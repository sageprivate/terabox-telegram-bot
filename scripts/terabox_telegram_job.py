#!/usr/bin/env python3
"""
MSMxS.A.G.E — TeraBox Full Video Telegram Downloader (GitHub Actions Backend v4 Turbo)

High-speed production pipeline:
1. Validates job_id and TeraBox share URL against strict domain allowlist.
2. Resolves downloadable media + optional HLS fallback via layered resolvers:
   - Custom TERABOX_RESOLVER_URL (if set)
   - Native TeraBox Web API (with optional TERABOX_NDUS_COOKIE + folder recursion)
   - FlowVideo Edge Worker (/internal/resolve) & Direct fallback
3. Turbo disk-backed download:
   - Primary: aria2c 16-connection parallel downloader (with Python 8-thread HTTP Range fallback)
   - Smart Throttle Watchdog: if direct TeraBox dlink is throttled (<450 KB/s sustained for 35s on
     files >40 MB) and an HLS video stream is available, auto-switches to 12-thread Parallel HLS
     segment download + lossless FFmpeg remux!
   - Live progress (% + MB + MB/s) printed every 5s in GitHub logs & sent to Telegram.
   - Optional lossless MKV -> MP4 remux for native Telegram inline playback.
4. Turbo MTProto Upload:
   - Parallel SaveBigFilePartRequest uploader (6 concurrent 512 KB workers) for files > 10 MB,
     with FloodWait handling, retries, and safe fallback to standard Telethon send_file.
   - Verifies backup message ID in private backup channel.
5. Triggers Cloudflare Worker server-side copyMessage delivery to the original requesting user.

Made by MSMxS.A.G.E
"""

from __future__ import annotations

import asyncio
import concurrent.futures
import hashlib
import ipaddress
import json
import logging
import math
import mimetypes
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Optional
from urllib.parse import parse_qs, unquote, urlencode, urljoin, urlparse

import requests
from telethon import TelegramClient
from telethon.errors import (
    ChannelPrivateError,
    ChatAdminRequiredError,
    ChatWriteForbiddenError,
    FloodWaitError,
    RPCError,
)
from telethon.sessions import MemorySession, StringSession
from telethon.tl.functions.upload import SaveBigFilePartRequest
from telethon.tl.types import (
    DocumentAttributeFilename,
    DocumentAttributeVideo,
    InputFileBig,
    PeerChannel,
)

# ---------------------------------------------------------------------------
# Constants & Allowlists
# ---------------------------------------------------------------------------

BRAND_FOOTER = "Made by MSMxS.A.G.E"

ALLOWED_TERABOX_DOMAINS: frozenset[str] = frozenset(
    {
        "terabox.com",
        "teraboxapp.com",
        "1024terabox.com",
        "1024terabox.app",
        "1024tera.com",
        "terabox.app",
        "teraboxlink.com",
        "teraboxshare.com",
        "terasharelink.com",
        "terafileshare.com",
        "teraboxurl.com",
        "terabox.fun",
        "terabox.club",
        "dubox.com",
        "4funbox.com",
        "mirrobox.com",
        "nephobox.com",
        "freeterabox.com",
        "momerybox.com",
        "tibibox.com",
    }
)

NATIVE_TERABOX_HOSTS = (
    "www.1024terabox.com",
    "www.terabox.app",
    "www.terabox.com",
    "www.teraboxapp.com",
)

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Safari/537.36"
)

JOB_ID_PATTERN = re.compile(r"^tb_[A-Za-z0-9_-]{8,64}$")
SURL_PATTERN = re.compile(r"^[A-Za-z0-9_-]{6,64}$")
SHARE_CODE_PATH_RE = re.compile(r"/s/([A-Za-z0-9_-]{4,64})")

BOT_MAX_UPLOAD_BYTES = 2000 * 1024 * 1024  # 2000 MiB standard bot MTProto limit
PREMIUM_MAX_UPLOAD_BYTES = 4000 * 1024 * 1024  # 4000 MiB optional user-session limit

DOWNLOAD_CHUNK_BYTES = 1024 * 1024  # 1 MiB
MAX_REDIRECT_HOPS = 10
HTTP_TIMEOUT_SECONDS = 35
DOWNLOAD_READ_TIMEOUT_SECONDS = 60
MAX_DOWNLOAD_RETRIES = 3
MAX_UPLOAD_RETRIES = 3
MAX_FLOODWAIT_SECONDS = 300
MIN_VALID_VIDEO_BYTES = 1024

# Turbo speed settings (v5)
ARIA2_CONNECTIONS = 16
PYTHON_RANGE_WORKERS = 8
HLS_SEGMENT_WORKERS = 24
MTPROTO_UPLOAD_WORKERS = 8
MTPROTO_PART_SIZE = 512 * 1024  # 512 KB (Telegram max part size)

# Fast throttle watchdog: if >25 MB file stays below 1.0 MB/s after 12s, auto-switch to 24x Parallel HLS!
THROTTLE_FILE_MIN_BYTES = 25 * 1024 * 1024
THROTTLE_WARMUP_SEC = 6.0
THROTTLE_CHECK_AFTER_SEC = 6.0
THROTTLE_MIN_SPEED_BPS = 1024 * 1024  # 1.0 MB/s

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".mov", ".webm", ".avi", ".m4v", ".ts", ".flv", ".3gp"}
NON_MEDIA_CONTENT_TYPES = ("text/html", "application/json", "application/xml")
HLS_CONTENT_TYPES = ("application/vnd.apple.mpegurl", "application/x-mpegurl", "audio/mpegurl")
BENIGN_ERROR_VALUES = {"", "0", "false", "none", "null", "ok", "success"}


# ---------------------------------------------------------------------------
# Typed Domain Exceptions
# ---------------------------------------------------------------------------

class JobError(Exception):
    def __init__(self, code: str, user_message: str, retriable: bool = False) -> None:
        super().__init__(user_message)
        self.code = code
        self.user_message = user_message
        self.retriable = retriable


class InvalidURLError(JobError):
    pass


class UnsupportedDomainError(JobError):
    pass


class DeletedShareError(JobError):
    pass


class PrivateShareError(JobError):
    pass


class PasswordProtectedShareError(JobError):
    pass


class ExpiredShareError(JobError):
    pass


class ResolverTimeoutError(JobError):
    pass


class ResolverAPIError(JobError):
    pass


class ResolverSchemaError(JobError):
    pass


class DownloadError(JobError):
    pass


class ThrottledDownloadError(DownloadError):
    """Internal signal that direct dlink is severely throttled and HLS fallback should run."""
    pass


class MediaValidationError(JobError):
    pass


class FileTooLargeError(JobError):
    pass


class MTProtoUploadError(JobError):
    pass


class BackupVerificationError(JobError):
    pass


# ---------------------------------------------------------------------------
# Secret Redaction Logging Filter
# ---------------------------------------------------------------------------

class SecretRedactingFilter(logging.Filter):
    SENSITIVE_QUERY_RE = re.compile(
        r"([?&](?:sign|sig|token|access_token|auth|expires|key|secret|s|hdnea|policy|ndus|jsToken|bdstoken)=)[^&\s]+",
        re.IGNORECASE,
    )

    def __init__(self, secrets_to_redact: list[str]) -> None:
        super().__init__()
        self._secrets = [s for s in secrets_to_redact if s and len(s) >= 6]

    def _redact(self, text: str) -> str:
        out = self.SENSITIVE_QUERY_RE.sub(r"\1[REDACTED]", text)
        for secret in self._secrets:
            if secret in out:
                out = out.replace(secret, "[REDACTED]")
        return out

    def filter(self, record: logging.LogRecord) -> bool:
        if isinstance(record.msg, str):
            record.msg = self._redact(record.msg)
        if record.args:
            if isinstance(record.args, tuple):
                record.args = tuple(
                    self._redact(a) if isinstance(a, str) else a for a in record.args
                )
            elif isinstance(record.args, dict):
                record.args = {
                    k: self._redact(v) if isinstance(v, str) else v
                    for k, v in record.args.items()
                }
        return True


def configure_logging(secrets_to_redact: list[str]) -> logging.Logger:
    logger = logging.getLogger("terabox_telegram_job")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    handler = logging.StreamHandler(sys.stdout)
    handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s"))
    handler.addFilter(SecretRedactingFilter(secrets_to_redact))
    logger.addHandler(handler)
    return logger


# ---------------------------------------------------------------------------
# URL Validation, Normalization, Sanitization & SSRF Guard
# ---------------------------------------------------------------------------

def validate_job_id(job_id: str) -> str:
    cleaned = (job_id or "").strip()
    if not JOB_ID_PATTERN.match(cleaned):
        raise InvalidURLError("INVALID_JOB_ID", "Invalid job identifier.")
    return cleaned


def is_allowed_terabox_host(hostname: str) -> bool:
    host = (hostname or "").lower().strip(".")
    if not host:
        return False
    for domain in ALLOWED_TERABOX_DOMAINS:
        if host == domain or host.endswith(f".{domain}"):
            return True
    return False


def validate_terabox_url(raw_url: str) -> str:
    url = (raw_url or "").strip()
    if not url or len(url) > 2048:
        raise InvalidURLError("INVALID_URL", "Please send a valid TeraBox share link.")

    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        raise InvalidURLError("INVALID_URL", "Only HTTP/HTTPS TeraBox links are supported.")
    if parsed.username or parsed.password:
        raise InvalidURLError("INVALID_URL", "URLs containing credentials are not allowed.")
    if not parsed.hostname:
        raise InvalidURLError("INVALID_URL", "The submitted link is missing a hostname.")
    if not is_allowed_terabox_host(parsed.hostname):
        raise UnsupportedDomainError(
            "UNSUPPORTED_DOMAIN",
            "This domain is not supported. Please send a valid TeraBox share link.",
        )

    qs = parse_qs(parsed.query)
    has_share_path = bool(SHARE_CODE_PATH_RE.search(parsed.path))
    has_surl_query = bool(qs.get("surl") and SURL_PATTERN.match(qs["surl"][0]))
    if not (has_share_path or has_surl_query):
        raise InvalidURLError(
            "INVALID_SHARE_PATH",
            "This does not look like a TeraBox share link (expected /s/... or ?surl=...).",
        )
    return url


def extract_share_code(share_url: str) -> Optional[str]:
    parsed = urlparse(share_url.strip())
    m = SHARE_CODE_PATH_RE.search(parsed.path)
    if m:
        return m.group(1)
    qs = parse_qs(parsed.query)
    surl_vals = qs.get("surl")
    if surl_vals and SURL_PATTERN.match(surl_vals[0]):
        return surl_vals[0]
    return None


def split_share_codes(share_url: str) -> tuple[str, str]:
    code = extract_share_code(share_url)
    if not code:
        raise InvalidURLError("INVALID_SHARE_PATH", "Could not extract TeraBox share code.")
    if len(code) > 8 and code.startswith("1"):
        return code, code[1:]
    return f"1{code}", code


def build_candidate_share_urls(share_url: str) -> list[str]:
    original = share_url.strip()
    candidates: list[str] = []
    code = extract_share_code(original)
    if code:
        with_one, no_one = split_share_codes(original)
        ordered = [
            f"https://www.terabox.app/wap/share/filelist?surl={with_one}",
            f"https://www.terabox.com/s/{with_one}",
            f"https://www.1024terabox.com/s/{with_one}",
            f"https://www.terabox.app/sharing/link?surl={no_one}",
            original,
        ]
        for cand in ordered:
            if cand not in candidates:
                candidates.append(cand)
    else:
        candidates.append(original)
    return candidates


def derive_worker_resolve_url(callback_url: str) -> Optional[str]:
    cb = (callback_url or "").strip()
    if cb.endswith("/internal/job-callback"):
        return cb[: -len("/internal/job-callback")] + "/internal/resolve"
    return None


def parse_ndus_cookie(raw_cookie: Optional[str]) -> dict[str, str]:
    val = (raw_cookie or "").strip()
    if not val:
        return {}
    if "=" not in val:
        return {"ndus": val}
    cookies: dict[str, str] = {}
    for part in val.split(";"):
        part = part.strip()
        if "=" in part:
            k, v = part.split("=", 1)
            k, v = k.strip(), v.strip()
            if k and v:
                cookies[k] = v
    return cookies


def _is_forbidden_ip(ip_str: str) -> bool:
    try:
        ip = ipaddress.ip_address(ip_str)
    except ValueError:
        return True
    return (
        ip.is_private
        or ip.is_loopback
        or ip.is_link_local
        or ip.is_multicast
        or ip.is_reserved
        or ip.is_unspecified
    )


def assert_safe_public_url(url: str) -> None:
    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        raise DownloadError("UNSAFE_URL", "Resolved media URL uses an unsupported scheme.")
    if not parsed.hostname or parsed.username or parsed.password:
        raise DownloadError("UNSAFE_URL", "Resolved media URL is malformed.")

    host = parsed.hostname.lower().strip(".")
    if host in {"localhost", "metadata.google.internal"} or host.endswith(".local"):
        raise DownloadError("SSRF_BLOCKED", "Resolved media host is not permitted.")

    try:
        ipaddress.ip_address(host)
        if _is_forbidden_ip(host):
            raise DownloadError("SSRF_BLOCKED", "Resolved media IP address is not permitted.")
        return
    except ValueError:
        pass

    try:
        infos = socket.getaddrinfo(host, parsed.port or (443 if parsed.scheme == "https" else 80))
    except socket.gaierror as exc:
        raise DownloadError(
            "DNS_FAILED",
            "Could not reach the media server. Please try again later.",
            retriable=True,
        ) from exc

    if not infos:
        raise DownloadError("DNS_FAILED", "Could not resolve media host.", retriable=True)

    for info in infos:
        ip_addr = info[4][0]
        if _is_forbidden_ip(ip_addr):
            raise DownloadError("SSRF_BLOCKED", "Resolved media host points to a private network.")


def sanitize_filename(name: str, default_ext: str = ".mp4") -> str:
    base = Path(name or "terabox_video").name
    base = re.sub(r"[\x00-\x1f<>:\"/\\|?*]+", "_", base).strip(" .")
    if not base:
        base = "terabox_video"

    stem = Path(base).stem[:140] or "terabox_video"
    ext = Path(base).suffix.lower()
    if ext not in VIDEO_EXTENSIONS:
        ext = default_ext
    return f"{stem}{ext}"


def _safe_preview(text: str, limit: int = 240) -> str:
    cleaned = re.sub(r"https?://\S+", "[URL]", str(text or ""))
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned[:limit]


def _sha256_file(path: Path) -> str:
    hasher = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(DOWNLOAD_CHUNK_BYTES)
            if not chunk:
                break
            hasher.update(chunk)
    return hasher.hexdigest()


# ---------------------------------------------------------------------------
# Data Models
# ---------------------------------------------------------------------------

@dataclass
class ResolvedMedia:
    download_url: str
    filename: str
    expected_size: Optional[int] = None
    thumbnail_url: Optional[str] = None
    extra_headers: dict[str, str] = field(default_factory=dict)
    cookies: dict[str, str] = field(default_factory=dict)
    is_hls: bool = False
    hls_fallback_url: Optional[str] = None
    hls_quality_label: Optional[str] = None
    quality_label: str = "Original"
    supports_range: bool = False
    source: str = "unknown"


@dataclass
class DownloadedVideo:
    file_path: Path
    filename: str
    file_size: int
    sha256: str
    mime_type: str
    duration: int
    width: int
    height: int
    thumbnail_path: Optional[Path] = None


@dataclass
class BackupResult:
    channel_id: int
    message_id: int
    file_size: int
    filename: str


# ---------------------------------------------------------------------------
# Strategy 2: Native TeraBox Web Share Resolver
# ---------------------------------------------------------------------------

class NativeTeraBoxResolver:
    JSTOKEN_PATTERNS = (
        re.compile(r'fn%28%22([A-Fa-f0-9]{32,256})%22%29'),
        re.compile(r'fn\(["\']([A-Fa-f0-9]{32,256})["\']\)'),
        re.compile(r'"jsToken"\s*:\s*"([A-Fa-f0-9]{32,256})"'),
        re.compile(r'jsToken\s*=\s*["\']([A-Fa-f0-9]{32,256})["\']'),
    )

    def __init__(
        self,
        ndus_cookie: Optional[str] = None,
        timeout: int = HTTP_TIMEOUT_SECONDS,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.cookies_seed = parse_ndus_cookie(ndus_cookie)
        self.has_ndus = "ndus" in self.cookies_seed
        self.timeout = timeout
        self.logger = logger or logging.getLogger(__name__)

    @classmethod
    def extract_js_token(cls, html: str) -> str:
        for pat in cls.JSTOKEN_PATTERNS:
            m = pat.search(html or "")
            if m:
                return m.group(1)
        return ""

    @staticmethod
    def _classify_errno(errno: Any, errmsg: str = "") -> None:
        try:
            code = int(errno)
        except (TypeError, ValueError):
            code = -999
        if code == 0:
            return
        if code in (-1, 105, 115, 145, 31066, -12):
            raise DeletedShareError("DELETED_SHARE", "This TeraBox share has been deleted or expired.")
        if code in (-9, 9013, 9019):
            raise PasswordProtectedShareError(
                "PASSWORD_PROTECTED",
                "This TeraBox share is password-protected or requires an extraction code.",
            )
        if code in (400141, 4000023, -6):
            raise ResolverAPIError(
                "TERABOX_AUTH_REQUIRED",
                "TeraBox temporarily blocked access to this link. Please try again shortly.",
                retriable=False,
            )
        raise ResolverAPIError(
            f"TERABOX_ERRNO_{code}",
            f"TeraBox returned an error (code {code}). {_safe_preview(errmsg)}".strip(),
            retriable=False,
        )

    @staticmethod
    def _is_video_item(item: dict[str, Any]) -> bool:
        if str(item.get("isdir", "0")) == "1":
            return False
        category = str(item.get("category", ""))
        name = str(item.get("server_filename") or item.get("filename") or "").lower()
        return category == "1" or any(name.endswith(ext) for ext in VIDEO_EXTENSIONS)

    def _pick_best_file(
        self,
        session: requests.Session,
        base: str,
        shorturl_param: str,
        js_token: str,
        share_id: Any,
        uk: Any,
        items: list[dict[str, Any]],
        depth: int = 0,
    ) -> Optional[dict[str, Any]]:
        videos = [it for it in items if isinstance(it, dict) and self._is_video_item(it)]
        if videos:
            videos.sort(key=lambda x: int(x.get("size") or 0), reverse=True)
            return videos[0]

        if depth < 2:
            dirs = [it for it in items if isinstance(it, dict) and str(it.get("isdir", "0")) == "1"]
            for folder in dirs[:5]:
                folder_path = folder.get("path")
                if not folder_path:
                    continue
                sub_params = {
                    "app_id": "250528",
                    "web": "1",
                    "channel": "dubox",
                    "clienttype": "0",
                    "jsToken": js_token,
                    "shorturl": shorturl_param,
                    "dir": folder_path,
                    "root": "0",
                    "page": "1",
                    "num": "20",
                }
                if share_id and uk:
                    sub_params["shareid"] = str(share_id)
                    sub_params["uk"] = str(uk)
                try:
                    resp = session.get(f"{base}/share/list", params=sub_params, timeout=self.timeout)
                    sub_data = resp.json()
                    if int(sub_data.get("errno", -1)) == 0 and isinstance(sub_data.get("list"), list):
                        found = self._pick_best_file(
                            session, base, shorturl_param, js_token, share_id, uk, sub_data["list"], depth + 1
                        )
                        if found:
                            return found
                except Exception:
                    continue

        files = [it for it in items if isinstance(it, dict) and str(it.get("isdir", "0")) != "1"]
        if files:
            files.sort(key=lambda x: int(x.get("size") or 0), reverse=True)
            return files[0]
        return None

    def _probe_direct_url(
        self,
        url: str,
        headers: dict[str, str],
        cookies: dict[str, str],
    ) -> tuple[bool, str, bool, Optional[int], float]:
        """
        Probes candidate URL following redirects manually (SSRF-safe) AND measures real
        download throughput over a ~1 MB sample (capped at 2.5s) so throttled links are
        detected instantly instead of wasting 12-50 seconds.
        Returns (ok, final_url, supports_range, total_size, speed_mbps).
        """
        try:
            probe_headers = {**headers, "Range": "bytes=0-1048575"}
            s = requests.Session()
            s.cookies.update(cookies)
            resp, final_url = _open_safe_stream_with_final_url(
                url, headers=probe_headers, session=s, timeout=(10, 12)
            )
            with resp:
                ct = (resp.headers.get("Content-Type") or "").lower()
                ok = resp.status_code in (200, 206) and not any(bad in ct for bad in NON_MEDIA_CONTENT_TYPES)
                supports_range = resp.status_code == 206 or "bytes" in (
                    resp.headers.get("Accept-Ranges") or ""
                ).lower()
                total_size: Optional[int] = None
                cr = resp.headers.get("Content-Range") or ""
                if "/" in cr:
                    tail = cr.rsplit("/", 1)[-1].strip()
                    if tail.isdigit():
                        total_size = int(tail)
                elif resp.status_code == 200:
                    cl = resp.headers.get("Content-Length") or ""
                    if cl.isdigit():
                        total_size = int(cl)

                speed_mbps = 0.0
                if ok:
                    t0 = time.monotonic()
                    read_b = 0
                    for chunk in resp.iter_content(chunk_size=65536):
                        if not chunk:
                            continue
                        read_b += len(chunk)
                        if read_b >= 1048576 or (time.monotonic() - t0) >= 2.2:
                            break
                    elapsed = max(time.monotonic() - t0, 0.05)
                    speed_mbps = (read_b / (1024 * 1024)) / elapsed

                self.logger.info(
                    "Native dlink probe -> HTTP %s | Content-Type=%s | range=%s | speed=%.2f MB/s | ok=%s",
                    resp.status_code,
                    ct or "unknown",
                    supports_range,
                    speed_mbps,
                    ok,
                )
                return ok, final_url, supports_range, total_size, speed_mbps
        except Exception as exc:
            self.logger.warning("Native dlink probe failed: %s", type(exc).__name__)
            return False, url, False, None, 0.0

    def _try_share_download(
        self,
        session: requests.Session,
        base: str,
        js_token: str,
        share_id: Any,
        uk: Any,
        sign: Any,
        timestamp: Any,
        fs_id: Any,
    ) -> Optional[str]:
        if not (share_id and uk and sign and timestamp and fs_id):
            return None
        try:
            params = {
                "app_id": "250528",
                "web": "1",
                "channel": "dubox",
                "clienttype": "0",
                "jsToken": js_token,
                "sign": str(sign),
                "timestamp": str(timestamp),
                "shareid": str(share_id),
                "uk": str(uk),
                "primaryid": str(share_id),
                "product": "share",
                "nozip": "0",
                "fid_list": f"[{fs_id}]",
            }
            resp = session.get(f"{base}/share/download", params=params, timeout=self.timeout)
            data = resp.json()
            self.logger.info("Native /share/download -> HTTP %s | errno=%r", resp.status_code, data.get("errno"))
            if int(data.get("errno", -1)) == 0:
                if isinstance(data.get("dlink"), str) and data["dlink"].startswith("http"):
                    return data["dlink"]
                lst = data.get("list")
                if isinstance(lst, list) and lst and isinstance(lst[0], dict):
                    dl = lst[0].get("dlink")
                    if isinstance(dl, str) and dl.startswith("http"):
                        return dl
        except Exception as exc:
            self.logger.warning("Native /share/download error: %s", type(exc).__name__)
        return None

    def _try_hls_streaming(
        self,
        session: requests.Session,
        base: str,
        js_token: str,
        share_id: Any,
        uk: Any,
        sign: Any,
        timestamp: Any,
        fs_id: Any,
    ) -> tuple[Optional[str], Optional[str]]:
        if not (share_id and uk and fs_id):
            return None, None
        for stream_type, label in (
            ("M3U8_AUTO_1080", "1080p HD"),
            ("M3U8_AUTO_720", "720p HD"),
            ("M3U8_AUTO_480", "480p"),
            ("M3U8_AUTO_360", "360p"),
        ):
            params = {
                "uk": str(uk),
                "shareid": str(share_id),
                "type": stream_type,
                "fid": str(fs_id),
                "sign": str(sign or ""),
                "timestamp": str(timestamp or ""),
                "jsToken": js_token,
                "esl": "1",
                "isplayer": "1",
                "ehps": "1",
                "clienttype": "0",
                "app_id": "250528",
                "web": "1",
                "channel": "dubox",
            }
            stream_url = f"{base}/share/streaming?{urlencode(params)}"
            try:
                resp = session.get(stream_url, timeout=12)
                text = resp.text or ""
                if resp.status_code == 200 and "#EXTM3U" in text:
                    self.logger.info("Native HLS stream verified (%s).", stream_type)
                    return stream_url, label
            except Exception:
                continue
        return None, None

    def resolve(self, share_url: str) -> ResolvedMedia:
        code_with_1, surl_no_1 = split_share_codes(share_url)
        orig_host = (urlparse(share_url).hostname or "").lower()
        hosts: list[str] = []
        if orig_host:
            pref = orig_host if orig_host.startswith("www.") else f"www.{orig_host}"
            hosts.append(pref)
        for h in NATIVE_TERABOX_HOSTS:
            if h not in hosts:
                hosts.append(h)

        last_err: Optional[Exception] = None

        for host in hosts[:3]:
            base = f"https://{host}"
            session = requests.Session()
            session.headers.update(
                {
                    "User-Agent": BROWSER_UA,
                    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Referer": f"{base}/",
                }
            )
            if self.cookies_seed:
                for ck, cv in self.cookies_seed.items():
                    session.cookies.set(ck, cv)

            try:
                page_url = f"{base}/sharing/link?surl={surl_no_1}"
                self.logger.info(
                    "Native TeraBox: loading share page on %s (ndus=%s).",
                    host,
                    "yes" if self.has_ndus else "no",
                )
                page_resp = session.get(page_url, timeout=self.timeout, allow_redirects=True)
                final_parsed = urlparse(page_resp.url)
                if final_parsed.hostname and is_allowed_terabox_host(final_parsed.hostname):
                    base = f"{final_parsed.scheme}://{final_parsed.hostname}"

                js_token = self.extract_js_token(page_resp.text)
                if not js_token:
                    alt_resp = session.get(f"{base}/s/{code_with_1}", timeout=self.timeout, allow_redirects=True)
                    js_token = self.extract_js_token(alt_resp.text)

                self.logger.info(
                    "Native TeraBox (%s): page HTTP %s | jsToken=%s | cookies=%d",
                    host,
                    page_resp.status_code,
                    "found" if js_token else "missing",
                    len(session.cookies),
                )

                session.headers.update(
                    {
                        "Accept": "application/json, text/plain, */*",
                        "X-Requested-With": "XMLHttpRequest",
                        "Referer": page_resp.url or page_url,
                    }
                )

                info_data: Optional[dict[str, Any]] = None
                used_shorturl = surl_no_1
                for ep, surl_val in [
                    ("/api/shorturlinfo", code_with_1),
                    ("/api/shorturlinfo", surl_no_1),
                    ("/share/list", code_with_1),
                    ("/share/list", surl_no_1),
                ]:
                    params = {
                        "app_id": "250528",
                        "web": "1",
                        "channel": "dubox",
                        "clienttype": "0",
                        "shorturl": surl_val,
                        "root": "1",
                    }
                    if js_token:
                        params["jsToken"] = js_token
                    resp = session.get(f"{base}{ep}", params=params, timeout=self.timeout)
                    try:
                        data = resp.json()
                    except ValueError:
                        continue

                    errno = data.get("errno")
                    self.logger.info(
                        "Native %s (shorturl=%s) -> HTTP %s | errno=%r | items=%d",
                        ep,
                        "1+surl" if surl_val == code_with_1 else "surl",
                        resp.status_code,
                        errno,
                        len(data.get("list") or []) if isinstance(data.get("list"), list) else 0,
                    )
                    if errno == 0 and isinstance(data.get("list"), list) and data["list"]:
                        info_data = data
                        used_shorturl = surl_val
                        break
                    if errno in (-1, 105, 115, 145, 31066, -9, 9013):
                        self._classify_errno(errno, str(data.get("errmsg") or ""))

                if not info_data:
                    last_err = ResolverAPIError(
                        "NATIVE_TERABOX_NO_LIST",
                        "TeraBox did not return file metadata for this link.",
                        retriable=True,
                    )
                    continue

                share_id = info_data.get("shareid") or info_data.get("share_id")
                uk = info_data.get("uk")
                sign = info_data.get("sign")
                timestamp = info_data.get("timestamp")

                target_item = self._pick_best_file(
                    session, base, used_shorturl, js_token, share_id, uk, info_data["list"]
                )
                if not target_item:
                    raise DeletedShareError("NO_VIDEO_IN_SHARE", "No video file was found inside this TeraBox share.")

                raw_name = str(
                    target_item.get("server_filename") or target_item.get("filename") or "terabox_video.mp4"
                )
                filename = sanitize_filename(raw_name)
                expected_size = None
                raw_sz = target_item.get("size")
                if isinstance(raw_sz, int) and raw_sz > 0:
                    expected_size = raw_sz
                elif isinstance(raw_sz, str) and raw_sz.isdigit() and int(raw_sz) > 0:
                    expected_size = int(raw_sz)

                fs_id = target_item.get("fs_id")
                cookie_dict = session.cookies.get_dict()
                dl_headers = {
                    "User-Agent": BROWSER_UA,
                    "Accept": "*/*",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Referer": f"{base}/",
                }

                # Pre-check fast HLS fallback URL for videos >= 25 MB
                hls_fallback, hls_label = (None, None)
                if expected_size and expected_size >= THROTTLE_FILE_MIN_BYTES:
                    hls_fallback, hls_label = self._try_hls_streaming(
                        session, base, js_token, share_id, uk, sign, timestamp, fs_id
                    )

                def _choose_fastest(
                    final_url: str,
                    supports_range: bool,
                    probed_size: Optional[int],
                    speed_mbps: float,
                    src_tag: str,
                ) -> ResolvedMedia:
                    real_size = probed_size or expected_size
                    if (
                        hls_fallback
                        and real_size
                        and real_size >= THROTTLE_FILE_MIN_BYTES
                        and speed_mbps < 0.9
                    ):
                        self.logger.info(
                            "Direct probe speed %.2f MB/s is throttled for %.1f MB video -> instant 24x HLS launch!",
                            speed_mbps,
                            real_size / (1024 * 1024),
                        )
                        return ResolvedMedia(
                            download_url=hls_fallback,
                            filename=sanitize_filename(Path(filename).stem + ".mp4"),
                            expected_size=None,
                            extra_headers=dl_headers,
                            cookies=cookie_dict,
                            is_hls=True,
                            quality_label=hls_label or "HD",
                            source=f"instant_hls:{host}",
                        )
                    return ResolvedMedia(
                        download_url=final_url,
                        filename=filename,
                        expected_size=real_size,
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=False,
                        hls_fallback_url=hls_fallback,
                        hls_quality_label=hls_label,
                        quality_label="Original Quality",
                        supports_range=supports_range,
                        source=src_tag,
                    )

                # Candidate 1: direct dlink from list response
                dlink = target_item.get("dlink")
                if isinstance(dlink, str) and dlink.startswith(("http://", "https://")):
                    ok, final_url, supports_range, probed_size, speed_mbps = self._probe_direct_url(
                        dlink, dl_headers, cookie_dict
                    )
                    if ok:
                        return _choose_fastest(
                            final_url, supports_range, probed_size, speed_mbps, f"native_dlink:{host}"
                        )

                # Candidate 2: /share/download
                dl2 = self._try_share_download(
                    session, base, js_token, share_id, uk, sign, timestamp, fs_id
                )
                if dl2:
                    ok, final_url, supports_range, probed_size, speed_mbps = self._probe_direct_url(
                        dl2, dl_headers, cookie_dict
                    )
                    if ok:
                        return _choose_fastest(
                            final_url, supports_range, probed_size, speed_mbps, f"native_share_download:{host}"
                        )

                # Candidate 3: HLS /share/streaming directly
                if not hls_fallback:
                    hls_fallback, hls_label = self._try_hls_streaming(
                        session, base, js_token, share_id, uk, sign, timestamp, fs_id
                    )
                if hls_fallback:
                    return ResolvedMedia(
                        download_url=hls_fallback,
                        filename=sanitize_filename(Path(filename).stem + ".mp4"),
                        expected_size=None,
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=True,
                        quality_label=hls_label or "Turbo Stream",
                        source=f"native_hls:{host}",
                    )

                last_err = ResolverAPIError(
                    "TERABOX_DLINK_REJECTED",
                    "This TeraBox video could not be accessed right now. Please try again later.",
                    retriable=False,
                )

            except (DeletedShareError, PasswordProtectedShareError, PrivateShareError, ExpiredShareError):
                raise
            except requests.Timeout as exc:
                last_err = ResolverTimeoutError(
                    "NATIVE_TERABOX_TIMEOUT",
                    "TeraBox timed out while loading share details.",
                    retriable=True,
                )
                self.logger.warning("Native TeraBox (%s) timed out: %s", host, exc)
            except Exception as exc:
                last_err = exc if isinstance(exc, JobError) else ResolverAPIError(
                    "NATIVE_TERABOX_ERROR",
                    "Could not resolve directly from TeraBox.",
                    retriable=True,
                )
                self.logger.warning("Native TeraBox (%s) failed: %s", host, exc)

        assert last_err is not None
        raise last_err


# ---------------------------------------------------------------------------
# Strategy 1, 3 & 4: FlowVideo + External Resolver Orchestrator
# ---------------------------------------------------------------------------

class FlowVideoResolver:
    BASE_URL = "https://flowvideoplayer.com"
    CSRF_META_RE = re.compile(
        r"""<meta\b[^>]*name\s*=\s*["']csrf-token["'][^>]*content\s*=\s*["']([^"']+)["']""",
        re.IGNORECASE,
    )
    CSRF_META_REV_RE = re.compile(
        r"""<meta\b[^>]*content\s*=\s*["']([^"']+)["'][^>]*name\s*=\s*["']csrf-token["']""",
        re.IGNORECASE,
    )

    def __init__(
        self,
        external_resolver_url: Optional[str] = None,
        worker_resolve_url: Optional[str] = None,
        worker_auth_secret: Optional[str] = None,
        ndus_cookie: Optional[str] = None,
        timeout: int = HTTP_TIMEOUT_SECONDS,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.external_resolver_url = (external_resolver_url or "").strip() or None
        self.worker_resolve_url = (worker_resolve_url or "").strip() or None
        self.worker_auth_secret = (worker_auth_secret or "").strip() or None
        self.ndus_cookie = (ndus_cookie or "").strip() or None
        self.timeout = timeout
        self.logger = logger or logging.getLogger(__name__)
        self.session = requests.Session()
        self.csrf_token = ""
        self.fingerprint = self._generate_fingerprint()
        self.session.headers.update(self._build_headers(self.fingerprint))

    @staticmethod
    def _pick(items: list[Any]) -> Any:
        return items[secrets.randbelow(len(items))]

    def _generate_fingerprint(self) -> dict[str, Any]:
        os_choice = self._pick(["Win", "Mac", "And"])
        cpu = self._pick([4, 8, 12, 16])
        memory = self._pick([4, 8, 16, 32])
        lang = self._pick(["en-US", "en-GB"])
        backup_token = secrets.token_hex(32)

        if os_choice == "Win":
            platform, vendor, ua = "Win32", "Google Inc.", BROWSER_UA
            webgl_vendor = "Google Inc. (NVIDIA)"
            webgl_renderer = f"ANGLE (NVIDIA, NVIDIA GeForce RTX {30 + secrets.randbelow(20)}60 Direct3D11 vs_5_0 ps_5_0)"
            touch = secrets.randbelow(2) * 10
        elif os_choice == "Mac":
            platform, vendor = "MacIntel", "Apple Computer, Inc."
            ua = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Safari/537.36"
            webgl_vendor = "Apple Inc."
            webgl_renderer = f"ANGLE (Apple, Apple M{1 + secrets.randbelow(3)}, OpenGL ES 3.0)"
            touch = 0
        else:
            platform, vendor = "Linux armv81", "Google Inc."
            ua = "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Mobile Safari/537.36"
            webgl_vendor = "Google Inc. (Qualcomm)"
            webgl_renderer = f"ANGLE (Qualcomm, Adreno (TM) {610 + secrets.randbelow(130)}, OpenGL ES 3.2)"
            touch = 1 + secrets.randbelow(10)

        return {
            "cpu": cpu,
            "memory": memory,
            "touch": touch,
            "platform": platform,
            "lang": lang,
            "vendor": vendor,
            "webgl_vendor": webgl_vendor,
            "webgl_renderer": webgl_renderer,
            "ua": ua,
            "backup_token": backup_token,
        }

    def _build_headers(self, fp: dict[str, Any]) -> dict[str, str]:
        is_win = "Win" in str(fp.get("platform", ""))
        is_mac = "Mac" in str(fp.get("platform", ""))
        return {
            "accept": "application/json",
            "accept-language": str(fp.get("lang", "en-US")),
            "cache-control": "no-cache",
            "content-type": "application/json",
            "origin": self.BASE_URL,
            "pragma": "no-cache",
            "priority": "u=1, i",
            "referer": f"{self.BASE_URL}/",
            "user-agent": str(fp.get("ua", "")),
            "sec-fetch-dest": "empty",
            "sec-fetch-mode": "cors",
            "sec-fetch-site": "same-origin",
            "sec-ch-ua": '"Chromium";v="127", "Not)A;Brand";v="99", "Google Chrome";v="127"',
            "sec-ch-ua-mobile": "?0" if (is_win or is_mac) else "?1",
            "sec-ch-ua-platform": '"Windows"' if is_win else '"macOS"' if is_mac else '"Android"',
        }

    @classmethod
    def extract_csrf(cls, html: str) -> str:
        match = cls.CSRF_META_RE.search(html or "") or cls.CSRF_META_REV_RE.search(html or "")
        return match.group(1).strip() if match else ""

    def _reset_session(self) -> None:
        self.session = requests.Session()
        self.csrf_token = ""
        self.fingerprint = self._generate_fingerprint()
        self.session.headers.update(self._build_headers(self.fingerprint))

    def _init_session(self) -> None:
        home_resp = self.session.get(f"{self.BASE_URL}/", timeout=self.timeout)
        if home_resp.status_code >= 400:
            raise ResolverAPIError("RESOLVER_HTTP", f"Resolver init failed (HTTP {home_resp.status_code}).")
        self.csrf_token = self.extract_csrf(home_resp.text) or unquote(
            self.session.cookies.get("XSRF-TOKEN") or ""
        )
        if not self.csrf_token:
            raise ResolverAPIError("RESOLVER_CSRF_MISSING", "Missing CSRF token.")
        init_resp = self.session.post(
            f"{self.BASE_URL}/device/init",
            json=self.fingerprint,
            headers={"x-csrf-token": self.csrf_token, "x-requested-with": "XMLHttpRequest"},
            timeout=self.timeout,
        )
        if init_resp.status_code >= 400:
            raise ResolverAPIError("RESOLVER_INIT_FAILED", f"Device init failed (HTTP {init_resp.status_code}).")

    def _query_worker_edge(self, target: str) -> Optional[Any]:
        if not (self.worker_resolve_url and self.worker_auth_secret):
            return None
        assert_safe_public_url(self.worker_resolve_url)
        try:
            resp = requests.post(
                self.worker_resolve_url,
                json={"url": target},
                headers={
                    "Authorization": f"Bearer {self.worker_auth_secret}",
                    "Accept": "application/json",
                    "Content-Type": "application/json",
                },
                timeout=self.timeout,
            )
        except requests.RequestException:
            return None
        if resp.status_code == 404:
            return None
        try:
            payload = resp.json()
        except ValueError:
            return None
        if isinstance(payload, dict) and payload.get("ok") is True and "data" in payload:
            return payload["data"]
        if resp.status_code >= 400:
            msg = str(payload.get("error") or payload.get("message") or "") if isinstance(payload, dict) else ""
            self._classify_error_message(msg, resp.status_code)
        return payload

    def query_raw(self, share_url: str, *, use_direct: bool = False) -> Any:
        target = share_url.strip()
        if self.external_resolver_url and not use_direct:
            assert_safe_public_url(self.external_resolver_url)
            resp = requests.post(
                self.external_resolver_url,
                json={"url": target},
                timeout=self.timeout,
                headers={"Accept": "application/json", "Content-Type": "application/json"},
            )
        else:
            if not self.csrf_token:
                self._init_session()
            resp = self.session.post(
                f"{self.BASE_URL}/telegram/bot/search/video",
                json={"url": target},
                headers={"x-csrf-token": self.csrf_token, "x-requested-with": "XMLHttpRequest"},
                timeout=self.timeout,
            )
        payload = resp.json()
        if resp.status_code >= 400:
            msg = str(payload.get("message") or payload.get("error") or "") if isinstance(payload, dict) else ""
            self._classify_error_message(msg, resp.status_code)
        return payload

    @staticmethod
    def _is_truthy_error(val: Any) -> bool:
        if val is None or val is False or val == 0:
            return False
        if isinstance(val, str):
            return val.strip().lower() not in BENIGN_ERROR_VALUES
        return True

    @staticmethod
    def _classify_error_message(message: str, status_code: int = 200) -> None:
        lower = (message or "").lower()
        if any(k in lower for k in ("password", "passcode", "extract code", "pwd")):
            raise PasswordProtectedShareError("PASSWORD_PROTECTED", "This TeraBox link is password-protected.")
        if any(k in lower for k in ("private", "unauthorized", "permission", "access denied")):
            raise PrivateShareError("PRIVATE_SHARE", "This TeraBox link is private or restricted.")
        if any(k in lower for k in ("deleted", "removed", "not found", "does not exist", "no file")):
            raise DeletedShareError("DELETED_SHARE", "This TeraBox share has been deleted or has no video.")
        if any(k in lower for k in ("expired", "share expired")):
            raise ExpiredShareError("EXPIRED_SHARE", "This TeraBox share link has expired.")
        if status_code >= 500:
            raise ResolverAPIError("RESOLVER_SERVER_ERROR", "Resolver temporarily unavailable.", retriable=True)
        if status_code >= 400:
            raise ResolverAPIError("RESOLVER_CLIENT_ERROR", "Could not resolve this TeraBox link.")

    def parse_response(self, payload: Any) -> ResolvedMedia:
        if not isinstance(payload, dict):
            raise ResolverSchemaError("RESOLVER_UNEXPECTED_SCHEMA", "Resolver returned unrecognized format.")
        ok_flag = payload.get("ok")
        status_flag = payload.get("status")
        success_flag = payload.get("success")
        raw_error = payload.get("error")
        raw_message = payload.get("message") or payload.get("msg") or ""
        combined = " | ".join(
            p for p in (str(raw_error).strip() if self._is_truthy_error(raw_error) else "", str(raw_message).strip()) if p
        )
        if (
            ok_flag is False
            or status_flag is False
            or success_flag is False
            or (isinstance(status_flag, str) and status_flag.lower() in {"error", "fail", "failed", "false"})
            or self._is_truthy_error(raw_error)
        ):
            self._classify_error_message(combined, status_code=400)

        for item in self._collect_media_objects(payload):
            media = self._extract_from_item(item)
            if media is not None:
                return media

        raise ResolverSchemaError("RESOLVER_NO_MEDIA_URL", "No downloadable video URL returned.")

    def _collect_media_objects(
        self, node: Any, depth: int = 0, inherited: Optional[dict[str, Any]] = None
    ) -> list[dict[str, Any]]:
        if depth > 6:
            return []
        found: list[dict[str, Any]] = []
        meta_keys = ("filename", "file_name", "server_filename", "title", "name", "size_bytes", "file_size", "size")
        if isinstance(node, dict):
            merged = dict(inherited or {})
            merged.update(node)
            found.append(merged)
            next_inh = {k: merged[k] for k in meta_keys if k in merged and merged[k] is not None}
            for key in ("data", "result", "video", "videos", "file", "files", "list", "items", "medias", "links"):
                child = node.get(key)
                if isinstance(child, (dict, list)):
                    found.extend(self._collect_media_objects(child, depth + 1, next_inh))
        elif isinstance(node, list):
            for elem in node[:20]:
                if isinstance(elem, (dict, list)):
                    found.extend(self._collect_media_objects(elem, depth + 1, inherited))
        return found

    def _extract_from_item(self, item: dict[str, Any]) -> Optional[ResolvedMedia]:
        url_keys = (
            "download_url", "downloadUrl", "direct_link", "directLink", "fast_download_link",
            "fastDownloadLink", "dlink", "download_link", "proxy_url", "video_url", "play_url",
            "stream_url", "m3u8", "hd", "sd", "url", "link",
        )
        download_url = ""
        for key in url_keys:
            val = item.get(key)
            if isinstance(val, str) and val.startswith(("http://", "https://")):
                parsed = urlparse(val)
                if is_allowed_terabox_host(parsed.hostname or "") and ("/s/" in parsed.path or "surl=" in parsed.query):
                    continue
                if key in ("url", "link") and any(
                    parsed.path.lower().endswith(ext) for ext in (".jpg", ".jpeg", ".png", ".webp")
                ):
                    continue
                download_url = val
                break
        if not download_url:
            return None

        raw_name = (
            item.get("filename") or item.get("file_name") or item.get("server_filename") or item.get("title") or "terabox_video.mp4"
        )
        filename = sanitize_filename(str(raw_name))
        raw_sz = item.get("size_bytes") or item.get("file_size") or item.get("size")
        expected_size = int(raw_sz) if (isinstance(raw_sz, int) and raw_sz > 0) or (isinstance(raw_sz, str) and raw_sz.isdigit() and int(raw_sz) > 0) else None
        is_hls = ".m3u8" in urlparse(download_url).path.lower() or "m3u8" in download_url.lower()
        return ResolvedMedia(
            download_url=download_url,
            filename=filename,
            expected_size=None if is_hls else expected_size,
            extra_headers={"User-Agent": BROWSER_UA, "Accept": "*/*"},
            is_hls=is_hls,
            source="flowvideo_or_external",
        )

    def resolve(self, share_url: str) -> ResolvedMedia:
        candidates = build_candidate_share_urls(share_url)
        last_error: Optional[Exception] = None

        if self.external_resolver_url:
            for idx, cand in enumerate(candidates[:3]):
                try:
                    self.logger.info("Strategy 1 (External resolver) format %d/3.", idx + 1)
                    payload = self.query_raw(cand, use_direct=False)
                    media = self.parse_response(payload)
                    assert_safe_public_url(media.download_url)
                    return media
                except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                    raise
                except Exception as exc:
                    last_error = exc if isinstance(exc, JobError) else ResolverAPIError("EXT_ERR", str(exc))

        try:
            self.logger.info("Strategy 2: Resolving via Native TeraBox Web API.")
            native = NativeTeraBoxResolver(
                ndus_cookie=self.ndus_cookie,
                timeout=self.timeout,
                logger=self.logger,
            )
            media = native.resolve(share_url)
            assert_safe_public_url(media.download_url)
            self.logger.info("Native TeraBox resolved successfully via %s.", media.source)
            return media
        except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
            raise
        except JobError as exc:
            last_error = exc
            self.logger.warning("Strategy 2 (Native TeraBox) failed [%s]: %s", exc.code, exc.user_message)

        if self.worker_resolve_url and self.worker_auth_secret:
            for idx, cand in enumerate(candidates[:3]):
                try:
                    payload = self._query_worker_edge(cand)
                    if payload is None:
                        break
                    media = self.parse_response(payload)
                    assert_safe_public_url(media.download_url)
                    return media
                except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                    raise
                except Exception as exc:
                    last_error = exc if isinstance(exc, JobError) else ResolverAPIError("EDGE_ERR", str(exc))

        for idx, cand in enumerate(candidates[:2]):
            try:
                if idx > 0:
                    self._reset_session()
                payload = self.query_raw(cand, use_direct=True)
                media = self.parse_response(payload)
                assert_safe_public_url(media.download_url)
                return media
            except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                raise
            except Exception as exc:
                last_error = exc if isinstance(exc, JobError) else ResolverAPIError("FV_ERR", str(exc))

        assert last_error is not None
        raise last_error


# ---------------------------------------------------------------------------
# Turbo Download Engines (aria2c 16x + Python Range 8x + Parallel HLS 12x)
# ---------------------------------------------------------------------------

def _open_safe_stream_with_final_url(
    url: str,
    headers: dict[str, str],
    session: Optional[requests.Session] = None,
    timeout: tuple[int, int] = (HTTP_TIMEOUT_SECONDS, DOWNLOAD_READ_TIMEOUT_SECONDS),
) -> tuple[requests.Response, str]:
    client = session or requests.Session()
    current_url = url
    for _ in range(MAX_REDIRECT_HOPS + 1):
        assert_safe_public_url(current_url)
        resp = client.get(
            current_url,
            headers=headers,
            stream=True,
            allow_redirects=False,
            timeout=timeout,
        )
        if resp.status_code in (301, 302, 303, 307, 308):
            location = resp.headers.get("Location")
            resp.close()
            if not location:
                raise DownloadError("BROKEN_REDIRECT", "Media server returned an invalid redirect.")
            current_url = urljoin(current_url, location)
            continue
        return resp, current_url
    raise DownloadError("TOO_MANY_REDIRECTS", "Media download exceeded maximum redirect limit.")


def _open_safe_stream(
    url: str,
    headers: dict[str, str],
    session: Optional[requests.Session] = None,
    timeout: tuple[int, int] = (HTTP_TIMEOUT_SECONDS, DOWNLOAD_READ_TIMEOUT_SECONDS),
) -> requests.Response:
    resp, _ = _open_safe_stream_with_final_url(url, headers=headers, session=session, timeout=timeout)
    return resp


def _parse_size_token(token: str) -> int:
    m = re.match(r"^([\d.]+)\s*(B|KiB|MiB|GiB|KB|MB|GB)?$", token.strip(), re.IGNORECASE)
    if not m:
        return 0
    val = float(m.group(1))
    unit = (m.group(2) or "B").lower()
    mult = {
        "b": 1,
        "kib": 1024,
        "kb": 1000,
        "mib": 1024 ** 2,
        "mb": 1000 ** 2,
        "gib": 1024 ** 3,
        "gb": 1000 ** 3,
    }.get(unit, 1)
    return int(val * mult)


ARIA2_PROGRESS_RE = re.compile(
    r"([0-9.]+(?:B|KiB|MiB|GiB|KB|MB|GB))/([0-9.]+(?:B|KiB|MiB|GiB|KB|MB|GB))\((\d+)%\).*?DL:([0-9.]+(?:B|KiB|MiB|GiB|KB|MB|GB))",
    re.IGNORECASE,
)


def _download_with_aria2c(
    media: ResolvedMedia,
    dest_path: Path,
    max_upload_bytes: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """
    Downloads the verified direct URL using aria2c with 16 parallel connections.
    Monitors live speed and raises ThrottledDownloadError if TeraBox severely throttles
    a large video while an HLS fallback stream is available.
    """
    assert_safe_public_url(media.download_url)
    cookie_str = "; ".join(f"{k}={v}" for k, v in media.cookies.items())
    cmd = [
        "aria2c",
        f"--max-connection-per-server={ARIA2_CONNECTIONS}",
        f"--split={ARIA2_CONNECTIONS}",
        "--min-split-size=1M",
        "--file-allocation=none",
        "--allow-overwrite=true",
        "--auto-file-renaming=false",
        "--max-tries=5",
        "--retry-wait=3",
        "--timeout=45",
        "--connect-timeout=25",
        "--summary-interval=5",
        "--console-log-level=notice",
        f"--user-agent={media.extra_headers.get('User-Agent', BROWSER_UA)}",
        f"--dir={dest_path.parent}",
        f"--out={dest_path.name}",
    ]
    for k, v in media.extra_headers.items():
        if k.lower() != "user-agent":
            cmd.append(f"--header={k}: {v}")
    if cookie_str:
        cmd.append(f"--header=Cookie: {cookie_str}")
    cmd.append(media.download_url)

    logger.info("Starting turbo aria2c download (%d connections) -> %s", ARIA2_CONNECTIONS, dest_path.name)
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        bufsize=1,
    )

    start_ts = time.monotonic()
    last_log_ts = 0.0
    last_cb_ts = 0.0
    total_bytes = media.expected_size or 0
    slow_since: Optional[float] = None
    throttled = False

    try:
        assert proc.stdout is not None
        for raw_line in proc.stdout:
            line = raw_line.strip()
            if not line:
                continue
            m = ARIA2_PROGRESS_RE.search(line)
            if not m:
                continue

            done_b = _parse_size_token(m.group(1))
            tot_b = _parse_size_token(m.group(2)) or total_bytes
            pct = int(m.group(3))
            dl_bps = _parse_size_token(m.group(4))
            if tot_b > 0:
                total_bytes = tot_b

            if total_bytes > max_upload_bytes or done_b > max_upload_bytes:
                proc.kill()
                limit_mb = max_upload_bytes // (1024 * 1024)
                raise FileTooLargeError(
                    "FILE_TOO_LARGE",
                    f"This video exceeds Telegram's {limit_mb} MB upload limit.",
                )

            speed_mbps = dl_bps / (1024 * 1024)
            now = time.monotonic()
            elapsed = now - start_ts

            if now - last_log_ts >= 4.0:
                logger.info(
                    "Turbo aria2c: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                    pct,
                    done_b / (1024 * 1024),
                    total_bytes / (1024 * 1024) if total_bytes else 0.0,
                    speed_mbps,
                )
                last_log_ts = now

            if progress_cb and (now - last_cb_ts >= 4.5):
                progress_cb(done_b, total_bytes, pct, speed_mbps)
                last_cb_ts = now

            # Fast throttle watchdog: switches in ~12s if direct dlink is below 1.0 MB/s!
            if (
                media.hls_fallback_url
                and total_bytes >= THROTTLE_FILE_MIN_BYTES
                and elapsed >= THROTTLE_WARMUP_SEC
                and pct < 50
            ):
                avg_bps = done_b / max(elapsed, 1.0)
                if max(dl_bps, avg_bps) < THROTTLE_MIN_SPEED_BPS:
                    if slow_since is None:
                        slow_since = now
                    elif now - slow_since >= THROTTLE_CHECK_AFTER_SEC:
                        logger.warning(
                            "Direct dlink throttled (%.2f MB/s after %.0fs). Auto-switching to 24-thread Parallel HLS!",
                            speed_mbps,
                            elapsed,
                        )
                        throttled = True
                        proc.kill()
                        break
                else:
                    slow_since = None

        rc = proc.wait(timeout=30)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=10)
        aria_ctrl = Path(str(dest_path) + ".aria2")
        if aria_ctrl.exists():
            aria_ctrl.unlink(missing_ok=True)

    if throttled:
        if dest_path.exists():
            dest_path.unlink(missing_ok=True)
        raise ThrottledDownloadError("THROTTLED_DLINK", "Direct link throttled; switching to HLS.")

    if rc != 0 or not dest_path.exists():
        raise DownloadError("ARIA2_FAILED", f"aria2c exited with status {rc}.", retriable=True)

    actual_size = dest_path.stat().st_size
    if actual_size < MIN_VALID_VIDEO_BYTES:
        raise DownloadError("EMPTY_OR_TINY_FILE", "Downloaded file was empty.", retriable=True)
    if media.expected_size and actual_size != media.expected_size:
        raise DownloadError("PARTIAL_DOWNLOAD", "Downloaded file size did not match expected size.", retriable=True)

    logger.info(
        "aria2c download completed: %.1f MB in %.1fs (avg %.2f MB/s).",
        actual_size / (1024 * 1024),
        max(time.monotonic() - start_ts, 0.1),
        (actual_size / (1024 * 1024)) / max(time.monotonic() - start_ts, 0.1),
    )
    return actual_size, _sha256_file(dest_path)


def _download_with_python_range(
    media: ResolvedMedia,
    dest_path: Path,
    total_size: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """8-thread Python HTTP Range parallel downloader fallback if aria2c is unavailable."""
    num_workers = min(PYTHON_RANGE_WORKERS, max(2, total_size // (4 * 1024 * 1024)))
    part_size = math.ceil(total_size / num_workers)
    ranges = [
        (i, i * part_size, min(total_size - 1, (i + 1) * part_size - 1))
        for i in range(num_workers)
        if i * part_size < total_size
    ]

    # Pre-allocate destination file
    with dest_path.open("wb") as fh:
        fh.truncate(total_size)

    lock = threading.Lock()
    bytes_done = 0
    start_ts = time.monotonic()
    last_log_ts = 0.0
    last_cb_ts = 0.0
    abort_event = threading.Event()
    throttled_flag = [False]

    def _worker(part_idx: int, start_b: int, end_b: int) -> None:
        nonlocal bytes_done, last_log_ts, last_cb_ts
        cur = start_b
        s = requests.Session()
        s.cookies.update(media.cookies)
        for attempt in range(3):
            if abort_event.is_set() or cur > end_b:
                return
            try:
                hdrs = {**media.extra_headers, "Range": f"bytes={cur}-{end_b}"}
                resp = _open_safe_stream(media.download_url, headers=hdrs, session=s)
                with resp:
                    if resp.status_code not in (200, 206):
                        raise DownloadError("RANGE_HTTP", f"HTTP {resp.status_code}", retriable=True)
                    with dest_path.open("r+b") as fh:
                        fh.seek(cur)
                        for chunk in resp.iter_content(chunk_size=256 * 1024):
                            if abort_event.is_set():
                                return
                            if not chunk:
                                continue
                            remaining = end_b - cur + 1
                            if len(chunk) > remaining:
                                chunk = chunk[:remaining]
                            fh.write(chunk)
                            cur += len(chunk)
                            with lock:
                                bytes_done += len(chunk)
                                now = time.monotonic()
                                elapsed = max(now - start_ts, 0.1)
                                speed_bps = bytes_done / elapsed
                                speed_mbps = speed_bps / (1024 * 1024)
                                pct = min(100, int((bytes_done * 100) / total_size))
                                if now - last_log_ts >= 5.0:
                                    logger.info(
                                        "Parallel download: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                                        pct,
                                        bytes_done / (1024 * 1024),
                                        total_size / (1024 * 1024),
                                        speed_mbps,
                                    )
                                    last_log_ts = now
                                if progress_cb and (now - last_cb_ts >= 6.0):
                                    progress_cb(bytes_done, total_size, pct, speed_mbps)
                                    last_cb_ts = now
                                if (
                                    media.hls_fallback_url
                                    and total_size >= THROTTLE_FILE_MIN_BYTES
                                    and elapsed >= THROTTLE_CHECK_AFTER_SEC
                                    and pct < 50
                                    and speed_bps < THROTTLE_MIN_SPEED_BPS
                                ):
                                    throttled_flag[0] = True
                                    abort_event.set()
                                    return
                            if cur > end_b:
                                return
            except Exception:
                if attempt == 2:
                    abort_event.set()
                    raise
                time.sleep(2)

    logger.info("Starting Python %d-thread parallel Range download -> %s", len(ranges), dest_path.name)
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(ranges)) as pool:
        futs = [pool.submit(_worker, idx, s_b, e_b) for idx, s_b, e_b in ranges]
        for fut in concurrent.futures.as_completed(futs):
            fut.result()

    if throttled_flag[0]:
        dest_path.unlink(missing_ok=True)
        raise ThrottledDownloadError("THROTTLED_DLINK", "Direct link throttled; switching to HLS.")

    actual_size = dest_path.stat().st_size
    if actual_size != total_size:
        raise DownloadError("PARTIAL_DOWNLOAD", "Parallel download ended incomplete.", retriable=True)
    return actual_size, _sha256_file(dest_path)


def _download_hls_parallel_to_mp4(
    media: ResolvedMedia,
    dest_path: Path,
    max_upload_bytes: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """
    High-speed Parallel HLS Downloader:
    Fetches M3U8 playlist, resolves nested master playlists if needed, downloads all .ts segments
    concurrently (12 workers) with live progress, then losslessly remuxes with FFmpeg (-c copy).
    """
    assert_safe_public_url(media.download_url)
    dl_session = requests.Session()
    dl_session.cookies.update(media.cookies)

    def _fetch_m3u8(m3u8_url: str) -> tuple[str, str]:
        resp, final_u = _open_safe_stream_with_final_url(
            m3u8_url, headers=media.extra_headers, session=dl_session
        )
        with resp:
            if resp.status_code >= 400:
                raise DownloadError("HLS_HTTP_ERROR", f"HLS returned HTTP {resp.status_code}.", retriable=True)
            txt = resp.text or ""
        if "#EXTM3U" not in txt:
            raise DownloadError("HLS_INVALID_PLAYLIST", "Stream did not return a valid HLS playlist.")
        return txt, final_u

    playlist_text, playlist_url = _fetch_m3u8(media.download_url)

    # Handle master playlist (pick highest-bandwidth variant)
    if "#EXT-X-STREAM-INF" in playlist_text:
        variants: list[tuple[int, str]] = []
        lines = [l.strip() for l in playlist_text.splitlines() if l.strip()]
        for i, line in enumerate(lines):
            if line.startswith("#EXT-X-STREAM-INF") and i + 1 < len(lines) and not lines[i + 1].startswith("#"):
                bw_m = re.search(r"BANDWIDTH=(\d+)", line)
                bw = int(bw_m.group(1)) if bw_m else 0
                variants.append((bw, urljoin(playlist_url, lines[i + 1])))
        if variants:
            variants.sort(key=lambda x: x[0], reverse=True)
            playlist_text, playlist_url = _fetch_m3u8(variants[0][1])

    # If encrypted HLS (#EXT-X-KEY), delegate cleanly to FFmpeg directly
    if "#EXT-X-KEY" in playlist_text and "METHOD=NONE" not in playlist_text:
        return _download_hls_ffmpeg_fallback(media, playlist_url, dest_path, max_upload_bytes, logger)

    seg_urls: list[str] = []
    for line in playlist_text.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        seg_urls.append(urljoin(playlist_url, s))

    if not seg_urls:
        raise DownloadError("HLS_NO_SEGMENTS", "HLS playlist contained no downloadable segments.")

    # SSRF check unique segment hosts
    checked_hosts: set[str] = set()
    for su in seg_urls:
        h = (urlparse(su).hostname or "").lower()
        if h not in checked_hosts:
            assert_safe_public_url(su)
            checked_hosts.add(h)

    seg_dir = dest_path.parent / f"hls_segs_{secrets.token_hex(4)}"
    seg_dir.mkdir(parents=True, exist_ok=True)
    total_segs = len(seg_urls)
    logger.info("Starting %d-thread Parallel HLS download (%d segments).", HLS_SEGMENT_WORKERS, total_segs)

    lock = threading.Lock()
    done_segs = 0
    bytes_total_dl = 0
    start_ts = time.monotonic()
    last_log_ts = 0.0
    last_cb_ts = 0.0
    tls_local = threading.local()

    def _get_pooled_session() -> requests.Session:
        sess = getattr(tls_local, "session", None)
        if sess is None:
            sess = requests.Session()
            adapter = requests.adapters.HTTPAdapter(pool_connections=4, pool_maxsize=4)
            sess.mount("https://", adapter)
            sess.mount("http://", adapter)
            sess.cookies.update(media.cookies)
            tls_local.session = sess
        return sess

    def _dl_seg(idx: int, seg_url: str) -> Path:
        nonlocal done_segs, bytes_total_dl, last_log_ts, last_cb_ts
        out_seg = seg_dir / f"seg_{idx:06d}.ts"
        for attempt in range(5):
            sess = _get_pooled_session()
            try:
                # Tight (8, 12)s timeout on first tries kills slow CDN tail stalls immediately
                t_out = (8, 12) if attempt < 2 else (12, 25)
                resp = _open_safe_stream(seg_url, headers=media.extra_headers, session=sess, timeout=t_out)
                with resp:
                    if resp.status_code >= 400:
                        raise DownloadError("SEG_HTTP", f"HTTP {resp.status_code}", retriable=True)
                    data = resp.content
                out_seg.write_bytes(data)
                with lock:
                    done_segs += 1
                    bytes_total_dl += len(data)
                    if bytes_total_dl > max_upload_bytes:
                        raise FileTooLargeError("FILE_TOO_LARGE", "HLS stream exceeds Telegram's upload limit.")
                    now = time.monotonic()
                    elapsed = max(now - start_ts, 0.1)
                    speed_mbps = (bytes_total_dl / (1024 * 1024)) / elapsed
                    pct = int((done_segs * 100) / total_segs)
                    est_total = int((bytes_total_dl / max(done_segs, 1)) * total_segs)
                    if now - last_log_ts >= 4.0 or done_segs == total_segs:
                        logger.info(
                            "Parallel HLS (%dx): %d%% (%d/%d segs, %.1f MB) @ %.2f MB/s",
                            HLS_SEGMENT_WORKERS,
                            pct,
                            done_segs,
                            total_segs,
                            bytes_total_dl / (1024 * 1024),
                            speed_mbps,
                        )
                        last_log_ts = now
                    if progress_cb and (now - last_cb_ts >= 4.5 or done_segs == total_segs):
                        progress_cb(bytes_total_dl, est_total, pct, speed_mbps)
                        last_cb_ts = now
                return out_seg
            except FileTooLargeError:
                raise
            except Exception:
                # Reset stale socket on timeout/error so next retry gets a fresh fast CDN edge
                tls_local.session = None
                if attempt == 4:
                    raise DownloadError("HLS_SEG_FAILED", f"Failed to download segment {idx}.", retriable=True)
                time.sleep(0.5 * (attempt + 1))
        raise DownloadError("HLS_SEG_FAILED", "Segment retries exhausted.", retriable=True)

    try:
        seg_paths: list[Optional[Path]] = [None] * total_segs
        with concurrent.futures.ThreadPoolExecutor(max_workers=HLS_SEGMENT_WORKERS) as pool:
            fut_map = {pool.submit(_dl_seg, i, u): i for i, u in enumerate(seg_urls)}
            for fut in concurrent.futures.as_completed(fut_map):
                idx = fut_map[fut]
                seg_paths[idx] = fut.result()

        concat_file = seg_dir / "concat.txt"
        with concat_file.open("w", encoding="utf-8") as cf:
            for sp in seg_paths:
                assert sp is not None
                cf.write(f"file '{sp.as_posix()}'\n")

        cmd = [
            "ffmpeg",
            "-y",
            "-hide_banner",
            "-loglevel",
            "warning",
            "-f",
            "concat",
            "-safe",
            "0",
            "-i",
            str(concat_file),
            "-c",
            "copy",
            "-bsf:a",
            "aac_adtstoasc",
            "-movflags",
            "+faststart",
            str(dest_path),
        ]
        logger.info("Remuxing %d HLS segments into MP4...", total_segs)
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300, check=False)
        if proc.returncode != 0 or not dest_path.exists():
            # Retry without aac_adtstoasc filter in case audio isn't ADTS
            cmd2 = [c for c in cmd if c not in ("-bsf:a", "aac_adtstoasc")]
            proc2 = subprocess.run(cmd2, capture_output=True, text=True, timeout=300, check=False)
            if proc2.returncode != 0 or not dest_path.exists():
                raise DownloadError("HLS_REMUX_FAILED", "Could not assemble HLS video segments.", retriable=True)

        actual_size = dest_path.stat().st_size
        if actual_size < MIN_VALID_VIDEO_BYTES:
            raise DownloadError("EMPTY_OR_TINY_FILE", "Assembled HLS video was empty.", retriable=True)
        if actual_size > max_upload_bytes:
            limit_mb = max_upload_bytes // (1024 * 1024)
            raise FileTooLargeError("FILE_TOO_LARGE", f"Video exceeds Telegram's {limit_mb} MB limit.")
        return actual_size, _sha256_file(dest_path)
    finally:
        shutil.rmtree(seg_dir, ignore_errors=True)


def _download_hls_ffmpeg_fallback(
    media: ResolvedMedia,
    playlist_url: str,
    dest_path: Path,
    max_upload_bytes: int,
    logger: logging.Logger,
) -> tuple[int, str]:
    header_lines = [f"{k}: {v}" for k, v in media.extra_headers.items() if k.lower() != "user-agent"]
    if media.cookies:
        header_lines.append("Cookie: " + "; ".join(f"{k}={v}" for k, v in media.cookies.items()))
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "warning",
        "-protocol_whitelist", "file,http,https,tcp,tls,crypto",
        "-user_agent", media.extra_headers.get("User-Agent", BROWSER_UA),
    ]
    if header_lines:
        cmd.extend(["-headers", "\r\n".join(header_lines) + "\r\n"])
    cmd.extend([
        "-i", playlist_url, "-c", "copy", "-movflags", "+faststart",
        "-fs", str(max_upload_bytes), str(dest_path),
    ])
    logger.info("Running FFmpeg encrypted HLS remux...")
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, check=False)
    if proc.returncode != 0 or not dest_path.exists():
        raise DownloadError("HLS_FFMPEG_FAILED", "Could not download encrypted HLS stream.", retriable=True)
    return dest_path.stat().st_size, _sha256_file(dest_path)


def maybe_remux_mkv_to_mp4(video_path: Path, workdir: Path, logger: logging.Logger) -> Path:
    """Losslessly remuxes .mkv to .mp4 (+faststart) for native Telegram streaming; keeps .mkv on failure."""
    if video_path.suffix.lower() != ".mkv":
        return video_path
    mp4_path = workdir / f"{video_path.stem}.mp4"
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
        "-i", str(video_path),
        "-map", "0:v:0", "-map", "0:a:0?",
        "-c", "copy", "-movflags", "+faststart",
        str(mp4_path),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120, check=False)
        if proc.returncode == 0 and mp4_path.exists() and mp4_path.stat().st_size > MIN_VALID_VIDEO_BYTES:
            logger.info("Losslessly remuxed MKV -> MP4 for smooth Telegram streaming.")
            video_path.unlink(missing_ok=True)
            return mp4_path
    except Exception:
        pass
    mp4_path.unlink(missing_ok=True)
    return video_path


def probe_video_metadata(file_path: Path) -> tuple[int, int, int, str]:
    cmd = [
        "ffprobe", "-v", "error",
        "-show_entries", "format=duration,format_name:stream=codec_type,width,height",
        "-of", "json", str(file_path),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60, check=False)
    except FileNotFoundError as exc:
        raise MediaValidationError("FFPROBE_MISSING", "Media verification tool is unavailable.") from exc
    except subprocess.TimeoutExpired as exc:
        raise MediaValidationError("FFPROBE_TIMEOUT", "Media verification timed out.") from exc

    if proc.returncode != 0:
        raise MediaValidationError(
            "CORRUPTED_MEDIA",
            "The downloaded file appears corrupted or is not a supported video format.",
        )

    data = json.loads(proc.stdout or "{}")
    streams = data.get("streams") or []
    video_stream = next((s for s in streams if s.get("codec_type") == "video"), None)
    if not video_stream:
        raise MediaValidationError("NOT_A_VIDEO", "The TeraBox link did not resolve to a valid video file.")

    width = int(video_stream.get("width") or 0)
    height = int(video_stream.get("height") or 0)
    raw_duration = (data.get("format") or {}).get("duration")
    try:
        duration = max(0, int(round(float(raw_duration)))) if raw_duration is not None else 0
    except (TypeError, ValueError):
        duration = 0

    guessed_mime, _ = mimetypes.guess_type(file_path.name)
    mime_type = guessed_mime if (guessed_mime and guessed_mime.startswith("video/")) else "video/mp4"
    return duration, width, height, mime_type


def generate_video_thumbnail(video_path: Path, workdir: Path, duration: int) -> Optional[Path]:
    thumb_path = workdir / "thumb.jpg"
    seek_sec = min(max(1, duration // 5), 10) if duration > 2 else 0
    cmd = [
        "ffmpeg", "-y", "-ss", str(seek_sec), "-i", str(video_path),
        "-vframes", "1",
        "-vf", "scale='min(320,iw)':'min(320,ih)':force_original_aspect_ratio=decrease",
        "-q:v", "5", str(thumb_path),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=45, check=False)
        if proc.returncode == 0 and thumb_path.exists() and 0 < thumb_path.stat().st_size <= 200 * 1024:
            return thumb_path
    except Exception:
        pass
    return None


def download_and_verify_video(
    share_url: str,
    resolver: FlowVideoResolver,
    workdir: Path,
    max_upload_bytes: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]] = None,
    stage_cb: Optional[Callable[[str, dict[str, Any]], None]] = None,
    logger: Optional[logging.Logger] = None,
) -> DownloadedVideo:
    log = logger or logging.getLogger(__name__)
    media = resolver.resolve(share_url)
    if stage_cb:
        stage_cb(
            "resolved",
            {
                "filename": media.filename,
                "file_size": media.expected_size or 0,
                "quality": media.quality_label,
                "mode": "hls" if media.is_hls else "direct",
            },
        )
    last_error: Optional[Exception] = None

    for attempt in range(1, MAX_DOWNLOAD_RETRIES + 1):
        if media.expected_size and media.expected_size > max_upload_bytes:
            limit_mb = max_upload_bytes // (1024 * 1024)
            actual_mb = media.expected_size / (1024 * 1024)
            raise FileTooLargeError(
                "FILE_TOO_LARGE",
                f"This video is {actual_mb:.1f} MB, which exceeds Telegram's {limit_mb} MB upload limit.",
            )

        dest_path = workdir / media.filename
        if dest_path.exists():
            dest_path.unlink()

        try:
            # Route A: HLS stream directly
            if media.is_hls:
                actual_size, sha256_hex = _download_hls_parallel_to_mp4(
                    media, dest_path, max_upload_bytes, progress_cb, log
                )
            else:
                # Route B: Turbo aria2c (16 connections) -> Python Range (8 threads) -> Single stream
                used_turbo = False
                if shutil.which("aria2c"):
                    try:
                        actual_size, sha256_hex = _download_with_aria2c(
                            media, dest_path, max_upload_bytes, progress_cb, log
                        )
                        used_turbo = True
                    except ThrottledDownloadError:
                        # Auto-switch immediately to high-speed 24x Parallel HLS!
                        assert media.hls_fallback_url
                        hls_q = media.hls_quality_label or "Turbo Stream"
                        media = ResolvedMedia(
                            download_url=media.hls_fallback_url,
                            filename=sanitize_filename(Path(media.filename).stem + ".mp4"),
                            expected_size=None,
                            extra_headers=media.extra_headers,
                            cookies=media.cookies,
                            is_hls=True,
                            quality_label=hls_q,
                            source="auto_hls_fallback",
                        )
                        if stage_cb:
                            stage_cb(
                                "turbo_switch",
                                {"filename": media.filename, "quality": hls_q},
                            )
                        dest_path = workdir / media.filename
                        actual_size, sha256_hex = _download_hls_parallel_to_mp4(
                            media, dest_path, max_upload_bytes, progress_cb, log
                        )
                        used_turbo = True
                    except FileTooLargeError:
                        raise
                    except DownloadError as aria_err:
                        log.warning("aria2c attempt failed (%s); falling back to Python downloader.", aria_err.code)

                if not used_turbo and media.supports_range and media.expected_size and media.expected_size >= 8 * 1024 * 1024:
                    try:
                        actual_size, sha256_hex = _download_with_python_range(
                            media, dest_path, media.expected_size, progress_cb, log
                        )
                        used_turbo = True
                    except ThrottledDownloadError:
                        assert media.hls_fallback_url
                        media = ResolvedMedia(
                            download_url=media.hls_fallback_url,
                            filename=sanitize_filename(Path(media.filename).stem + ".mp4"),
                            expected_size=None,
                            extra_headers=media.extra_headers,
                            cookies=media.cookies,
                            is_hls=True,
                            source="auto_hls_fallback",
                        )
                        dest_path = workdir / media.filename
                        actual_size, sha256_hex = _download_hls_parallel_to_mp4(
                            media, dest_path, max_upload_bytes, progress_cb, log
                        )
                        used_turbo = True
                    except Exception as range_err:
                        log.warning("Python Range fallback failed (%s); using single stream.", type(range_err).__name__)

                if not used_turbo:
                    # Single-stream fallback with live speed logging every 5s
                    dl_session = requests.Session()
                    dl_session.cookies.update(media.cookies)
                    dl_headers = {"User-Agent": BROWSER_UA, "Accept": "*/*", **media.extra_headers}
                    resp = _open_safe_stream(media.download_url, headers=dl_headers, session=dl_session)
                    with resp:
                        if resp.status_code in (401, 403, 410):
                            if attempt < MAX_DOWNLOAD_RETRIES:
                                resolver.csrf_token = ""
                                media = resolver.resolve(share_url)
                                continue
                            raise ExpiredShareError("DOWNLOAD_URL_EXPIRED", "Temporary video link expired.")
                        if resp.status_code not in (200, 206):
                            raise DownloadError("DOWNLOAD_HTTP_ERROR", f"HTTP {resp.status_code}", retriable=True)
                        ct = (resp.headers.get("Content-Type") or "").lower()
                        if any(bad in ct for bad in NON_MEDIA_CONTENT_TYPES):
                            raise DownloadError("INVALID_CONTENT_TYPE", "Resolved link returned a web page.", retriable=False)
                        cl_header = resp.headers.get("Content-Length")
                        content_length = int(cl_header) if (cl_header and cl_header.isdigit()) else None
                        if content_length and content_length > max_upload_bytes:
                            raise FileTooLargeError("FILE_TOO_LARGE", "Video exceeds Telegram upload limit.")

                        hasher = hashlib.sha256()
                        bytes_written = 0
                        start_ts = time.monotonic()
                        last_log_ts = 0.0
                        last_cb_ts = 0.0
                        with dest_path.open("wb") as fh:
                            for chunk in resp.iter_content(chunk_size=DOWNLOAD_CHUNK_BYTES):
                                if not chunk:
                                    continue
                                bytes_written += len(chunk)
                                if bytes_written > max_upload_bytes:
                                    raise FileTooLargeError("FILE_TOO_LARGE", "Video exceeds Telegram upload limit.")
                                fh.write(chunk)
                                hasher.update(chunk)
                                now = time.monotonic()
                                elapsed = max(now - start_ts, 0.1)
                                speed_mbps = (bytes_written / (1024 * 1024)) / elapsed
                                pct = int((bytes_written * 100) / content_length) if content_length else None
                                if now - last_log_ts >= 5.0:
                                    log.info(
                                        "Stream download: %s (%.1f / %.1f MB) @ %.2f MB/s",
                                        f"{pct}%" if pct is not None else "?",
                                        bytes_written / (1024 * 1024),
                                        (content_length or 0) / (1024 * 1024),
                                        speed_mbps,
                                    )
                                    last_log_ts = now
                                if progress_cb and (now - last_cb_ts >= 6.0):
                                    progress_cb(bytes_written, content_length or 0, pct, speed_mbps)
                                    last_cb_ts = now
                    actual_size = dest_path.stat().st_size
                    if actual_size < MIN_VALID_VIDEO_BYTES:
                        raise DownloadError("EMPTY_OR_TINY_FILE", "Downloaded file was empty.", retriable=True)
                    if content_length and actual_size != content_length:
                        raise DownloadError("PARTIAL_DOWNLOAD", "Download interrupted.", retriable=True)
                    sha256_hex = hasher.hexdigest()

            # Verify video metadata & optionally remux MKV -> MP4 for Telegram inline streaming
            probe_video_metadata(dest_path)
            final_path = maybe_remux_mkv_to_mp4(dest_path, workdir, log)
            if final_path != dest_path:
                actual_size = final_path.stat().st_size
                sha256_hex = _sha256_file(final_path)

            duration, width, height, mime_type = probe_video_metadata(final_path)
            thumb_path = generate_video_thumbnail(final_path, workdir, duration)

            return DownloadedVideo(
                file_path=final_path,
                filename=final_path.name,
                file_size=actual_size,
                sha256=sha256_hex,
                mime_type=mime_type,
                duration=duration,
                width=width,
                height=height,
                thumbnail_path=thumb_path,
            )

        except (FileTooLargeError, MediaValidationError, ExpiredShareError):
            if dest_path.exists():
                dest_path.unlink(missing_ok=True)
            raise
        except (requests.Timeout, requests.RequestException) as exc:
            if dest_path.exists():
                dest_path.unlink(missing_ok=True)
            last_error = DownloadError(
                "DOWNLOAD_TIMEOUT" if isinstance(exc, requests.Timeout) else "DOWNLOAD_NETWORK",
                "Network interruption while downloading the video.",
                retriable=True,
            )
        except DownloadError as exc:
            if dest_path.exists():
                dest_path.unlink(missing_ok=True)
            if not exc.retriable:
                raise
            last_error = exc

        if attempt < MAX_DOWNLOAD_RETRIES:
            backoff = 2 ** attempt
            log.warning("Download attempt %d failed; retrying in %ds.", attempt, backoff)
            time.sleep(backoff)

    assert last_error is not None
    raise last_error


# ---------------------------------------------------------------------------
# Worker Callback Client
# ---------------------------------------------------------------------------

class WorkerCallbackClient:
    def __init__(
        self,
        callback_url: str,
        callback_secret: str,
        job_id: str,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.callback_url = callback_url.strip()
        self.callback_secret = callback_secret.strip()
        self.job_id = job_id
        self.logger = logger or logging.getLogger(__name__)

    def send_event(self, event: str, payload: Optional[dict[str, Any]] = None) -> dict[str, Any]:
        body: dict[str, Any] = {"job_id": self.job_id, "event": event}
        if payload:
            body.update(payload)

        headers = {
            "Authorization": f"Bearer {self.callback_secret}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        }
        for attempt in range(1, 4):
            try:
                resp = requests.post(self.callback_url, json=body, headers=headers, timeout=20)
                if resp.status_code < 300:
                    try:
                        return resp.json()
                    except ValueError:
                        return {"ok": True}
                if 400 <= resp.status_code < 500 and resp.status_code != 429:
                    return {"ok": False, "status": resp.status_code}
            except requests.RequestException:
                pass
            if attempt < 3:
                time.sleep(2 ** attempt)
        return {"ok": False}


# ---------------------------------------------------------------------------
# Turbo Parallel Telethon MTProto Backup Uploader
# ---------------------------------------------------------------------------

class MTProtoBackupUploader:
    """
    Uploads the verified full video to the private Telegram Backup Channel via Telethon MTProto.
    Uses 6 concurrent SaveBigFilePartRequest workers (512 KB chunks) for files > 10 MB
    to maximize GitHub Actions upload throughput, with safe fallback to standard send_file.
    """

    def __init__(
        self,
        api_id: int,
        api_hash: str,
        bot_token: str,
        backup_channel_id: int,
        user_session_string: Optional[str] = None,
        allow_user_session_fallback: bool = False,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.api_id = api_id
        self.api_hash = api_hash
        self.bot_token = bot_token
        self.backup_channel_id = backup_channel_id
        self.user_session_string = (user_session_string or "").strip() or None
        self.allow_user_session_fallback = allow_user_session_fallback
        self.logger = logger or logging.getLogger(__name__)

    async def _connect_client(self) -> TelegramClient:
        if self.allow_user_session_fallback and self.user_session_string:
            client = TelegramClient(
                StringSession(self.user_session_string),
                self.api_id,
                self.api_hash,
                request_retries=3,
                connection_retries=5,
                retry_delay=2,
            )
            await client.connect()
            if not await client.is_user_authorized():
                await client.disconnect()
                raise MTProtoUploadError("MTPROTO_AUTH_ERROR", "Configured user session is invalid.")
            return client

        client = TelegramClient(
            MemorySession(),
            self.api_id,
            self.api_hash,
            request_retries=3,
            connection_retries=5,
            retry_delay=2,
        )
        await client.start(bot_token=self.bot_token)
        return client

    async def _resolve_backup_entity(self, client: TelegramClient) -> Any:
        raw_id = self.backup_channel_id
        try:
            return await client.get_input_entity(raw_id)
        except ValueError:
            pass
        try:
            return await client.get_entity(raw_id)
        except ValueError:
            pass
        raw_str = str(raw_id)
        if raw_str.startswith("-100"):
            return await client.get_entity(PeerChannel(int(raw_str[4:])))
        raise ValueError(f"Could not resolve backup channel entity for ID {raw_id}")

    async def _parallel_upload_big_file(
        self,
        client: TelegramClient,
        video: DownloadedVideo,
        progress_cb: Optional[Callable[[int, int, int, float], None]],
    ) -> InputFileBig:
        file_size = video.file_size
        total_parts = math.ceil(file_size / MTPROTO_PART_SIZE)
        file_id = secrets.randbits(63)
        queue: asyncio.Queue[int] = asyncio.Queue()
        for part_idx in range(total_parts):
            queue.put_nowait(part_idx)

        sent_bytes = 0
        start_ts = time.monotonic()
        last_log_ts = 0.0
        last_cb_ts = 0.0

        self.logger.info(
            "Starting %d-worker parallel MTProto upload (%.1f MB, %d parts).",
            MTPROTO_UPLOAD_WORKERS,
            file_size / (1024 * 1024),
            total_parts,
        )

        async def _worker() -> None:
            nonlocal sent_bytes, last_log_ts, last_cb_ts
            while True:
                try:
                    part_idx = queue.get_nowait()
                except asyncio.QueueEmpty:
                    return
                offset = part_idx * MTPROTO_PART_SIZE
                with video.file_path.open("rb") as fh:
                    fh.seek(offset)
                    data = fh.read(MTPROTO_PART_SIZE)

                for attempt in range(1, 5):
                    try:
                        ok = await client(SaveBigFilePartRequest(file_id, part_idx, total_parts, data))
                        if not ok:
                            raise RuntimeError(f"Telegram rejected part {part_idx}")
                        break
                    except FloodWaitError as fw:
                        if fw.seconds > MAX_FLOODWAIT_SECONDS:
                            raise
                        self.logger.warning("MTProto FloodWait on part %d: sleeping %ds", part_idx, fw.seconds + 1)
                        await asyncio.sleep(fw.seconds + 1)
                    except Exception:
                        if attempt == 4:
                            raise
                        await asyncio.sleep(2 * attempt)

                sent_bytes += len(data)
                now = time.monotonic()
                elapsed = max(now - start_ts, 0.1)
                speed_mbps = (sent_bytes / (1024 * 1024)) / elapsed
                pct = min(100, int((sent_bytes * 100) / file_size))
                if now - last_log_ts >= 5.0 or sent_bytes >= file_size:
                    self.logger.info(
                        "MTProto upload: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                        pct,
                        sent_bytes / (1024 * 1024),
                        file_size / (1024 * 1024),
                        speed_mbps,
                    )
                    last_log_ts = now
                if progress_cb and (now - last_cb_ts >= 6.0 or sent_bytes >= file_size):
                    progress_cb(sent_bytes, file_size, pct, speed_mbps)
                    last_cb_ts = now

        workers = [asyncio.create_task(_worker()) for _ in range(min(MTPROTO_UPLOAD_WORKERS, total_parts))]
        try:
            await asyncio.gather(*workers)
        except Exception:
            for w in workers:
                if not w.done():
                    w.cancel()
            raise

        return InputFileBig(id=file_id, parts=total_parts, name=video.filename)

    async def upload_backup(
        self,
        video: DownloadedVideo,
        job_id: str,
        progress_cb: Optional[Callable[[int, int, int, float], None]] = None,
    ) -> BackupResult:
        client = await self._connect_client()
        try:
            try:
                entity = await self._resolve_backup_entity(client)
            except (ValueError, ChannelPrivateError, RPCError) as exc:
                self.logger.error("Failed to resolve backup channel entity: %s", type(exc).__name__)
                raise MTProtoUploadError(
                    "BACKUP_CHANNEL_INACCESSIBLE",
                    "Unable to process delivery right now. Please try again in a moment.",
                ) from exc

            attributes = [
                DocumentAttributeVideo(
                    duration=video.duration,
                    w=video.width,
                    h=video.height,
                    supports_streaming=True,
                ),
                DocumentAttributeFilename(file_name=video.filename),
            ]
            caption = f"{video.filename}\nJob: {job_id}\n{BRAND_FOOTER}"

            upload_target: Any = str(video.file_path)
            if video.file_size > 10 * 1024 * 1024:
                try:
                    upload_target = await self._parallel_upload_big_file(client, video, progress_cb)
                except Exception as exc:
                    self.logger.warning(
                        "Parallel MTProto upload failed (%s); falling back to standard send_file.",
                        type(exc).__name__,
                    )
                    upload_target = str(video.file_path)

            start_ts = time.monotonic()
            last_cb_ts = 0.0

            def _telethon_progress(sent: int, total: int) -> None:
                nonlocal last_cb_ts
                if not progress_cb or total <= 0:
                    return
                now = time.monotonic()
                pct = min(100, int((sent * 100) / total))
                speed_mbps = (sent / (1024 * 1024)) / max(now - start_ts, 0.1)
                if now - last_cb_ts >= 6.0 or pct == 100:
                    self.logger.info(
                        "MTProto upload: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                        pct,
                        sent / (1024 * 1024),
                        total / (1024 * 1024),
                        speed_mbps,
                    )
                    progress_cb(sent, total, pct, speed_mbps)
                    last_cb_ts = now

            sent_msg = None
            for attempt in range(1, MAX_UPLOAD_RETRIES + 1):
                try:
                    sent_msg = await client.send_file(
                        entity,
                        file=upload_target,
                        caption=caption,
                        thumb=str(video.thumbnail_path) if video.thumbnail_path else None,
                        mime_type=video.mime_type,
                        attributes=attributes,
                        supports_streaming=True,
                        force_document=False,
                        part_size_kb=512,
                        progress_callback=_telethon_progress if isinstance(upload_target, str) else None,
                    )
                    break
                except FloodWaitError as exc:
                    if exc.seconds > MAX_FLOODWAIT_SECONDS:
                        raise MTProtoUploadError("TELEGRAM_FLOODWAIT", "Telegram rate-limited upload.") from exc
                    await asyncio.sleep(exc.seconds + 1)
                except (ChatWriteForbiddenError, ChatAdminRequiredError, ChannelPrivateError) as exc:
                    raise MTProtoUploadError(
                        "BACKUP_CHANNEL_PERMISSION",
                        "Unable to complete video delivery right now. Please try again later.",
                    ) from exc
                except (RPCError, OSError, asyncio.TimeoutError) as exc:
                    if attempt >= MAX_UPLOAD_RETRIES:
                        raise MTProtoUploadError("MTPROTO_UPLOAD_FAILED", "Upload to Telegram failed.") from exc
                    await asyncio.sleep(3 * attempt)

            if sent_msg is None or not getattr(sent_msg, "id", None):
                raise BackupVerificationError("BACKUP_MISSING_ID", "Telegram did not return a backup message ID.")

            verified_msg = await client.get_messages(entity, ids=sent_msg.id)
            if not verified_msg or not getattr(verified_msg, "media", None):
                raise BackupVerificationError("BACKUP_VERIFICATION_FAILED", "Backup message could not be verified.")

            return BackupResult(
                channel_id=self.backup_channel_id,
                message_id=int(verified_msg.id),
                file_size=video.file_size,
                filename=video.filename,
            )
        finally:
            await client.disconnect()


# ---------------------------------------------------------------------------
# End-to-End Job Runner
# ---------------------------------------------------------------------------

def _require_env(name: str) -> str:
    val = os.environ.get(name, "").strip()
    if not val:
        raise RuntimeError(f"Missing required environment variable: {name}")
    return val


def run_job() -> int:
    job_id_raw = os.environ.get("JOB_ID", "")
    share_url_raw = os.environ.get("SHARE_URL", "")

    api_id_str = _require_env("TELEGRAM_API_ID")
    api_hash = _require_env("TELEGRAM_API_HASH")
    bot_token = _require_env("TELEGRAM_BOT_TOKEN")
    backup_channel_str = _require_env("TELEGRAM_BACKUP_CHANNEL_ID")
    callback_url = _require_env("WORKER_CALLBACK_URL")
    callback_secret = _require_env("JOB_CALLBACK_SECRET")

    ndus_cookie = os.environ.get("TERABOX_NDUS_COOKIE", "").strip() or None
    resolver_url = os.environ.get("TERABOX_RESOLVER_URL", "").strip() or None
    user_session = os.environ.get("TELEGRAM_USER_SESSION_STRING", "").strip() or None
    allow_user_fallback = os.environ.get("ALLOW_USER_SESSION_FALLBACK", "false").lower() == "true"

    logger = configure_logging([api_hash, bot_token, callback_secret, user_session or "", ndus_cookie or ""])

    job_id = validate_job_id(job_id_raw)
    callback = WorkerCallbackClient(callback_url, callback_secret, job_id, logger=logger)
    worker_resolve_url = derive_worker_resolve_url(callback_url)

    workdir_env = os.environ.get("JOB_WORKDIR", "").strip()
    created_temp = False
    if workdir_env:
        workdir = Path(workdir_env)
        workdir.mkdir(parents=True, exist_ok=True)
    else:
        workdir = Path(tempfile.mkdtemp(prefix=f"sage_tb_{job_id}_"))
        created_temp = True

    max_upload_bytes = (
        PREMIUM_MAX_UPLOAD_BYTES if (allow_user_fallback and user_session) else BOT_MAX_UPLOAD_BYTES
    )

    try:
        share_url = validate_terabox_url(share_url_raw)
        callback.send_event("resolving")
        logger.info(
            "Job %s: resolving TeraBox link (ndus_configured=%s, aria2c=%s).",
            job_id,
            "yes" if ndus_cookie else "no",
            "yes" if shutil.which("aria2c") else "no",
        )

        resolver = FlowVideoResolver(
            external_resolver_url=resolver_url,
            worker_resolve_url=worker_resolve_url,
            worker_auth_secret=callback_secret,
            ndus_cookie=ndus_cookie,
            logger=logger,
        )

        job_start_ts = time.monotonic()

        def _eta_seconds(done: int, total: int, speed_mbps: float) -> Optional[int]:
            if total > done and speed_mbps > 0.05:
                return max(1, int((total - done) / (speed_mbps * 1024 * 1024)))
            return None

        video = download_and_verify_video(
            share_url=share_url,
            resolver=resolver,
            workdir=workdir,
            max_upload_bytes=max_upload_bytes,
            stage_cb=lambda ev, data: callback.send_event(ev, data),
            progress_cb=lambda done, total, pct, speed: callback.send_event(
                "downloading",
                {
                    "bytes_done": done,
                    "bytes_total": total,
                    "speed_mbps": round(speed, 2),
                    **(
                        {"eta_sec": _eta_seconds(done, total, speed)}
                        if _eta_seconds(done, total, speed) is not None
                        else {}
                    ),
                    **({"percent": pct} if pct is not None else {}),
                },
            ),
            logger=logger,
        )

        logger.info(
            "Job %s: download verified (%s, %.1f MB, %ds, %dx%d, sha256=%s).",
            job_id,
            video.filename,
            video.file_size / (1024 * 1024),
            video.duration,
            video.width,
            video.height,
            video.sha256[:16],
        )
        callback.send_event(
            "download_verified",
            {"filename": video.filename, "file_size": video.file_size, "duration": video.duration},
        )

        callback.send_event("uploading_backup", {"percent": 0})
        uploader = MTProtoBackupUploader(
            api_id=int(api_id_str),
            api_hash=api_hash,
            bot_token=bot_token,
            backup_channel_id=int(backup_channel_str),
            user_session_string=user_session,
            allow_user_session_fallback=allow_user_fallback,
            logger=logger,
        )
        backup = asyncio.run(
            uploader.upload_backup(
                video=video,
                job_id=job_id,
                progress_cb=lambda sent, total, pct, speed: callback.send_event(
                    "uploading_backup",
                    {
                        "bytes_sent": sent,
                        "bytes_total": total,
                        "percent": pct,
                        "speed_mbps": round(speed, 2),
                        **(
                            {"eta_sec": _eta_seconds(sent, total, speed)}
                            if _eta_seconds(sent, total, speed) is not None
                            else {}
                        ),
                    },
                ),
            )
        )
        logger.info("Job %s: backup verified in channel (message_id=%d).", job_id, backup.message_id)

        delivery_resp = callback.send_event(
            "backup_completed",
            {
                "backup_message_id": backup.message_id,
                "filename": video.filename,
                "file_size": video.file_size,
                "duration": video.duration,
                "width": video.width,
                "height": video.height,
                "sha256": video.sha256,
                "elapsed_sec": int(time.monotonic() - job_start_ts),
            },
        )

        if not delivery_resp.get("delivered"):
            logger.error(
                "Job %s: backup succeeded (message_id=%d) but user delivery failed: %s",
                job_id,
                backup.message_id,
                delivery_resp.get("delivery_error", "unknown"),
            )
            return 2

        logger.info("Job %s: backup and user delivery both completed successfully.", job_id)
        return 0

    except JobError as exc:
        logger.error("Job %s failed [%s]: %s", job_id, exc.code, exc.user_message)
        callback.send_event("failed", {"error_code": exc.code, "user_message": exc.user_message})
        return 1
    except Exception as exc:
        logger.exception("Job %s unexpected failure: %s", job_id, type(exc).__name__)
        callback.send_event(
            "failed",
            {
                "error_code": "INTERNAL_ERROR",
                "user_message": "An unexpected error occurred while processing your video. Please try again later.",
            },
        )
        return 1
    finally:
        if created_temp and workdir.exists():
            shutil.rmtree(workdir, ignore_errors=True)
        elif workdir.exists():
            for child in workdir.iterdir():
                if child.is_dir():
                    shutil.rmtree(child, ignore_errors=True)
                else:
                    child.unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(run_job())
