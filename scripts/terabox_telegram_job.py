#!/usr/bin/env python3
"""
MSMxS.A.G.E — TeraBox Full Video Telegram Downloader (GitHub Actions Backend v3)

Practical, multi-strategy production pipeline:
1. Validates job_id and TeraBox share URL against strict domain allowlist.
2. Resolves downloadable video using a layered resolver engine:
   - Strategy 1: Custom TERABOX_RESOLVER_URL (if configured)
   - Strategy 2: Native TeraBox Web Share API (www.1024terabox.com / www.terabox.app / www.terabox.com)
       * Supports optional TERABOX_NDUS_COOKIE secret for 100%-reliable direct downloads
       * Automatically opens single-level/nested folders (isdir == 1) to find the video
       * Tries direct dlink -> /share/download -> HLS /share/streaming (M3U8_AUTO_1080/720/480/360)
   - Strategy 3: FlowVideo via Cloudflare Worker Edge (/internal/resolve) with fixed URL formats
   - Strategy 4: FlowVideo Direct Python fallback
3. Downloads the full video to disk (clean streaming HTTP download OR lossless FFmpeg HLS remux)
   with SSRF protection on every hop, size-limit enforcement, SHA-256 hashing, FFprobe verification,
   and JPEG thumbnail extraction.
4. Uploads the verified full video to the private Telegram Backup Channel via Telethon MTProto
   (with robust PeerChannel resolution for fresh MemorySession bots) and verifies the message ID.
5. Reports verified backup metadata to the Cloudflare Worker callback endpoint for zero-double-upload
   server-side copyMessage delivery to the original requesting user.

Made by MSMxS.A.G.E
"""

from __future__ import annotations

import asyncio
import hashlib
import ipaddress
import json
import logging
import mimetypes
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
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
from telethon.tl.types import DocumentAttributeFilename, DocumentAttributeVideo, PeerChannel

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

# Telegram standard MTProto upload limit for bot accounts (2000 MiB = 2,097,152,000 bytes)
BOT_MAX_UPLOAD_BYTES = 2000 * 1024 * 1024
# Optional Telegram Premium user-session limit (4000 MiB) if explicitly opted in
PREMIUM_MAX_UPLOAD_BYTES = 4000 * 1024 * 1024

DOWNLOAD_CHUNK_BYTES = 1024 * 1024  # 1 MiB streaming chunks
MAX_REDIRECT_HOPS = 10
HTTP_TIMEOUT_SECONDS = 35
DOWNLOAD_READ_TIMEOUT_SECONDS = 60
MAX_DOWNLOAD_RETRIES = 3
MAX_UPLOAD_RETRIES = 3
MAX_FLOODWAIT_SECONDS = 300
MIN_VALID_VIDEO_BYTES = 1024

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".mov", ".webm", ".avi", ".m4v", ".ts", ".flv", ".3gp"}
NON_MEDIA_CONTENT_TYPES = ("text/html", "application/json", "application/xml")
HLS_CONTENT_TYPES = ("application/vnd.apple.mpegurl", "application/x-mpegurl", "audio/mpegurl")
BENIGN_ERROR_VALUES = {"", "0", "false", "none", "null", "ok", "success"}


# ---------------------------------------------------------------------------
# Typed Domain Exceptions
# ---------------------------------------------------------------------------

class JobError(Exception):
    """Base error carrying a safe user-facing message and error code."""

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
    """Redacts known secret values, cookies, and signed query parameters from logs."""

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
    """Validates and normalizes a user-supplied TeraBox share URL."""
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
    """Extracts the share identifier from /s/<code> or ?surl=<code>."""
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
    """Returns (code_with_1, surl_without_1) for a validated TeraBox share URL."""
    code = extract_share_code(share_url)
    if not code:
        raise InvalidURLError("INVALID_SHARE_PATH", "Could not extract TeraBox share code.")
    if len(code) > 8 and code.startswith("1"):
        return code, code[1:]
    return f"1{code}", code


def build_candidate_share_urls(share_url: str) -> list[str]:
    """
    Returns ordered TeraBox URL formats for FlowVideo / external resolvers,
    preserving the exact teramerabox.js format (with leading 1) as well as canonical domains.
    """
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
    """Accepts either a raw ndus token value or a full Cookie header string."""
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
    """Prevents SSRF by validating scheme, host, and resolved DNS IP addresses."""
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
    """Produces a safe filesystem and Telegram filename without path traversal."""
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
# Strategy 2: Native TeraBox Web Share Resolver (Zero 3rd-Party Dependency!)
# ---------------------------------------------------------------------------

class NativeTeraBoxResolver:
    """
    Resolves public TeraBox share links directly against TeraBox's own web API:
      1. Fetches the share page to obtain session cookies + jsToken.
      2. Queries /api/shorturlinfo and /share/list (recursing into folders if needed).
      3. Returns a verified direct dlink, /share/download URL, or HLS /share/streaming playlist.
    Works in public mode AND with an optional TERABOX_NDUS_COOKIE secret for 100% reliability.
    """

    JSTOKEN_PATTERNS = (
        re.compile(r'fn%28%22([A-Fa-f0-9]{32,256})%22%29'),
        re.compile(r'fn\(["\']([A-Fa-f0-9]{32,256})["\']\)'),
        re.compile(r'"jsToken"\s*:\s*"([A-Fa-f0-9]{32,256})"'),
        re.compile(r'jsToken\s*=\s*["\']([A-Fa-f0-9]{32,256})["\']'),
    )
    BDSTOKEN_RE = re.compile(r'"bdstoken"\s*:\s*"([A-Za-z0-9_-]{8,128})"')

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

    @classmethod
    def extract_bdstoken(cls, html: str) -> str:
        m = cls.BDSTOKEN_RE.search(html or "")
        return m.group(1) if m else ""

    @staticmethod
    def _classify_errno(errno: Any, errmsg: str = "") -> None:
        try:
            code = int(errno)
        except (TypeError, ValueError):
            code = -999
        if code == 0:
            return
        if code in (-1, 105, 115, 145, 31066, -12):
            raise DeletedShareError(
                "DELETED_SHARE",
                "This TeraBox share has been deleted or expired.",
            )
        if code in (-9, 9013, 9019):
            raise PasswordProtectedShareError(
                "PASSWORD_PROTECTED",
                "This TeraBox share is password-protected or requires an extraction code.",
            )
        if code in (400141, 4000023, -6):
            raise ResolverAPIError(
                "TERABOX_AUTH_REQUIRED",
                "TeraBox requested session verification. Configure TERABOX_NDUS_COOKIE for reliable downloads.",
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

        # Fallback: pick largest non-directory file if category metadata was missing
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
    ) -> bool:
        """Verifies that a candidate dlink actually serves media (200/206) and not a 403/HTML page."""
        try:
            assert_safe_public_url(url)
            probe_headers = {**headers, "Range": "bytes=0-1023"}
            s = requests.Session()
            s.cookies.update(cookies)
            resp = _open_safe_stream(url, headers=probe_headers, session=s, timeout=(15, 20))
            with resp:
                ct = (resp.headers.get("Content-Type") or "").lower()
                ok = resp.status_code in (200, 206) and not any(bad in ct for bad in NON_MEDIA_CONTENT_TYPES)
                self.logger.info(
                    "Native dlink probe -> HTTP %s | Content-Type=%s | ok=%s",
                    resp.status_code,
                    ct or "unknown",
                    ok,
                )
                return ok
        except Exception as exc:
            self.logger.warning("Native dlink probe failed: %s", type(exc).__name__)
            return False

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
    ) -> Optional[str]:
        if not (share_id and uk and fs_id):
            return None
        for stream_type in ("M3U8_AUTO_1080", "M3U8_AUTO_720", "M3U8_AUTO_480", "M3U8_AUTO_360"):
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
                resp = session.get(stream_url, timeout=20)
                text = resp.text or ""
                if resp.status_code == 200 and "#EXTM3U" in text:
                    self.logger.info("Native HLS stream verified (%s).", stream_type)
                    return stream_url
                self.logger.info(
                    "Native /share/streaming (%s) -> HTTP %s | preview=%s",
                    stream_type,
                    resp.status_code,
                    _safe_preview(text, 100),
                )
            except Exception as exc:
                self.logger.warning("Native /share/streaming (%s) error: %s", stream_type, type(exc).__name__)
        return None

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
                # Step 1: Load share page to get cookies + jsToken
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

                # Step 2: Query /api/shorturlinfo and /share/list
                session.headers.update(
                    {
                        "Accept": "application/json, text/plain, */*",
                        "X-Requested-With": "XMLHttpRequest",
                        "Referer": page_resp.url or page_url,
                    }
                )

                info_data: Optional[dict[str, Any]] = None
                used_shorturl = surl_no_1
                endpoints_to_try = [
                    ("/api/shorturlinfo", surl_no_1),
                    ("/api/shorturlinfo", code_with_1),
                    ("/share/list", surl_no_1),
                    ("/share/list", code_with_1),
                ]

                for ep, surl_val in endpoints_to_try:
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
                        self.logger.warning(
                            "Native %s (%s) returned non-JSON (HTTP %s).", ep, host, resp.status_code
                        )
                        continue

                    errno = data.get("errno")
                    self.logger.info(
                        "Native %s (shorturl=%s) -> HTTP %s | errno=%r | items=%d",
                        ep,
                        "surl" if surl_val == surl_no_1 else "1+surl",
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
                    raise DeletedShareError(
                        "NO_VIDEO_IN_SHARE",
                        "No video file was found inside this TeraBox share.",
                    )

                raw_name = str(
                    target_item.get("server_filename")
                    or target_item.get("filename")
                    or "terabox_video.mp4"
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

                # Candidate 1: direct dlink from list response
                dlink = target_item.get("dlink")
                if isinstance(dlink, str) and dlink.startswith(("http://", "https://")):
                    if self._probe_direct_url(dlink, dl_headers, cookie_dict):
                        return ResolvedMedia(
                            download_url=dlink,
                            filename=filename,
                            expected_size=expected_size,
                            extra_headers=dl_headers,
                            cookies=cookie_dict,
                            is_hls=False,
                            source=f"native_dlink:{host}",
                        )

                # Candidate 2: /share/download
                dl2 = self._try_share_download(
                    session, base, js_token, share_id, uk, sign, timestamp, fs_id
                )
                if dl2 and self._probe_direct_url(dl2, dl_headers, cookie_dict):
                    return ResolvedMedia(
                        download_url=dl2,
                        filename=filename,
                        expected_size=expected_size,
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=False,
                        source=f"native_share_download:{host}",
                    )

                # Candidate 3: Official HLS /share/streaming (remuxed losslessly with FFmpeg!)
                hls_url = self._try_hls_streaming(
                    session, base, js_token, share_id, uk, sign, timestamp, fs_id
                )
                if hls_url:
                    return ResolvedMedia(
                        download_url=hls_url,
                        filename=sanitize_filename(Path(filename).stem + ".mp4"),
                        expected_size=None,  # HLS remuxed size may differ slightly from raw file size
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=True,
                        source=f"native_hls:{host}",
                    )

                last_err = ResolverAPIError(
                    "TERABOX_DLINK_REJECTED",
                    "Found video metadata on TeraBox, but direct download requires a TeraBox session cookie (TERABOX_NDUS_COOKIE).",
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
# Strategy 3 & 4: FlowVideo Resolver (Edge Worker + Direct Python Fallback)
# ---------------------------------------------------------------------------

class FlowVideoResolver:
    """
    Resolves TeraBox share links via:
      1. Explicit external TERABOX_RESOLVER_URL (if set)
      2. Native TeraBox Web Share API (NativeTeraBoxResolver)
      3. Authenticated Cloudflare Worker /internal/resolve (FlowVideo on CF Edge)
      4. Direct Python FlowVideo session fallback
    """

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
            platform = "Win32"
            vendor = "Google Inc."
            ua = BROWSER_UA
            webgl_vendor = "Google Inc. (NVIDIA)"
            webgl_renderer = (
                f"ANGLE (NVIDIA, NVIDIA GeForce RTX {30 + secrets.randbelow(20)}60 "
                "Direct3D11 vs_5_0 ps_5_0)"
            )
            touch = secrets.randbelow(2) * 10
        elif os_choice == "Mac":
            platform = "MacIntel"
            vendor = "Apple Computer, Inc."
            ua = (
                "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
                "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Safari/537.36"
            )
            webgl_vendor = "Apple Inc."
            webgl_renderer = f"ANGLE (Apple, Apple M{1 + secrets.randbelow(3)}, OpenGL ES 3.0)"
            touch = 0
        else:
            platform = "Linux armv81"
            vendor = "Google Inc."
            ua = (
                "Mozilla/5.0 (Linux; Android 10; K) "
                "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Mobile Safari/537.36"
            )
            webgl_vendor = "Google Inc. (Qualcomm)"
            webgl_renderer = (
                f"ANGLE (Qualcomm, Adreno (TM) {610 + secrets.randbelow(130)}, OpenGL ES 3.2)"
            )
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
        try:
            home_resp = self.session.get(f"{self.BASE_URL}/", timeout=self.timeout)
        except requests.Timeout as exc:
            raise ResolverTimeoutError(
                "RESOLVER_TIMEOUT",
                "The TeraBox resolver timed out. Please try again shortly.",
                retriable=True,
            ) from exc
        except requests.RequestException as exc:
            raise ResolverAPIError(
                "RESOLVER_NETWORK",
                "Could not reach the TeraBox resolver service.",
                retriable=True,
            ) from exc

        self.logger.info("FlowVideo GET / -> HTTP %s", home_resp.status_code)
        if home_resp.status_code >= 400:
            raise ResolverAPIError(
                "RESOLVER_HTTP",
                f"Resolver initialization failed (HTTP {home_resp.status_code}).",
                retriable=home_resp.status_code >= 500,
            )

        self.csrf_token = self.extract_csrf(home_resp.text)
        if not self.csrf_token:
            xsrf_cookie = self.session.cookies.get("XSRF-TOKEN")
            if xsrf_cookie:
                self.csrf_token = unquote(xsrf_cookie)

        if not self.csrf_token:
            raise ResolverAPIError(
                "RESOLVER_CSRF_MISSING",
                "Resolver session could not be initialized (missing CSRF token).",
                retriable=True,
            )

        init_headers = {
            "x-csrf-token": self.csrf_token,
            "x-requested-with": "XMLHttpRequest",
        }
        try:
            init_resp = self.session.post(
                f"{self.BASE_URL}/device/init",
                json=self.fingerprint,
                headers=init_headers,
                timeout=self.timeout,
            )
        except requests.Timeout as exc:
            raise ResolverTimeoutError(
                "RESOLVER_TIMEOUT",
                "The TeraBox resolver timed out during session setup.",
                retriable=True,
            ) from exc
        except requests.RequestException as exc:
            raise ResolverAPIError(
                "RESOLVER_NETWORK",
                "Network error while initializing TeraBox resolver.",
                retriable=True,
            ) from exc

        self.logger.info("FlowVideo POST /device/init -> HTTP %s", init_resp.status_code)
        if init_resp.status_code >= 400:
            raise ResolverAPIError(
                "RESOLVER_INIT_FAILED",
                f"Resolver device initialization failed (HTTP {init_resp.status_code}).",
                retriable=init_resp.status_code >= 500,
            )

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
        except requests.RequestException as exc:
            self.logger.warning("Worker edge resolver unreachable (%s).", type(exc).__name__)
            return None

        if resp.status_code == 404:
            self.logger.info("Worker /internal/resolve not deployed (HTTP 404).")
            return None

        self.logger.info("Worker /internal/resolve -> HTTP %s", resp.status_code)
        try:
            payload = resp.json()
        except ValueError:
            self.logger.warning("Worker /internal/resolve non-JSON: %s", _safe_preview(resp.text))
            return None

        if isinstance(payload, dict) and payload.get("ok") is True and "data" in payload:
            return payload["data"]

        err_msg = str(payload.get("error") or payload.get("message") or "") if isinstance(payload, dict) else ""
        self.logger.warning(
            "Worker /internal/resolve error HTTP %s: %s", resp.status_code, _safe_preview(err_msg)
        )
        if resp.status_code >= 400:
            self._classify_error_message(err_msg, resp.status_code)
        return payload

    def query_raw(self, share_url: str, *, use_direct: bool = False) -> Any:
        target = share_url.strip()
        if target and not target.startswith(("http://", "https://")):
            target = f"https://www.terabox.app/wap/share/filelist?surl={target}"

        if self.external_resolver_url and not use_direct:
            assert_safe_public_url(self.external_resolver_url)
            try:
                resp = requests.post(
                    self.external_resolver_url,
                    json={"url": target},
                    timeout=self.timeout,
                    headers={"Accept": "application/json", "Content-Type": "application/json"},
                )
            except requests.Timeout as exc:
                raise ResolverTimeoutError(
                    "RESOLVER_TIMEOUT",
                    "The TeraBox resolver endpoint timed out.",
                    retriable=True,
                ) from exc
            except requests.RequestException as exc:
                raise ResolverAPIError(
                    "RESOLVER_NETWORK",
                    "Could not reach the configured TeraBox resolver endpoint.",
                    retriable=True,
                ) from exc
            self.logger.info("External resolver -> HTTP %s", resp.status_code)
        else:
            if not self.csrf_token:
                self._init_session()
            try:
                resp = self.session.post(
                    f"{self.BASE_URL}/telegram/bot/search/video",
                    json={"url": target},
                    headers={
                        "x-csrf-token": self.csrf_token,
                        "x-requested-with": "XMLHttpRequest",
                    },
                    timeout=self.timeout,
                )
            except requests.Timeout as exc:
                raise ResolverTimeoutError(
                    "RESOLVER_TIMEOUT",
                    "The TeraBox resolver timed out while looking up this link.",
                    retriable=True,
                ) from exc
            except requests.RequestException as exc:
                raise ResolverAPIError(
                    "RESOLVER_NETWORK",
                    "Network error while querying the TeraBox resolver.",
                    retriable=True,
                ) from exc
            self.logger.info("FlowVideo POST /telegram/bot/search/video -> HTTP %s", resp.status_code)

        try:
            payload = resp.json()
        except ValueError as exc:
            self.logger.warning(
                "Resolver non-JSON response (HTTP %s): %s", resp.status_code, _safe_preview(resp.text)
            )
            raise ResolverAPIError(
                "RESOLVER_NON_JSON",
                "TeraBox resolver returned an invalid response.",
                retriable=resp.status_code >= 500,
            ) from exc

        if resp.status_code >= 400:
            msg = ""
            if isinstance(payload, dict):
                msg = f"{payload.get('error') or ''} {payload.get('message') or ''}".strip()
            self.logger.warning(
                "Resolver HTTP %s | message=%s", resp.status_code, _safe_preview(msg or resp.text)
            )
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
            raise PasswordProtectedShareError(
                "PASSWORD_PROTECTED",
                "This TeraBox link is password-protected and cannot be downloaded automatically.",
            )
        if any(k in lower for k in ("private", "unauthorized", "permission", "access denied")):
            raise PrivateShareError(
                "PRIVATE_SHARE",
                "This TeraBox link is private or restricted.",
            )
        if any(k in lower for k in ("deleted", "removed", "not found", "does not exist", "no file")):
            raise DeletedShareError(
                "DELETED_SHARE",
                "This TeraBox share appears to have been deleted or contains no accessible video.",
            )
        if any(k in lower for k in ("expired", "share expired")):
            raise ExpiredShareError(
                "EXPIRED_SHARE",
                "This TeraBox share link has expired.",
            )
        if status_code == 429 or "rate limit" in lower or "too many" in lower:
            raise ResolverAPIError(
                "RESOLVER_RATE_LIMITED",
                "The TeraBox resolver is rate-limiting requests right now. Please try again in a minute.",
                retriable=True,
            )
        if status_code == 403 or "forbidden" in lower or "cloudflare" in lower or "captcha" in lower:
            raise ResolverAPIError(
                "RESOLVER_BLOCKED",
                "The TeraBox resolver temporarily blocked this server request. Please try again shortly.",
                retriable=True,
            )
        if status_code >= 500:
            raise ResolverAPIError(
                "RESOLVER_SERVER_ERROR",
                "The TeraBox resolver is temporarily unavailable. Please try again later.",
                retriable=True,
            )
        if status_code >= 400:
            raise ResolverAPIError(
                "RESOLVER_CLIENT_ERROR",
                "Could not resolve this TeraBox link. Please verify the URL is public and valid.",
                retriable=False,
            )

    def parse_response(self, payload: Any) -> ResolvedMedia:
        """
        Inspects external/FlowVideo JSON defensively without fabricating fields.
        Logs code, error, and message separately on failure.
        """
        if not isinstance(payload, dict):
            raise ResolverSchemaError(
                "RESOLVER_UNEXPECTED_SCHEMA",
                "TeraBox resolver returned an unrecognized format.",
            )

        ok_flag = payload.get("ok")
        status_flag = payload.get("status")
        success_flag = payload.get("success")
        raw_code = payload.get("code")
        raw_error = payload.get("error")
        raw_message = payload.get("message") or payload.get("msg") or ""
        combined_msg = " | ".join(
            part
            for part in (
                str(raw_error).strip() if self._is_truthy_error(raw_error) else "",
                str(raw_message).strip(),
            )
            if part
        )

        status_failed = (
            ok_flag is False
            or status_flag is False
            or success_flag is False
            or (isinstance(status_flag, str) and status_flag.lower() in {"error", "fail", "failed", "false"})
            or self._is_truthy_error(raw_error)
        )

        if status_failed:
            top_keys = sorted(str(k) for k in payload.keys())[:15]
            self.logger.warning(
                "FlowVideo failure payload | keys=%s | code=%r | error=%r | message=%s",
                top_keys,
                raw_code,
                raw_error,
                _safe_preview(str(raw_message)),
            )
            self._classify_error_message(combined_msg, status_code=400)

        candidates = self._collect_media_objects(payload)
        for item in candidates:
            media = self._extract_from_item(item)
            if media is not None:
                return media

        if combined_msg:
            self.logger.warning("Resolver payload had no media URL | msg=%s", _safe_preview(combined_msg))
            self._classify_error_message(combined_msg, status_code=200)

        top_keys = sorted(str(k) for k in payload.keys())[:15]
        self.logger.error("Unrecognized resolver schema. Top-level keys: %s", top_keys)
        raise ResolverSchemaError(
            "RESOLVER_NO_MEDIA_URL",
            "No downloadable video URL was returned for this TeraBox share.",
        )

    def _collect_media_objects(
        self,
        node: Any,
        depth: int = 0,
        inherited: Optional[dict[str, Any]] = None,
    ) -> list[dict[str, Any]]:
        if depth > 6:
            return []
        found: list[dict[str, Any]] = []
        meta_keys = (
            "filename",
            "file_name",
            "server_filename",
            "title",
            "name",
            "size_bytes",
            "file_size",
            "size",
            "thumbnail",
            "thumb",
            "thumbnail_url",
            "poster",
        )
        if isinstance(node, dict):
            merged = dict(inherited or {})
            merged.update(node)
            found.append(merged)
            next_inherited = {k: merged[k] for k in meta_keys if k in merged and merged[k] is not None}
            for key in (
                "data",
                "result",
                "video",
                "videos",
                "file",
                "files",
                "file_list",
                "video_list",
                "list",
                "items",
                "medias",
                "media",
                "links",
                "download",
            ):
                child = node.get(key)
                if isinstance(child, (dict, list)):
                    found.extend(self._collect_media_objects(child, depth + 1, next_inherited))
        elif isinstance(node, list):
            for elem in node[:20]:
                if isinstance(elem, (dict, list)):
                    found.extend(self._collect_media_objects(elem, depth + 1, inherited))
        return found

    def _extract_from_item(self, item: dict[str, Any]) -> Optional[ResolvedMedia]:
        url_keys = (
            "download_url",
            "downloadUrl",
            "direct_link",
            "directLink",
            "fast_download_link",
            "fastDownloadLink",
            "fast_link",
            "fastLink",
            "dlink",
            "download_link",
            "downloadLink",
            "proxy_url",
            "proxyUrl",
            "video_url",
            "videoUrl",
            "play_url",
            "playUrl",
            "stream_url",
            "streamUrl",
            "streaming_url",
            "m3u8",
            "hd",
            "sd",
            "url",
            "link",
        )
        download_url = ""
        for key in url_keys:
            val = item.get(key)
            if isinstance(val, str) and val.startswith(("http://", "https://")):
                parsed = urlparse(val)
                if is_allowed_terabox_host(parsed.hostname or "") and (
                    "/s/" in parsed.path or "surl=" in parsed.query
                ):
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
            item.get("filename")
            or item.get("file_name")
            or item.get("server_filename")
            or item.get("title")
            or item.get("name")
            or "terabox_video.mp4"
        )
        filename = sanitize_filename(str(raw_name))
        expected_size = self._parse_size(
            item.get("size_bytes") or item.get("file_size") or item.get("size")
        )
        is_hls = ".m3u8" in urlparse(download_url).path.lower() or "m3u8" in download_url.lower()

        return ResolvedMedia(
            download_url=download_url,
            filename=filename,
            expected_size=None if is_hls else expected_size,
            extra_headers={"User-Agent": BROWSER_UA, "Accept": "*/*"},
            cookies={},
            is_hls=is_hls,
            source="flowvideo_or_external",
        )

    @staticmethod
    def _parse_size(raw: Any) -> Optional[int]:
        if isinstance(raw, int) and raw > 0:
            return raw
        if isinstance(raw, str) and raw.strip().isdigit():
            val = int(raw.strip())
            return val if val > 0 else None
        return None

    def resolve(self, share_url: str) -> ResolvedMedia:
        candidates = build_candidate_share_urls(share_url)
        last_error: Optional[Exception] = None

        # Strategy 1: Custom external resolver URL (if explicitly configured)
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
                except JobError as exc:
                    last_error = exc

        # Strategy 2: Native TeraBox Web Share API (primary practical engine!)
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

        # Strategy 3: FlowVideo via Cloudflare Worker Edge (/internal/resolve)
        if self.worker_resolve_url and self.worker_auth_secret:
            for idx, cand in enumerate(candidates[:3]):
                try:
                    self.logger.info("Strategy 3 (FlowVideo Edge) format %d/3.", idx + 1)
                    payload = self._query_worker_edge(cand)
                    if payload is None:
                        break
                    media = self.parse_response(payload)
                    assert_safe_public_url(media.download_url)
                    return media
                except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                    raise
                except JobError as exc:
                    last_error = exc
                    self.logger.warning("Strategy 3 format %d failed [%s].", idx + 1, exc.code)

        # Strategy 4: FlowVideo Direct Python fallback
        for idx, cand in enumerate(candidates[:2]):
            try:
                if idx > 0:
                    self._reset_session()
                self.logger.info("Strategy 4 (FlowVideo Direct) format %d/2.", idx + 1)
                payload = self.query_raw(cand, use_direct=True)
                media = self.parse_response(payload)
                assert_safe_public_url(media.download_url)
                return media
            except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                raise
            except JobError as exc:
                last_error = exc
                self.logger.warning("Strategy 4 format %d failed [%s].", idx + 1, exc.code)

        assert last_error is not None
        raise last_error


# ---------------------------------------------------------------------------
# Disk-Backed Streaming Downloader + Safe HLS FFmpeg Remux + FFprobe Verifier
# ---------------------------------------------------------------------------

def _open_safe_stream(
    url: str,
    headers: dict[str, str],
    session: Optional[requests.Session] = None,
    timeout: tuple[int, int] = (HTTP_TIMEOUT_SECONDS, DOWNLOAD_READ_TIMEOUT_SECONDS),
) -> requests.Response:
    """Follows redirects manually so every single hop is SSRF-validated."""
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
        return resp
    raise DownloadError("TOO_MANY_REDIRECTS", "Media download exceeded maximum redirect limit.")


def _download_hls_to_mp4(
    media: ResolvedMedia,
    dest_path: Path,
    max_upload_bytes: int,
    logger: logging.Logger,
) -> tuple[int, str]:
    """Downloads and losslessly remuxes a verified HLS (.m3u8) stream into MP4 via FFmpeg."""
    assert_safe_public_url(media.download_url)

    # Fetch playlist first to validate it is genuine HLS and SSRF-check listed URLs
    dl_session = requests.Session()
    dl_session.cookies.update(media.cookies)
    resp = _open_safe_stream(media.download_url, headers=media.extra_headers, session=dl_session)
    with resp:
        if resp.status_code >= 400:
            raise DownloadError("HLS_HTTP_ERROR", f"HLS stream returned HTTP {resp.status_code}.", retriable=True)
        playlist_text = resp.text or ""

    if "#EXTM3U" not in playlist_text:
        raise DownloadError("HLS_INVALID_PLAYLIST", "Stream URL did not return a valid HLS playlist.")

    # SSRF-validate external URLs inside playlist (sample up to first 25 URL lines)
    checked = 0
    for line in playlist_text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        abs_seg = urljoin(media.download_url, line)
        assert_safe_public_url(abs_seg)
        checked += 1
        if checked >= 25:
            break

    header_lines: list[str] = []
    for k, v in media.extra_headers.items():
        if k.lower() != "user-agent":
            header_lines.append(f"{k}: {v}")
    if media.cookies:
        cookie_str = "; ".join(f"{k}={v}" for k, v in media.cookies.items())
        header_lines.append(f"Cookie: {cookie_str}")

    cmd = [
        "ffmpeg",
        "-y",
        "-hide_banner",
        "-loglevel",
        "warning",
        "-protocol_whitelist",
        "file,http,https,tcp,tls,crypto",
        "-user_agent",
        media.extra_headers.get("User-Agent", BROWSER_UA),
    ]
    if header_lines:
        cmd.extend(["-headers", "\r\n".join(header_lines) + "\r\n"])

    cmd.extend(
        [
            "-i",
            media.download_url,
            "-c",
            "copy",
            "-bsf:a",
            "aac_adtstoasc",
            "-movflags",
            "+faststart",
            "-fs",
            str(max_upload_bytes),
            str(dest_path),
        ]
    )

    logger.info("Starting lossless FFmpeg HLS remux to %s.", dest_path.name)
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, check=False)
    except subprocess.TimeoutExpired as exc:
        raise DownloadError("HLS_TIMEOUT", "HLS video download timed out.", retriable=True) from exc

    if proc.returncode != 0 or not dest_path.exists():
        logger.warning("FFmpeg HLS remux failed (rc=%s): %s", proc.returncode, _safe_preview(proc.stderr))
        raise DownloadError(
            "HLS_FFMPEG_FAILED",
            "Could not assemble video stream from TeraBox.",
            retriable=True,
        )

    actual_size = dest_path.stat().st_size
    if actual_size < MIN_VALID_VIDEO_BYTES:
        raise DownloadError("EMPTY_OR_TINY_FILE", "Downloaded video was empty.", retriable=True)
    if actual_size >= max_upload_bytes:
        limit_mb = max_upload_bytes // (1024 * 1024)
        raise FileTooLargeError(
            "FILE_TOO_LARGE",
            f"This video exceeds Telegram's {limit_mb} MB upload limit.",
        )

    hasher = hashlib.sha256()
    with dest_path.open("rb") as fh:
        while True:
            chunk = fh.read(DOWNLOAD_CHUNK_BYTES)
            if not chunk:
                break
            hasher.update(chunk)

    return actual_size, hasher.hexdigest()


def probe_video_metadata(file_path: Path) -> tuple[int, int, int, str]:
    """Verifies the downloaded file via ffprobe and returns (duration, width, height, mime_type)."""
    cmd = [
        "ffprobe",
        "-v",
        "error",
        "-show_entries",
        "format=duration,format_name:stream=codec_type,width,height",
        "-of",
        "json",
        str(file_path),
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

    try:
        data = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError as exc:
        raise MediaValidationError("FFPROBE_PARSE_ERROR", "Could not parse media metadata.") from exc

    streams = data.get("streams") or []
    video_stream = next((s for s in streams if s.get("codec_type") == "video"), None)
    if not video_stream:
        raise MediaValidationError(
            "NOT_A_VIDEO",
            "The TeraBox link did not resolve to a valid video file.",
        )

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
    """Generates a Telegram-compliant JPEG thumbnail (<=320px, <200KB) via ffmpeg."""
    thumb_path = workdir / "thumb.jpg"
    seek_sec = min(max(1, duration // 5), 10) if duration > 2 else 0
    cmd = [
        "ffmpeg",
        "-y",
        "-ss",
        str(seek_sec),
        "-i",
        str(video_path),
        "-vframes",
        "1",
        "-vf",
        "scale='min(320,iw)':'min(320,ih)':force_original_aspect_ratio=decrease",
        "-q:v",
        "5",
        str(thumb_path),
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
    progress_cb: Optional[Callable[[int, int, Optional[int]], None]] = None,
    logger: Optional[logging.Logger] = None,
) -> DownloadedVideo:
    """
    Resolves and downloads the video to disk (direct streaming OR lossless HLS remux)
    with retries, expired-URL re-resolution, size checks, SHA-256 hashing, and FFprobe verification.
    """
    log = logger or logging.getLogger(__name__)
    media = resolver.resolve(share_url)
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
            if media.is_hls:
                actual_size, sha256_hex = _download_hls_to_mp4(media, dest_path, max_upload_bytes, log)
                duration, width, height, mime_type = probe_video_metadata(dest_path)
                thumb_path = generate_video_thumbnail(dest_path, workdir, duration)
                return DownloadedVideo(
                    file_path=dest_path,
                    filename=media.filename,
                    file_size=actual_size,
                    sha256=sha256_hex,
                    mime_type=mime_type,
                    duration=duration,
                    width=width,
                    height=height,
                    thumbnail_path=thumb_path,
                )

            # Clean dedicated download session (never polluted with JSON/CORS headers)
            dl_session = requests.Session()
            if media.cookies:
                dl_session.cookies.update(media.cookies)
            dl_headers = {
                "User-Agent": BROWSER_UA,
                "Accept": "*/*",
                "Accept-Language": "en-US,en;q=0.9",
                **media.extra_headers,
            }

            resp = _open_safe_stream(media.download_url, headers=dl_headers, session=dl_session)
            switched_to_hls = False
            with resp:
                if resp.status_code in (401, 403, 410):
                    log.warning(
                        "Download URL returned HTTP %s on attempt %d; re-resolving.",
                        resp.status_code,
                        attempt,
                    )
                    if attempt < MAX_DOWNLOAD_RETRIES:
                        resolver.csrf_token = ""
                        media = resolver.resolve(share_url)
                        continue
                    raise ExpiredShareError(
                        "DOWNLOAD_URL_EXPIRED",
                        "The temporary video link expired before download could finish. Please try again.",
                    )

                if resp.status_code not in (200, 206):
                    raise DownloadError(
                        "DOWNLOAD_HTTP_ERROR",
                        f"Media server returned HTTP {resp.status_code}.",
                        retriable=resp.status_code >= 500 or resp.status_code == 429,
                    )

                content_type = (resp.headers.get("Content-Type") or "").lower()
                log.info(
                    "Download stream opened: HTTP %s | Content-Type=%s | Content-Length=%s",
                    resp.status_code,
                    content_type or "unknown",
                    resp.headers.get("Content-Length") or "unknown",
                )

                # Detect HLS returned dynamically by Content-Type
                if any(hct in content_type for hct in HLS_CONTENT_TYPES):
                    media.is_hls = True
                    switched_to_hls = True

                if not switched_to_hls:
                    if any(bad in content_type for bad in NON_MEDIA_CONTENT_TYPES):
                        raise DownloadError(
                            "INVALID_CONTENT_TYPE",
                            "The resolved link returned a web page instead of a downloadable video.",
                            retriable=False,
                        )

                    cl_header = resp.headers.get("Content-Length")
                    content_length = int(cl_header) if (cl_header and cl_header.isdigit()) else None
                    if content_length is not None and content_length > max_upload_bytes:
                        limit_mb = max_upload_bytes // (1024 * 1024)
                        actual_mb = content_length / (1024 * 1024)
                        raise FileTooLargeError(
                            "FILE_TOO_LARGE",
                            f"This video is {actual_mb:.1f} MB, which exceeds Telegram's {limit_mb} MB upload limit.",
                        )

                    hasher = hashlib.sha256()
                    bytes_written = 0
                    last_report_ts = 0.0
                    last_report_pct = -1

                    with dest_path.open("wb") as fh:
                        for chunk in resp.iter_content(chunk_size=DOWNLOAD_CHUNK_BYTES):
                            if not chunk:
                                continue
                            if bytes_written == 0 and chunk.lstrip().startswith(b"#EXTM3U"):
                                media.is_hls = True
                                switched_to_hls = True
                                break
                            bytes_written += len(chunk)
                            if bytes_written > max_upload_bytes:
                                limit_mb = max_upload_bytes // (1024 * 1024)
                                raise FileTooLargeError(
                                    "FILE_TOO_LARGE",
                                    f"Download stopped because the video exceeds Telegram's {limit_mb} MB upload limit.",
                                )
                            fh.write(chunk)
                            hasher.update(chunk)

                            if progress_cb:
                                now = time.monotonic()
                                pct = (
                                    int((bytes_written * 100) / content_length)
                                    if content_length and content_length > 0
                                    else None
                                )
                                if (now - last_report_ts >= 8.0) and (
                                    pct is None or pct >= last_report_pct + 10
                                ):
                                    progress_cb(bytes_written, content_length or 0, pct)
                                    last_report_ts = now
                                    if pct is not None:
                                        last_report_pct = pct

            if switched_to_hls:
                if dest_path.exists():
                    dest_path.unlink()
                actual_size, sha256_hex = _download_hls_to_mp4(media, dest_path, max_upload_bytes, log)
                duration, width, height, mime_type = probe_video_metadata(dest_path)
                thumb_path = generate_video_thumbnail(dest_path, workdir, duration)
                return DownloadedVideo(
                    file_path=dest_path,
                    filename=media.filename,
                    file_size=actual_size,
                    sha256=sha256_hex,
                    mime_type=mime_type,
                    duration=duration,
                    width=width,
                    height=height,
                    thumbnail_path=thumb_path,
                )

            actual_size = dest_path.stat().st_size
            if actual_size < MIN_VALID_VIDEO_BYTES:
                raise DownloadError(
                    "EMPTY_OR_TINY_FILE",
                    "Downloaded file was empty or incomplete.",
                    retriable=True,
                )
            if content_length is not None and actual_size != content_length:
                raise DownloadError(
                    "PARTIAL_DOWNLOAD",
                    "Video download was interrupted before completion.",
                    retriable=True,
                )

            duration, width, height, mime_type = probe_video_metadata(dest_path)
            thumb_path = generate_video_thumbnail(dest_path, workdir, duration)

            return DownloadedVideo(
                file_path=dest_path,
                filename=media.filename,
                file_size=actual_size,
                sha256=hasher.hexdigest(),
                mime_type=mime_type,
                duration=duration,
                width=width,
                height=height,
                thumbnail_path=thumb_path,
            )

        except (FileTooLargeError, MediaValidationError, ExpiredShareError):
            if dest_path.exists():
                dest_path.unlink()
            raise
        except (requests.Timeout, requests.RequestException) as exc:
            if dest_path.exists():
                dest_path.unlink()
            last_error = DownloadError(
                "DOWNLOAD_TIMEOUT" if isinstance(exc, requests.Timeout) else "DOWNLOAD_NETWORK",
                "Network interruption while downloading the video.",
                retriable=True,
            )
        except DownloadError as exc:
            if dest_path.exists():
                dest_path.unlink()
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
    """Sends authenticated job progress and completion reports to the Cloudflare Worker."""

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

        last_exc: Optional[Exception] = None
        for attempt in range(1, 4):
            try:
                resp = requests.post(
                    self.callback_url,
                    json=body,
                    headers=headers,
                    timeout=20,
                )
                if resp.status_code < 300:
                    try:
                        return resp.json()
                    except ValueError:
                        return {"ok": True}
                if 400 <= resp.status_code < 500 and resp.status_code != 429:
                    self.logger.error(
                        "Worker callback rejected event=%s with HTTP %s", event, resp.status_code
                    )
                    return {"ok": False, "status": resp.status_code}
            except requests.RequestException as exc:
                last_exc = exc

            if attempt < 3:
                time.sleep(2 ** attempt)

        self.logger.warning("Worker callback failed for event=%s: %s", event, last_exc)
        return {"ok": False}


# ---------------------------------------------------------------------------
# Isolated Telethon MTProto Backup Uploader
# ---------------------------------------------------------------------------

class MTProtoBackupUploader:
    """
    Uploads the verified full video to the private Telegram Backup Channel
    using Telethon MTProto (Bot session by default; optional explicit user session).
    Includes resilient PeerChannel resolution for fresh MemorySession bot logins.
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
            self.logger.warning(
                "Using explicitly configured user MTProto session fallback. "
                "Keep TELEGRAM_USER_SESSION_STRING tightly restricted."
            )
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
                raise MTProtoUploadError(
                    "MTPROTO_AUTH_ERROR",
                    "Configured Telegram user session is invalid or expired.",
                )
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
            bare_id = int(raw_str[4:])
            return await client.get_entity(PeerChannel(bare_id))
        raise ValueError(f"Could not resolve backup channel entity for ID {raw_id}")

    async def upload_backup(
        self,
        video: DownloadedVideo,
        job_id: str,
        progress_cb: Optional[Callable[[int, int, int], None]] = None,
    ) -> BackupResult:
        client = await self._connect_client()
        try:
            try:
                entity = await self._resolve_backup_entity(client)
            except (ValueError, ChannelPrivateError, RPCError) as exc:
                self.logger.error("Failed to resolve backup channel entity: %s", type(exc).__name__)
                raise MTProtoUploadError(
                    "BACKUP_CHANNEL_INACCESSIBLE",
                    "Backup channel is unreachable. Ensure the bot is an admin in the private backup channel and the -100 ID is correct.",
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

            last_report_ts = 0.0
            last_report_pct = -1

            def _telethon_progress(sent: int, total: int) -> None:
                nonlocal last_report_ts, last_report_pct
                if not progress_cb or total <= 0:
                    return
                pct = min(100, int((sent * 100) / total))
                now = time.monotonic()
                if (now - last_report_ts >= 8.0 and pct >= last_report_pct + 10) or pct == 100:
                    progress_cb(sent, total, pct)
                    last_report_ts = now
                    last_report_pct = pct

            sent_msg = None
            for attempt in range(1, MAX_UPLOAD_RETRIES + 1):
                try:
                    sent_msg = await client.send_file(
                        entity,
                        file=str(video.file_path),
                        caption=caption,
                        thumb=str(video.thumbnail_path) if video.thumbnail_path else None,
                        mime_type=video.mime_type,
                        attributes=attributes,
                        supports_streaming=True,
                        force_document=False,
                        part_size_kb=512,
                        progress_callback=_telethon_progress,
                    )
                    break
                except FloodWaitError as exc:
                    if exc.seconds > MAX_FLOODWAIT_SECONDS:
                        raise MTProtoUploadError(
                            "TELEGRAM_FLOODWAIT",
                            "Telegram rate-limited the upload for too long. Please retry later.",
                        ) from exc
                    self.logger.warning("Telegram FloodWait: sleeping %ds.", exc.seconds + 1)
                    await asyncio.sleep(exc.seconds + 1)
                except (ChatWriteForbiddenError, ChatAdminRequiredError, ChannelPrivateError) as exc:
                    raise MTProtoUploadError(
                        "BACKUP_CHANNEL_PERMISSION",
                        "Bot lacks permission to post videos to the private backup channel.",
                    ) from exc
                except (RPCError, OSError, asyncio.TimeoutError) as exc:
                    if attempt >= MAX_UPLOAD_RETRIES:
                        raise MTProtoUploadError(
                            "MTPROTO_UPLOAD_FAILED",
                            "Video upload to Telegram failed after multiple retries.",
                        ) from exc
                    backoff = 3 * attempt
                    self.logger.warning("MTProto upload attempt %d failed; retrying in %ds.", attempt, backoff)
                    await asyncio.sleep(backoff)

            if sent_msg is None or not getattr(sent_msg, "id", None):
                raise BackupVerificationError(
                    "BACKUP_MISSING_ID",
                    "Telegram did not return a valid backup message ID.",
                )

            verified_msg = await client.get_messages(entity, ids=sent_msg.id)
            if not verified_msg or not getattr(verified_msg, "media", None):
                raise BackupVerificationError(
                    "BACKUP_VERIFICATION_FAILED",
                    "Uploaded backup message could not be verified in the backup channel.",
                )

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
            "Job %s: resolving TeraBox link (ndus_configured=%s).",
            job_id,
            "yes" if ndus_cookie else "no",
        )

        resolver = FlowVideoResolver(
            external_resolver_url=resolver_url,
            worker_resolve_url=worker_resolve_url,
            worker_auth_secret=callback_secret,
            ndus_cookie=ndus_cookie,
            logger=logger,
        )

        callback.send_event("downloading", {"percent": 0})
        video = download_and_verify_video(
            share_url=share_url,
            resolver=resolver,
            workdir=workdir,
            max_upload_bytes=max_upload_bytes,
            progress_cb=lambda done, total, pct: callback.send_event(
                "downloading",
                {
                    "bytes_done": done,
                    "bytes_total": total,
                    **({"percent": pct} if pct is not None else {}),
                },
            ),
            logger=logger,
        )

        logger.info(
            "Job %s: download verified (%s, %d bytes, %ds, %dx%d, sha256=%s).",
            job_id,
            video.filename,
            video.file_size,
            video.duration,
            video.width,
            video.height,
            video.sha256[:16],
        )
        callback.send_event(
            "download_verified",
            {
                "filename": video.filename,
                "file_size": video.file_size,
                "duration": video.duration,
            },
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
                progress_cb=lambda sent, total, pct: callback.send_event(
                    "uploading_backup",
                    {"bytes_sent": sent, "bytes_total": total, "percent": pct},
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
        callback.send_event(
            "failed",
            {"error_code": exc.code, "user_message": exc.user_message},
        )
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
