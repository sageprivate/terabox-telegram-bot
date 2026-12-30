#!/usr/bin/env python3
"""
MSMxS.A.G.E — TeraBox Full Video Telegram Downloader (GitHub Actions Backend)

Isolated worker script that:
1. Validates the incoming job_id and TeraBox share URL.
2. Resolves downloadable media metadata via:
   - Configured TERABOX_RESOLVER_URL (if set), OR
   - Cloudflare Worker edge resolver (/internal/resolve, matching teramerabox.js), OR
   - Direct FlowVideo Python session fallback,
   with automatic TeraBox mirror URL normalization (e.g. 1024terabox.com -> surl/terabox.com)
   and clear, redacted diagnostic logging.
3. Streams the full video to temporary disk with SSRF protection, Content-Length check,
   SHA-256 hashing, and FFprobe integrity verification.
4. Uploads the full video to the private Telegram Backup Channel via Telethon MTProto
   and verifies the uploaded message ID.
5. Reports verified backup metadata to the Cloudflare Worker callback endpoint, which
   performs server-side copyMessage delivery to the original requesting user.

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
from urllib.parse import parse_qs, unquote, urljoin, urlparse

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
from telethon.tl.types import DocumentAttributeFilename, DocumentAttributeVideo

# ---------------------------------------------------------------------------
# Constants & Allowlists
# ---------------------------------------------------------------------------

BRAND_FOOTER = "Made by MSMxS.A.G.E"

ALLOWED_TERABOX_DOMAINS: frozenset[str] = frozenset(
    {
        "terabox.com",
        "teraboxapp.com",
        "1024terabox.com",
        "terabox.app",
        "teraboxlink.com",
        "teraboxshare.com",
        "4funbox.com",
        "mirrobox.com",
        "nephobox.com",
        "freeterabox.com",
        "momerybox.com",
        "tibibox.com",
    }
)

JOB_ID_PATTERN = re.compile(r"^tb_[A-Za-z0-9_-]{8,64}$")
SURL_PATTERN = re.compile(r"^[A-Za-z0-9_-]{6,64}$")
SHARE_CODE_PATH_RE = re.compile(r"/s/([A-Za-z0-9_-]{4,64})")

# Telegram standard MTProto upload limit for bot accounts (2000 MiB = 2,097,152,000 bytes)
BOT_MAX_UPLOAD_BYTES = 2000 * 1024 * 1024
# Optional Telegram Premium user-session limit (4000 MiB) if explicitly opted in
PREMIUM_MAX_UPLOAD_BYTES = 4000 * 1024 * 1024

DOWNLOAD_CHUNK_BYTES = 1024 * 1024  # 1 MiB streaming chunks
MAX_REDIRECT_HOPS = 8
HTTP_TIMEOUT_SECONDS = 35
DOWNLOAD_READ_TIMEOUT_SECONDS = 60
MAX_DOWNLOAD_RETRIES = 3
MAX_UPLOAD_RETRIES = 3
MAX_FLOODWAIT_SECONDS = 300
MIN_VALID_VIDEO_BYTES = 1024

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".mov", ".webm", ".avi", ".m4v", ".ts", ".flv", ".3gp"}
NON_MEDIA_CONTENT_TYPES = ("text/html", "application/json", "application/xml", "text/plain")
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
    """Redacts known secret values and signed query parameters from logs."""

    SENSITIVE_QUERY_RE = re.compile(
        r"([?&](?:sign|sig|token|access_token|auth|expires|key|secret|s|hdnea|policy)=)[^&\s]+",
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


def build_candidate_share_urls(share_url: str) -> list[str]:
    """
    Returns ordered TeraBox URL formats to try if FlowVideo rejects a mirror domain
    (e.g. 1024terabox.com) or expects a canonical terabox.app / terabox.com format.
    """
    original = share_url.strip()
    candidates: list[str] = [original]
    code = extract_share_code(original)
    if code:
        surl_no_prefix = code[1:] if (len(code) > 8 and code.startswith("1")) else code
        with_one = code if code.startswith("1") else f"1{code}"
        extras = [
            f"https://www.terabox.app/wap/share/filelist?surl={surl_no_prefix}",
            f"https://terabox.com/s/{with_one}",
            f"https://teraboxapp.com/s/{with_one}",
        ]
        for cand in extras:
            if cand not in candidates:
                candidates.append(cand)
    return candidates


def derive_worker_resolve_url(callback_url: str) -> Optional[str]:
    """Derives the authenticated Cloudflare Worker /internal/resolve endpoint from WORKER_CALLBACK_URL."""
    cb = (callback_url or "").strip()
    if not cb:
        return None
    if cb.endswith("/internal/job-callback"):
        return cb[: -len("/internal/job-callback")] + "/internal/resolve"
    return None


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
    """Sanitizes upstream error text for safe logging (strips URLs and truncates)."""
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
# FlowVideo TeraBox Resolver (Edge Worker + Direct Python Fallback)
# ---------------------------------------------------------------------------

class FlowVideoResolver:
    """
    Resolves TeraBox share links via:
      1. Explicit external TERABOX_RESOLVER_URL (if configured)
      2. Authenticated Cloudflare Worker /internal/resolve (runs teramerabox.js on CF Edge)
      3. Direct Python FlowVideo session (CSRF -> /device/init -> /telegram/bot/search/video)
    Also retries canonical TeraBox URL formats if a mirror domain is rejected.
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
        timeout: int = HTTP_TIMEOUT_SECONDS,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.external_resolver_url = (external_resolver_url or "").strip() or None
        self.worker_resolve_url = (worker_resolve_url or "").strip() or None
        self.worker_auth_secret = (worker_auth_secret or "").strip() or None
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
            ua = (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/127.0.0.0 Safari/537.36"
            )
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
            # Fallback to XSRF-TOKEN cookie if meta tag wasn't present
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
            self.logger.warning(
                "FlowVideo /device/init error body: %s", _safe_preview(init_resp.text)
            )
            raise ResolverAPIError(
                "RESOLVER_INIT_FAILED",
                f"Resolver device initialization failed (HTTP {init_resp.status_code}).",
                retriable=init_resp.status_code >= 500,
            )

    def _query_worker_edge(self, target: str) -> Optional[Any]:
        """Queries the Cloudflare Worker /internal/resolve endpoint (returns None if endpoint not deployed)."""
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
            self.logger.warning("Worker edge resolver unreachable (%s); falling back to direct.", type(exc).__name__)
            return None

        if resp.status_code == 404:
            self.logger.info("Worker /internal/resolve not deployed (HTTP 404); using direct FlowVideo.")
            return None

        self.logger.info("Worker /internal/resolve -> HTTP %s", resp.status_code)
        try:
            payload = resp.json()
        except ValueError:
            self.logger.warning("Worker /internal/resolve returned non-JSON: %s", _safe_preview(resp.text))
            return None

        if isinstance(payload, dict) and payload.get("ok") is True and "data" in payload:
            return payload["data"]

        err_msg = ""
        if isinstance(payload, dict):
            err_msg = str(payload.get("error") or payload.get("message") or "")
        self.logger.warning(
            "Worker /internal/resolve returned HTTP %s: %s",
            resp.status_code,
            _safe_preview(err_msg or resp.text),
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
                "Resolver non-JSON response (HTTP %s): %s",
                resp.status_code,
                _safe_preview(resp.text),
            )
            raise ResolverAPIError(
                "RESOLVER_NON_JSON",
                "TeraBox resolver returned an invalid response.",
                retriable=resp.status_code >= 500,
            ) from exc

        if resp.status_code >= 400:
            msg = ""
            keys = []
            if isinstance(payload, dict):
                msg = str(payload.get("message") or payload.get("error") or "")
                keys = sorted(str(k) for k in payload.keys())[:15]
            self.logger.warning(
                "Resolver HTTP %s | keys=%s | message=%s",
                resp.status_code,
                keys,
                _safe_preview(msg or resp.text),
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
        Inspects the FlowVideo response defensively without inventing fake fields.
        Checks explicit error fields first, then extracts a verified HTTP/HTTPS download URL.
        """
        if not isinstance(payload, dict):
            raise ResolverSchemaError(
                "RESOLVER_UNEXPECTED_SCHEMA",
                "TeraBox resolver returned an unrecognized format.",
            )

        ok_flag = payload.get("ok")
        status_flag = payload.get("status")
        success_flag = payload.get("success")
        raw_error = payload.get("error")
        err_msg = str(
            (raw_error if self._is_truthy_error(raw_error) else "")
            or payload.get("message")
            or payload.get("msg")
            or ""
        ).strip()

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
                "Resolver returned failure payload | keys=%s | status=%r | ok=%r | success=%r | msg=%s",
                top_keys,
                status_flag,
                ok_flag,
                success_flag,
                _safe_preview(err_msg),
            )
            self._classify_error_message(err_msg, status_code=400)

        candidates = self._collect_media_objects(payload)
        for item in candidates:
            media = self._extract_from_item(item)
            if media is not None:
                return media

        if err_msg:
            self.logger.warning("Resolver payload had no media URL | msg=%s", _safe_preview(err_msg))
            self._classify_error_message(err_msg, status_code=200)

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

        thumb_url = None
        for tkey in ("thumbnail", "thumb", "thumbnail_url", "poster", "image"):
            tval = item.get(tkey)
            if isinstance(tval, str) and tval.startswith(("http://", "https://")):
                thumb_url = tval
                break
            if isinstance(tval, dict):
                for subk in ("url3", "url2", "url1", "url"):
                    sval = tval.get(subk)
                    if isinstance(sval, str) and sval.startswith(("http://", "https://")):
                        thumb_url = sval
                        break

        extra_headers: dict[str, str] = {}
        if not self.external_resolver_url:
            extra_headers["User-Agent"] = str(self.fingerprint.get("ua", ""))
            extra_headers["Referer"] = f"{self.BASE_URL}/"

        return ResolvedMedia(
            download_url=download_url,
            filename=filename,
            expected_size=expected_size,
            thumbnail_url=thumb_url,
            extra_headers=extra_headers,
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

        # Strategy 1: If explicit external resolver URL is set, use it
        if self.external_resolver_url:
            for idx, cand in enumerate(candidates):
                try:
                    self.logger.info("Resolving via external endpoint (format %d/%d).", idx + 1, len(candidates))
                    payload = self.query_raw(cand, use_direct=False)
                    media = self.parse_response(payload)
                    assert_safe_public_url(media.download_url)
                    return media
                except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                    raise
                except JobError as exc:
                    last_error = exc
            assert last_error is not None
            raise last_error

        # Strategy 2: Try Cloudflare Worker /internal/resolve (runs teramerabox.js on CF Edge)
        if self.worker_resolve_url and self.worker_auth_secret:
            for idx, cand in enumerate(candidates):
                try:
                    self.logger.info("Resolving via Worker edge endpoint (format %d/%d).", idx + 1, len(candidates))
                    payload = self._query_worker_edge(cand)
                    if payload is None:
                        break  # Worker endpoint unavailable/404 -> skip straight to direct FlowVideo
                    media = self.parse_response(payload)
                    assert_safe_public_url(media.download_url)
                    return media
                except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                    raise
                except JobError as exc:
                    last_error = exc
                    self.logger.warning("Worker edge resolve format %d failed [%s].", idx + 1, exc.code)

        # Strategy 3: Direct Python FlowVideo session fallback
        for idx, cand in enumerate(candidates):
            try:
                if idx > 0:
                    self._reset_session()
                self.logger.info("Resolving via direct FlowVideo (format %d/%d).", idx + 1, len(candidates))
                payload = self.query_raw(cand, use_direct=True)
                media = self.parse_response(payload)
                assert_safe_public_url(media.download_url)
                return media
            except (PasswordProtectedShareError, PrivateShareError, DeletedShareError, ExpiredShareError):
                raise
            except JobError as exc:
                last_error = exc
                self.logger.warning("Direct FlowVideo format %d failed [%s].", idx + 1, exc.code)

        assert last_error is not None
        raise last_error


# ---------------------------------------------------------------------------
# Disk-Backed Streaming Downloader + FFprobe Integrity Verifier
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
    Resolves and downloads the video to disk with retries, expired-URL re-resolution,
    Content-Length checks, SHA-256 hashing, and FFprobe verification.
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
            resp = _open_safe_stream(
                media.download_url,
                headers=media.extra_headers,
                session=resolver.session if not resolver.external_resolver_url else None,
            )
            with resp:
                if resp.status_code in (401, 403, 410):
                    log.warning(
                        "Download URL returned HTTP %s on attempt %d; refreshing resolver session.",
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

    async def upload_backup(
        self,
        video: DownloadedVideo,
        job_id: str,
        progress_cb: Optional[Callable[[int, int, int], None]] = None,
    ) -> BackupResult:
        client = await self._connect_client()
        try:
            try:
                entity = await client.get_input_entity(self.backup_channel_id)
            except (ValueError, ChannelPrivateError) as exc:
                raise MTProtoUploadError(
                    "BACKUP_CHANNEL_INACCESSIBLE",
                    "Backup channel is unreachable. Ensure the bot is an admin in the private backup channel.",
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

    resolver_url = os.environ.get("TERABOX_RESOLVER_URL", "").strip() or None
    user_session = os.environ.get("TELEGRAM_USER_SESSION_STRING", "").strip() or None
    allow_user_fallback = os.environ.get("ALLOW_USER_SESSION_FALLBACK", "false").lower() == "true"

    logger = configure_logging([api_hash, bot_token, callback_secret, user_session or ""])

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
        logger.info("Job %s: resolving TeraBox link.", job_id)

        resolver = FlowVideoResolver(
            external_resolver_url=resolver_url,
            worker_resolve_url=worker_resolve_url,
            worker_auth_secret=callback_secret,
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
