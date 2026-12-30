#!/usr/bin/env python3
"""
MSMxS.A.G.E — TeraBox Full Video Telegram Downloader (V7 ULTRA Backend)

Architecture & Priorities:
  DATA INTEGRITY -> VIDEO QUALITY -> SECURITY -> RELIABILITY -> PERFORMANCE -> UX

Key V7 ULTRA Capabilities:
1. Secure Opaque Job Input Retrieval:
   - Fetches share URL, requested quality, selected file ID, and fallback policy
     via HMAC-SHA256 signed + nonce-protected POST /internal/job-input (no raw share URLs
     exposed in GitHub Actions inputs or logs; legacy SHARE_URL env supported for manual runs).
2. Video Quality Preservation Engine:
   - Orientation-aware resolution classification (landscape 1280x720 and portrait 720x1280 -> 720p).
   - Full HLS master playlist parser (#EXT-X-STREAM-INF: RESOLUTION first, BANDWIDTH second).
   - Never silently downgrades 720p/1080p/Original requests to 480p for speed.
   - FFprobe pre-upload verification + quality mismatch detection & same-quality retry.
   - Lossless FFmpeg remux (-c copy, zero scale filters, preserves audio & compatible subtitles).
3. Hardened Download Engine:
   - Strict HTTP 206 + Content-Range boundary validation in parallel Range downloader;
     HTTP 200 cleanly falls back to sequential streaming (never corrupts chunks).
   - Atomic .part -> final os.replace() writes, per-chunk byte accounting, SHA-256 verification,
     disk space pre-checks (INSUFFICIENT_DISK), adaptive CPU/size-aware concurrency,
     and exponential backoff with jitter.
   - Restricted FFmpeg protocol whitelist (no `file` protocol for remote playlists).
4. Non-Blocking Callback Dispatcher:
   - Dedicated background thread with bounded queue, progress coalescing, throttling,
     terminal-event priority, cancellation propagation, and HMAC-SHA256 replay protection.
5. Structured Observability & Secret Redaction:
   - Standardized error taxonomy, stage timings, and strict redaction of tokens, cookies,
     auth headers, and raw share URLs.

Made by MSMxS.A.G.E
"""

from __future__ import annotations

import asyncio
import concurrent.futures
import hashlib
import hmac
import ipaddress
import json
import logging
import math
import mimetypes
import os
import queue
import random
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import asdict, dataclass, field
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
# Constants, Allowlists & Error Taxonomy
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
CONTENT_RANGE_RE = re.compile(r"^bytes\s+(\d+)-(\d+)/(\d+|\*)$", re.IGNORECASE)

# Quality tiers ordered by canonical short-side height (orientation-aware)
VALID_QUALITY_PREFERENCES = ("480p", "360p")
QUALITY_TARGET_HEIGHT: dict[str, int] = {
    "2160p": 2160,
    "1440p": 1440,
    "1080p": 1080,
    "720p": 720,
    "480p": 480,
    "360p": 360,
    "240p": 240,
}

# Telegram standard MTProto upload limit for bot accounts (2000 MiB)
BOT_MAX_UPLOAD_BYTES = 2000 * 1024 * 1024
PREMIUM_MAX_UPLOAD_BYTES = 4000 * 1024 * 1024

DOWNLOAD_CHUNK_BYTES = 1024 * 1024  # 1 MiB
MAX_REDIRECT_HOPS = 10
HTTP_TIMEOUT_SECONDS = 35
DOWNLOAD_READ_TIMEOUT_SECONDS = 60
MAX_DOWNLOAD_RETRIES = 3
MAX_UPLOAD_RETRIES = 3
MAX_FLOODWAIT_SECONDS = 300
MIN_VALID_VIDEO_BYTES = 1024
MIN_FREE_DISK_HEADROOM_BYTES = 512 * 1024 * 1024  # Keep at least 512 MiB free

MTPROTO_PART_SIZE = 512 * 1024  # 512 KB max MTProto chunk size

VIDEO_EXTENSIONS = {".mp4", ".mkv", ".mov", ".webm", ".avi", ".m4v", ".ts", ".flv", ".3gp"}
SAFE_DOCUMENT_EXTENSIONS = {
    ".pdf", ".zip", ".rar", ".7z", ".tar", ".gz", ".bz2", ".xz",
    ".apk", ".xapk", ".epub", ".mobi", ".txt", ".csv", ".doc", ".docx",
    ".xls", ".xlsx", ".ppt", ".pptx", ".mp3", ".m4a", ".aac", ".flac",
    ".ogg", ".wav", ".jpg", ".jpeg", ".png", ".webp", ".srt", ".ass", ".vtt",
}
BLOCKED_EXTENSIONS = {
    ".exe", ".msi", ".bat", ".cmd", ".ps1", ".sh", ".bash", ".zsh",
    ".vbs", ".vbe", ".js", ".jse", ".wsf", ".wsh", ".scr", ".com", ".pif", ".jar",
}
ALLOWED_FILE_EXTENSIONS = VIDEO_EXTENSIONS | SAFE_DOCUMENT_EXTENSIONS
NON_MEDIA_CONTENT_TYPES = ("text/html", "application/json", "application/xml")
HLS_CONTENT_TYPES = ("application/vnd.apple.mpegurl", "application/x-mpegurl", "audio/mpegurl")
BENIGN_ERROR_VALUES = {"", "0", "false", "none", "null", "ok", "success"}

# Standardized Error Categories (Phase 11)
ERR_INVALID_LINK = "INVALID_LINK"
ERR_UNSUPPORTED_LINK = "UNSUPPORTED_LINK"
ERR_RESOLVER_UNAVAILABLE = "RESOLVER_UNAVAILABLE"
ERR_SOURCE_RATE_LIMITED = "SOURCE_RATE_LIMITED"
ERR_DOWNLOAD_FAILED = "DOWNLOAD_FAILED"
ERR_RANGE_VALIDATION_FAILED = "RANGE_VALIDATION_FAILED"
ERR_QUALITY_MISMATCH = "QUALITY_MISMATCH"
ERR_HLS_FAILED = "HLS_FAILED"
ERR_INSUFFICIENT_DISK = "INSUFFICIENT_DISK"
ERR_MEDIA_VERIFICATION_FAILED = "MEDIA_VERIFICATION_FAILED"
ERR_BACKUP_UPLOAD_FAILED = "BACKUP_UPLOAD_FAILED"
ERR_TELEGRAM_DELIVERY_FAILED = "TELEGRAM_DELIVERY_FAILED"
ERR_CALLBACK_AUTH_FAILED = "CALLBACK_AUTH_FAILED"
ERR_JOB_EXPIRED = "JOB_EXPIRED"


# ---------------------------------------------------------------------------
# Typed Domain Exceptions
# ---------------------------------------------------------------------------

class JobError(Exception):
    """Domain error with standardized category, safe user message, and retry flag."""

    def __init__(
        self,
        code: str,
        user_message: str,
        retriable: bool = False,
        category: Optional[str] = None,
        extra: Optional[dict[str, Any]] = None,
    ) -> None:
        super().__init__(user_message)
        self.code = code
        self.category = category or code
        self.user_message = user_message
        self.retriable = retriable
        self.extra = extra or {}


class JobCancelledError(JobError):
    def __init__(self) -> None:
        super().__init__("CANCELLED", "This download was cancelled.", retriable=False, category="CANCELLED")


class InvalidURLError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_INVALID_LINK)


class UnsupportedDomainError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_UNSUPPORTED_LINK)


class DeletedShareError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_JOB_EXPIRED)


class PrivateShareError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_UNSUPPORTED_LINK)


class PasswordProtectedShareError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_UNSUPPORTED_LINK)


class ExpiredShareError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_JOB_EXPIRED)


class ResolverTimeoutError(JobError):
    def __init__(self, code: str, user_message: str, retriable: bool = True) -> None:
        super().__init__(code, user_message, retriable=retriable, category=ERR_RESOLVER_UNAVAILABLE)


class ResolverAPIError(JobError):
    def __init__(self, code: str, user_message: str, retriable: bool = False, category: Optional[str] = None) -> None:
        super().__init__(code, user_message, retriable=retriable, category=category or ERR_RESOLVER_UNAVAILABLE)


class ResolverSchemaError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_RESOLVER_UNAVAILABLE)


class DownloadError(JobError):
    def __init__(self, code: str, user_message: str, retriable: bool = False, category: Optional[str] = None) -> None:
        super().__init__(code, user_message, retriable=retriable, category=category or ERR_DOWNLOAD_FAILED)


class RangeValidationError(DownloadError):
    """Raised when server ignores Range (HTTP 200) or violates Content-Range boundaries."""

    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_RANGE_VALIDATION_FAILED)


class InsufficientDiskError(JobError):
    def __init__(self, user_message: str) -> None:
        super().__init__(ERR_INSUFFICIENT_DISK, user_message, retriable=False, category=ERR_INSUFFICIENT_DISK)


class QualityMismatchError(JobError):
    def __init__(
        self,
        user_message: str,
        *,
        requested_quality: str,
        actual_quality: str,
        actual_width: int,
        actual_height: int,
    ) -> None:
        super().__init__(
            ERR_QUALITY_MISMATCH,
            user_message,
            retriable=False,
            category=ERR_QUALITY_MISMATCH,
            extra={
                "requested_quality": requested_quality,
                "actual_video_quality": actual_quality,
                "actual_video_width": actual_width,
                "actual_video_height": actual_height,
            },
        )


class MediaValidationError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_MEDIA_VERIFICATION_FAILED)


class FileTooLargeError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_DOWNLOAD_FAILED)


class MTProtoUploadError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_BACKUP_UPLOAD_FAILED)


class BackupVerificationError(JobError):
    def __init__(self, code: str, user_message: str) -> None:
        super().__init__(code, user_message, retriable=False, category=ERR_BACKUP_UPLOAD_FAILED)


# ---------------------------------------------------------------------------
# Secret & Raw Share URL Redaction + Structured Logging
# ---------------------------------------------------------------------------

class SecretRedactingFilter(logging.Filter):
    """Redacts known secrets, auth headers, signed query tokens, and raw share URLs."""

    SENSITIVE_QUERY_RE = re.compile(
        r"([?&](?:sign|sig|token|access_token|auth|expires|key|secret|s|hdnea|policy|ndus|jsToken|bdstoken)=)[^&\s]+",
        re.IGNORECASE,
    )
    AUTH_HEADER_RE = re.compile(r"(Bearer\s+)[A-Za-z0-9._~+/=-]+", re.IGNORECASE)
    SHARE_URL_RE = re.compile(
        r"https?://(?:[A-Za-z0-9-]+\.)*(?:terabox|1024tera|4funbox|mirrobox|nephobox|dubox)[^\s\"']*",
        re.IGNORECASE,
    )

    def __init__(self, secrets_to_redact: list[str]) -> None:
        super().__init__()
        self._secrets: list[str] = [s for s in secrets_to_redact if s and len(s) >= 6]
        self._lock = threading.Lock()

    def add_secret(self, val: str) -> None:
        if val and len(val) >= 6:
            with self._lock:
                if val not in self._secrets:
                    self._secrets.append(val)

    def _redact(self, text: str) -> str:
        out = self.SENSITIVE_QUERY_RE.sub(r"\1[REDACTED]", text)
        out = self.AUTH_HEADER_RE.sub(r"\1[REDACTED]", out)
        out = self.SHARE_URL_RE.sub("[REDACTED_SHARE_URL]", out)
        with self._lock:
            secrets_snapshot = list(self._secrets)
        for secret in secrets_snapshot:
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


def configure_logging(secrets_to_redact: list[str]) -> tuple[logging.Logger, SecretRedactingFilter]:
    logger = logging.getLogger("terabox_telegram_job")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    filt = SecretRedactingFilter(secrets_to_redact)
    handler = logging.StreamHandler(sys.stdout)
    handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s"))
    handler.addFilter(filt)
    logger.addHandler(handler)
    return logger, filt


def log_structured(logger: logging.Logger, event: str, **fields: Any) -> None:
    """Emits a compact structured JSON log line (still passes through SecretRedactingFilter)."""
    payload = {"event": event, **fields}
    logger.info("STRUCTURED %s", json.dumps(payload, default=str, separators=(",", ":")))


# ---------------------------------------------------------------------------
# Adaptive Concurrency & Backoff Helpers (Phase 4.3 & 4.4)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ConcurrencyProfile:
    aria2_connections: int
    range_workers: int
    hls_workers: int
    mtproto_workers: int


def compute_adaptive_concurrency(
    file_size_bytes: Optional[int] = None,
    cpu_count: Optional[int] = None,
) -> ConcurrencyProfile:
    """
    Tunes concurrency responsibly to runner CPU cores and file size so we maximize
    throughput without overloading GitHub Actions 4-vCPU runners or tripping rate limits.
    """
    cpus = max(1, int(cpu_count or os.cpu_count() or 2))
    size_mb = (file_size_bytes or 0) / (1024 * 1024)

    # Small files (< 15 MB) gain nothing from excessive connections
    if 0 < size_mb < 15:
        return ConcurrencyProfile(
            aria2_connections=4,
            range_workers=2,
            hls_workers=min(8, cpus * 2),
            mtproto_workers=min(4, max(2, cpus)),
        )

    aria2_conn = min(12, max(6, cpus * 3))
    range_w = min(8, max(4, cpus * 2))
    hls_w = min(24, max(16, cpus * 6))
    mtproto_w = min(8, max(6, cpus * 2))
    return ConcurrencyProfile(
        aria2_connections=aria2_conn,
        range_workers=range_w,
        hls_workers=hls_w,
        mtproto_workers=mtproto_w,
    )


def backoff_delay(attempt: int, base: float = 1.5, cap: float = 20.0) -> float:
    """Bounded exponential backoff with full jitter."""
    exp = min(cap, base * (2 ** max(0, attempt - 1)))
    return round(random.uniform(exp * 0.5, exp), 2)


def assert_sufficient_disk_space(path: Path, required_bytes: int) -> None:
    """Verifies sufficient free disk space before writing/remuxing large files."""
    if required_bytes <= 0:
        return
    usage = shutil.disk_usage(path)
    # Need room for target + remux copy headroom
    needed = required_bytes + MIN_FREE_DISK_HEADROOM_BYTES
    if usage.free < needed:
        free_mb = usage.free / (1024 * 1024)
        req_mb = needed / (1024 * 1024)
        raise InsufficientDiskError(
            f"Not enough temporary disk space ({free_mb:.0f} MB free, need {req_mb:.0f} MB)."
        )


# ---------------------------------------------------------------------------
# Quality Classification & HLS Master Playlist Parser (Phase 3)
# ---------------------------------------------------------------------------

def normalize_quality_preference(raw: Optional[str]) -> str:
    """Caps max default quality at 480p for unthrottled fast TeraBox HLS downloads."""
    val = str(raw or "480p").strip().lower()
    if val in ("360p", "360"):
        return "360p"
    # Any higher/default/best request maps cleanly to max 480p fast stream
    return "480p"


def classify_resolution(width: int, height: int) -> str:
    """
    Orientation-aware video quality classification based on the short dimension
    so both landscape (1280x720) and portrait (720x1280) classify accurately as 720p.
    Returns 'unknown' when dimensions are missing/invalid (never fabricates metadata).
    """
    if width <= 0 or height <= 0:
        return "unknown"
    short_side = min(width, height)
    if short_side >= 2000:
        return "2160p"
    if short_side >= 1350:
        return "1440p"
    if short_side >= 1000:
        return "1080p"
    if short_side >= 680:
        return "720p"
    if short_side >= 440:
        return "480p"
    if short_side >= 320:
        return "360p"
    return f"{short_side}p"


def quality_meets_request(actual_quality: str, requested_quality: str) -> bool:
    """Checks whether actual verified quality satisfies the requested tier."""
    req = normalize_quality_preference(requested_quality)
    if req == "best":
        return actual_quality != "unknown"
    req_h = QUALITY_TARGET_HEIGHT.get(req, 0)
    act_h = QUALITY_TARGET_HEIGHT.get(actual_quality, 0)
    if act_h == 0 and actual_quality.endswith("p") and actual_quality[:-1].isdigit():
        act_h = int(actual_quality[:-1])
    if req_h == 0 or act_h == 0:
        return False
    return act_h >= req_h


@dataclass
class HLSVariant:
    url: str
    bandwidth: int
    average_bandwidth: Optional[int] = None
    width: Optional[int] = None
    height: Optional[int] = None
    codecs: Optional[str] = None
    quality_label: str = "unknown"

    @property
    def short_side(self) -> int:
        if self.width and self.height:
            return min(self.width, self.height)
        return 0

    @property
    def resolution_str(self) -> Optional[str]:
        if self.width and self.height:
            return f"{self.width}x{self.height}"
        return None


_ATTR_TOKEN_RE = re.compile(r'([A-Z0-9-]+)=("[^"]*"|[^,]*)')


def parse_hls_master_playlist(playlist_text: str, base_url: str) -> list[HLSVariant]:
    """
    Parses all valid #EXT-X-STREAM-INF entries from an HLS master playlist.
    Extracts RESOLUTION, BANDWIDTH, AVERAGE-BANDWIDTH, CODECS, and resolves relative URLs.
    Deduplicates identical variant URLs and skips malformed entries without inventing resolution.
    """
    if not playlist_text or "#EXT-X-STREAM-INF" not in playlist_text:
        return []

    raw_lines = [line.strip() for line in playlist_text.splitlines() if line.strip()]
    variants: list[HLSVariant] = []
    seen_urls: set[str] = set()

    i = 0
    while i < len(raw_lines):
        line = raw_lines[i]
        if line.startswith("#EXT-X-STREAM-INF:"):
            attr_str = line.split(":", 1)[1]
            attrs: dict[str, str] = {}
            for k, v in _ATTR_TOKEN_RE.findall(attr_str):
                attrs[k.upper()] = v.strip().strip('"')

            # Find next non-comment URI line
            j = i + 1
            while j < len(raw_lines) and raw_lines[j].startswith("#"):
                j += 1
            if j >= len(raw_lines):
                break

            variant_url = urljoin(base_url, raw_lines[j])
            i = j + 1

            parsed_v = urlparse(variant_url)
            if parsed_v.scheme not in ("http", "https") or not parsed_v.hostname:
                continue
            if variant_url in seen_urls:
                continue
            seen_urls.add(variant_url)

            bw_raw = attrs.get("BANDWIDTH", "")
            bw = int(bw_raw) if bw_raw.isdigit() else 0

            avg_bw_raw = attrs.get("AVERAGE-BANDWIDTH", "")
            avg_bw = int(avg_bw_raw) if avg_bw_raw.isdigit() else None

            width: Optional[int] = None
            height: Optional[int] = None
            res_raw = attrs.get("RESOLUTION", "")
            if "x" in res_raw.lower():
                parts = res_raw.lower().split("x", 1)
                if parts[0].isdigit() and parts[1].isdigit():
                    w_val, h_val = int(parts[0]), int(parts[1])
                    if w_val > 0 and h_val > 0:
                        width, height = w_val, h_val

            codecs = attrs.get("CODECS") or None
            q_label = classify_resolution(width or 0, height or 0) if (width and height) else "unknown"

            variants.append(
                HLSVariant(
                    url=variant_url,
                    bandwidth=bw,
                    average_bandwidth=avg_bw,
                    width=width,
                    height=height,
                    codecs=codecs,
                    quality_label=q_label,
                )
            )
        else:
            i += 1

    return variants


def select_hls_variant(
    variants: list[HLSVariant],
    requested_quality: str = "best",
    allow_downgrade: bool = False,
) -> tuple[Optional[HLSVariant], Optional[str]]:
    """
    Selects the best HLS variant using RESOLUTION FIRST and BANDWIDTH SECOND.
    - For 'best': highest verified short-side resolution, then highest bandwidth.
    - For specific tier (e.g. '720p'): exact tier match preferred; if unavailable,
      picks closest higher tier if available, or falls back to highest lower tier ONLY
      if allow_downgrade=True (returning an explicit fallback_reason).
    - Handles missing RESOLUTION gracefully without inventing dimensions.
    """
    if not variants:
        return None, None

    req = normalize_quality_preference(requested_quality)
    known_res = [v for v in variants if v.short_side > 0]
    unknown_res = [v for v in variants if v.short_side == 0]

    def _sort_key_desc(v: HLSVariant) -> tuple[int, int, int]:
        return (v.short_side, v.average_bandwidth or v.bandwidth, v.bandwidth)

    if not known_res:
        # No variant advertised RESOLUTION; pick highest bandwidth & report unknown resolution honestly
        unknown_res.sort(key=lambda v: (v.average_bandwidth or v.bandwidth, v.bandwidth), reverse=True)
        return unknown_res[0], "playlist_missing_resolution_attribute"

    known_res.sort(key=_sort_key_desc, reverse=True)

    if req == "best":
        return known_res[0], None

    target_h = QUALITY_TARGET_HEIGHT.get(req, 0)
    # 1. Exact quality label match (e.g. 720p)
    exact = [v for v in known_res if v.quality_label == req]
    if exact:
        return exact[0], None

    # 2. If exact tier missing, prefer smallest variant strictly above target (preserves quality!)
    higher = [v for v in known_res if v.short_side >= target_h]
    if higher:
        higher.sort(key=lambda v: (v.short_side, -(v.average_bandwidth or v.bandwidth)))
        chosen = higher[0]
        return chosen, f"requested_{req}_unavailable_selected_higher_{chosen.quality_label}"

    # 3. Only lower resolutions exist
    best_lower = known_res[0]
    if allow_downgrade:
        return best_lower, f"requested_{req}_unavailable_downgraded_to_{best_lower.quality_label}"
    return None, f"requested_{req}_unavailable_max_available_{best_lower.quality_label}"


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


def derive_worker_endpoint(callback_url: str, path_suffix: str) -> Optional[str]:
    cb = (callback_url or "").strip()
    if cb.endswith("/internal/job-callback"):
        return cb[: -len("/internal/job-callback")] + path_suffix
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


def sanitize_filename(name: str, default_ext: str = ".bin") -> str:
    base = Path(name or "terabox_file").name
    base = re.sub(r"[\x00-\x1f<>:\"/\\|?*]+", "_", base).strip(" .")
    if not base:
        base = "terabox_file"
    stem = Path(base).stem[:140] or "terabox_file"
    ext = Path(base).suffix.lower()
    if ext in BLOCKED_EXTENSIONS:
        raise UnsupportedDomainError(
            "BLOCKED_FILE_TYPE",
            f"Executable file type ({ext}) is blocked for security.",
        )
    if ext not in ALLOWED_FILE_EXTENSIONS:
        ext = default_ext
    return f"{stem}{ext}"


def _safe_preview(text: str, limit: int = 200) -> str:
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
# Strict HTTP 206 Content-Range Validator (Phase 4.1)
# ---------------------------------------------------------------------------

def validate_content_range(
    status_code: int,
    content_range_header: Optional[str],
    expected_start: int,
    expected_end: int,
    expected_total: Optional[int] = None,
) -> tuple[int, int, Optional[int]]:
    """
    Validates a partial Range HTTP response strictly.
    - Rejects HTTP 200 (server ignored Range header -> would corrupt parallel writes!).
    - Requires HTTP 206 with valid `Content-Range: bytes start-end/total`.
    - Verifies exact start/end boundaries and total size consistency.
    """
    if status_code == 200:
        raise RangeValidationError(
            "RANGE_IGNORED_HTTP_200",
            "Source server returned HTTP 200 instead of 206 Partial Content; switching to sequential download.",
        )
    if status_code != 206:
        raise DownloadError(
            f"RANGE_HTTP_{status_code}",
            f"Unexpected HTTP {status_code} for partial range request.",
            retriable=status_code >= 500 or status_code == 429,
        )

    header = (content_range_header or "").strip()
    m = CONTENT_RANGE_RE.match(header)
    if not m:
        raise RangeValidationError(
            "INVALID_CONTENT_RANGE",
            "Server returned HTTP 206 without a valid Content-Range header.",
        )

    r_start = int(m.group(1))
    r_end = int(m.group(2))
    r_total = int(m.group(3)) if m.group(3).isdigit() else None

    if r_start != expected_start or r_end != expected_end or r_end < r_start:
        raise RangeValidationError(
            "CONTENT_RANGE_BOUNDARY_MISMATCH",
            f"Content-Range {r_start}-{r_end} did not match requested {expected_start}-{expected_end}.",
        )
    if expected_total is not None and r_total is not None and r_total != expected_total:
        raise RangeValidationError(
            "CONTENT_RANGE_TOTAL_MISMATCH",
            f"Content-Range total {r_total} did not match expected size {expected_total}.",
        )

    return r_start, r_end, r_total


# ---------------------------------------------------------------------------
# Data Models & Quality Telemetry (Phase 3.6)
# ---------------------------------------------------------------------------

@dataclass
class QualityTelemetry:
    requested_quality: str = "best"
    resolver_quality: str = "unknown"
    hls_requested_type: Optional[str] = None
    selected_variant_resolution: Optional[str] = None
    selected_variant_bandwidth: Optional[int] = None
    download_method: str = "unknown"
    actual_video_width: int = 0
    actual_video_height: int = 0
    actual_video_quality: str = "unknown"
    final_video_width: int = 0
    final_video_height: int = 0
    quality_fallback_reason: Optional[str] = None


@dataclass
class VideoCandidateInfo:
    fs_id: str
    filename: str
    size: int


@dataclass
class ResolvedMedia:
    download_url: str
    filename: str
    expected_size: Optional[int] = None
    thumbnail_url: Optional[str] = None
    extra_headers: dict[str, str] = field(default_factory=dict)
    cookies: dict[str, str] = field(default_factory=dict)
    is_hls: bool = False
    direct_fallback_url: Optional[str] = None
    hls_candidates: dict[str, str] = field(default_factory=dict)  # e.g. {"1080p": url, "720p": url}
    hls_requested_type: Optional[str] = None
    resolver_quality: str = "original"
    supports_range: bool = False
    direct_speed_mbps: float = 0.0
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
    quality: QualityTelemetry
    thumbnail_path: Optional[Path] = None
    media_kind: str = "video"  # "video" | "document"


@dataclass
class BackupResult:
    channel_id: int
    message_id: int
    file_size: int
    filename: str


# ---------------------------------------------------------------------------
# HMAC-SHA256 Request Signing & Non-Blocking Callback Dispatcher (Phase 6 & 7.4)
# ---------------------------------------------------------------------------

def sign_internal_request(secret: str, body_bytes: bytes) -> dict[str, str]:
    """Produces HMAC-SHA256 replay-protected headers + backward-compatible Bearer token."""
    ts = str(int(time.time()))
    nonce = secrets.token_hex(16)
    signing_input = f"{ts}.{nonce}.".encode("utf-8") + body_bytes
    sig = hmac.new(secret.encode("utf-8"), signing_input, hashlib.sha256).hexdigest()
    return {
        "Authorization": f"Bearer {secret}",
        "Content-Type": "application/json",
        "Accept": "application/json",
        "X-Sage-Timestamp": ts,
        "X-Sage-Nonce": nonce,
        "X-Sage-Signature": sig,
    }


def fetch_secure_job_input(
    input_url: str,
    input_secret: str,
    job_id: str,
    logger: logging.Logger,
) -> dict[str, Any]:
    """Retrieves short-lived, authenticated job input (share_url, requested_quality, etc.) from Worker."""
    assert_safe_public_url(input_url)
    body = json.dumps({"job_id": job_id}, separators=(",", ":")).encode("utf-8")
    for attempt in range(1, 4):
        headers = sign_internal_request(input_secret, body)
        try:
            resp = requests.post(input_url, data=body, headers=headers, timeout=15)
            if resp.status_code == 200:
                data = resp.json()
                if isinstance(data, dict) and data.get("ok") and data.get("share_url"):
                    return data
                raise JobError(
                    ERR_CALLBACK_AUTH_FAILED,
                    "Job input payload was incomplete.",
                    category=ERR_CALLBACK_AUTH_FAILED,
                )
            if resp.status_code in (401, 403):
                raise JobError(
                    ERR_CALLBACK_AUTH_FAILED,
                    "Internal job authentication failed.",
                    category=ERR_CALLBACK_AUTH_FAILED,
                )
            if resp.status_code in (404, 410):
                raise JobError(
                    ERR_JOB_EXPIRED,
                    "This download job has expired or was already consumed.",
                    category=ERR_JOB_EXPIRED,
                )
        except JobError:
            raise
        except requests.RequestException as exc:
            logger.warning("Job input fetch attempt %d failed: %s", attempt, type(exc).__name__)
        if attempt < 3:
            time.sleep(backoff_delay(attempt, base=1.0, cap=5.0))
    raise JobError(
        ERR_RESOLVER_UNAVAILABLE,
        "Could not retrieve job details right now. Please try again.",
        category=ERR_RESOLVER_UNAVAILABLE,
    )


class AsyncCallbackDispatcher:
    """
    Non-blocking progress & lifecycle callback sender (Phase 6.1).
    - Progress events (`downloading`, `uploading_backup`) are coalesced in memory and
      throttled so download/HLS/upload workers NEVER block on HTTP calls or hold locks.
    - Critical milestone/terminal events (`resolving`, `resolved`, `download_verified`,
      `backup_completed`, `failed`, `cancelled`, `multi_file_choices`) bypass coalescing
      and can be awaited synchronously with guaranteed delivery retries.
    - Tracks cancellation signals returned by the Worker (`{"cancelled": true}`).
    """

    COALESCED_EVENTS = frozenset({"downloading", "uploading_backup"})

    def __init__(
        self,
        callback_url: str,
        callback_secret: str,
        job_id: str,
        min_progress_interval: float = 4.0,
        max_queue_size: int = 32,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.callback_url = callback_url.strip()
        self.callback_secret = callback_secret.strip()
        self.job_id = job_id
        self.min_progress_interval = min_progress_interval
        self.logger = logger or logging.getLogger(__name__)

        self._queue: queue.Queue[Optional[tuple[str, dict[str, Any]]]] = queue.Queue(maxsize=max_queue_size)
        self._progress_lock = threading.Lock()
        self._latest_progress: Optional[tuple[str, dict[str, Any]]] = None
        self._last_progress_sent_ts = 0.0
        self._stop_event = threading.Event()
        self._cancelled_event = threading.Event()
        self._session = requests.Session()

        self._thread = threading.Thread(
            target=self._run_loop, name=f"cb-{job_id[:12]}", daemon=True
        )
        self._thread.start()

    @property
    def is_cancelled(self) -> bool:
        return self._cancelled_event.is_set()

    def check_cancelled(self) -> None:
        if self._cancelled_event.is_set():
            raise JobCancelledError()

    def emit_progress(self, event: str, payload: dict[str, Any]) -> None:
        """O(1), non-blocking progress submission with automatic coalescing."""
        with self._progress_lock:
            self._latest_progress = (event, dict(payload))

    def emit_async(self, event: str, payload: Optional[dict[str, Any]] = None) -> None:
        """Non-blocking queued milestone event (drops oldest only if queue full)."""
        if event in self.COALESCED_EVENTS:
            self.emit_progress(event, payload or {})
            return
        item = (event, dict(payload or {}))
        try:
            self._queue.put_nowait(item)
        except queue.Full:
            try:
                self._queue.get_nowait()
            except queue.Empty:
                pass
            try:
                self._queue.put_nowait(item)
            except queue.Full:
                pass

    def send_sync(self, event: str, payload: Optional[dict[str, Any]] = None) -> dict[str, Any]:
        """Priority synchronous delivery for critical/terminal events (never silently dropped)."""
        return self._post_event(event, dict(payload or {}), retries=3)

    def _post_event(self, event: str, payload: dict[str, Any], retries: int = 2) -> dict[str, Any]:
        body_dict: dict[str, Any] = {"job_id": self.job_id, "event": event, **payload}
        body_bytes = json.dumps(body_dict, separators=(",", ":")).encode("utf-8")

        for attempt in range(1, retries + 1):
            headers = sign_internal_request(self.callback_secret, body_bytes)
            try:
                resp = self._session.post(
                    self.callback_url,
                    data=body_bytes,
                    headers=headers,
                    timeout=12,
                )
                if resp.status_code < 300:
                    try:
                        data = resp.json()
                    except ValueError:
                        data = {"ok": True}
                    if isinstance(data, dict) and data.get("cancelled"):
                        self._cancelled_event.set()
                    return data if isinstance(data, dict) else {"ok": True}
                if 400 <= resp.status_code < 500 and resp.status_code != 429:
                    self.logger.warning("Callback rejected event=%s HTTP %s", event, resp.status_code)
                    return {"ok": False, "status": resp.status_code}
            except requests.RequestException as exc:
                if attempt == retries:
                    self.logger.warning("Callback failed event=%s: %s", event, type(exc).__name__)
            if attempt < retries:
                time.sleep(backoff_delay(attempt, base=0.8, cap=4.0))
        return {"ok": False}

    def _flush_progress_if_due(self, force: bool = False) -> None:
        now = time.monotonic()
        with self._progress_lock:
            pending = self._latest_progress
            if pending is None:
                return
            if not force and (now - self._last_progress_sent_ts) < self.min_progress_interval:
                return
            self._latest_progress = None
            self._last_progress_sent_ts = now
        self._post_event(pending[0], pending[1], retries=1)

    def _run_loop(self) -> None:
        while not self._stop_event.is_set():
            try:
                item = self._queue.get(timeout=0.5)
                if item is None:
                    break
                self._post_event(item[0], item[1], retries=2)
            except queue.Empty:
                pass
            self._flush_progress_if_due(force=False)

        # Drain remaining milestone events on shutdown
        while True:
            try:
                item = self._queue.get_nowait()
                if item is None:
                    continue
                self._post_event(item[0], item[1], retries=2)
            except queue.Empty:
                break

    def close(self, timeout: float = 5.0) -> None:
        self._stop_event.set()
        try:
            self._queue.put_nowait(None)
        except queue.Full:
            pass
        if self._thread.is_alive():
            self._thread.join(timeout=timeout)
        self._session.close()


# ---------------------------------------------------------------------------
# Strategy 2: Native TeraBox Web Share Resolver (Quality-Preserving)
# ---------------------------------------------------------------------------

class NativeTeraBoxResolver:
    """
    Resolves TeraBox shares via native web endpoints.
    V7 ULTRA Quality Preservation:
    - Never abandons Original Quality direct download for a lower-resolution HLS stream!
    - Enumerates all videos in a multi-file share (supports selected_fs_id).
    - Probes direct URL cleanly for Range support and content type without triggering
      unnecessary downgrades.
    - Probes HLS stream endpoints strictly matching the requested quality tier.
    """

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
                "This TeraBox share is password-protected.",
            )
        if code in (400141, 4000023, -6):
            raise ResolverAPIError(
                "TERABOX_AUTH_REQUIRED",
                "TeraBox temporarily requested session verification for this link.",
                retriable=False,
                category=ERR_SOURCE_RATE_LIMITED,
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
        ext = Path(str(item.get("server_filename") or item.get("filename") or "")).suffix.lower()
        if ext in BLOCKED_EXTENSIONS:
            return False
        return True

    def _collect_videos(
        self,
        session: requests.Session,
        base: str,
        shorturl_param: str,
        js_token: str,
        share_id: Any,
        uk: Any,
        items: list[dict[str, Any]],
        depth: int = 0,
    ) -> list[dict[str, Any]]:
        videos = [it for it in items if isinstance(it, dict) and self._is_video_item(it)]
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
                    "num": "30",
                }
                if share_id and uk:
                    sub_params["shareid"] = str(share_id)
                    sub_params["uk"] = str(uk)
                try:
                    resp = session.get(f"{base}/share/list", params=sub_params, timeout=self.timeout)
                    sub_data = resp.json()
                    if int(sub_data.get("errno", -1)) == 0 and isinstance(sub_data.get("list"), list):
                        videos.extend(
                            self._collect_videos(
                                session, base, shorturl_param, js_token, share_id, uk, sub_data["list"], depth + 1
                            )
                        )
                except Exception:
                    continue
        return videos

    def _probe_direct_url(
        self,
        url: str,
        headers: dict[str, str],
        cookies: dict[str, str],
    ) -> tuple[bool, str, bool, Optional[int], float]:
        """Probes candidate direct URL following redirects (SSRF-safe)."""
        try:
            probe_headers = {**headers, "Range": "bytes=0-262143"}  # 256 KB lightweight probe
            s = requests.Session()
            s.cookies.update(cookies)
            resp, final_url = _open_safe_stream_with_final_url(
                url, headers=probe_headers, session=s, timeout=(10, 12)
            )
            with resp:
                ct = (resp.headers.get("Content-Type") or "").lower()
                ok = resp.status_code in (200, 206) and not any(bad in ct for bad in NON_MEDIA_CONTENT_TYPES)
                supports_range = resp.status_code == 206
                total_size: Optional[int] = None
                cr = resp.headers.get("Content-Range") or ""
                if resp.status_code == 206 and "/" in cr:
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
                        if read_b >= 262144 or (time.monotonic() - t0) >= 2.0:
                            break
                    speed_mbps = (read_b / (1024 * 1024)) / max(time.monotonic() - t0, 0.05)

                self.logger.info(
                    "Native dlink probe -> HTTP %s | type=%s | range=%s | speed=%.2f MB/s | ok=%s",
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

    def _discover_hls_streams(
        self,
        session: requests.Session,
        base: str,
        js_token: str,
        share_id: Any,
        uk: Any,
        sign: Any,
        timestamp: Any,
        fs_id: Any,
        requested_quality: str,
    ) -> tuple[dict[str, str], Optional[str]]:
        """
        Probes TeraBox HLS streaming tiers in order of requested quality.
        Returns (available_tier_urls_map, first_matched_hls_type).
        NOTE: TeraBox's M3U8_AUTO_* endpoints do not always guarantee their advertised
        resolution; downstream FFprobe verification validates the real dimensions!
        """
        if not (share_id and uk and fs_id):
            return {}, None

        req = normalize_quality_preference(requested_quality)
        tier_order = (
            [("360p", "M3U8_AUTO_360"), ("480p", "M3U8_AUTO_480")]
            if req == "360p"
            else [("480p", "M3U8_AUTO_480"), ("360p", "M3U8_AUTO_360")]
        )

        found: dict[str, str] = {}
        first_type: Optional[str] = None
        for label, stream_type in tier_order:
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
                resp = session.get(stream_url, timeout=10)
                if resp.status_code == 200 and "#EXTM3U" in (resp.text or ""):
                    found[label] = stream_url
                    if first_type is None:
                        first_type = stream_type
                    self.logger.info("Discovered HLS endpoint %s (%s).", stream_type, label)
                    # Stop early if we already matched the exact requested tier or best=1080p
                    if label == req or (req == "best" and label == "1080p"):
                        break
            except Exception:
                continue
        return found, first_type

    def resolve(
        self,
        share_url: str,
        requested_quality: str = "best",
        selected_fs_id: Optional[str] = None,
        allow_quality_fallback: bool = False,
        multi_file_cb: Optional[Callable[[list[VideoCandidateInfo]], None]] = None,
    ) -> ResolvedMedia:
        req_q = normalize_quality_preference(requested_quality)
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
                page_resp = session.get(page_url, timeout=self.timeout, allow_redirects=True)
                final_parsed = urlparse(page_resp.url)
                if final_parsed.hostname and is_allowed_terabox_host(final_parsed.hostname):
                    base = f"{final_parsed.scheme}://{final_parsed.hostname}"

                js_token = self.extract_js_token(page_resp.text)
                if not js_token:
                    alt_resp = session.get(f"{base}/s/{code_with_1}", timeout=self.timeout, allow_redirects=True)
                    js_token = self.extract_js_token(alt_resp.text)

                session.headers.update(
                    {
                        "Accept": "application/json, text/plain, */*",
                        "X-Requested-With": "XMLHttpRequest",
                        "Referer": page_resp.url or page_url,
                    }
                )

                info_data: Optional[dict[str, Any]] = None
                used_shorturl = code_with_1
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
                    if errno == 0 and isinstance(data.get("list"), list) and data["list"]:
                        info_data = data
                        used_shorturl = surl_val
                        break
                    if errno in (-1, 105, 115, 145, 31066, -9, 9013):
                        self._classify_errno(errno, str(data.get("errmsg") or ""))

                if not info_data:
                    last_err = ResolverAPIError(
                        "NATIVE_TERABOX_NO_LIST",
                        "Could not read file information from TeraBox.",
                        retriable=True,
                    )
                    continue

                share_id = info_data.get("shareid") or info_data.get("share_id")
                uk = info_data.get("uk")
                sign = info_data.get("sign")
                timestamp = info_data.get("timestamp")

                all_videos = self._collect_videos(
                    session, base, used_shorturl, js_token, share_id, uk, info_data["list"]
                )
                if not all_videos:
                    raise DeletedShareError("NO_FILE_IN_SHARE", "No downloadable file was found in this TeraBox link.")

                # Multi-file share support (Phase 10.5)
                target_item: Optional[dict[str, Any]] = None
                if selected_fs_id:
                    target_item = next(
                        (v for v in all_videos if str(v.get("fs_id")) == str(selected_fs_id)),
                        None,
                    )
                if target_item is None:
                    if len(all_videos) > 1 and multi_file_cb is not None and not selected_fs_id:
                        candidates = [
                            VideoCandidateInfo(
                                fs_id=str(v.get("fs_id")),
                                filename=sanitize_filename(str(v.get("server_filename") or v.get("filename") or "video.mp4")),
                                size=int(v.get("size") or 0),
                            )
                            for v in all_videos[:30]
                        ]
                        multi_file_cb(candidates)
                        raise JobError(
                            "AWAITING_FILE_SELECTION",
                            "Multiple videos found; awaiting user selection.",
                            category="AWAITING_FILE_SELECTION",
                        )
                    all_videos.sort(key=lambda x: int(x.get("size") or 0), reverse=True)
                    target_item = all_videos[0]

                raw_name = str(
                    target_item.get("server_filename") or target_item.get("filename") or "terabox_video.mp4"
                )
                filename = sanitize_filename(raw_name)
                raw_sz = target_item.get("size")
                expected_size = (
                    int(raw_sz)
                    if (isinstance(raw_sz, int) and raw_sz > 0)
                    or (isinstance(raw_sz, str) and raw_sz.isdigit() and int(raw_sz) > 0)
                    else None
                )
                fs_id = target_item.get("fs_id")
                cookie_dict = session.cookies.get_dict()
                dl_headers = {
                    "User-Agent": BROWSER_UA,
                    "Accept": "*/*",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Referer": f"{base}/",
                }

                # FAST-FIRST MODE (Max 480p):
                # 1. Discover unthrottled TeraBox HLS (480p / 360p) FIRST — skips 0.06 MB/s dlink throttling!
                hls_map, hls_first_type = self._discover_hls_streams(
                    session, base, js_token, share_id, uk, sign, timestamp, fs_id, req_q
                )

                if hls_map:
                    chosen_q = req_q if req_q in hls_map else (
                        "480p" if "480p" in hls_map else next(iter(hls_map.keys()))
                    )
                    self.logger.info(
                        "Fast HLS mode selected (%s) -> skipping throttled direct dlink.",
                        chosen_q,
                    )
                    return ResolvedMedia(
                        download_url=hls_map[chosen_q],
                        filename=sanitize_filename(Path(filename).stem + ".mp4"),
                        expected_size=None,
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=True,
                        direct_fallback_url=None,
                        hls_candidates=hls_map,
                        hls_requested_type=f"M3U8_AUTO_{chosen_q[:-1]}",
                        resolver_quality=chosen_q,
                        supports_range=False,
                        source=f"fast_hls_{chosen_q}:{host}",
                    )

                # 2. Fallback to direct download ONLY if HLS is unavailable for this video
                direct_url: Optional[str] = None
                direct_range = False
                direct_size = expected_size
                direct_speed = 0.0
                direct_src = f"native_direct:{host}"

                dlink = target_item.get("dlink")
                if isinstance(dlink, str) and dlink.startswith(("http://", "https://")):
                    ok, final_u, rng, probed_sz, spd = self._probe_direct_url(dlink, dl_headers, cookie_dict)
                    if ok:
                        direct_url, direct_range, direct_size, direct_speed = (
                            final_u,
                            rng,
                            probed_sz or expected_size,
                            spd,
                        )
                        direct_src = f"native_dlink:{host}"

                if not direct_url:
                    dl2 = self._try_share_download(
                        session, base, js_token, share_id, uk, sign, timestamp, fs_id
                    )
                    if dl2:
                        ok, final_u, rng, probed_sz, spd = self._probe_direct_url(dl2, dl_headers, cookie_dict)
                        if ok:
                            direct_url, direct_range, direct_size, direct_speed = (
                                final_u,
                                rng,
                                probed_sz or expected_size,
                                spd,
                            )
                            direct_src = f"native_share_download:{host}"

                if direct_url:
                    return ResolvedMedia(
                        download_url=direct_url,
                        filename=filename,
                        expected_size=direct_size,
                        extra_headers=dl_headers,
                        cookies=cookie_dict,
                        is_hls=False,
                        direct_fallback_url=direct_url,
                        hls_candidates={},
                        hls_requested_type=None,
                        resolver_quality="original",
                        supports_range=direct_range,
                        direct_speed_mbps=direct_speed,
                        source=direct_src,
                    )

                last_err = ResolverAPIError(
                    "TERABOX_NO_DOWNLOAD_ROUTE",
                    "Could not obtain a downloadable video stream from TeraBox right now.",
                    retriable=False,
                )

            except (
                DeletedShareError,
                PasswordProtectedShareError,
                PrivateShareError,
                ExpiredShareError,
                QualityMismatchError,
            ):
                raise
            except JobError as exc:
                if exc.code == "AWAITING_FILE_SELECTION":
                    raise
                last_err = exc
            except requests.Timeout:
                last_err = ResolverTimeoutError(
                    "NATIVE_TERABOX_TIMEOUT",
                    "TeraBox timed out while loading video info.",
                    retriable=True,
                )
            except Exception as exc:
                last_err = ResolverAPIError(
                    "NATIVE_TERABOX_ERROR",
                    "Could not resolve video details from TeraBox.",
                    retriable=True,
                )
                self.logger.warning("Native TeraBox (%s) error: %s", host, type(exc).__name__)

        assert last_err is not None
        raise last_err


# ---------------------------------------------------------------------------
# Resolver Orchestrator (External / Native TeraBox / Optional Authorized Resolver)
# ---------------------------------------------------------------------------

class MediaResolverOrchestrator:
    def __init__(
        self,
        external_resolver_url: Optional[str] = None,
        external_resolver_secret: Optional[str] = None,
        ndus_cookie: Optional[str] = None,
        timeout: int = HTTP_TIMEOUT_SECONDS,
        logger: Optional[logging.Logger] = None,
    ) -> None:
        self.external_resolver_url = (external_resolver_url or "").strip() or None
        self.external_resolver_secret = (external_resolver_secret or "").strip() or None
        self.ndus_cookie = (ndus_cookie or "").strip() or None
        self.timeout = timeout
        self.logger = logger or logging.getLogger(__name__)

    def _query_external(self, share_url: str) -> ResolvedMedia:
        assert self.external_resolver_url is not None
        assert_safe_public_url(self.external_resolver_url)
        body = json.dumps({"url": share_url}, separators=(",", ":")).encode("utf-8")
        headers = (
            sign_internal_request(self.external_resolver_secret, body)
            if self.external_resolver_secret
            else {"Accept": "application/json", "Content-Type": "application/json"}
        )
        try:
            resp = requests.post(self.external_resolver_url, data=body, headers=headers, timeout=self.timeout)
        except requests.Timeout as exc:
            raise ResolverTimeoutError("EXT_TIMEOUT", "External resolver timed out.") from exc
        except requests.RequestException as exc:
            raise ResolverAPIError("EXT_NETWORK", "External resolver unreachable.", retriable=True) from exc

        if resp.status_code >= 400:
            raise ResolverAPIError("EXT_HTTP", f"External resolver returned HTTP {resp.status_code}.")
        payload = resp.json()
        return self.parse_external_payload(payload)

    @staticmethod
    def parse_external_payload(payload: Any) -> ResolvedMedia:
        if not isinstance(payload, dict):
            raise ResolverSchemaError("RESOLVER_UNEXPECTED_SCHEMA", "Unrecognized resolver response.")
        if payload.get("ok") is False or payload.get("status") is False:
            msg = str(payload.get("error") or payload.get("message") or "Resolver error")
            raise ResolverAPIError("RESOLVER_FAILED", _safe_preview(msg))

        # Traverse nested dict/list defensively
        stack: list[Any] = [payload]
        visited = 0
        url_keys = ("download_url", "downloadUrl", "direct_link", "dlink", "video_url", "play_url", "url")
        while stack and visited < 50:
            node = stack.pop(0)
            visited += 1
            if isinstance(node, dict):
                for key in url_keys:
                    val = node.get(key)
                    if isinstance(val, str) and val.startswith(("http://", "https://")):
                        parsed = urlparse(val)
                        if is_allowed_terabox_host(parsed.hostname or "") and (
                            "/s/" in parsed.path or "surl=" in parsed.query
                        ):
                            continue
                        raw_name = (
                            node.get("filename")
                            or node.get("server_filename")
                            or node.get("title")
                            or "terabox_video.mp4"
                        )
                        raw_sz = node.get("size_bytes") or node.get("file_size") or node.get("size")
                        sz = int(raw_sz) if str(raw_sz or "").isdigit() and int(raw_sz) > 0 else None
                        is_hls = ".m3u8" in parsed.path.lower() or "m3u8" in val.lower()
                        return ResolvedMedia(
                            download_url=val,
                            filename=sanitize_filename(str(raw_name)),
                            expected_size=None if is_hls else sz,
                            extra_headers={"User-Agent": BROWSER_UA, "Accept": "*/*"},
                            is_hls=is_hls,
                            resolver_quality="unknown" if is_hls else "original",
                            source="external_resolver",
                        )
                for k in ("data", "result", "list", "files", "video", "links"):
                    child = node.get(k)
                    if isinstance(child, (dict, list)):
                        stack.append(child)
            elif isinstance(node, list):
                stack.extend(node[:10])
        raise ResolverSchemaError("RESOLVER_NO_MEDIA_URL", "No downloadable video URL found.")

    def resolve(
        self,
        share_url: str,
        requested_quality: str = "best",
        selected_fs_id: Optional[str] = None,
        allow_quality_fallback: bool = False,
        multi_file_cb: Optional[Callable[[list[VideoCandidateInfo]], None]] = None,
    ) -> ResolvedMedia:
        last_error: Optional[Exception] = None
        if self.external_resolver_url:
            try:
                media = self._query_external(share_url)
                assert_safe_public_url(media.download_url)
                return media
            except JobError as exc:
                last_error = exc
                self.logger.warning("External resolver failed [%s]; trying native TeraBox.", exc.code)

        native = NativeTeraBoxResolver(
            ndus_cookie=self.ndus_cookie,
            timeout=self.timeout,
            logger=self.logger,
        )
        try:
            media = native.resolve(
                share_url,
                requested_quality=requested_quality,
                selected_fs_id=selected_fs_id,
                allow_quality_fallback=allow_quality_fallback,
                multi_file_cb=multi_file_cb,
            )
            assert_safe_public_url(media.download_url)
            return media
        except JobError:
            raise
        except Exception as exc:
            if last_error:
                raise last_error
            raise ResolverAPIError("RESOLVER_FAILED", "Could not resolve this TeraBox link.") from exc


# ---------------------------------------------------------------------------
# Safe HTTP Redirect Helper & Download Engines (Phase 4 & 5)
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
    connections: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    cancel_check: Optional[Callable[[], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """
    Downloads the verified direct URL into an atomic .part file using aria2c.
    Preserves original video quality (never silently downgrades!).
    """
    assert_safe_public_url(media.download_url)
    if media.expected_size:
        assert_sufficient_disk_space(dest_path.parent, media.expected_size)

    part_path = dest_path.with_suffix(dest_path.suffix + ".part")
    part_path.unlink(missing_ok=True)
    aria_ctrl = Path(str(part_path) + ".aria2")
    aria_ctrl.unlink(missing_ok=True)

    cookie_str = "; ".join(f"{k}={v}" for k, v in media.cookies.items())
    cmd = [
        "aria2c",
        f"--max-connection-per-server={connections}",
        f"--split={connections}",
        "--min-split-size=2M",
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
        f"--dir={part_path.parent}",
        f"--out={part_path.name}",
    ]
    for k, v in media.extra_headers.items():
        if k.lower() != "user-agent":
            cmd.append(f"--header={k}: {v}")
    if cookie_str:
        cmd.append(f"--header=Cookie: {cookie_str}")
    cmd.append(media.download_url)

    logger.info("Starting aria2c download (%d connections) -> %s", connections, dest_path.name)
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
    start_ts = time.monotonic()
    last_log_ts = 0.0
    total_bytes = media.expected_size or 0

    try:
        assert proc.stdout is not None
        for raw_line in proc.stdout:
            if cancel_check:
                try:
                    cancel_check()
                except JobCancelledError:
                    proc.kill()
                    raise
            line = raw_line.strip()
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
            if now - last_log_ts >= 5.0:
                logger.info(
                    "aria2c: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                    pct,
                    done_b / (1024 * 1024),
                    total_bytes / (1024 * 1024) if total_bytes else 0.0,
                    speed_mbps,
                )
                last_log_ts = now
            if progress_cb:
                progress_cb(done_b, total_bytes, pct, speed_mbps)

        rc = proc.wait(timeout=30)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=10)
        aria_ctrl.unlink(missing_ok=True)

    if rc != 0 or not part_path.exists():
        part_path.unlink(missing_ok=True)
        raise DownloadError("ARIA2_FAILED", f"aria2c exited with status {rc}.", retriable=True)

    actual_size = part_path.stat().st_size
    if actual_size < MIN_VALID_VIDEO_BYTES:
        part_path.unlink(missing_ok=True)
        raise DownloadError("EMPTY_OR_TINY_FILE", "Downloaded file was empty.", retriable=True)
    if media.expected_size and actual_size != media.expected_size:
        part_path.unlink(missing_ok=True)
        raise DownloadError("PARTIAL_DOWNLOAD", "Downloaded file size mismatch.", retriable=True)

    os.replace(part_path, dest_path)
    elapsed = max(time.monotonic() - start_ts, 0.1)
    logger.info(
        "aria2c completed: %.1f MB in %.1fs (avg %.2f MB/s).",
        actual_size / (1024 * 1024),
        elapsed,
        (actual_size / (1024 * 1024)) / elapsed,
    )
    return actual_size, _sha256_file(dest_path)


def _download_with_python_range(
    media: ResolvedMedia,
    dest_path: Path,
    total_size: int,
    max_workers: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    cancel_check: Optional[Callable[[], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """
    Hardened parallel HTTP Range downloader (Phase 4.1):
    - Strictly enforces HTTP 206 + Content-Range exact boundary matching.
    - Never accepts HTTP 200 into parallel chunks (raises RangeValidationError -> safe sequential).
    - Writes to .part file, verifies exact per-chunk byte accounting, atomically promotes to dest_path.
    - Never calls network progress callbacks while holding the shared thread lock.
    """
    assert_sufficient_disk_space(dest_path.parent, total_size)
    part_path = dest_path.with_suffix(dest_path.suffix + ".part")
    part_path.unlink(missing_ok=True)

    num_workers = min(max_workers, max(2, total_size // (4 * 1024 * 1024)))
    part_size = math.ceil(total_size / num_workers)
    ranges = [
        (i, i * part_size, min(total_size - 1, (i + 1) * part_size - 1))
        for i in range(num_workers)
        if i * part_size < total_size
    ]

    with part_path.open("wb") as fh:
        fh.truncate(total_size)

    lock = threading.Lock()
    bytes_done = 0
    chunk_written = [0] * len(ranges)
    start_ts = time.monotonic()
    last_log_ts = 0.0
    abort_event = threading.Event()

    def _worker(part_idx: int, start_b: int, end_b: int) -> None:
        nonlocal bytes_done, last_log_ts
        expected_len = end_b - start_b + 1
        cur = start_b
        s = requests.Session()
        s.cookies.update(media.cookies)

        for attempt in range(1, 4):
            if abort_event.is_set() or cur > end_b:
                return
            if cancel_check:
                cancel_check()
            try:
                hdrs = {**media.extra_headers, "Range": f"bytes={cur}-{end_b}"}
                resp = _open_safe_stream(media.download_url, headers=hdrs, session=s)
                with resp:
                    # STRICT HTTP 206 + Content-Range validation!
                    validate_content_range(
                        resp.status_code,
                        resp.headers.get("Content-Range"),
                        expected_start=cur,
                        expected_end=end_b,
                        expected_total=total_size,
                    )
                    with part_path.open("r+b") as fh:
                        fh.seek(cur)
                        for chunk in resp.iter_content(chunk_size=256 * 1024):
                            if abort_event.is_set():
                                return
                            if cancel_check:
                                cancel_check()
                            if not chunk:
                                continue
                            remaining = end_b - cur + 1
                            if len(chunk) > remaining:
                                raise RangeValidationError(
                                    "CHUNK_OVERFLOW",
                                    "Server sent more bytes than requested in Range.",
                                )
                            fh.write(chunk)
                            cur += len(chunk)
                            emit_args: Optional[tuple[int, int, int, float]] = None
                            with lock:
                                chunk_written[part_idx] += len(chunk)
                                bytes_done += len(chunk)
                                now = time.monotonic()
                                elapsed = max(now - start_ts, 0.1)
                                speed_mbps = (bytes_done / (1024 * 1024)) / elapsed
                                pct = min(100, int((bytes_done * 100) / total_size))
                                if now - last_log_ts >= 5.0:
                                    logger.info(
                                        "Range download: %d%% (%.1f / %.1f MB) @ %.2f MB/s",
                                        pct,
                                        bytes_done / (1024 * 1024),
                                        total_size / (1024 * 1024),
                                        speed_mbps,
                                    )
                                    last_log_ts = now
                                if progress_cb:
                                    emit_args = (bytes_done, total_size, pct, speed_mbps)
                            # Emit progress OUTSIDE lock (non-blocking)!
                            if emit_args and progress_cb:
                                progress_cb(*emit_args)
                            if cur > end_b:
                                break
                if chunk_written[part_idx] == expected_len:
                    return
                raise DownloadError("INCOMPLETE_CHUNK", f"Chunk {part_idx} ended short.", retriable=True)
            except (RangeValidationError, JobCancelledError):
                abort_event.set()
                raise
            except Exception:
                if attempt == 3:
                    abort_event.set()
                    raise
                time.sleep(backoff_delay(attempt, base=1.0, cap=6.0))

    logger.info("Starting hardened %d-thread Range download -> %s", len(ranges), dest_path.name)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(ranges)) as pool:
            futs = [pool.submit(_worker, idx, s_b, e_b) for idx, s_b, e_b in ranges]
            for fut in concurrent.futures.as_completed(futs):
                fut.result()

        # Verify every single chunk wrote its exact expected byte count (never trust file size alone!)
        for idx, s_b, e_b in ranges:
            exp = e_b - s_b + 1
            if chunk_written[idx] != exp:
                raise DownloadError(
                    "MISSING_CHUNK_DATA",
                    f"Chunk {idx} incomplete ({chunk_written[idx]}/{exp} bytes).",
                    retriable=True,
                )
        if sum(chunk_written) != total_size or part_path.stat().st_size != total_size:
            raise DownloadError("PARTIAL_DOWNLOAD", "Parallel Range total byte mismatch.", retriable=True)

        os.replace(part_path, dest_path)
        return total_size, _sha256_file(dest_path)
    except Exception:
        part_path.unlink(missing_ok=True)
        raise


def _download_sequential_stream(
    media: ResolvedMedia,
    dest_path: Path,
    max_upload_bytes: int,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    cancel_check: Optional[Callable[[], None]],
    logger: logging.Logger,
) -> tuple[int, str, bool]:
    """
    Safe sequential streaming download with atomic .part write, resume support on transient reset,
    Content-Length verification, and dynamic HLS detection.
    Returns (actual_size, sha256_hex, detected_hls).
    """
    part_path = dest_path.with_suffix(dest_path.suffix + ".part")
    part_path.unlink(missing_ok=True)

    dl_session = requests.Session()
    dl_session.cookies.update(media.cookies)
    dl_headers = {"User-Agent": BROWSER_UA, "Accept": "*/*", **media.extra_headers}

    resp = _open_safe_stream(media.download_url, headers=dl_headers, session=dl_session)
    with resp:
        if resp.status_code in (401, 403, 410):
            raise ExpiredShareError("DOWNLOAD_URL_EXPIRED", "Temporary video link expired.")
        if resp.status_code not in (200, 206):
            raise DownloadError(
                "DOWNLOAD_HTTP_ERROR",
                f"Media server returned HTTP {resp.status_code}.",
                retriable=resp.status_code >= 500 or resp.status_code == 429,
                category=ERR_SOURCE_RATE_LIMITED if resp.status_code == 429 else ERR_DOWNLOAD_FAILED,
            )

        ct = (resp.headers.get("Content-Type") or "").lower()
        if any(hct in ct for hct in HLS_CONTENT_TYPES):
            return 0, "", True
        if any(bad in ct for bad in NON_MEDIA_CONTENT_TYPES):
            raise DownloadError("INVALID_CONTENT_TYPE", "Resolved link returned a web page.", retriable=False)

        cl_header = resp.headers.get("Content-Length")
        content_length = int(cl_header) if (cl_header and cl_header.isdigit()) else None
        if content_length:
            if content_length > max_upload_bytes:
                limit_mb = max_upload_bytes // (1024 * 1024)
                raise FileTooLargeError("FILE_TOO_LARGE", f"Video exceeds Telegram's {limit_mb} MB limit.")
            assert_sufficient_disk_space(dest_path.parent, content_length)

        hasher = hashlib.sha256()
        bytes_written = 0
        start_ts = time.monotonic()
        last_log_ts = 0.0

        with part_path.open("wb") as fh:
            for chunk in resp.iter_content(chunk_size=DOWNLOAD_CHUNK_BYTES):
                if cancel_check:
                    cancel_check()
                if not chunk:
                    continue
                if bytes_written == 0 and chunk.lstrip().startswith(b"#EXTM3U"):
                    part_path.unlink(missing_ok=True)
                    return 0, "", True
                bytes_written += len(chunk)
                if bytes_written > max_upload_bytes:
                    part_path.unlink(missing_ok=True)
                    raise FileTooLargeError("FILE_TOO_LARGE", "Video exceeds Telegram upload limit.")
                fh.write(chunk)
                hasher.update(chunk)

                now = time.monotonic()
                speed_mbps = (bytes_written / (1024 * 1024)) / max(now - start_ts, 0.1)
                pct = int((bytes_written * 100) / content_length) if content_length else None
                if now - last_log_ts >= 5.0:
                    logger.info(
                        "Stream download: %s (%.1f / %.1f MB) @ %.2f MB/s",
                        f"{pct}%" if pct is not None else "?",
                        bytes_written / (1024 * 1024),
                        (content_length or 0) / (1024 * 1024),
                        speed_mbps,
                    )
                    last_log_ts = now
                if progress_cb:
                    progress_cb(bytes_written, content_length or 0, pct, speed_mbps)

    actual_size = part_path.stat().st_size
    if actual_size < MIN_VALID_VIDEO_BYTES:
        part_path.unlink(missing_ok=True)
        raise DownloadError("EMPTY_OR_TINY_FILE", "Downloaded file was empty.", retriable=True)
    if content_length is not None and actual_size != content_length:
        part_path.unlink(missing_ok=True)
        raise DownloadError("PARTIAL_DOWNLOAD", "Download interrupted before completion.", retriable=True)

    os.replace(part_path, dest_path)
    return actual_size, hasher.hexdigest(), False


def _download_hls_parallel_to_mp4(
    media: ResolvedMedia,
    dest_path: Path,
    max_upload_bytes: int,
    requested_quality: str,
    allow_quality_fallback: bool,
    hls_workers: int,
    telemetry: QualityTelemetry,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]],
    cancel_check: Optional[Callable[[], None]],
    logger: logging.Logger,
) -> tuple[int, str]:
    """
    Resolution-Aware Parallel HLS Downloader (Phase 3.2 & Phase 5):
    - Parses #EXT-X-STREAM-INF master playlists (RESOLUTION first, BANDWIDTH second).
    - Populates QualityTelemetry (selected_variant_resolution, selected_variant_bandwidth, fallback_reason).
    - Downloads segments concurrently with keep-alive pooling & SSRF validation on every unique host.
    - Never holds locks during callback emission!
    - Remuxes losslessly (-c copy, zero scale filters) into atomic .part -> dest_path.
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
                raise DownloadError(
                    "HLS_HTTP_ERROR",
                    f"HLS returned HTTP {resp.status_code}.",
                    retriable=True,
                    category=ERR_HLS_FAILED,
                )
            txt = resp.text or ""
        if "#EXTM3U" not in txt:
            raise DownloadError(
                "HLS_INVALID_PLAYLIST",
                "Stream did not return a valid HLS playlist.",
                category=ERR_HLS_FAILED,
            )
        return txt, final_u

    playlist_text, playlist_url = _fetch_m3u8(media.download_url)

    # Master playlist resolution-first selection
    if "#EXT-X-STREAM-INF" in playlist_text:
        variants = parse_hls_master_playlist(playlist_text, playlist_url)
        chosen, fallback_reason = select_hls_variant(
            variants,
            requested_quality=requested_quality,
            allow_downgrade=allow_quality_fallback,
        )
        if chosen is None:
            best_avail = max((v.quality_label for v in variants if v.short_side > 0), default="unknown")
            raise QualityMismatchError(
                f"Requested quality ({requested_quality}) is not available in this stream (max available: {best_avail}).",
                requested_quality=requested_quality,
                actual_quality=best_avail,
                actual_width=0,
                actual_height=0,
            )
        telemetry.selected_variant_resolution = chosen.resolution_str
        telemetry.selected_variant_bandwidth = chosen.average_bandwidth or chosen.bandwidth
        if fallback_reason:
            telemetry.quality_fallback_reason = fallback_reason
        logger.info(
            "HLS variant selected: res=%s (%s) bw=%s",
            chosen.resolution_str or "unlisted",
            chosen.quality_label,
            chosen.bandwidth,
        )
        playlist_text, playlist_url = _fetch_m3u8(chosen.url)

    # Encrypted HLS (#EXT-X-KEY): validate key URI SSRF, then delegate to hardened FFmpeg (no `file` protocol!)
    if "#EXT-X-KEY" in playlist_text and "METHOD=NONE" not in playlist_text:
        for key_m in re.finditer(r'URI="([^"]+)"', playlist_text):
            assert_safe_public_url(urljoin(playlist_url, key_m.group(1)))
        return _download_hls_ffmpeg_fallback(media, playlist_url, dest_path, max_upload_bytes, logger)

    seg_urls: list[str] = []
    for line in playlist_text.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        seg_urls.append(urljoin(playlist_url, s))

    if not seg_urls:
        raise DownloadError("HLS_NO_SEGMENTS", "HLS playlist contained no segments.", category=ERR_HLS_FAILED)

    checked_hosts: set[str] = set()
    for su in seg_urls:
        h = (urlparse(su).hostname or "").lower()
        if h not in checked_hosts:
            assert_safe_public_url(su)
            checked_hosts.add(h)

    seg_dir = dest_path.parent / f"hls_segs_{secrets.token_hex(4)}"
    seg_dir.mkdir(parents=True, exist_ok=True)
    total_segs = len(seg_urls)
    logger.info("Starting %d-thread Parallel HLS download (%d segments).", hls_workers, total_segs)

    lock = threading.Lock()
    done_segs = 0
    bytes_total_dl = 0
    start_ts = time.monotonic()
    last_log_ts = 0.0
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
        nonlocal done_segs, bytes_total_dl, last_log_ts
        out_seg = seg_dir / f"seg_{idx:06d}.ts"
        for attempt in range(1, 6):
            if cancel_check:
                cancel_check()
            sess = _get_pooled_session()
            try:
                t_out = (8, 12) if attempt <= 2 else (12, 25)
                resp = _open_safe_stream(seg_url, headers=media.extra_headers, session=sess, timeout=t_out)
                with resp:
                    if resp.status_code >= 400:
                        raise DownloadError(
                            "SEG_HTTP",
                            f"Segment HTTP {resp.status_code}",
                            retriable=True,
                            category=ERR_HLS_FAILED,
                        )
                    data = resp.content
                if not data:
                    raise DownloadError("EMPTY_SEG", f"Segment {idx} empty", retriable=True, category=ERR_HLS_FAILED)
                out_seg.write_bytes(data)

                emit_args: Optional[tuple[int, int, int, float]] = None
                with lock:
                    done_segs += 1
                    bytes_total_dl += len(data)
                    if bytes_total_dl > max_upload_bytes:
                        raise FileTooLargeError("FILE_TOO_LARGE", "HLS stream exceeds Telegram's upload limit.")
                    now = time.monotonic()
                    speed_mbps = (bytes_total_dl / (1024 * 1024)) / max(now - start_ts, 0.1)
                    pct = int((done_segs * 100) / total_segs)
                    est_total = int((bytes_total_dl / max(done_segs, 1)) * total_segs)
                    if now - last_log_ts >= 5.0 or done_segs == total_segs:
                        logger.info(
                            "Parallel HLS (%dx): %d%% (%d/%d segs, %.1f MB) @ %.2f MB/s",
                            hls_workers,
                            pct,
                            done_segs,
                            total_segs,
                            bytes_total_dl / (1024 * 1024),
                            speed_mbps,
                        )
                        last_log_ts = now
                    if progress_cb:
                        emit_args = (bytes_total_dl, est_total, pct, speed_mbps)
                # Emit progress strictly OUTSIDE lock!
                if emit_args and progress_cb:
                    progress_cb(*emit_args)
                return out_seg
            except (FileTooLargeError, JobCancelledError):
                raise
            except Exception:
                tls_local.session = None
                if attempt == 5:
                    raise DownloadError(
                        "HLS_SEG_FAILED",
                        f"Failed to download HLS segment {idx}.",
                        retriable=True,
                        category=ERR_HLS_FAILED,
                    )
                time.sleep(backoff_delay(attempt, base=0.5, cap=5.0))
        raise DownloadError("HLS_SEG_FAILED", "Segment retries exhausted.", retriable=True, category=ERR_HLS_FAILED)

    part_path = dest_path.with_suffix(dest_path.suffix + ".part")
    try:
        seg_paths: list[Optional[Path]] = [None] * total_segs
        with concurrent.futures.ThreadPoolExecutor(max_workers=hls_workers) as pool:
            fut_map = {pool.submit(_dl_seg, i, u): i for i, u in enumerate(seg_urls)}
            for fut in concurrent.futures.as_completed(fut_map):
                idx = fut_map[fut]
                seg_paths[idx] = fut.result()

        assert_sufficient_disk_space(dest_path.parent, bytes_total_dl)
        concat_file = seg_dir / "concat.txt"
        with concat_file.open("w", encoding="utf-8") as cf:
            for sp in seg_paths:
                assert sp is not None and sp.exists()
                cf.write(f"file '{sp.as_posix()}'\n")

        # Lossless remux (-c copy, NO scale filters!)
        # Explicit `-f mp4` is REQUIRED because part_path ends in `.part`!
        cmd = [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "warning",
            "-f", "concat", "-safe", "0",
            "-i", str(concat_file),
            "-c", "copy", "-bsf:a", "aac_adtstoasc",
            "-movflags", "+faststart",
            "-f", "mp4",
            str(part_path),
        ]
        logger.info("Losslessly remuxing %d HLS segments into MP4...", total_segs)
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=300, check=False)
        if proc.returncode != 0 or not part_path.exists():
            logger.warning("HLS remux attempt 1 failed (rc=%s): %s", proc.returncode, _safe_preview(proc.stderr))
            cmd2 = [c for c in cmd if c not in ("-bsf:a", "aac_adtstoasc")]
            proc2 = subprocess.run(cmd2, capture_output=True, text=True, timeout=300, check=False)
            if proc2.returncode != 0 or not part_path.exists():
                logger.error("HLS remux attempt 2 failed (rc=%s): %s", proc2.returncode, _safe_preview(proc2.stderr))
                raise DownloadError("HLS_REMUX_FAILED", "Could not assemble HLS video segments.", retriable=True, category=ERR_HLS_FAILED)

        actual_size = part_path.stat().st_size
        if actual_size < MIN_VALID_VIDEO_BYTES:
            raise DownloadError("EMPTY_OR_TINY_FILE", "Assembled HLS video was empty.", retriable=True, category=ERR_HLS_FAILED)
        if actual_size > max_upload_bytes:
            limit_mb = max_upload_bytes // (1024 * 1024)
            raise FileTooLargeError("FILE_TOO_LARGE", f"Video exceeds Telegram's {limit_mb} MB limit.")

        os.replace(part_path, dest_path)
        return actual_size, _sha256_file(dest_path)
    finally:
        part_path.unlink(missing_ok=True)
        shutil.rmtree(seg_dir, ignore_errors=True)


def _download_hls_ffmpeg_fallback(
    media: ResolvedMedia,
    playlist_url: str,
    dest_path: Path,
    max_upload_bytes: int,
    logger: logging.Logger,
) -> tuple[int, str]:
    """Hardened remote HLS FFmpeg fallback: explicitly EXCLUDES `file` protocol!"""
    assert_safe_public_url(playlist_url)
    part_path = dest_path.with_suffix(dest_path.suffix + ".part")
    header_lines = [f"{k}: {v}" for k, v in media.extra_headers.items() if k.lower() != "user-agent"]
    if media.cookies:
        header_lines.append("Cookie: " + "; ".join(f"{k}={v}" for k, v in media.cookies.items()))

    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "warning",
        "-protocol_whitelist", "http,https,tcp,tls,crypto",  # NO local file:// reads!
        "-user_agent", media.extra_headers.get("User-Agent", BROWSER_UA),
    ]
    if header_lines:
        cmd.extend(["-headers", "\r\n".join(header_lines) + "\r\n"])
    cmd.extend([
        "-i", playlist_url,
        "-c", "copy",  # Lossless, preserves resolution & audio
        "-movflags", "+faststart",
        "-fs", str(max_upload_bytes),
        "-f", "mp4",
        str(part_path),
    ])
    logger.info("Running hardened FFmpeg remote HLS remux (no file protocol)...")
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, check=False)
        if proc.returncode != 0 or not part_path.exists():
            raise DownloadError("HLS_FFMPEG_FAILED", "Could not download HLS stream.", retriable=True, category=ERR_HLS_FAILED)
        actual_size = part_path.stat().st_size
        if actual_size < MIN_VALID_VIDEO_BYTES:
            raise DownloadError("EMPTY_OR_TINY_FILE", "HLS output was empty.", retriable=True, category=ERR_HLS_FAILED)
        os.replace(part_path, dest_path)
        return actual_size, _sha256_file(dest_path)
    finally:
        part_path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# FFmpeg Lossless Remux & FFprobe Verification (Phase 3.4 & 3.5)
# ---------------------------------------------------------------------------

def maybe_remux_mkv_to_mp4(
    video_path: Path,
    workdir: Path,
    orig_width: int,
    orig_height: int,
    logger: logging.Logger,
) -> Path:
    """
    Losslessly remuxes .mkv -> .mp4 (-c copy, zero scale filters, preserves audio & compatible
    text subtitles) for native Telegram streaming. Verifies dimensions remain identical after remux!
    """
    if video_path.suffix.lower() != ".mkv":
        return video_path
    assert_sufficient_disk_space(workdir, video_path.stat().st_size)
    mp4_part = workdir / f"{video_path.stem}.remux.mp4"
    mp4_final = workdir / f"{video_path.stem}.mp4"

    # Attempt 1: Preserve video + all audio + mov_text subtitles where compatible
    attempts = [
        [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
            "-i", str(video_path),
            "-map", "0:v:0", "-map", "0:a?", "-map", "0:s?",
            "-c:v", "copy", "-c:a", "copy", "-c:s", "mov_text",
            "-movflags", "+faststart",
            str(mp4_part),
        ],
        [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
            "-i", str(video_path),
            "-map", "0:v:0", "-map", "0:a:0?",
            "-c", "copy",
            "-movflags", "+faststart",
            str(mp4_part),
        ],
    ]
    for cmd in attempts:
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=180, check=False)
            if proc.returncode == 0 and mp4_part.exists() and mp4_part.stat().st_size > MIN_VALID_VIDEO_BYTES:
                # Verify post-remux dimensions strictly match original!
                _, rw, rh, _ = probe_video_metadata(mp4_part)
                if rw == orig_width and rh == orig_height:
                    os.replace(mp4_part, mp4_final)
                    video_path.unlink(missing_ok=True)
                    logger.info("Losslessly remuxed MKV -> MP4 preserving %dx%d.", rw, rh)
                    return mp4_final
                logger.warning("Post-remux dimensions mismatch (%dx%d vs %dx%d); keeping original MKV.", rw, rh, orig_width, orig_height)
        except Exception:
            pass
        mp4_part.unlink(missing_ok=True)

    return video_path


def probe_video_metadata(file_path: Path) -> tuple[int, int, int, str]:
    """Verifies file integrity via FFprobe and returns (duration, width, height, mime_type)."""
    cmd = [
        "ffprobe", "-v", "error",
        "-show_entries", "format=duration,format_name:stream=codec_type,width,height,side_data_list:stream_tags=rotate",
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
            "The downloaded file appears corrupted or is not a valid video.",
        )

    try:
        data = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError as exc:
        raise MediaValidationError("FFPROBE_PARSE_ERROR", "Could not read video metadata.") from exc

    streams = data.get("streams") or []
    video_stream = next((s for s in streams if s.get("codec_type") == "video"), None)
    if not video_stream:
        raise MediaValidationError("NOT_A_VIDEO", "This link did not contain a valid video file.")

    width = int(video_stream.get("width") or 0)
    height = int(video_stream.get("height") or 0)

    # Respect display rotation metadata (90/-90/270 swaps displayed width & height)
    rotation = 0
    tags = video_stream.get("tags") or {}
    if str(tags.get("rotate", "")).lstrip("-").isdigit():
        rotation = int(tags["rotate"])
    else:
        for sd in video_stream.get("side_data_list") or []:
            if "rotation" in sd:
                try:
                    rotation = int(round(float(sd["rotation"])))
                except (TypeError, ValueError):
                    pass
    if abs(rotation) in (90, 270) and width > 0 and height > 0:
        width, height = height, width

    raw_duration = (data.get("format") or {}).get("duration")
    try:
        duration = max(0, int(round(float(raw_duration)))) if raw_duration is not None else 0
    except (TypeError, ValueError):
        duration = 0

    guessed_mime, _ = mimetypes.guess_type(file_path.name)
    mime_type = guessed_mime if (guessed_mime and guessed_mime.startswith("video/")) else "video/mp4"
    return duration, width, height, mime_type


def generate_video_thumbnail(video_path: Path, workdir: Path, duration: int) -> Optional[Path]:
    """Generates a Telegram-compliant JPEG thumbnail (<=320px, <200KB). Never modifies the video."""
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


# ---------------------------------------------------------------------------
# Quality-Preserving Download & Verification Pipeline (Phase 3 & 4)
# ---------------------------------------------------------------------------

def download_and_verify_video(
    share_url: str,
    resolver: MediaResolverOrchestrator,
    workdir: Path,
    max_upload_bytes: int,
    requested_quality: str = "480p",
    selected_fs_id: Optional[str] = None,
    allow_quality_fallback: bool = True,
    progress_cb: Optional[Callable[[int, int, Optional[int], float], None]] = None,
    stage_cb: Optional[Callable[[str, dict[str, Any]], None]] = None,
    cancel_check: Optional[Callable[[], None]] = None,
    multi_file_cb: Optional[Callable[[list[VideoCandidateInfo]], None]] = None,
    logger: Optional[logging.Logger] = None,
) -> DownloadedVideo:
    log = logger or logging.getLogger(__name__)
    req_q = normalize_quality_preference(requested_quality)
    media = resolver.resolve(
        share_url,
        requested_quality=req_q,
        selected_fs_id=selected_fs_id,
        allow_quality_fallback=allow_quality_fallback,
        multi_file_cb=multi_file_cb,
    )

    telemetry = QualityTelemetry(
        requested_quality=req_q,
        resolver_quality=media.resolver_quality,
        hls_requested_type=media.hls_requested_type,
    )

    if stage_cb:
        stage_cb(
            "resolved",
            {
                "filename": media.filename,
                "file_size": media.expected_size or 0,
                "requested_quality": req_q,
                "resolver_quality": media.resolver_quality,
                "mode": "hls" if media.is_hls else "direct",
            },
        )

    def _execute_media_download(cur_media: ResolvedMedia) -> tuple[Path, int, str]:
        profile = compute_adaptive_concurrency(cur_media.expected_size)
        dest = workdir / cur_media.filename
        dest.unlink(missing_ok=True)

        if cur_media.is_hls:
            telemetry.download_method = "hls_parallel"
            sz, sha = _download_hls_parallel_to_mp4(
                cur_media,
                dest,
                max_upload_bytes,
                requested_quality=req_q,
                allow_quality_fallback=allow_quality_fallback,
                hls_workers=profile.hls_workers,
                telemetry=telemetry,
                progress_cb=progress_cb,
                cancel_check=cancel_check,
                logger=log,
            )
            return dest, sz, sha

        # Direct original-quality download path: aria2c -> hardened Range -> safe sequential
        if shutil.which("aria2c"):
            try:
                telemetry.download_method = "aria2c"
                sz, sha = _download_with_aria2c(
                    cur_media,
                    dest,
                    max_upload_bytes,
                    connections=profile.aria2_connections,
                    progress_cb=progress_cb,
                    cancel_check=cancel_check,
                    logger=log,
                )
                return dest, sz, sha
            except (FileTooLargeError, InsufficientDiskError, JobCancelledError):
                raise
            except DownloadError as err:
                log.warning("aria2c failed [%s]; falling back cleanly.", err.code)

        if cur_media.supports_range and cur_media.expected_size and cur_media.expected_size >= 8 * 1024 * 1024:
            try:
                telemetry.download_method = "http_range"
                sz, sha = _download_with_python_range(
                    cur_media,
                    dest,
                    cur_media.expected_size,
                    max_workers=profile.range_workers,
                    progress_cb=progress_cb,
                    cancel_check=cancel_check,
                    logger=log,
                )
                return dest, sz, sha
            except (FileTooLargeError, InsufficientDiskError, JobCancelledError):
                raise
            except (RangeValidationError, DownloadError) as err:
                log.warning("Range download fallback [%s]: switching to safe sequential.", err.code)

        telemetry.download_method = "http_sequential"
        sz, sha, detected_hls = _download_sequential_stream(
            cur_media, dest, max_upload_bytes, progress_cb, cancel_check, log
        )
        if detected_hls:
            cur_media.is_hls = True
            telemetry.download_method = "hls_parallel"
            sz, sha = _download_hls_parallel_to_mp4(
                cur_media,
                dest,
                max_upload_bytes,
                requested_quality=req_q,
                allow_quality_fallback=allow_quality_fallback,
                hls_workers=profile.hls_workers,
                telemetry=telemetry,
                progress_cb=progress_cb,
                cancel_check=cancel_check,
                logger=log,
            )
        return dest, sz, sha

    last_error: Optional[Exception] = None
    for attempt in range(1, MAX_DOWNLOAD_RETRIES + 1):
        if cancel_check:
            cancel_check()
        if media.expected_size and media.expected_size > max_upload_bytes:
            limit_mb = max_upload_bytes // (1024 * 1024)
            actual_mb = media.expected_size / (1024 * 1024)
            raise FileTooLargeError(
                "FILE_TOO_LARGE",
                f"This video is {actual_mb:.1f} MB, exceeding Telegram's {limit_mb} MB limit.",
            )

        dest_path: Optional[Path] = None
        try:
            dest_path, actual_size, sha256_hex = _execute_media_download(media)

            ext_lower = dest_path.suffix.lower()
            is_video_file = media.is_hls or (ext_lower in VIDEO_EXTENSIONS)

            if not is_video_file:
                # Reject HTML/error pages disguised as files
                head = dest_path.read_bytes()[:512].lstrip().lower()
                if head.startswith((b"<!doctype html", b"<html", b"<head", b"<?xml")):
                    raise MediaValidationError(
                        "HTML_INSTEAD_OF_FILE",
                        "The shared link returned a web page instead of a downloadable file.",
                    )
                guessed_mime, _ = mimetypes.guess_type(dest_path.name)
                doc_mime = guessed_mime or "application/octet-stream"
                telemetry.actual_video_quality = "document"
                return DownloadedVideo(
                    file_path=dest_path,
                    filename=dest_path.name,
                    file_size=actual_size,
                    sha256=sha256_hex,
                    mime_type=doc_mime,
                    duration=0,
                    width=0,
                    height=0,
                    quality=telemetry,
                    thumbnail_path=None,
                    media_kind="document",
                )

            # FFprobe integrity & real dimension verification (Phase 3.5)
            duration, dl_w, dl_h, _ = probe_video_metadata(dest_path)
            actual_q = classify_resolution(dl_w, dl_h)
            telemetry.actual_video_width = dl_w
            telemetry.actual_video_height = dl_h
            telemetry.actual_video_quality = actual_q

            # QUALITY MISMATCH GUARD:
            if media.is_hls and req_q != "best" and not quality_meets_request(actual_q, req_q):
                if media.direct_fallback_url:
                    log.warning(
                        "QUALITY_MISMATCH on HLS: requested=%s but FFprobe measured %dx%d (%s). Retrying Original Direct!",
                        req_q,
                        dl_w,
                        dl_h,
                        actual_q,
                    )
                    dest_path.unlink(missing_ok=True)
                    media = ResolvedMedia(
                        download_url=media.direct_fallback_url,
                        filename=media.filename,
                        expected_size=media.expected_size,
                        extra_headers=media.extra_headers,
                        cookies=media.cookies,
                        is_hls=False,
                        direct_fallback_url=None,
                        resolver_quality="original",
                        supports_range=media.supports_range,
                        source="quality_mismatch_direct_retry",
                    )
                    telemetry.resolver_quality = "original"
                    telemetry.quality_fallback_reason = f"hls_delivered_{actual_q}_retried_direct"
                    continue

                if not allow_quality_fallback:
                    # Preserve valid file metadata but STOP silent delivery of downgraded video!
                    raise QualityMismatchError(
                        f"Requested {req_q}, but the source only provided {actual_q} ({dl_w}x{dl_h}). "
                        f"Enable 'Allow lower quality fallback' in Settings to download {actual_q}.",
                        requested_quality=req_q,
                        actual_quality=actual_q,
                        actual_width=dl_w,
                        actual_height=dl_h,
                    )
                telemetry.quality_fallback_reason = f"source_only_provided_{actual_q}"

            # If original direct file itself is smaller than requested (e.g. user asked 1080p for a 480p source)
            if not media.is_hls and req_q != "best" and not quality_meets_request(actual_q, req_q):
                telemetry.quality_fallback_reason = f"original_source_is_{actual_q}"

            # Lossless MKV -> MP4 remux with strict dimension preservation check
            final_path = maybe_remux_mkv_to_mp4(dest_path, workdir, dl_w, dl_h, log)
            if final_path != dest_path:
                actual_size = final_path.stat().st_size
                sha256_hex = _sha256_file(final_path)

            final_dur, final_w, final_h, mime_type = probe_video_metadata(final_path)
            telemetry.final_video_width = final_w
            telemetry.final_video_height = final_h
            telemetry.actual_video_quality = classify_resolution(final_w, final_h)

            if final_w != dl_w or final_h != dl_h:
                raise QualityMismatchError(
                    f"Unexpected resolution change during processing ({dl_w}x{dl_h} -> {final_w}x{final_h}).",
                    requested_quality=req_q,
                    actual_quality=classify_resolution(final_w, final_h),
                    actual_width=final_w,
                    actual_height=final_h,
                )

            thumb_path = generate_video_thumbnail(final_path, workdir, final_dur)
            return DownloadedVideo(
                file_path=final_path,
                filename=final_path.name,
                file_size=actual_size,
                sha256=sha256_hex,
                mime_type=mime_type,
                duration=final_dur,
                width=final_w,
                height=final_h,
                quality=telemetry,
                thumbnail_path=thumb_path,
            )

        except (
            FileTooLargeError,
            InsufficientDiskError,
            MediaValidationError,
            QualityMismatchError,
            JobCancelledError,
        ):
            if dest_path and dest_path.exists():
                dest_path.unlink(missing_ok=True)
            raise
        except ExpiredShareError:
            if dest_path and dest_path.exists():
                dest_path.unlink(missing_ok=True)
            if attempt < MAX_DOWNLOAD_RETRIES:
                log.warning("Download URL expired on attempt %d; re-resolving.", attempt)
                media = resolver.resolve(
                    share_url,
                    requested_quality=req_q,
                    selected_fs_id=selected_fs_id,
                    allow_quality_fallback=allow_quality_fallback,
                )
                continue
            raise
        except (requests.Timeout, requests.RequestException) as exc:
            if dest_path and dest_path.exists():
                dest_path.unlink(missing_ok=True)
            last_error = DownloadError(
                "DOWNLOAD_TIMEOUT" if isinstance(exc, requests.Timeout) else "DOWNLOAD_NETWORK",
                "Network interruption while downloading video.",
                retriable=True,
            )
        except DownloadError as exc:
            if dest_path and dest_path.exists():
                dest_path.unlink(missing_ok=True)
            if not exc.retriable:
                raise
            last_error = exc

        if attempt < MAX_DOWNLOAD_RETRIES:
            delay = backoff_delay(attempt, base=2.0, cap=15.0)
            log.warning("Download attempt %d failed; retrying in %.1fs.", attempt, delay)
            time.sleep(delay)

    assert last_error is not None
    raise last_error


# ---------------------------------------------------------------------------
# Adaptive Parallel Telethon MTProto Backup Uploader (Phase 4.3 & 9)
# ---------------------------------------------------------------------------

class MTProtoBackupUploader:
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
        num_workers: int,
        progress_cb: Optional[Callable[[int, int, int, float], None]],
        cancel_check: Optional[Callable[[], None]],
    ) -> InputFileBig:
        file_size = video.file_size
        total_parts = math.ceil(file_size / MTPROTO_PART_SIZE)
        file_id = secrets.randbits(63)
        part_queue: asyncio.Queue[int] = asyncio.Queue()
        for part_idx in range(total_parts):
            part_queue.put_nowait(part_idx)

        sent_bytes = 0
        start_ts = time.monotonic()
        last_log_ts = 0.0

        self.logger.info(
            "Starting %d-worker parallel MTProto upload (%.1f MB, %d parts).",
            num_workers,
            file_size / (1024 * 1024),
            total_parts,
        )

        async def _worker() -> None:
            nonlocal sent_bytes, last_log_ts
            while True:
                if cancel_check:
                    cancel_check()
                try:
                    part_idx = part_queue.get_nowait()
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
                        await asyncio.sleep(backoff_delay(attempt, base=1.5, cap=10.0))

                sent_bytes += len(data)
                now = time.monotonic()
                speed_mbps = (sent_bytes / (1024 * 1024)) / max(now - start_ts, 0.1)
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
                if progress_cb:
                    progress_cb(sent_bytes, file_size, pct, speed_mbps)

        workers = [asyncio.create_task(_worker()) for _ in range(min(num_workers, total_parts))]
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
        cancel_check: Optional[Callable[[], None]] = None,
    ) -> BackupResult:
        profile = compute_adaptive_concurrency(video.file_size)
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

            is_vid_upload = video.media_kind == "video" and video.width > 0 and video.height > 0
            attributes = (
                [
                    DocumentAttributeVideo(
                        duration=video.duration,
                        w=video.width,
                        h=video.height,
                        supports_streaming=True,
                    ),
                    DocumentAttributeFilename(file_name=video.filename),
                ]
                if is_vid_upload
                else [DocumentAttributeFilename(file_name=video.filename)]
            )
            meta_line = (
                f"{video.width}x{video.height} ({video.quality.actual_video_quality})"
                if is_vid_upload
                else f"File ({video.mime_type})"
            )
            caption = f"{video.filename}\n{meta_line}\nJob: {job_id}\n{BRAND_FOOTER}"

            upload_target: Any = str(video.file_path)
            if video.file_size > 10 * 1024 * 1024:
                try:
                    upload_target = await self._parallel_upload_big_file(
                        client, video, profile.mtproto_workers, progress_cb, cancel_check
                    )
                except JobCancelledError:
                    raise
                except Exception as exc:
                    self.logger.warning("Parallel MTProto failed (%s); falling back to send_file.", type(exc).__name__)
                    upload_target = str(video.file_path)

            start_ts = time.monotonic()

            def _telethon_progress(sent: int, total: int) -> None:
                if cancel_check:
                    cancel_check()
                if not progress_cb or total <= 0:
                    return
                pct = min(100, int((sent * 100) / total))
                speed_mbps = (sent / (1024 * 1024)) / max(time.monotonic() - start_ts, 0.1)
                progress_cb(sent, total, pct, speed_mbps)

            sent_msg = None
            for attempt in range(1, MAX_UPLOAD_RETRIES + 1):
                if cancel_check:
                    cancel_check()
                try:
                    sent_msg = await client.send_file(
                        entity,
                        file=upload_target,
                        caption=caption,
                        thumb=str(video.thumbnail_path) if (is_vid_upload and video.thumbnail_path) else None,
                        mime_type=video.mime_type,
                        attributes=attributes,
                        supports_streaming=is_vid_upload,
                        force_document=not is_vid_upload,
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
                    await asyncio.sleep(backoff_delay(attempt, base=2.0, cap=12.0))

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
# End-to-End Job Runner (Structured Observability + Safe Cleanup)
# ---------------------------------------------------------------------------

def _require_env(name: str) -> str:
    val = os.environ.get(name, "").strip()
    if not val:
        raise RuntimeError(f"Missing required environment variable: {name}")
    return val


def run_job() -> int:
    job_id_raw = os.environ.get("JOB_ID", "")
    legacy_share_url = os.environ.get("SHARE_URL", "").strip()

    api_id_str = _require_env("TELEGRAM_API_ID")
    api_hash = _require_env("TELEGRAM_API_HASH")
    bot_token = _require_env("TELEGRAM_BOT_TOKEN")
    backup_channel_str = _require_env("TELEGRAM_BACKUP_CHANNEL_ID")
    callback_url = _require_env("WORKER_CALLBACK_URL")
    callback_secret = _require_env("JOB_CALLBACK_SECRET")

    # Optional dedicated separated secrets (backward-compatible fallback to JOB_CALLBACK_SECRET)
    input_secret = os.environ.get("JOB_INPUT_SECRET", "").strip() or callback_secret
    resolver_secret = os.environ.get("RESOLVER_SECRET", "").strip() or callback_secret

    ndus_cookie = os.environ.get("TERABOX_NDUS_COOKIE", "").strip() or None
    resolver_url = os.environ.get("TERABOX_RESOLVER_URL", "").strip() or None
    user_session = os.environ.get("TELEGRAM_USER_SESSION_STRING", "").strip() or None
    allow_user_fallback = os.environ.get("ALLOW_USER_SESSION_FALLBACK", "false").lower() == "true"

    logger, redactor = configure_logging(
        [api_hash, bot_token, callback_secret, input_secret, resolver_secret, user_session or "", ndus_cookie or ""]
    )

    job_id = validate_job_id(job_id_raw)
    dispatcher = AsyncCallbackDispatcher(callback_url, callback_secret, job_id, logger=logger)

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
    job_start_ts = time.monotonic()

    try:
        # 1. Retrieve share_url & job preferences securely from Worker /internal/job-input
        requested_quality = "480p"
        selected_fs_id: Optional[str] = None
        allow_quality_fallback = True

        input_url = derive_worker_endpoint(callback_url, "/internal/job-input")
        if not legacy_share_url and input_url:
            job_input = fetch_secure_job_input(input_url, input_secret, job_id, logger)
            raw_share_url = str(job_input.get("share_url", ""))
            requested_quality = normalize_quality_preference(job_input.get("requested_quality"))
            selected_fs_id = str(job_input.get("selected_fs_id") or "") or None
            allow_quality_fallback = bool(job_input.get("allow_quality_fallback", True))
        elif legacy_share_url:
            raw_share_url = legacy_share_url
        else:
            raise InvalidURLError("MISSING_SHARE_URL", "No TeraBox share link was provided for this job.")

        redactor.add_secret(raw_share_url)
        share_url = validate_terabox_url(raw_share_url)

        log_structured(
            logger,
            "job_started",
            job_id=job_id,
            requested_quality=requested_quality,
            allow_quality_fallback=allow_quality_fallback,
            ndus_configured=bool(ndus_cookie),
            aria2_available=bool(shutil.which("aria2c")),
        )
        dispatcher.send_sync("resolving", {"requested_quality": requested_quality})

        resolver = MediaResolverOrchestrator(
            external_resolver_url=resolver_url,
            external_resolver_secret=resolver_secret if resolver_url else None,
            ndus_cookie=ndus_cookie,
            logger=logger,
        )

        def _eta(done: int, total: int, speed_mbps: float) -> Optional[int]:
            if total > done and speed_mbps > 0.05:
                return max(1, int((total - done) / (speed_mbps * 1024 * 1024)))
            return None

        dl_start = time.monotonic()
        video = download_and_verify_video(
            share_url=share_url,
            resolver=resolver,
            workdir=workdir,
            max_upload_bytes=max_upload_bytes,
            requested_quality=requested_quality,
            selected_fs_id=selected_fs_id,
            allow_quality_fallback=allow_quality_fallback,
            stage_cb=lambda ev, data: dispatcher.send_sync(ev, data),
            progress_cb=lambda done, total, pct, spd: dispatcher.emit_progress(
                "downloading",
                {
                    "bytes_done": done,
                    "bytes_total": total,
                    "speed_mbps": round(spd, 2),
                    **({"eta_sec": _eta(done, total, spd)} if _eta(done, total, spd) else {}),
                    **({"percent": pct} if pct is not None else {}),
                },
            ),
            cancel_check=dispatcher.check_cancelled,
            multi_file_cb=lambda candidates: dispatcher.send_sync(
                "multi_file_choices",
                {"files": [asdict(c) for c in candidates]},
            ),
            logger=logger,
        )
        dl_duration = round(time.monotonic() - dl_start, 2)

        q_dict = asdict(video.quality)
        log_structured(
            logger,
            "download_verified",
            job_id=job_id,
            file_size=video.file_size,
            duration=video.duration,
            download_sec=dl_duration,
            **q_dict,
        )
        dispatcher.send_sync(
            "download_verified",
            {
                "filename": video.filename,
                "file_size": video.file_size,
                "duration": video.duration,
                "width": video.width,
                "height": video.height,
                **q_dict,
            },
        )

        # 2. MTProto Backup Upload
        ul_start = time.monotonic()
        dispatcher.send_sync("uploading_backup", {"percent": 0, "bytes_total": video.file_size})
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
                progress_cb=lambda sent, total, pct, spd: dispatcher.emit_progress(
                    "uploading_backup",
                    {
                        "bytes_sent": sent,
                        "bytes_total": total,
                        "percent": pct,
                        "speed_mbps": round(spd, 2),
                        **({"eta_sec": _eta(sent, total, spd)} if _eta(sent, total, spd) else {}),
                    },
                ),
                cancel_check=dispatcher.check_cancelled,
            )
        )
        ul_duration = round(time.monotonic() - ul_start, 2)
        total_elapsed = int(time.monotonic() - job_start_ts)

        delivery_resp = dispatcher.send_sync(
            "backup_completed",
            {
                "backup_message_id": backup.message_id,
                "filename": video.filename,
                "file_size": video.file_size,
                "duration": video.duration,
                "width": video.width,
                "height": video.height,
                "media_kind": video.media_kind,
                "sha256": video.sha256,
                "elapsed_sec": total_elapsed,
                **q_dict,
            },
        )

        log_structured(
            logger,
            "job_finished",
            job_id=job_id,
            backup_message_id=backup.message_id,
            delivered=bool(delivery_resp.get("delivered")),
            download_sec=dl_duration,
            upload_sec=ul_duration,
            total_sec=total_elapsed,
            actual_video_quality=video.quality.actual_video_quality,
        )

        if not delivery_resp.get("delivered"):
            logger.error("Job %s: backup ok (msg=%d) but delivery failed.", job_id, backup.message_id)
            return 2
        return 0

    except JobCancelledError:
        log_structured(logger, "job_cancelled", job_id=job_id)
        dispatcher.send_sync("cancelled", {})
        return 0
    except JobError as exc:
        if exc.code == "AWAITING_FILE_SELECTION":
            log_structured(logger, "job_awaiting_file_selection", job_id=job_id)
            return 0
        log_structured(
            logger,
            "job_failed",
            job_id=job_id,
            error_category=exc.category,
            error_code=exc.code,
            **exc.extra,
        )
        dispatcher.send_sync(
            "failed",
            {
                "error_code": exc.category,
                "detail_code": exc.code,
                "user_message": exc.user_message,
                **exc.extra,
            },
        )
        return 1
    except Exception as exc:
        logger.exception("Job %s unexpected error: %s", job_id, type(exc).__name__)
        dispatcher.send_sync(
            "failed",
            {
                "error_code": ERR_DOWNLOAD_FAILED,
                "user_message": "An unexpected error occurred while processing your video. Please try again.",
            },
        )
        return 1
    finally:
        dispatcher.close(timeout=5.0)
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
