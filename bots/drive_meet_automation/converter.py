#!/usr/bin/env python3
"""
Google Drive Meet Recording / Public Folder -> Studio MP3 -> Private Telegram Sender.
Supports single files, recursive public Drive folders, pipelined parallel Range downloads,
fast FFmpeg encoding (with MP3 stream-copy fast-path), and 8-worker MTProto uploads.
"""

from __future__ import annotations

import argparse
import asyncio
from concurrent.futures import Future, ThreadPoolExecutor
from datetime import datetime
import html
import json
import math
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import unquote
from zoneinfo import ZoneInfo

import requests
from requests.adapters import HTTPAdapter

MAX_TELEGRAM_MB = 49.0
MAX_TELEGRAM_BYTES = int(MAX_TELEGRAM_MB * 1024 * 1024)
MAX_MTPROTO_BYTES = int(1950 * 1024 * 1024)
TARGET_SINGLE_FILE_MB = 48.2
SHEIKH_CHAT_ID = (os.getenv("SHEIKH_CHAT_ID") or "").strip()
SUPERVISOR_FALLBACK_CHAT_ID = (os.getenv("SUPERVISOR_FALLBACK_CHAT_ID") or "").strip()
RANGE_CHUNK_BYTES = 8 * 1024 * 1024
DOWNLOAD_WORKERS = 8
UPLOAD_WORKERS = 8


def _load_known_usernames() -> Dict[str, str]:
    raw = (os.getenv("KNOWN_USERNAMES_JSON") or "").strip()
    if not raw:
        return {}
    try:
        data = json.loads(raw)
        if isinstance(data, dict):
            return {
                str(k).strip(): str(v).strip()
                for k, v in data.items()
                if str(k).strip() and str(v).strip()
            }
    except Exception:
        pass
    return {}


KNOWN_USERNAMES: Dict[str, str] = _load_known_usernames()

MEDIA_EXTENSIONS = {
    "mp4", "mkv", "mov", "webm", "m4a", "mp3", "wav",
    "ogg", "aac", "opus", "flac", "3gp", "avi", "m4v",
}
NON_MEDIA_EXTENSIONS = {
    "sbv", "srt", "vtt", "txt", "pdf", "doc", "docx",
    "gdoc", "gsheet", "gslides", "csv", "xlsx", "pptx",
    "zip", "rar", "jpg", "jpeg", "png",
}


def extract_drive_id(raw: str) -> str:
    """Extract a Google Drive file or folder ID from a URL or raw ID string."""
    val = (raw or "").strip()
    if not val:
        return ""
    patterns = (
        r"/file/d/([a-zA-Z0-9_-]{10,})",
        r"/folders/([a-zA-Z0-9_-]{10,})",
        r"[?&]id=([a-zA-Z0-9_-]{10,})",
        r"^([a-zA-Z0-9_-]{15,})$",
    )
    for pat in patterns:
        match = re.search(pat, val)
        if match:
            return match.group(1)
    return ""


def clean_recording_title(filename: str, fallback_id: str = "") -> str:
    """Convert raw Google Meet filenames into clean Arabic titles while keeping custom titles."""
    stem = Path((filename or "").strip()).stem.strip()
    if not stem or stem == f"Drive_{fallback_id}":
        return "تسجيل درس مباشر"

    meet_match = re.match(
        r"^[a-z]{3}-[a-z]{4}-[a-z]{3}\s*\((\d{4}-\d{2}-\d{2})(?:\s+at)?\s+(\d{2}[:.]\d{2})[^)]*\)$",
        stem,
        flags=re.IGNORECASE,
    )
    if meet_match:
        date_str = meet_match.group(1)
        time_str = meet_match.group(2).replace(".", ":")
        return f"تسجيل درس — {date_str} ({time_str})"

    return re.sub(r"\s+", " ", stem).strip()


def _parse_arabic_time_minutes(time_label: str) -> Optional[int]:
    """Parse first HH:MM + Arabic period from schedule time_label into minutes since midnight."""
    m = re.search(r"(\d{1,2}):(\d{2})", time_label or "")
    if not m:
        return None
    hour = int(m.group(1))
    minute = int(m.group(2))
    has_pm = any(p in time_label for p in ("مساء", "عصر", "ظهر"))
    has_am = "صباح" in time_label
    if has_pm and hour < 12:
        if "ظهر" in time_label and hour == 12:
            pass
        else:
            hour += 12
    elif has_am and hour == 12:
        hour = 0
    return hour * 60 + minute


def resolve_schedule_title_if_generic(
    raw_file_name: str,
    fallback_title: str,
    api_url: str = "https://algohari.com/api/live/mobile_api.php?action=bootstrap",
) -> str:
    """When Drive filename is generic Meet code+timestamp, match algohari.com schedule by weekday & time."""
    stem = Path((raw_file_name or "").strip()).stem.strip()
    meet_match = re.match(
        r"^[a-z]{3}-[a-z]{4}-[a-z]{3}\s*\((\d{4}-\d{2}-\d{2})(?:\s+at)?\s+(\d{2}[:.]\d{2})(?:\s*GMT([+-]\d+))?[^)]*\)$",
        stem,
        flags=re.IGNORECASE,
    )
    is_generic = bool(meet_match) or not stem or stem.startswith("Drive_")
    if not is_generic:
        return fallback_title

    cairo_tz = ZoneInfo("Africa/Cairo")
    if meet_match:
        date_str = meet_match.group(1)
        hh, mm = [int(x) for x in meet_match.group(2).replace(".", ":").split(":")]
        dt = datetime.strptime(f"{date_str} {hh:02d}:{mm:02d}", "%Y-%m-%d %H:%M")
        target_weekday = dt.weekday()
        target_mins = hh * 60 + mm
        date_suffix = date_str
    else:
        now_cairo = datetime.now(cairo_tz)
        target_weekday = now_cairo.weekday()
        target_mins = now_cairo.hour * 60 + now_cairo.minute
        date_suffix = now_cairo.strftime("%Y-%m-%d")

    weekday_ar = {
        0: "الإثنين",
        1: "الثلاثاء",
        2: "الأربعاء",
        3: "الخميس",
        4: "الجمعة",
        5: "السبت",
        6: "الأحد",
    }.get(target_weekday, "")

    try:
        resp = requests.get(api_url, headers={"Accept": "application/json"}, timeout=6)
        if resp.status_code != 200:
            return fallback_title
        lessons = (resp.json() or {}).get("scheduled_lessons") or []
    except Exception:
        return fallback_title

    best_title = ""
    best_delta = 36
    for lesson in lessons:
        if not isinstance(lesson, dict):
            continue
        title = str(lesson.get("title") or "").strip()
        days = lesson.get("days") or []
        time_label = str(lesson.get("time_label") or "")
        if not title or not time_label:
            continue
        day_ok = any("كل يوم" in str(d) or (weekday_ar and weekday_ar in str(d)) for d in days)
        if not day_ok:
            continue
        sched_mins = _parse_arabic_time_minutes(time_label)
        if sched_mins is None:
            continue
        delta = abs(target_mins - sched_mins)
        if delta < best_delta:
            best_delta = delta
            best_title = title

    if best_title:
        return f"{best_title} — {date_suffix}"
    return fallback_title


def build_edit_keyboard_bot_api(duration_sec: float) -> dict:
    """Build inline quick-edit keyboard attached under delivered Telegram audio."""
    dur = max(1, int(round(duration_sec)))
    return {
        "inline_keyboard": [
            [{"text": "✏️ تعديل الاسم والوصف", "callback_data": f"ed:{dur}"}]
        ]
    }


def calculate_target_bitrate_kbps(
    duration_sec: float,
    quality_mode: str = "high",
    max_mb: float = TARGET_SINGLE_FILE_MB,
    mtproto_enabled: bool = False,
) -> int:
    """Choose optimal MP3 bitrate (kbps): small=32, compact=64, high=128 (fast), studio=192."""
    mode = (quality_mode or "high").strip().lower()
    if mode == "small":
        return 32
    if mode == "compact":
        return 64
    if mode == "studio":
        return 192
    if mtproto_enabled:
        return 128

    safe_dur = max(float(duration_sec or 0), 1.0)
    fit_kbps = int((max_mb * 8192.0) / safe_dur) - 2
    return max(48, min(128, fit_kbps))


def is_non_media_drive_item(name: str, mime_type: str = "") -> bool:
    low_name = (name or "").strip().lower()
    low_mime = (mime_type or "").strip().lower()
    if not low_name:
        return True
    if low_mime.startswith("application/vnd.google-apps.") and low_mime != "application/vnd.google-apps.folder":
        return True
    if (
        low_name.endswith("- نص المحادثة")
        or "ملاحظات من gemini" in low_name
        or "notes by gemini" in low_name
    ):
        return True
    ext = Path(low_name).suffix.lstrip(".")
    return ext in NON_MEDIA_EXTENSIONS


def is_supported_recording(name: str, mime_type: str = "") -> bool:
    clean_name = (name or "").strip()
    low_mime = (mime_type or "").strip().lower()
    if not clean_name or low_mime == "application/vnd.google-apps.folder":
        return False
    if is_non_media_drive_item(clean_name, low_mime):
        return False
    if low_mime.startswith(("video/", "audio/")):
        return True
    ext = Path(clean_name).suffix.lstrip(".").lower()
    if ext in MEDIA_EXTENSIONS:
        return True
    if re.match(r"^[a-z]{3}-[a-z]{4}-[a-z]{3}\s*\(\d{4}[-/]\d{2}[-/]\d{2}", clean_name, re.I):
        return True
    return False


def parse_embedded_folder_html(html_text: str) -> Tuple[List[Dict[str, str]], List[Dict[str, str]]]:
    """Parse Google Drive embeddedfolderview HTML into (media_files, subfolders)."""
    files: List[Dict[str, str]] = []
    folders: List[Dict[str, str]] = []
    seen: set[str] = set()
    matches = list(re.finditer(r'id="entry-([a-zA-Z0-9_-]{10,})"', html_text))

    for i, m in enumerate(matches):
        entry_id = m.group(1)
        if entry_id in seen:
            continue
        seen.add(entry_id)

        start = m.start()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(html_text)
        block = html_text[start:end]

        tm = re.search(r'<div class="flip-entry-title">([\s\S]*?)</div>', block)
        raw_title = re.sub(r"<[^>]+>", "", tm.group(1)) if tm else ""
        name = html.unescape(raw_title).strip()
        if not name:
            continue

        if (
            "/drive/folders/" in block
            or 'aria-label="Folder"' in block
            or "drive-sprite-folder" in block
        ):
            folders.append({"id": entry_id, "name": name})
            continue

        mime = ""
        if re.search(
            r'docs\.google\.com/(?:document|spreadsheets|presentation|forms)/|alt="Google\s+(?:Docs|Sheets|Slides|Forms)"',
            block,
            re.I,
        ):
            mime = "application/vnd.google-apps.document"
        elif re.search(r'alt="Video"|type=video', block, re.I):
            mime = "video/mp4"
        elif re.search(r'alt="Audio"|type=audio', block, re.I):
            mime = "audio/mpeg"

        mm = re.search(r'class="flip-entry-last-modified"><div>([\s\S]*?)</div>', block)
        modified = html.unescape(re.sub(r"<[^>]+>", "", mm.group(1))).strip() if mm else ""

        if is_supported_recording(name, mime):
            files.append({
                "id": entry_id,
                "name": name,
                "mimeType": mime,
                "createdTime": modified,
            })
    return files, folders


def _natural_sort_key(item: Dict[str, str]) -> Tuple[int, List[Any]]:
    created = (item.get("createdTime") or "").strip()
    name = (item.get("name") or "").strip()
    ts = 0
    for candidate in (created, name):
        m = re.search(r"(\d{4})[-/](\d{2})[-/](\d{2})(?:\s+(?:at\s+)?(\d{2})[:.](\d{2}))?", candidate)
        if m:
            try:
                dt = datetime(
                    int(m.group(1)), int(m.group(2)), int(m.group(3)),
                    int(m.group(4) or 0), int(m.group(5) or 0),
                )
                ts = int(dt.timestamp())
                break
            except ValueError:
                pass
    parts: List[Any] = [
        int(tok) if tok.isdigit() else tok.lower()
        for tok in re.split(r"(\d+)", name)
        if tok
    ]
    return (0 if ts else 1, [ts, parts])


def list_public_drive_folder_recursive(
    folder_id: str,
    api_key: str = "",
    max_depth: int = 3,
    max_files: int = 200,
) -> List[Dict[str, str]]:
    """Recursively list supported media files inside a public Google Drive folder in ascending order."""
    visited_folders: set[str] = set()
    seen_files: set[str] = set()
    collected: List[Dict[str, str]] = []
    queue: List[Tuple[str, int]] = [(folder_id, 0)]

    while queue and len(collected) < max_files:
        cur_id, depth = queue.pop(0)
        if not cur_id or cur_id in visited_folders:
            continue
        visited_folders.add(cur_id)

        files: List[Dict[str, str]] = []
        folders: List[Dict[str, str]] = []
        used_api = False

        if api_key:
            try:
                page_token = ""
                for _ in range(5):
                    params = {
                        "q": f"'{cur_id}' in parents and trashed = false",
                        "fields": "nextPageToken,files(id,name,mimeType,size,createdTime,modifiedTime)",
                        "orderBy": "createdTime asc",
                        "pageSize": "100",
                        "supportsAllDrives": "true",
                        "includeItemsFromAllDrives": "true",
                        "key": api_key,
                    }
                    if page_token:
                        params["pageToken"] = page_token
                    res = requests.get("https://www.googleapis.com/drive/v3/files", params=params, timeout=15)
                    if res.status_code != 200:
                        raise RuntimeError(f"Drive API HTTP {res.status_code}")
                    data = res.json()
                    for f in data.get("files") or []:
                        if f.get("mimeType") == "application/vnd.google-apps.folder":
                            folders.append({"id": f["id"], "name": f.get("name", "")})
                        elif is_supported_recording(f.get("name", ""), f.get("mimeType", "")):
                            files.append({
                                "id": f["id"],
                                "name": f["name"],
                                "mimeType": f.get("mimeType", ""),
                                "createdTime": f.get("createdTime") or f.get("modifiedTime") or "",
                            })
                    page_token = (data.get("nextPageToken") or "").strip()
                    if not page_token:
                        break
                used_api = True
            except Exception:
                files, folders = [], []
                used_api = False

        if not used_api:
            r = requests.get(
                f"https://drive.google.com/embeddedfolderview?id={cur_id}#list",
                headers={"User-Agent": "Mozilla/5.0 (compatible; AlgohariDriveWatcher/2.0)"},
                timeout=20,
            )
            r.raise_for_status()
            if re.search(r"accounts\.google\.com/ServiceLogin", r.text, re.I):
                raise RuntimeError("المجلد غير متاح للعامة (Anyone with the link -> Viewer)")
            files, folders = parse_embedded_folder_html(r.text)

        for f in files:
            if f["id"] not in seen_files:
                seen_files.add(f["id"])
                collected.append(f)
                if len(collected) >= max_files:
                    break

        if depth < max_depth:
            for sub in folders:
                if sub["id"] not in visited_folders:
                    queue.append((sub["id"], depth + 1))

    collected.sort(key=_natural_sort_key)
    return collected


def extract_content_disposition_filename(headers: Any) -> str:
    """Extract clean UTF-8 filename from HTTP Content-Disposition header."""
    cd = str(headers.get("Content-Disposition") or "")
    if not cd:
        return ""
    m_star = re.search(r"filename\*\s*=\s*(?:UTF-8''|utf-8'')([^;\r\n]+)", cd)
    if m_star:
        return unquote(m_star.group(1)).strip().strip('"')
    m_plain = re.search(r'filename\s*=\s*"([^"]+)"|filename\s*=\s*([^;\r\n]+)', cd)
    if m_plain:
        raw = (m_plain.group(1) or m_plain.group(2) or "").strip()
        try:
            # Handle requests latin-1 default header decoding for UTF-8 filenames
            fixed = raw.encode("latin-1").decode("utf-8")
            if fixed:
                return fixed
        except Exception:
            pass
        return raw
    return ""


def fetch_drive_filename(file_id: str, api_key: str = "") -> str:
    """Resolve the real filename of a public Google Drive file when missing from trigger."""
    if api_key:
        try:
            r = requests.get(
                f"https://www.googleapis.com/drive/v3/files/{file_id}",
                params={"fields": "name", "supportsAllDrives": "true", "key": api_key},
                timeout=12,
            )
            if r.status_code == 200:
                name = str(r.json().get("name") or "").strip()
                if name:
                    return name
        except Exception:
            pass

    try:
        r = requests.get(
            f"https://drive.google.com/file/d/{file_id}/view",
            headers={"User-Agent": "Mozilla/5.0", "Accept-Language": "ar,en;q=0.9"},
            timeout=15,
        )
        if r.status_code == 200 and r.text:
            for pat in (
                r'<meta\s+property="og:title"\s+content="([^"]+)"',
                r"<title>([^<]+)</title>",
            ):
                m = re.search(pat, r.text, flags=re.IGNORECASE)
                if m:
                    raw_name = html.unescape(m.group(1)).strip()
                    raw_name = re.sub(r"\s*-\s*Google Drive\s*$", "", raw_name, flags=re.IGNORECASE).strip()
                    if raw_name and raw_name.lower() not in {"google drive", "error"}:
                        return raw_name
    except Exception:
        pass
    return ""


def format_duration_hms(seconds: float) -> str:
    """Format seconds into HH:MM:SS."""
    total = max(0, int(round(seconds)))
    hrs, rem = divmod(total, 3600)
    mins, secs = divmod(rem, 60)
    return f"{hrs:02d}:{mins:02d}:{secs:02d}"


def _is_valid_downloaded_media(path: Path) -> bool:
    if not path.is_file() or path.stat().st_size < 10 * 1024:
        return False
    with path.open("rb") as fh:
        head = fh.read(512).lstrip().lower()
    if head.startswith(b"<!doctype html") or head.startswith(b"<html"):
        return False
    return True


def _build_pooled_session(pool_size: int = 16) -> requests.Session:
    sess = requests.Session()
    adapter = HTTPAdapter(pool_connections=pool_size, pool_maxsize=pool_size)
    sess.mount("https://", adapter)
    sess.mount("http://", adapter)
    return sess


def _stream_download(
    url: str,
    out_path: Path,
    timeout: int = 900,
    resolved_name_out: Optional[List[str]] = None,
) -> bool:
    try:
        with requests.get(url, stream=True, timeout=(15, timeout), allow_redirects=True) as resp:
            if resp.status_code != 200:
                return False
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if "text/html" in ctype:
                return False
            if resolved_name_out is not None:
                fname = extract_content_disposition_filename(resp.headers)
                if fname:
                    resolved_name_out.append(fname)
            with out_path.open("wb") as fh:
                for chunk in resp.iter_content(chunk_size=1024 * 1024):
                    if chunk:
                        fh.write(chunk)
        return _is_valid_downloaded_media(out_path)
    except Exception:
        return False


def _parallel_range_download(
    url: str,
    out_path: Path,
    resolved_name_out: Optional[List[str]] = None,
    workers: int = DOWNLOAD_WORKERS,
    chunk_bytes: int = RANGE_CHUNK_BYTES,
) -> bool:
    """Fast 8-connection HTTP Range downloader for large public Drive files."""
    sess = _build_pooled_session(pool_size=max(16, workers * 2))
    try:
        probe = sess.get(url, headers={"Range": "bytes=0-0"}, timeout=15, allow_redirects=True)
        if probe.status_code != 206:
            return False
        ctype = (probe.headers.get("Content-Type") or "").lower()
        if "text/html" in ctype:
            return False
        if resolved_name_out is not None:
            fname = extract_content_disposition_filename(probe.headers)
            if fname:
                resolved_name_out.append(fname)

        cr = str(probe.headers.get("Content-Range") or "")
        m_tot = re.search(r"/(\d+)$", cr)
        if not m_tot:
            return False
        total_size = int(m_tot.group(1))
        if total_size < chunk_bytes:
            return False

        ranges: List[Tuple[int, int]] = []
        pos = 0
        while pos < total_size:
            end = min(total_size - 1, pos + chunk_bytes - 1)
            ranges.append((pos, end))
            pos = end + 1

        with out_path.open("wb") as fh:
            fh.truncate(total_size)

        write_lock = threading.Lock()
        with out_path.open("r+b") as fh:
            def fetch_part(span: Tuple[int, int]) -> None:
                start, end = span
                last_exc: Optional[Exception] = None
                for attempt in range(3):
                    try:
                        r = sess.get(
                            url,
                            headers={"Range": f"bytes={start}-{end}"},
                            timeout=(15, 180),
                            allow_redirects=True,
                        )
                        if r.status_code not in (200, 206):
                            raise RuntimeError(f"HTTP {r.status_code}")
                        data = r.content
                        expected = end - start + 1
                        if len(data) != expected:
                            raise RuntimeError(f"Short chunk {len(data)} != {expected}")
                        with write_lock:
                            fh.seek(start)
                            fh.write(data)
                        return
                    except Exception as exc:
                        last_exc = exc
                        time.sleep(0.5 * (attempt + 1))
                raise RuntimeError(f"Range download failed at {start}-{end}: {last_exc}")

            with ThreadPoolExecutor(max_workers=min(workers, len(ranges))) as pool:
                list(pool.map(fetch_part, ranges))

        if out_path.stat().st_size != total_size:
            return False
        return _is_valid_downloaded_media(out_path)
    except Exception as exc:
        print(f"[info] Parallel Range fallback to single stream: {exc}", flush=True)
        return False
    finally:
        sess.close()


def download_public_drive_file(
    file_id: str,
    out_path: Path,
    api_key: str = "",
    resolved_name_out: Optional[List[str]] = None,
) -> Path:
    """Download public Google Drive file via 8-stream HTTP Range, then single stream / API / gdown."""
    if out_path.exists():
        out_path.unlink()

    direct_url = f"https://drive.usercontent.google.com/download?id={file_id}&export=download&confirm=t"
    if _parallel_range_download(direct_url, out_path, resolved_name_out=resolved_name_out):
        return out_path
    if out_path.exists():
        out_path.unlink()

    if _stream_download(direct_url, out_path, resolved_name_out=resolved_name_out):
        return out_path
    if out_path.exists():
        out_path.unlink()

    if api_key:
        api_url = f"https://www.googleapis.com/drive/v3/files/{file_id}?alt=media&key={api_key}"
        if _stream_download(api_url, out_path, resolved_name_out=resolved_name_out):
            return out_path
        if out_path.exists():
            out_path.unlink()

    try:
        import gdown

        gdown.download(id=file_id, output=str(out_path), quiet=True, fuzzy=True)
        if _is_valid_downloaded_media(out_path):
            return out_path
    except Exception as exc:
        print(f"[warn] gdown failed: {exc}", flush=True)

    if out_path.exists():
        out_path.unlink()

    raise RuntimeError("تعذر تحميل الملف من Google Drive. تأكد من أن الملف متاح للعامة.")


def probe_duration_seconds(media_path: Path) -> float:
    """Get exact media duration in seconds using ffprobe."""
    cmd = [
        "ffprobe",
        "-v", "error",
        "-show_entries", "format=duration",
        "-of", "default=noprint_wrappers=1:nokey=1",
        str(media_path),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return max(1.0, float((res.stdout or "0").strip()))


def probe_audio_codec(media_path: Path) -> str:
    """Detect primary audio codec via ffprobe for instant MP3 stream-copy detection."""
    cmd = [
        "ffprobe",
        "-v", "error",
        "-select_streams", "a:0",
        "-show_entries", "stream=codec_name",
        "-of", "default=noprint_wrappers=1:nokey=1",
        str(media_path),
    ]
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, check=True)
        return (res.stdout or "").strip().lower()
    except Exception:
        return ""


def _measure_loudnorm_stats(
    input_path: Path,
    start_sec: Optional[float] = None,
    duration_sec: Optional[float] = None,
) -> Optional[dict]:
    """Measure integrated loudness in pass 1 for clean linear normalization without distortion."""
    cmd = ["ffmpeg", "-hide_banner"]
    if start_sec is not None and start_sec > 0:
        cmd.extend(["-ss", f"{start_sec:.3f}"])
    if duration_sec is not None and duration_sec > 0:
        cmd.extend(["-t", f"{duration_sec:.3f}"])
    cmd.extend([
        "-i", str(input_path),
        "-vn",
        "-af", "highpass=f=60,loudnorm=I=-16:TP=-1.5:LRA=11:print_format=json",
        "-f", "null", "-",
    ])
    proc = subprocess.run(cmd, capture_output=True, text=True)
    text = (proc.stderr or "") + "\n" + (proc.stdout or "")
    m = re.search(r"\{[^{}]*\"input_i\"[^{}]*\}", text, flags=re.DOTALL)
    if not m:
        return None
    try:
        return json.loads(m.group(0))
    except Exception:
        return None


def convert_to_studio_mp3(
    input_path: Path,
    output_path: Path,
    title: str,
    bitrate_kbps: int,
    quality_mode: str = "high",
    start_sec: Optional[float] = None,
    duration_sec: Optional[float] = None,
) -> Path:
    """Fast MP3 conversion: stream-copy existing MP3s except in small/studio modes; mono speech output otherwise."""
    mode = (quality_mode or "high").strip().lower()
    codec = probe_audio_codec(input_path)
    if (
        codec == "mp3"
        and mode not in ("studio", "small")
        and start_sec is None
        and duration_sec is None
        and input_path.stat().st_size <= MAX_MTPROTO_BYTES
    ):
        copy_cmd = [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "warning",
            "-i", str(input_path),
            "-vn", "-c:a", "copy", "-id3v2_version", "3",
            "-metadata", "artist=الشيخ أحمد الجوهري",
            "-metadata", f"title={title}",
            str(output_path),
        ]
        res = subprocess.run(copy_cmd, capture_output=True, text=True)
        if res.returncode == 0 and output_path.is_file() and output_path.stat().st_size >= 1024:
            print("[fast-path] Source is already MP3 -> copied without re-encoding.", flush=True)
            return output_path

    af_filter: Optional[str] = None
    sample_rate = "48000" if mode == "studio" else "44100"
    channels_args: List[str] = [] if mode == "studio" else ["-ac", "1"]
    comp_lvl = "5" if mode == "studio" else "7"

    if mode == "studio":
        stats = _measure_loudnorm_stats(input_path, start_sec=start_sec, duration_sec=duration_sec)
        if stats and all(k in stats for k in ("input_i", "input_lra", "input_tp", "input_thresh", "target_offset")):
            af_filter = (
                "highpass=f=60,"
                f"loudnorm=I=-16:TP=-1.5:LRA=11:"
                f"measured_I={stats['input_i']}:"
                f"measured_LRA={stats['input_lra']}:"
                f"measured_TP={stats['input_tp']}:"
                f"measured_thresh={stats['input_thresh']}:"
                f"offset={stats['target_offset']}:"
                "linear=true:print_format=summary"
            )

    cmd = ["ffmpeg", "-y", "-hide_banner", "-loglevel", "warning"]
    if start_sec is not None and start_sec > 0:
        cmd.extend(["-ss", f"{start_sec:.3f}"])
    if duration_sec is not None and duration_sec > 0:
        cmd.extend(["-t", f"{duration_sec:.3f}"])

    cmd.extend(["-i", str(input_path), "-vn", *channels_args, "-ar", sample_rate])
    if af_filter:
        cmd.extend(["-af", af_filter])
    cmd.extend([
        "-c:a", "libmp3lame",
        "-b:a", f"{bitrate_kbps}k",
        "-compression_level", comp_lvl,
        "-threads", "0",
        "-id3v2_version", "3",
        "-metadata", "artist=الشيخ أحمد الجوهري",
        "-metadata", f"title={title}",
        str(output_path),
    ])
    subprocess.run(cmd, check=True)
    if not output_path.is_file() or output_path.stat().st_size < 1024:
        raise RuntimeError("فشل تحويل الصوت إلى MP3")
    return output_path


def detect_silences(media_path: Path) -> List[float]:
    """Return midpoint timestamps (seconds) of silence gaps >= 1.2s."""
    cmd = [
        "ffmpeg", "-hide_banner", "-i", str(media_path),
        "-af", "silencedetect=noise=-32dB:d=1.2",
        "-f", "null", "-",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    output = (proc.stderr or "") + "\n" + (proc.stdout or "")

    silences: List[float] = []
    last_start: Optional[float] = None
    for line in output.splitlines():
        m_start = re.search(r"silence_start:\s*([0-9.]+)", line)
        if m_start:
            last_start = float(m_start.group(1))
            continue
        m_end = re.search(r"silence_end:\s*([0-9.]+)", line)
        if m_end and last_start is not None:
            silences.append((last_start + float(m_end.group(1))) / 2.0)
            last_start = None
    return silences


def pick_silence_split_point(
    target_sec: float,
    silence_points: List[float],
    window_sec: float = 90.0,
) -> float:
    """Pick the silence timestamp closest to target_sec within +/- window_sec, else target_sec."""
    candidates = [p for p in silence_points if abs(p - target_sec) <= window_sec]
    if not candidates:
        return target_sec
    return min(candidates, key=lambda p: abs(p - target_sec))


def split_mp3_if_needed(
    mp3_path: Path,
    duration_sec: float,
    bitrate_kbps: int,
    title: str,
    work_dir: Path,
) -> List[Tuple[Path, float]]:
    """Ensure every output MP3 stays <= 49 MB by splitting cleanly at detected silences."""
    size_bytes = mp3_path.stat().st_size
    if size_bytes <= MAX_TELEGRAM_BYTES:
        return [(mp3_path, duration_sec)]

    num_parts = max(2, int(math.ceil(size_bytes / (47.5 * 1024 * 1024))))
    silences = detect_silences(mp3_path)

    boundaries = [0.0]
    for idx in range(1, num_parts):
        ideal = (duration_sec * idx) / num_parts
        chosen = pick_silence_split_point(ideal, silences, window_sec=120.0)
        if chosen <= boundaries[-1] + 30.0 or chosen >= duration_sec - 30.0:
            chosen = ideal
        boundaries.append(chosen)
    boundaries.append(duration_sec)

    parts: List[Tuple[Path, float]] = []
    for i in range(len(boundaries) - 1):
        start_s = boundaries[i]
        seg_dur = boundaries[i + 1] - start_s
        part_title = f"{title} (الجزء {i + 1}/{num_parts})"
        part_path = work_dir / f"part_{i + 1}.mp3"
        cmd = [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "warning",
            "-ss", f"{start_s:.3f}", "-t", f"{seg_dur:.3f}",
            "-i", str(mp3_path),
            "-c:a", "copy",
            "-id3v2_version", "3",
            "-metadata", "artist=الشيخ أحمد الجوهري",
            "-metadata", f"title={part_title}",
            str(part_path),
        ]
        subprocess.run(cmd, check=True)
        parts.append((part_path, seg_dur))
    return parts


def prepare_sheikh_thumbnail(work_dir: Path) -> Optional[Path]:
    """Locate repo sheikh-avatar.jpg and resize to <=320x320 JPEG for Telegram audio thumbnail."""
    repo_root = Path(__file__).resolve().parents[2]
    candidates = [
        repo_root / "assets" / "images" / "sheikh-avatar.jpg",
        repo_root / "assets" / "images" / "icons" / "sheikh-notif-192.png",
    ]
    src = next((c for c in candidates if c.is_file()), None)
    if not src:
        return None

    try:
        from PIL import Image

        thumb_path = work_dir / "thumb.jpg"
        with Image.open(src) as im:
            im = im.convert("RGB")
            im.thumbnail((320, 320))
            im.save(thumb_path, format="JPEG", quality=85, optimize=True)
        return thumb_path if thumb_path.stat().st_size <= 200 * 1024 else None
    except Exception:
        return None


def telegram_post(bot_token: str, method: str, data: dict, files: Optional[dict] = None) -> dict:
    url = f"https://api.telegram.org/bot{bot_token}/{method}"
    resp = requests.post(url, data=data, files=files, timeout=(15, 300))
    try:
        return resp.json()
    except Exception:
        return {"ok": False, "description": resp.text[:250]}


def build_audio_caption(
    full_title: str,
    duration_sec: float,
    bitrate_kbps: int = 0,
    size_bytes: int = 0,
    file_id: str = "",
) -> str:
    """Format a clean, forwarding-ready Telegram HTML caption with zero technical jargon."""
    dur_str = format_duration_hms(duration_sec)
    safe_title = html.escape(full_title)
    return (
        f"🎙️ <b>{safe_title}</b>\n"
        f"👤 فضيلة الشيخ أحمد الجوهري\n"
        f"⏱️ المدة: <code>{dur_str}</code>"
    )


async def _fast_upload_mtproto(client: Any, file_path: Path, upload_name: str, workers: int = UPLOAD_WORKERS) -> Any:
    """Parallel 8-worker MTProto uploader with per-part retry and bounded memory."""
    from telethon.tl.functions.upload import SaveBigFilePartRequest
    from telethon.tl.types import InputFileBig

    file_size = file_path.stat().st_size
    if file_size <= 8 * 1024 * 1024:
        return await client.upload_file(file_path, file_name=upload_name)

    part_size = 524288  # 512 KB
    total_parts = math.ceil(file_size / part_size)
    mtproto_file_id = int.from_bytes(secrets.token_bytes(8), "big", signed=True)

    async def upload_part(idx: int, chunk: bytes) -> None:
        for attempt in range(3):
            try:
                await client(
                    SaveBigFilePartRequest(
                        file_id=mtproto_file_id,
                        file_part=idx,
                        file_total_parts=total_parts,
                        bytes=chunk,
                    )
                )
                return
            except Exception:
                if attempt == 2:
                    raise
                await asyncio.sleep(0.5 * (attempt + 1))

    pending: set[asyncio.Task] = set()
    with file_path.open("rb") as fh:
        for part_idx in range(total_parts):
            data = fh.read(part_size)
            task = asyncio.create_task(upload_part(part_idx, data))
            pending.add(task)
            if len(pending) >= workers:
                done, pending = await asyncio.wait(pending, return_when=asyncio.FIRST_COMPLETED)
                for d in done:
                    d.result()
    if pending:
        await asyncio.gather(*pending)

    return InputFileBig(id=mtproto_file_id, parts=total_parts, name=upload_name)


def resolve_recipient_username(bot_token: str, chat_id: str) -> Optional[str]:
    """Fetch recipient @username via Bot API getChat, falling back to known admins map."""
    cid = str(chat_id).strip()
    try:
        res = telegram_post(bot_token, "getChat", {"chat_id": cid})
        if res.get("ok"):
            uname = (res.get("result") or {}).get("username")
            if uname:
                return str(uname).lstrip("@").strip()
    except Exception:
        pass
    return KNOWN_USERNAMES.get(cid)


def _is_unstarted_tg_error(err_text: str) -> bool:
    low = (err_text or "").lower()
    markers = (
        "chat not found",
        "user is blocked",
        "user_is_blocked",
        "bot was blocked",
        "can't initiate conversation",
        "haven't started",
        "peer_id_invalid",
        "peeruser",
        "chatwriteforbidden",
        "inputuserdeactivated",
    )
    return any(m in low for m in markers)


def _tg_state_dir() -> Path:
    return Path(os.getenv("TG_STATE_DIR") or ".tg_state")


def _tg_flood_remaining() -> int:
    try:
        until = float((_tg_state_dir() / "flood.txt").read_text(encoding="utf-8").strip())
        return max(0, int(until - time.time()))
    except Exception:
        return 0


def _mark_tg_flood(seconds: int) -> None:
    try:
        state_dir = _tg_state_dir()
        state_dir.mkdir(parents=True, exist_ok=True)
        (state_dir / "flood.txt").write_text(str(time.time() + max(0, seconds) + 10), encoding="utf-8")
    except Exception:
        pass


class MtprotoBatchSender:
    """Reusable single-connection MTProto uploader for single files or multi-file folder batches."""

    def __init__(self, api_id: int, api_hash: str, bot_token: str, recipients: List[str]) -> None:
        self.api_id = api_id
        self.api_hash = api_hash
        self.bot_token = bot_token
        self.recipients = recipients
        self.client: Any = None
        self.resolved_pairs: List[Tuple[str, object]] = []
        self.retry_bot_api: List[str] = list(recipients)

    async def __aenter__(self) -> "MtprotoBatchSender":
        from telethon import TelegramClient
        from telethon.sessions import StringSession

        state_dir = _tg_state_dir()
        remaining = _tg_flood_remaining()
        if remaining > 0:
            raise RuntimeError(
                f"MTProto flood wait still active ({remaining}s remaining) - using Bot API instead"
            )

        session_str = (os.getenv("TG_SESSION") or "").strip()
        session_file = state_dir / "session.txt"
        if not session_str and session_file.is_file():
            try:
                session_str = session_file.read_text(encoding="utf-8").strip()
            except Exception:
                session_str = ""

        self.client = TelegramClient(StringSession(session_str), self.api_id, self.api_hash)
        try:
            await self.client.start(bot_token=self.bot_token)
        except Exception as exc:
            wait_secs = 0
            try:
                from telethon.errors import FloodWaitError

                if isinstance(exc, FloodWaitError):
                    wait_secs = int(getattr(exc, "seconds", 0) or 0)
            except Exception:
                wait_secs = 0
            if wait_secs > 0:
                _mark_tg_flood(wait_secs)
            try:
                await self.client.disconnect()
            except Exception:
                pass
            self.client = None
            raise

        try:
            saved = self.client.session.save()
            if saved:
                state_dir.mkdir(parents=True, exist_ok=True)
                session_file.write_text(saved, encoding="utf-8")
            flood_file = state_dir / "flood.txt"
            if flood_file.is_file():
                flood_file.unlink(missing_ok=True)
        except Exception:
            pass

        self.resolved_pairs = []
        self.retry_bot_api = []
        for cid in self.recipients:
            entity = None
            uname = resolve_recipient_username(self.bot_token, cid)
            candidates: List[object] = []
            if uname:
                candidates.append(uname)
            try:
                candidates.append(int(cid))
            except ValueError:
                pass
            for cand in candidates:
                try:
                    entity = await self.client.get_input_entity(cand)
                    break
                except Exception:
                    entity = None
            if entity is not None:
                self.resolved_pairs.append((cid, entity))
            else:
                self.retry_bot_api.append(cid)
        return self

    async def __aexit__(self, exc_type, exc, tb) -> None:
        if self.client is not None:
            await self.client.disconnect()
            self.client = None

    async def send_file(
        self,
        mp3_path: Path,
        duration_sec: float,
        base_title: str,
        file_id: str,
        bitrate_kbps: int,
        thumb_path: Optional[Path],
    ) -> Tuple[List[str], List[str], List[str]]:
        from telethon import Button
        from telethon.tl.types import DocumentAttributeAudio

        if not self.resolved_pairs:
            return [], list(self.recipients), []

        caption = build_audio_caption(base_title, duration_sec, bitrate_kbps, mp3_path.stat().st_size, file_id)
        edit_buttons = [
            [Button.inline("✏️ تعديل الاسم والوصف", data=f"ed:{max(1, int(round(duration_sec)))}".encode("utf-8"))]
        ]
        attrs = [
            DocumentAttributeAudio(
                duration=max(1, int(round(duration_sec))),
                title=base_title[:120],
                performer="الشيخ أحمد الجوهري",
            )
        ]
        thumb_arg = str(thumb_path) if (thumb_path and thumb_path.is_file()) else None

        delivered: List[str] = []
        retry_bot_api = list(self.retry_bot_api)
        unstarted: List[str] = []
        cached_media = None

        for cid, entity in self.resolved_pairs:
            try:
                if cached_media is None:
                    file_handle = str(mp3_path)
                    try:
                        file_handle = await _fast_upload_mtproto(self.client, mp3_path, f"{base_title[:80]}.mp3")
                    except Exception as fast_exc:
                        print(f"[warn] Parallel upload fallback: {fast_exc}", flush=True)
                        file_handle = str(mp3_path)
                    sent_msg = await self.client.send_file(
                        entity,
                        file=file_handle,
                        caption=caption,
                        parse_mode="html",
                        thumb=thumb_arg,
                        supports_streaming=True,
                        attributes=attrs,
                        buttons=edit_buttons,
                    )
                    cached_media = sent_msg.media
                else:
                    await self.client.send_file(
                        entity,
                        file=cached_media,
                        caption=caption,
                        parse_mode="html",
                        buttons=edit_buttons,
                    )
                delivered.append(cid)
            except Exception as exc:
                err_s = str(exc)
                print(f"[warn] MTProto send skipped/failed for {cid}: {err_s}", flush=True)
                if _is_unstarted_tg_error(err_s):
                    unstarted.append(cid)
                else:
                    retry_bot_api.append(cid)

        return delivered, retry_bot_api, unstarted


def send_mp3_to_recipients(
    bot_token: str,
    recipients: List[str],
    mp3_parts: List[Tuple[Path, float]],
    base_title: str,
    file_id: str,
    bitrate_kbps: int,
    thumb_path: Optional[Path],
) -> Tuple[List[str], List[str]]:
    """Upload each MP3 part once via Bot API; return (delivered, unstarted)."""
    total_parts = len(mp3_parts)
    delivered_set: set[str] = set()
    unstarted_set: set[str] = set()

    for idx, (part_path, seg_dur) in enumerate(mp3_parts, start=1):
        part_suffix = f" (الجزء {idx}/{total_parts})" if total_parts > 1 else ""
        full_title = f"{base_title}{part_suffix}"
        caption = build_audio_caption(full_title, seg_dur, bitrate_kbps, part_path.stat().st_size, file_id)

        cached_tg_file_id: Optional[str] = None
        for chat_id in recipients:
            if chat_id in unstarted_set:
                continue
            common_data = {
                "chat_id": chat_id,
                "caption": caption,
                "parse_mode": "HTML",
                "title": full_title[:120],
                "performer": "الشيخ أحمد الجوهري",
                "duration": str(max(1, int(round(seg_dur)))),
                "reply_markup": json.dumps(build_edit_keyboard_bot_api(seg_dur), ensure_ascii=False),
            }

            if cached_tg_file_id:
                res = telegram_post(bot_token, "sendAudio", {**common_data, "audio": cached_tg_file_id})
            else:
                files_payload = {
                    "audio": (
                        f"lesson_{file_id}{f'_p{idx}' if total_parts > 1 else ''}.mp3",
                        part_path.open("rb"),
                        "audio/mpeg",
                    )
                }
                if thumb_path and thumb_path.is_file():
                    files_payload["thumbnail"] = ("thumb.jpg", thumb_path.open("rb"), "image/jpeg")
                try:
                    res = telegram_post(bot_token, "sendAudio", common_data, files=files_payload)
                finally:
                    for fp in files_payload.values():
                        fp[1].close()

                if res.get("ok"):
                    audio_obj = res.get("result", {}).get("audio") or res.get("result", {}).get("document") or {}
                    cached_tg_file_id = audio_obj.get("file_id")

            if res.get("ok"):
                delivered_set.add(chat_id)
            else:
                desc = str(res.get("description") or "")
                if _is_unstarted_tg_error(desc):
                    unstarted_set.add(chat_id)
                else:
                    raise RuntimeError(f"Telegram sendAudio failed for {chat_id}: {desc}")

    return list(delivered_set), list(unstarted_set)


def update_status_messages(bot_token: str, status_msgs: Dict[str, int], text: str) -> None:
    for cid, mid in status_msgs.items():
        try:
            telegram_post(
                bot_token,
                "editMessageText",
                {"chat_id": str(cid), "message_id": int(mid), "text": text, "parse_mode": "HTML"},
            )
        except Exception:
            pass


def cleanup_status_messages(bot_token: str, status_msgs: Dict[str, int]) -> None:
    for cid, mid in status_msgs.items():
        try:
            telegram_post(bot_token, "deleteMessage", {"chat_id": str(cid), "message_id": int(mid)})
        except Exception:
            pass


def notify_callback(callback_url: str, callback_secret: str, payload: dict) -> None:
    if not callback_url or not callback_secret:
        return
    try:
        requests.post(
            callback_url,
            headers={"Authorization": f"Bearer {callback_secret}", "Content-Type": "application/json"},
            json=payload,
            timeout=15,
        )
    except Exception as exc:
        print(f"[warn] Callback failed: {exc}", flush=True)


def run_self_tests() -> None:
    assert extract_drive_id("https://drive.google.com/file/d/1AbCdEfGhIjKlMnOpQr/view?usp=sharing") == "1AbCdEfGhIjKlMnOpQr"
    assert extract_drive_id("https://drive.google.com/drive/folders/1FolderIdSample12345") == "1FolderIdSample12345"
    assert extract_drive_id("https://drive.google.com/open?id=1OpenIdSample12345") == "1OpenIdSample12345"
    assert clean_recording_title("abc-defg-hij (2026-12-01 07:05 GMT+2).mp4") == "تسجيل درس — 2026-12-01 (07:05)"
    assert clean_recording_title("kkp-javg-xbh (2026-11-23 20:00 GMT)") == "تسجيل درس — 2026-11-23 (20:00)"
    assert clean_recording_title("فتح الباري - المجلس 45.mp4") == "فتح الباري - المجلس 45"
    assert calculate_target_bitrate_kbps(45 * 60, "high", mtproto_enabled=False) == 128
    assert calculate_target_bitrate_kbps(90 * 60, "high", mtproto_enabled=False) == 71
    assert calculate_target_bitrate_kbps(180 * 60, "high", mtproto_enabled=True) == 128
    assert calculate_target_bitrate_kbps(180 * 60, "studio", mtproto_enabled=True) == 192
    assert calculate_target_bitrate_kbps(90 * 60, "compact", mtproto_enabled=True) == 64
    assert calculate_target_bitrate_kbps(80 * 60, "small", mtproto_enabled=True) == 32
    assert pick_silence_split_point(1800.0, [1750.5, 1812.2, 2200.0], window_sec=90.0) == 1812.2
    assert pick_silence_split_point(1800.0, [1200.0, 2400.0], window_sec=90.0) == 1800.0
    assert format_duration_hms(3665) == "01:01:05"
    assert _is_unstarted_tg_error("Bad Request: chat not found") is True
    assert _is_unstarted_tg_error("Connection reset by peer") is False
    cap = build_audio_caption("فتح الباري - المجلس 45", 3665, 128, 50_000_000, "file123")
    assert "kbps" not in cap and "MB" not in cap and "drive.google.com" not in cap
    assert build_edit_keyboard_bot_api(3665)["inline_keyboard"][0][0]["callback_data"] == "ed:3665"
    assert _parse_arabic_time_minutes("7:00 – 8:00 صباحاً") == 420
    assert _parse_arabic_time_minutes("8:30 مساءً") == 20 * 60 + 30
    assert filter_recipients_for_profile(["1001", "1002"], "test") == ["1001", "1002"]
    assert filter_recipients_for_profile([], "prod") == ([SUPERVISOR_FALLBACK_CHAT_ID] if SUPERVISOR_FALLBACK_CHAT_ID else [])
    assert extract_content_disposition_filename({"Content-Disposition": 'attachment; filename="test (1).mp4"'}) == "test (1).mp4"

    # Embedded Drive HTML parser tests (no extension Meet video + subfolder + exclude chat/docs)
    sample_html = (
        '<div id="entry-1vMqYMlb61tB93iegzZdgT_Bh9t-aJZ18"><a href="https://drive.google.com/file/d/1vMqYMlb61tB93iegzZdgT_Bh9t-aJZ18/view">'
        '<img src="x" alt="Video"/></a><div class="flip-entry-title">kkp-javg-xbh (2026-11-23 20:00 GMT)</div></div>'
        '<div id="entry-1GrMQTXIBqXMm-9-c9DFhLqdVXtK3YMID"><a href="https://drive.google.com/file/d/1GrMQTXIBqXMm-9-c9DFhLqdVXtK3YMID/view">'
        '</a><div class="flip-entry-title">kkp-javg-xbh (2026-11-23 20:00 GMT) - نص المحادثة</div></div>'
        '<div id="entry-1E2_X8WeYUh8jKOiu1HjQmLgu_vF2Bk2bv3QBWytqIQQ"><a href="https://docs.google.com/document/d/1E2_X8WeYUh8jKOiu1HjQmLgu_vF2Bk2bv3QBWytqIQQ/edit">'
        '</a><div class="flip-entry-title">ملاحظات من Gemini</div></div>'
        '<div id="entry-1b6cPFyg8H2ZEvfFefVN-MwoaqyvfG0r9"><a href="https://drive.google.com/drive/folders/1b6cPFyg8H2ZEvfFefVN-MwoaqyvfG0r9">'
        '<div aria-label="Folder" class="drive-sprite-folder"></div></a><div class="flip-entry-title">sub-folder</div></div>'
    )
    f_parsed, d_parsed = parse_embedded_folder_html(sample_html)
    assert [x["id"] for x in f_parsed] == ["1vMqYMlb61tB93iegzZdgT_Bh9t-aJZ18"], f_parsed
    assert [x["id"] for x in d_parsed] == ["1b6cPFyg8H2ZEvfFefVN-MwoaqyvfG0r9"], d_parsed
    print("All self-tests passed!")


def resolve_runtime_credentials(bot_profile: str) -> Tuple[str, str]:
    """Select Telegram token & callback secret strictly isolated by bot_profile ('prod' vs 'test')."""
    prof = (bot_profile or "prod").strip().lower()
    if prof == "test":
        tok = (os.getenv("DRIVE_MEET_TEST_BOT_TOKEN") or "").strip()
        cb_secret = (
            os.getenv("DRIVE_MEET_TEST_CALLBACK_SECRET")
            or os.getenv("DRIVE_MEET_CALLBACK_SECRET")
            or ""
        ).strip()
        if not tok:
            raise SystemExit("Missing DRIVE_MEET_TEST_BOT_TOKEN for bot_profile=test")
        return tok, cb_secret
    tok = (os.getenv("DRIVE_MEET_BOT_TOKEN") or os.getenv("TELEGRAM_BOT_TOKEN") or "").strip()
    cb_secret = (os.getenv("DRIVE_MEET_CALLBACK_SECRET") or "").strip()
    return tok, cb_secret


def filter_recipients_for_profile(recipients: List[str], bot_profile: str) -> List[str]:
    """Hard safety guard: never deliver to the Sheikh chat ID when bot_profile == 'test'."""
    prof = (bot_profile or "prod").strip().lower()
    cleaned = [str(r).strip() for r in recipients if str(r).strip()]
    if prof == "test" and SHEIKH_CHAT_ID:
        cleaned = [r for r in cleaned if r != SHEIKH_CHAT_ID]
    return cleaned or ([SUPERVISOR_FALLBACK_CHAT_ID] if SUPERVISOR_FALLBACK_CHAT_ID else [])


def _download_item_worker(
    item: Dict[str, str],
    work_dir: Path,
    drive_api_key: str,
) -> Tuple[Path, str]:
    fid = item["id"]
    raw_name = (item.get("name") or "").strip()
    raw_path = work_dir / f"source_{fid}.bin"
    detected_names: List[str] = []
    download_public_drive_file(fid, raw_path, api_key=drive_api_key, resolved_name_out=detected_names)
    if (not raw_name or raw_name == f"Drive_{fid}") and detected_names:
        raw_name = detected_names[-1]
    elif (not raw_name or raw_name == f"Drive_{fid}"):
        fetched = fetch_drive_filename(fid, api_key=drive_api_key)
        if fetched:
            raw_name = fetched
    return raw_path, raw_name


async def process_batch_async(
    items: List[Dict[str, str]],
    quality_mode: str,
    bot_token: str,
    callback_secret: str,
    callback_url: str,
    drive_api_key: str,
    tg_api_id: int,
    tg_api_hash: str,
    recipients: List[str],
    status_msgs: Dict[str, int],
) -> Tuple[int, List[Tuple[str, str]]]:
    """Download-prefetch, encode, and upload a batch of Drive files in ascending order."""
    mtproto_enabled = bool(tg_api_id > 0 and tg_api_hash)
    work_dir = Path(tempfile.mkdtemp(prefix="algohari_meet_"))
    thumb_path = prepare_sheikh_thumbnail(work_dir)
    is_multi = len(items) > 1
    succeeded = 0
    failures: List[Tuple[str, str]] = []
    all_unstarted: set[str] = set()
    t0 = time.monotonic()

    try:
        sender_ctx: Optional[MtprotoBatchSender] = None
        if mtproto_enabled:
            candidate = MtprotoBatchSender(tg_api_id, tg_api_hash, bot_token, recipients)
            try:
                await candidate.__aenter__()
                sender_ctx = candidate
            except Exception as mt_start_exc:
                print(
                    f"[warn] MTProto session unavailable, using Bot API for this run: {mt_start_exc}",
                    flush=True,
                )
                try:
                    await candidate.__aexit__(None, None, None)
                except Exception:
                    pass
                sender_ctx = None

        try:
            with ThreadPoolExecutor(max_workers=2) as dl_pool:
                futures: List[Future] = [
                    dl_pool.submit(_download_item_worker, item, work_dir, drive_api_key)
                    for item in items[:2]
                ]

                for idx, item in enumerate(items):
                    fid = item["id"]
                    hint_name = (item.get("name") or "").strip() or fid
                    if is_multi and status_msgs:
                        update_status_messages(
                            bot_token,
                            status_msgs,
                            f"⏳ ({idx + 1}/{len(items)}) جاري سحب وتحويل: <b>{html.escape(hint_name)}</b>...",
                        )

                    # Schedule next prefetch cleanly so download overlaps with current encode/upload
                    next_to_submit = idx + 2
                    if next_to_submit < len(items):
                        futures.append(dl_pool.submit(_download_item_worker, items[next_to_submit], work_dir, drive_api_key))

                    raw_path: Optional[Path] = None
                    mp3_path = work_dir / f"master_{idx}.mp3"
                    try:
                        raw_path, raw_file_name = await asyncio.to_thread(futures[idx].result)
                        title = clean_recording_title(raw_file_name, fid)
                        title = resolve_schedule_title_if_generic(raw_file_name, title)
                        duration_sec = probe_duration_seconds(raw_path)
                        bitrate_kbps = calculate_target_bitrate_kbps(
                            duration_sec, quality_mode, mtproto_enabled=bool(sender_ctx is not None)
                        )
                        print(
                            f"[{idx + 1}/{len(items)}] {fid} | dur={duration_sec:.1f}s | {bitrate_kbps}k -> encoding...",
                            flush=True,
                        )
                        convert_to_studio_mp3(
                            raw_path, mp3_path, title=title, bitrate_kbps=bitrate_kbps, quality_mode=quality_mode
                        )
                        raw_path.unlink(missing_ok=True)
                        raw_path = None

                        parts_count = 1
                        delivered: List[str] = []
                        retry_bot_api: List[str] = list(recipients)

                        if sender_ctx is not None and mp3_path.stat().st_size <= MAX_MTPROTO_BYTES:
                            try:
                                delivered, retry_bot_api, unstarted = await sender_ctx.send_file(
                                    mp3_path, duration_sec, title, fid, bitrate_kbps, thumb_path
                                )
                                all_unstarted.update(unstarted)
                            except Exception as mt_exc:
                                print(f"[warn] MTProto upload failed, fallback Bot API: {mt_exc}", flush=True)
                                delivered = []
                                retry_bot_api = list(recipients)

                        if retry_bot_api:
                            mp3_parts = split_mp3_if_needed(mp3_path, duration_sec, bitrate_kbps, title, work_dir)
                            parts_count = max(parts_count, len(mp3_parts))
                            bot_del, bot_uns = send_mp3_to_recipients(
                                bot_token, retry_bot_api, mp3_parts, title, fid, bitrate_kbps, thumb_path
                            )
                            for cid in bot_del:
                                if cid not in delivered:
                                    delivered.append(cid)
                            all_unstarted.update(bot_uns)
                            for p_path, _ in mp3_parts:
                                if p_path != mp3_path:
                                    p_path.unlink(missing_ok=True)

                        if not delivered:
                            raise RuntimeError(f"لم يضغط أي مستلم على /start: {', '.join(all_unstarted or recipients)}")

                        succeeded += 1
                        notify_callback(
                            callback_url,
                            callback_secret,
                            {
                                "file_id": fid,
                                "file_name": raw_file_name or title,
                                "status": "done",
                                "parts_count": parts_count,
                                "duration_seconds": int(round(duration_sec)),
                            },
                        )
                    except Exception as exc:
                        err_s = str(exc)
                        failures.append((hint_name, err_s))
                        print(f"[error] {fid} ({hint_name}): {err_s}", file=sys.stderr, flush=True)
                        notify_callback(
                            callback_url,
                            callback_secret,
                            {"file_id": fid, "file_name": hint_name, "status": "failed", "error": err_s[:400]},
                        )
                        if not is_multi:
                            raise
                    finally:
                        if raw_path is not None:
                            raw_path.unlink(missing_ok=True)
                        mp3_path.unlink(missing_ok=True)
        finally:
            if sender_ctx is not None:
                await sender_ctx.__aexit__(None, None, None)

        cleanup_status_messages(bot_token, status_msgs)

        elapsed = int(time.monotonic() - t0)
        mins, secs = divmod(elapsed, 60)
        if is_multi and recipients:
            target = recipients[-1]
            summary = (
                f"✅ <b>اكتمل تحميل وإرسال ملفات المجلد</b>\n"
                f"• <b>الناجح:</b> {succeeded} من {len(items)}\n"
                f"• <b>الزمن الإجمالي:</b> {mins} دقيقة و{secs} ثانية"
            )
            if failures:
                err_lines = "\n".join(f"  - {html.escape(n)}: <code>{html.escape(e[:120])}</code>" for n, e in failures[:5])
                summary += f"\n\n⚠️ <b>تعذر ({len(failures)}):</b>\n{err_lines}"
            telegram_post(bot_token, "sendMessage", {"chat_id": target, "parse_mode": "HTML", "text": summary})
        elif all_unstarted and succeeded:
            note_target = recipients[-1]
            has_sheikh = bool(SHEIKH_CHAT_ID) and SHEIKH_CHAT_ID in all_unstarted
            note_text = (
                "ℹ️ تم تجهيز الصوتية لك بنجاح، ولن تصل لحساب فضيلة الشيخ إلا بعد أن يفتح البوت ويضغط <b>بدء (/start)</b>."
                if has_sheikh
                else "ℹ️ تم إرسال الصوتية بنجاح، مع تعذر الإرسال لأحد المستلمين لعدم تفعيل البوت لديه بعد."
            )
            telegram_post(bot_token, "sendMessage", {"chat_id": note_target, "parse_mode": "HTML", "text": note_text})

        return succeeded, failures
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def _humanize_error(msg: str) -> str:
    """Translate raw Telegram/HTTP errors into a clear Arabic hint."""
    raw = str(msg or "")
    low = raw.lower()
    m = re.search(r"(?:wait of|flood wait of)\s+(\d+)\s+seconds", low)
    if "flood" in low or m:
        mins = max(1, round(int(m.group(1)) / 60)) if m else 0
        suffix = f" (~{mins} دقيقة)" if mins else ""
        return (
            "تلجرام طلب الانتظار قليلاً بسبب ضغط على الخدمة"
            f"{suffix}. النظام تحوّل تلقائياً للإرسال العادي؛ أعد المحاولة بعد قليل."
        )
    if "request entity too large" in low or "(413)" in low or "too large" in low:
        return "حجم الصوتية أكبر من الحد المسموح؛ سيتم تقسيمها تلقائياً في المحاولة القادمة."
    if "chat not found" in low or "user not found" in low or "bot was blocked" in low:
        return "تعذر الوصول للمستلم: تأكد أن الحساب فتح البوت وضغط /start."
    if "لم يضغط أي مستلم" in raw:
        return raw
    return raw[:400]


def main() -> int:
    parser = argparse.ArgumentParser(description="Drive Meet Video / Folder -> Studio MP3 -> Telegram")
    parser.add_argument("--file-id", default=os.getenv("INPUT_FILE_ID", ""))
    parser.add_argument("--file-name", default=os.getenv("INPUT_FILE_NAME", ""))
    parser.add_argument("--folder-id", default=os.getenv("INPUT_FOLDER_ID", ""))
    parser.add_argument("--batch-files", default=os.getenv("INPUT_BATCH_FILES", ""))
    parser.add_argument("--quality", default=os.getenv("INPUT_QUALITY_MODE", "high"))
    parser.add_argument("--recipients", default=os.getenv("INPUT_RECIPIENTS", ""))
    parser.add_argument("--status-msgs", default=os.getenv("INPUT_STATUS_MSGS", "{}"))
    parser.add_argument("--callback-url", default=os.getenv("INPUT_CALLBACK_URL", ""))
    parser.add_argument("--bot-profile", default=os.getenv("INPUT_BOT_PROFILE", "prod"))
    parser.add_argument("--list-folder", default="", help="Debug: list recursive media items in public Drive folder")
    parser.add_argument("--test-self", action="store_true", help="Run built-in unit self-tests")
    args = parser.parse_args()

    if args.test_self:
        run_self_tests()
        return 0

    if args.list_folder:
        fid = extract_drive_id(args.list_folder) or args.list_folder.strip()
        listed = list_public_drive_folder_recursive(fid, api_key=(os.getenv("GOOGLE_DRIVE_API_KEY") or "").strip())
        print(f"Found {len(listed)} media files in {fid}:")
        for i, it in enumerate(listed, 1):
            print(f"  {i:2d}. {it['id']} | {it.get('mimeType','')} | {it['name']}")
        return 0

    bot_profile = (args.bot_profile or "prod").strip().lower()
    bot_token, callback_secret = resolve_runtime_credentials(bot_profile)
    drive_api_key = (os.getenv("GOOGLE_DRIVE_API_KEY") or "").strip()
    tg_api_id_raw = (os.getenv("TG_API_ID") or "").strip()
    tg_api_hash = (os.getenv("TG_API_HASH") or "").strip()
    tg_api_id = int(tg_api_id_raw) if tg_api_id_raw.isdigit() else 0

    if not bot_token:
        raise SystemExit("Missing DRIVE_MEET_BOT_TOKEN")

    recipients = filter_recipients_for_profile(args.recipients.split(","), bot_profile)
    try:
        status_msgs = json.loads(args.status_msgs or "{}")
        if not isinstance(status_msgs, dict):
            status_msgs = {}
    except Exception:
        status_msgs = {}

    items: List[Dict[str, str]] = []
    if (args.batch_files or "").strip():
        parsed = json.loads(args.batch_files)
        if isinstance(parsed, list):
            for entry in parsed:
                if isinstance(entry, dict) and entry.get("id"):
                    eid = extract_drive_id(str(entry["id"])) or str(entry["id"]).strip()
                    items.append({"id": eid, "name": str(entry.get("name") or "")})
    elif (args.folder_id or "").strip():
        fid_folder = extract_drive_id(args.folder_id) or args.folder_id.strip()
        items = list_public_drive_folder_recursive(fid_folder, api_key=drive_api_key)
    else:
        fid = extract_drive_id(args.file_id) or args.file_id.strip()
        if not fid:
            raise SystemExit("Missing --file-id / --folder-id / --batch-files")
        items = [{"id": fid, "name": (args.file_name or "").strip()}]

    if not items:
        raise SystemExit("No downloadable media items found.")

    try:
        succeeded, _ = asyncio.run(
            process_batch_async(
                items=items,
                quality_mode=args.quality,
                bot_token=bot_token,
                callback_secret=callback_secret,
                callback_url=args.callback_url,
                drive_api_key=drive_api_key,
                tg_api_id=tg_api_id,
                tg_api_hash=tg_api_hash,
                recipients=recipients,
                status_msgs=status_msgs,
            )
        )
        return 0 if succeeded > 0 else 1
    except Exception as exc:
        err_msg = str(exc)
        cleanup_status_messages(bot_token, status_msgs)
        notify_target = recipients[-1] if recipients else SUPERVISOR_FALLBACK_CHAT_ID
        telegram_post(
            bot_token,
            "sendMessage",
            {
                "chat_id": notify_target,
                "parse_mode": "HTML",
                "text": (
                    f"❌ <b>فشل تحويل تسجيل Google Drive</b>\n"
                    f"📁 الملف: <code>{html.escape(args.file_name or args.file_id or args.folder_id)}</code>\n"
                    f"⚠️ السبب: <code>{html.escape(_humanize_error(err_msg))}</code>"
                ),
            },
        )
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
