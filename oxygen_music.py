#!/usr/bin/env python3
import os
import sys
import re
import json
import time
import html
import uuid
import random
import hashlib
import secrets
import shutil
from urllib.parse import urlencode, quote
import glob
import math
import signal
import tarfile
import zipfile
import base64
import sqlite3
import subprocess
import threading
import warnings
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from io import BytesIO
from collections import deque

IS_WINDOWS = sys.platform == "win32"

# Suppress stderr on POSIX terminals while keeping PyInstaller --noconsole stdio valid
if IS_WINDOWS:
    if sys.stdout is None:
        sys.stdout = open(os.devnull, "w", encoding="utf-8", errors="ignore")
    if sys.stderr is None:
        sys.stderr = open(os.devnull, "w", encoding="utf-8", errors="ignore")
else:
    try:
        null_fd = os.open(os.devnull, os.O_RDWR)
        os.dup2(null_fd, 2)
    except Exception:
        pass

if getattr(sys, "frozen", False):
    for _bdir in (getattr(sys, "_MEIPASS", ""), os.path.dirname(os.path.abspath(sys.executable))):
        if _bdir and os.path.isdir(_bdir):
            if _bdir not in sys.path:
                sys.path.insert(0, _bdir)
            os.environ["PATH"] = _bdir + os.pathsep + os.environ.get("PATH", "")

def _subproc_run_kwargs() -> dict:
    if IS_WINDOWS:
        return {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000)}
    return {}

def _subproc_popen_kwargs() -> dict:
    if IS_WINDOWS:
        return {"creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000)}
    return {"start_new_session": True}

def _kill_proc(proc) -> None:
    if not proc:
        return
    try:
        if not IS_WINDOWS and hasattr(os, "killpg") and hasattr(os, "getpgid"):
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        else:
            proc.kill()
    except Exception:
        try:
            proc.terminate()
        except Exception:
            pass

warnings.filterwarnings("ignore")

import numpy as np
from scipy.io import wavfile
import requests

try:
    _SCRATCH_DIR = str(Path(__file__).resolve().parent)
    if _SCRATCH_DIR not in sys.path:
        sys.path.insert(0, _SCRATCH_DIR)
    import oxygencloud_server
    HAS_CLOUD = True
except Exception:
    oxygencloud_server = None
    HAS_CLOUD = False

from PyQt6.QtCore import (
    Qt, QUrl, QTimer, QThread, pyqtSignal, pyqtProperty, pyqtClassInfo, pyqtSlot, QRectF, QPointF, QPropertyAnimation, QEasingCurve,
    QVariantAnimation, QObject, QThreadPool, QRunnable, QSize, QRect, QPoint, QEvent
)
from PyQt6.QtGui import (
    QColor, QPainter, QBrush, QPen, QLinearGradient, QRadialGradient, 
    QFont, QFontMetrics, QPainterPath, QIcon, QShortcut, QKeySequence, QPixmap, QAction, QImage,
    QCursor, QConicalGradient
)
from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QPushButton, QLabel, QSlider, QListWidget, QListWidgetItem,
    QLineEdit, QFileDialog, QSplitter, QMessageBox, QFrame,
    QStackedWidget, QAbstractButton, QSystemTrayIcon, QMenu, QInputDialog, QDialog,
    QTabWidget, QCheckBox, QComboBox, QFontComboBox, QColorDialog, QStyledItemDelegate, QStyle, QListView,
    QAbstractItemView, QTableWidget, QTableWidgetItem, QHeaderView, QScrollArea, QScrollBar, QSizePolicy, QGridLayout,
    QGraphicsOpacityEffect, QStylePainter, QStyleOptionButton, QSpacerItem, QLayout, QTextEdit, QProgressBar
)
from PyQt6.QtMultimedia import QMediaPlayer, QAudioOutput, QVideoSink
try:
    from PyQt6.QtMultimedia import QAudioBufferOutput, QAudioFormat
    HAS_AUDIO_BUFFER = True
except ImportError:
    QAudioBufferOutput = None
    QAudioFormat = None
    HAS_AUDIO_BUFFER = False

# MPRIS D-Bus Linux Desktop Integration (exact D-Bus types via dbus-python + Qt's GLib dispatcher)
try:
    import dbus
    import dbus.service
    from dbus.mainloop.glib import DBusGMainLoop
    DBusGMainLoop(set_as_default=True)
    HAS_DBUS = True
except Exception:
    HAS_DBUS = False

# -------------------------------------------------------------------------
# STORAGE & DATABASE INITIALIZATION
# -------------------------------------------------------------------------
APP_DIR = Path.home() / ".local" / "share" / "oxygenmusic"
APP_DIR.mkdir(parents=True, exist_ok=True)
DB_PATH = APP_DIR / "library.db"

# -------------------------------------------------------------------------
# USER SETTINGS (themes, visualizer, equalizer, layout) - saved as JSON
# -------------------------------------------------------------------------
SETTINGS_PATH = APP_DIR / "settings.json"
EQ_CACHE_DIR = APP_DIR / "eq_cache"
COVER_DIR = APP_DIR / "covers"
STREAM_CACHE_DIR = APP_DIR / "stream_cache"
UPDATE_CACHE_DIR = APP_DIR / "updates"
MPRIS_ART_DIR = APP_DIR / "mpris_art"
MPRIS_ART_DIR.mkdir(parents=True, exist_ok=True)

APP_VERSION = "3.0.17"
GITHUB_REPO = "GODDark10251/OxygenMusic"


def _parse_semver(ver: str) -> tuple[int, ...]:
    nums = [int(x) for x in re.findall(r"\d+", str(ver or ""))[:4]]
    return tuple(nums) if nums else (0,)


def _is_newer_version(remote_ver: str, local_ver: str = APP_VERSION) -> bool:
    rt = _parse_semver(remote_ver)
    lt = _parse_semver(local_ver)
    mlen = max(len(rt), len(lt))
    return (rt + (0,) * (mlen - len(rt))) > (lt + (0,) * (mlen - len(lt)))

EQ_BANDS = [31, 62, 125, 250, 500, 1000, 2000, 4000, 8000, 16000]
EQ_BAND_LABELS = ["31", "62", "125", "250", "500", "1k", "2k", "4k", "8k", "16k"]
EQ_PRESETS = {
    "Flat":         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    "Bass Boost":   [6, 5, 4, 2, 0, 0, 0, 0, 0, 0],
    "Phonk / 808":  [7, 6, 4, 1, -1, 0, 2, 3, 2, 1],
    "Late Night":   [3, 2, 1, 0, 0, 1, 1, 0, -2, -3],
    "Treble Boost": [0, 0, 0, 0, 0, 1, 2, 4, 5, 6],
    "Vocal":        [-2, -2, -1, 1, 3, 4, 3, 1, 0, -1],
    "Rock":         [4, 3, 2, -1, -2, -1, 2, 3, 4, 4],
    "Pop":          [-1, 1, 3, 4, 3, 0, -1, -1, 1, 2],
    "Electronic":   [5, 4, 1, 0, -2, 2, 1, 2, 4, 5],
    "Acoustic":     [3, 3, 2, 1, 2, 2, 3, 3, 2, 1],
}
ACCENT_PRESETS = [("Peach", "#f2b872"), ("Crimson", "#eb0029"), ("Rose", "#ff2d78"), ("Amber", "#ff9f0a"), ("Emerald", "#16c47f"),
                  ("Ocean", "#0a84ff"), ("Violet", "#8e5cff")]
DEFAULT_FONT = "Google Sans"

DEFAULT_SETTINGS = {
    "dark": True,
    "accent": "#f2b872",
    "font": "",                    # "" = default
    "animated_backdrop": True,     # legacy (replaced by glass_fx)
    "glass_fx": "full",            # full (60 fps) / balanced (30 fps) / off
    "settings_version": 9,
    "bg_video": False,             # disabled: song-synced backdrop replaces background video
    "bg_video_file": "",
    "bg_dim": 62,
    "bg_video_offset": 0,
    "show_center_cover": True,     # album cover in the middle of the visualizer
    "dot_cursor": True,            # 6-state Material 3 Pixel Cursor System (Pointer, Squircle Halo, Playhead, Grip, I-Beam, Arc)
    "liquid_glass_mouse": False,   # legacy key kept disabled (click ripple glow removed in v2.9.2)
    "viz_style": "aurora",         # aurora / wave / peaks / bars / dots
    "viz_color": "sync",           # sync / accent / rainbow / mono
    "viz_gain": 1.0,
    "eq_on": False,
    "eq_gains": [0] * 10,
    "eq_preset": "Flat",
    "ai_enhance": False,           # adaptive AI audio mastering & vocal/air enhancement
    "ai_profile": "studio",        # studio / vocal / bass / hires
    "ai_strength": 0.72,           # 0.25 .. 1.0 AI mastering intensity
    "assistant_tts": False,        # optional spoken reply via espeak-ng
    "auto_update_check": True,     # check GitHub for newer OxygenMusic releases on startup
    "auto_download_update": False, # automatically download & stage new releases in background
    "skipped_version": "",
    "atmos_on": False,
    "atmos_profile": "music",      # music / headphone / cinema / live
    "atmos_width": 1.35,           # 1.0 .. 1.8 spatial stereo soundstage width
    "atmos_elevation": 0.60,       # 0.0 .. 1.0 overhead 3D reflections & air presence
    "atmos_bass": True,            # psychoacoustic sub-harmonic bass enhancer
    "show_sidebar": True,
    "show_search": True,
    "show_visualizer": True,
    "show_progress": True,
    "show_title": True,
    "show_volume": True,
    "show_queue": False,
    "dynamic_color": True,         # tint app palette from active song's cover color & audio tone
    "tone_sync_mode": "auto",      # auto (cover colour + audio tone fallback) / color / tone
    "play_white": True,            # Spotify-style white play button (off = accent colored)
    "shuffle": False,
    "repeat": "off",               # off / all / one
    "server": {},                  # saved Navidrome / Jellyfin login (token only - the password is never stored)
    "auth": {},                    # saved OxygenCloud account session (bearer token + user summary only)
    "dl_format": "mp3_320",        # mp3_320 (320 kbps MP3 max) / flac (lossless 700+ kbps) / m4a
    "recent_picks": [],            # recently played & added items surfaced inside Quick Picks & Library
}

AI_ENHANCE_PROFILES = [
    ("studio", "AI Studio Master", "Adaptive dynamics, de-mud 240Hz trim, vocal shimmer & peak-safe limiting"),
    ("vocal",  "AI Vocal Clarity", "Foregrounds vocals & acoustic texture while softening harsh sibilance"),
    ("bass",   "AI Deep Punch",    "Tightens sub-bass weight & kick transients without masking vocals"),
    ("hires",  "AI Hi-Res Upscale","48 kHz 28-bit SoXR resampling with wide air clarity & micro-detail"),
]
SETTINGS = json.loads(json.dumps(DEFAULT_SETTINGS))

def load_settings():
    try:
        if SETTINGS_PATH.exists():
            data = json.loads(SETTINGS_PATH.read_text(encoding="utf-8"))
            for k, v in data.items():
                if k in DEFAULT_SETTINGS and type(v) == type(DEFAULT_SETTINGS[k]):
                    SETTINGS[k] = v
            if "glass_fx" not in data and data.get("animated_backdrop") is False:
                SETTINGS["glass_fx"] = "off"          # keep the choice made with the old on/off switch
    except Exception:
        pass
    if not isinstance(SETTINGS.get("auth"), dict):
        SETTINGS["auth"] = {}
    else:
        SETTINGS["auth"].pop("password", None)        # never allow persisted plaintext passwords
    if not isinstance(SETTINGS.get("recent_picks"), list):
        SETTINGS["recent_picks"] = []
    g = SETTINGS.get("eq_gains")
    if not (isinstance(g, list) and len(g) == 10 and all(isinstance(x, (int, float)) for x in g)):
        SETTINGS["eq_gains"] = [0] * 10
    if SETTINGS["viz_style"] not in ("aurora", "bars", "wave", "dots", "peaks"):
        SETTINGS["viz_style"] = "aurora"
    if SETTINGS["viz_color"] not in ("sync", "accent", "rainbow", "mono"):
        SETTINGS["viz_color"] = "sync"
    migrated = False
    if "data" in locals() and isinstance(data, dict):
        ver = data.get("settings_version", 2)
        if ver < 3 and SETTINGS["viz_color"] == "accent":
            SETTINGS["viz_color"] = "sync"
        if ver < 4 and SETTINGS["viz_style"] == "bars":
            SETTINGS["viz_style"] = "peaks"
        if ver < 5:
            SETTINGS["show_center_cover"] = True
            migrated = True
        if ver < 7:
            SETTINGS["viz_style"] = "aurora"
            migrated = True
        if ver < 8:
            if str(SETTINGS.get("accent", "")).lower() in ("#eb0029", "#007aff", "#e11d48"):
                SETTINGS["accent"] = "#f2b872"
            SETTINGS["settings_version"] = 8
            migrated = True
        if ver < 9:
            SETTINGS["dynamic_color"] = True
            SETTINGS["tone_sync_mode"] = "auto"
            SETTINGS["viz_color"] = "sync"
            if str(SETTINGS.get("accent", "")).lower() in ("#eb0029", "#007aff", "#e11d48"):
                SETTINGS["accent"] = "#f2b872"
            SETTINGS["settings_version"] = 9
            migrated = True
    if SETTINGS.get("tone_sync_mode") not in ("auto", "color", "tone"):
        SETTINGS["tone_sync_mode"] = "auto"
    SETTINGS["bg_video"] = False
    if SETTINGS.get("ai_profile") not in ("studio", "vocal", "bass", "hires"):
        SETTINGS["ai_profile"] = "studio"
    try:
        SETTINGS["ai_strength"] = max(0.25, min(1.0, float(SETTINGS.get("ai_strength", 0.72))))
    except Exception:
        SETTINGS["ai_strength"] = 0.72
    if SETTINGS["repeat"] not in ("off", "all", "one"):
        SETTINGS["repeat"] = "off"
    if SETTINGS["glass_fx"] not in ("full", "balanced", "off"):
        SETTINGS["glass_fx"] = "full"
    SETTINGS["bg_dim"] = max(0, min(95, int(SETTINGS["bg_dim"])))
    if SETTINGS.get("atmos_profile") not in ("music", "headphone", "cinema", "live"):
        SETTINGS["atmos_profile"] = "music"
    try:
        SETTINGS["atmos_width"] = max(1.0, min(1.8, float(SETTINGS.get("atmos_width", 1.35))))
    except Exception:
        SETTINGS["atmos_width"] = 1.35
    try:
        SETTINGS["atmos_elevation"] = max(0.0, min(1.0, float(SETTINGS.get("atmos_elevation", 0.60))))
    except Exception:
        SETTINGS["atmos_elevation"] = 0.60
    SETTINGS["atmos_bass"] = bool(SETTINGS.get("atmos_bass", True))
    SETTINGS["atmos_on"] = bool(SETTINGS.get("atmos_on", False))
    SETTINGS["settings_version"] = 9
    if migrated:
        save_settings()

def save_settings():
    try:
        SETTINGS_PATH.write_text(json.dumps(SETTINGS, indent=2), encoding="utf-8")
        os.chmod(SETTINGS_PATH, 0o600)          # holds a server access token
    except Exception:
        pass

# Live accent colour + font: every widget reads these when it paints / restyles
ACCENT = QColor("#f2b872")
_SONG_SYNC_ACCENT = None
FONT_FAMILY = DEFAULT_FONT

def _contrast_on(bg: QColor, a: int = 252) -> QColor:
    """Return high-contrast dark espresso or crisp white text/glyph color for `bg`."""
    c = QColor(bg)
    if not c.isValid():
        return QColor(244, 237, 230, a)
    lum = (0.299 * c.redF()) + (0.587 * c.greenF()) + (0.114 * c.blueF())
    return QColor(46, 27, 6, a) if lum > 0.45 else QColor(244, 237, 230, a)

def _vibrant_song_accent(col: QColor, dark: bool = True) -> QColor:
    """Adapt an extracted song tint into a vivid, legible UI & cursor accent preserving exact hue."""
    c = QColor(col)
    if not c.isValid():
        base = QColor(SETTINGS.get("accent", "#f2b872"))
        return base if base.isValid() else QColor("#f2b872")
    h, s, v, _ = c.getHsvF()
    if h < 0.0 or s < 0.14:
        base = QColor(SETTINGS.get("accent", "#f2b872"))
        return base if base.isValid() else QColor("#f2b872")
    sat = max(0.50, min(0.86, s * 1.05))
    val = max(0.82, min(0.95, 0.78 + v * 0.22)) if dark else max(0.42, min(0.68, v * 0.82))
    return QColor.fromHsvF(h, sat, val)

def apply_global_style_settings(song_color: QColor | None = None):
    global ACCENT, FONT_FAMILY, _SONG_SYNC_ACCENT
    if song_color is not None and QColor(song_color).isValid() and SETTINGS.get("dynamic_color", True):
        _SONG_SYNC_ACCENT = _vibrant_song_accent(song_color, bool(SETTINGS.get("dark", True)))
        ACCENT = QColor(_SONG_SYNC_ACCENT)
    else:
        _SONG_SYNC_ACCENT = None
        c = QColor(SETTINGS.get("accent", "#f2b872"))
        ACCENT = c if c.isValid() else QColor("#f2b872")
    _M3_TOKENS_CACHE.clear()
    FONT_FAMILY = SETTINGS.get("font") or DEFAULT_FONT
    app = QApplication.instance()
    if app is not None:
        f = QFont(FONT_FAMILY)
        f.setWeight(QFont.Weight.Bold)
        app.setFont(f)


_M3_TOKENS_CACHE: dict[tuple[int, bool], dict[str, QColor]] = {}


def m3_tokens(dark: bool | None = None) -> dict[str, QColor]:
    """100% Opaque Pixel Material 3 / Material You Expressive tonal surface hierarchy."""
    d = bool(SETTINGS.get("dark", True)) if dark is None else bool(dark)
    synced = _SONG_SYNC_ACCENT is not None and bool(SETTINGS.get("dynamic_color", True))
    key = (int(ACCENT.rgb()), d, synced)
    if key in _M3_TOKENS_CACHE:
        return _M3_TOKENS_CACHE[key]
    h, s, _v, _ = ACCENT.getHsvF()
    h = 0.09 if h < 0.0 else h
    sat = max(0.08, min(0.92, s))
    # Use static reference constants only when NOT actively overridden by song sync and on default Peach/Amber hue
    is_warm_default = (not synced) and (abs(h - 0.09) <= 0.055 and sat >= 0.35)

    def _hsv(hf: float, sf: float, vf: float) -> QColor:
        return QColor.fromHsvF(hf % 1.0, max(0.0, min(1.0, sf)), max(0.0, min(1.0, vf)))

    if d:
        if is_warm_default:
            toks = {
                "surface": QColor("#141210"),
                "surface_container_low": QColor("#1B1816"),
                "surface_container": QColor("#201C19"),
                "surface_container_high": QColor("#2B2520"),
                "surface_container_highest": QColor("#362E28"),
                "primary": QColor("#F2B872"),
                "primary_ink": QColor("#F2B872"),
                "on_primary": QColor("#2E1B06"),
                "primary_container": QColor("#4A331C"),
                "on_primary_container": QColor("#FFE0BD"),
                "secondary_container": QColor("#362E28"),
                "on_secondary_container": QColor("#F4EDE6"),
                "tertiary_container": QColor("#332B24"),
                "outline_variant": QColor("#4D4238"),
                "on_surface": QColor("#F4EDE6"),
                "on_surface_variant": QColor("#C7B8A8"),
                "ready_bg": QColor("#1E3526"),
                "ready_fg": QColor("#8ED8A4"),
            }
        else:
            sat_n = min(0.32, max(0.16, sat * 0.34)) if (synced and sat >= 0.14) else (0.16 if sat >= 0.14 else 0.05)
            prim_sat = min(0.80, max(0.38, sat * 0.86)) if (synced and sat >= 0.14) else (min(0.62, max(0.20, sat * 0.72)) if sat >= 0.14 else 0.08)
            prim = _hsv(h, prim_sat, 0.95)
            on_surf = _hsv(h, min(0.08, sat * 0.10), 0.96) if synced else QColor("#F4EDE6")
            on_var = _hsv(h, min(0.20, max(0.08, sat * 0.24)), 0.79) if synced else QColor("#C7B8A8")
            toks = {
                "surface": _hsv(h, sat_n * 0.90, 0.075),
                "surface_container_low": _hsv(h, sat_n * 0.96, 0.105),
                "surface_container": _hsv(h, min(0.38, sat_n * 1.06), 0.130),
                "surface_container_high": _hsv(h, min(0.42, sat_n * 1.16), 0.178),
                "surface_container_highest": _hsv(h, min(0.46, sat_n * 1.28), 0.228),
                "primary": prim,
                "primary_ink": prim,
                "on_primary": _contrast_on(prim, 255),
                "primary_container": _hsv(h, min(0.68, max(0.28, sat * 0.72)), 0.31),
                "on_primary_container": _hsv(h, min(0.32, sat * 0.34), 0.98),
                "secondary_container": _hsv(h, min(0.40, sat_n * 1.16), 0.225),
                "on_secondary_container": on_surf,
                "tertiary_container": _hsv((h + 0.12) % 1.0, min(0.40, sat * 0.44), 0.22),
                "outline_variant": _hsv(h, min(0.36, sat_n * 1.12), 0.31),
                "on_surface": on_surf,
                "on_surface_variant": on_var,
                "ready_bg": QColor("#1E3526"),
                "ready_fg": QColor("#8ED8A4"),
            }
    else:
        if is_warm_default:
            toks = {
                "surface": QColor("#F6F0E8"),
                "surface_container_low": QColor("#FBF7F2"),
                "surface_container": QColor("#F3ECE4"),
                "surface_container_high": QColor("#EAE0D5"),
                "surface_container_highest": QColor("#E0D4C7"),
                "primary": QColor("#E9A353"),
                "primary_ink": QColor("#8D530C"),
                "on_primary": QColor("#2C1904"),
                "primary_container": QColor("#F4D4AD"),
                "on_primary_container": QColor("#2C1904"),
                "secondary_container": QColor("#E5DACD"),
                "on_secondary_container": QColor("#1F1A17"),
                "tertiary_container": QColor("#EFE6DC"),
                "outline_variant": QColor("#D8CCC0"),
                "on_surface": QColor("#1F1A17"),
                "on_surface_variant": QColor("#63564B"),
                "ready_bg": QColor("#D8EFE0"),
                "ready_fg": QColor("#18522E"),
            }
        else:
            sat_n = min(0.16, max(0.07, sat * 0.18)) if (synced and sat >= 0.14) else (0.08 if sat >= 0.14 else 0.025)
            prim_sat = min(0.76, max(0.42, sat * 0.84)) if (synced and sat >= 0.14) else (min(0.64, max(0.32, sat * 0.72)) if sat >= 0.14 else 0.10)
            prim = _hsv(h, prim_sat, 0.85)
            on_surf = _hsv(h, min(0.24, sat * 0.26), 0.12) if synced else QColor("#1F1A17")
            on_var = _hsv(h, min(0.24, sat * 0.26), 0.38) if synced else QColor("#63564B")
            toks = {
                "surface": _hsv(h, sat_n * 0.85, 0.955),
                "surface_container_low": _hsv(h, sat_n * 0.50, 0.985),
                "surface_container": _hsv(h, sat_n * 1.00, 0.942),
                "surface_container_high": _hsv(h, min(0.24, sat_n * 1.24), 0.902),
                "surface_container_highest": _hsv(h, min(0.28, sat_n * 1.42), 0.862),
                "primary": prim,
                "primary_ink": _hsv(h, min(0.86, max(0.48, sat * 0.92)), 0.44),
                "on_primary": _contrast_on(prim, 255),
                "primary_container": _hsv(h, min(0.44, max(0.22, sat * 0.48)), 0.92),
                "on_primary_container": on_surf,
                "secondary_container": _hsv(h, min(0.24, sat_n * 1.25), 0.89),
                "on_secondary_container": on_surf,
                "tertiary_container": _hsv((h + 0.12) % 1.0, min(0.22, sat_n * 1.2), 0.90),
                "outline_variant": _hsv(h, min(0.24, sat_n * 1.32), 0.82),
                "on_surface": on_surf,
                "on_surface_variant": on_var,
                "ready_bg": QColor("#D8EFE0"),
                "ready_fg": QColor("#18522E"),
            }
    if len(_M3_TOKENS_CACHE) > 24:
        _M3_TOKENS_CACHE.clear()
    _M3_TOKENS_CACHE[key] = toks
    return toks


def m3_scrollbar_qss(dark: bool | None = None) -> str:
    """Slim 5px curved pill 'Line Guider' scrollbars synced to the active Material You primary color."""
    tok = m3_tokens(dark)
    p = tok["primary"]
    r, g, b = p.red(), p.green(), p.blue()
    return (
        f"QScrollBar:vertical {{ background: transparent; width: 5px; margin: 12px 2px 12px 0; border: none; }}"
        f"QScrollBar::handle:vertical {{ background: rgba({r}, {g}, {b}, 0.35); border-radius: 2px; min-height: 28px; }}"
        f"QScrollBar::handle:vertical:hover, QScrollBar::handle:vertical:pressed {{ background: rgba({r}, {g}, {b}, 0.75); }}"
        f"QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical, QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {{ height: 0; background: none; border: none; }}"
        f"QScrollBar:horizontal {{ background: transparent; height: 5px; margin: 0 12px 2px 12px; border: none; }}"
        f"QScrollBar::handle:horizontal {{ background: rgba({r}, {g}, {b}, 0.35); border-radius: 2px; min-width: 28px; }}"
        f"QScrollBar::handle:horizontal:hover, QScrollBar::handle:horizontal:pressed {{ background: rgba({r}, {g}, {b}, 0.75); }}"
        f"QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal, QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal {{ width: 0; background: none; border: none; }}"
    )


def scroll_area_qss(dark: bool | None = None) -> str:
    return (
        "QScrollArea { background: transparent; border: none; }"
        "QScrollArea > QWidget > QWidget { background: transparent; }"
        + m3_scrollbar_qss(dark)
    )

def _with_alpha(c: QColor, a) -> QColor:
    c = QColor(c)
    c.setAlpha(max(0, min(255, int(a))))
    return c

def accent(a=255) -> QColor:
    return _with_alpha(ACCENT, a)

def accent_light(a=255) -> QColor:
    r, g, b = ACCENT.red(), ACCENT.green(), ACCENT.blue()
    return _with_alpha(QColor(int(r + (255 - r) * 0.38), int(g + (255 - g) * 0.38), int(b + (255 - b) * 0.38)), a)

def accent_dark(a=255) -> QColor:
    return _with_alpha(ACCENT.darker(125), a)

def accent_shift(deg, a=255) -> QColor:
    h, s, v, _ = ACCENT.getHsvF()
    h = 0.0 if h < 0 else h
    return _with_alpha(QColor.fromHsvF((h + deg / 360.0) % 1.0, s, v), a)

def accent_hex() -> str:
    return ACCENT.name()

def accent_rgba(alpha: float) -> str:
    return f"rgba({ACCENT.red()}, {ACCENT.green()}, {ACCENT.blue()}, {alpha})"

def accent_light_rgba(alpha: float) -> str:
    c = accent_light()
    return f"rgba({c.red()}, {c.green()}, {c.blue()}, {alpha})"

def init_db():
    conn = sqlite3.connect(DB_PATH)
    cur = conn.cursor()
    cur.execute("""
        CREATE TABLE IF NOT EXISTS songs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            title TEXT,
            filepath TEXT UNIQUE,
            liked INTEGER DEFAULT 0
        )
    """)
    try:
        cur.execute("ALTER TABLE songs ADD COLUMN liked INTEGER DEFAULT 0")
    except sqlite3.OperationalError:
        pass
    cur.execute("""
        CREATE TABLE IF NOT EXISTS liked_tracks (
            track_key TEXT PRIMARY KEY,
            title TEXT,
            liked_at INTEGER,
            meta TEXT DEFAULT ''
        )
    """)
    try:
        cur.execute("ALTER TABLE liked_tracks ADD COLUMN meta TEXT DEFAULT ''")
    except sqlite3.OperationalError:
        pass
    cur.execute("""
        CREATE TABLE IF NOT EXISTS lyrics_offsets (
            track_key TEXT PRIMARY KEY,
            offset_ms INTEGER DEFAULT 0
        )
    """)
    conn.commit()
    conn.close()

init_db()

def get_lyrics_offset(track_key: str) -> int:
    if not track_key:
        return 0
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        row = conn.cursor().execute("SELECT offset_ms FROM lyrics_offsets WHERE track_key = ?", (track_key,)).fetchone()
        conn.close()
        return int(row[0]) if row and row[0] is not None else 0
    except Exception:
        return 0

def set_lyrics_offset(track_key: str, offset_ms: int):
    if not track_key:
        return
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        if int(offset_ms) == 0:
            conn.cursor().execute("DELETE FROM lyrics_offsets WHERE track_key = ?", (track_key,))
        else:
            conn.cursor().execute(
                "INSERT OR REPLACE INTO lyrics_offsets (track_key, offset_ms) VALUES (?, ?)",
                (track_key, int(offset_ms))
            )
        conn.commit()
        conn.close()
    except Exception:
        pass

def is_local_track_liked(filepath: str) -> bool:
    if not filepath:
        return False
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        row = conn.cursor().execute("SELECT COALESCE(liked, 0) FROM songs WHERE filepath = ?", (filepath,)).fetchone()
        conn.close()
        return bool(row and row[0])
    except Exception:
        return False

def set_local_track_liked(filepath: str, liked: bool):
    if not filepath:
        return
    conn = sqlite3.connect(DB_PATH, timeout=5)
    conn.cursor().execute("UPDATE songs SET liked = ? WHERE filepath = ?", (1 if liked else 0, filepath))
    conn.commit()
    conn.close()
    if HAS_CLOUD and oxygencloud_server is not None and hasattr(oxygencloud_server, "sync_track_like"):
        try:
            oxygencloud_server.sync_track_like(filepath=filepath, liked=bool(liked))
        except Exception:
            pass

def is_stream_liked(track_key: str) -> bool:
    if not track_key:
        return False
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        row = conn.cursor().execute("SELECT 1 FROM liked_tracks WHERE track_key = ?", (track_key,)).fetchone()
        conn.close()
        return row is not None
    except Exception:
        return False

def set_stream_liked(track_key: str, title: str, liked: bool, meta: dict = None):
    if not track_key:
        return
    conn = sqlite3.connect(DB_PATH, timeout=5)
    if liked:
        meta_json = ""
        if isinstance(meta, dict):
            clean_meta = {
                k: meta.get(k)
                for k in ("id", "title", "raw_title", "artist", "album", "duration", "url",
                          "direct_url", "cover", "thumb", "source", "official_badge", "is_official")
                if meta.get(k) not in (None, "")
            }
            meta_json = json.dumps(clean_meta, ensure_ascii=False)
        conn.cursor().execute(
            "INSERT OR REPLACE INTO liked_tracks (track_key, title, liked_at, meta) VALUES (?, ?, ?, ?)",
            (track_key, title, int(time.time()), meta_json)
        )
    else:
        conn.cursor().execute("DELETE FROM liked_tracks WHERE track_key = ?", (track_key,))
    conn.commit()
    conn.close()


def list_liked_local_songs() -> list[dict]:
    """Return all locally downloaded offline tracks marked liked=1 in SQLite."""
    out = []
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        rows = conn.cursor().execute(
            "SELECT title, filepath FROM songs WHERE COALESCE(liked, 0) = 1 ORDER BY id DESC"
        ).fetchall()
        conn.close()
        for raw_t, fp in rows:
            if not fp or not os.path.exists(fp):
                continue
            art, clean_t = split_track_title(raw_t or "")
            base = os.path.splitext(fp)[0]
            cov = next((base + ext for ext in (".jpg", ".jpeg", ".png", ".webp") if os.path.exists(base + ext)), "")
            out.append({
                "id": f"local:{fp}",
                "title": clean_t or raw_t or os.path.basename(fp),
                "raw_title": raw_t or "",
                "artist": _humanize_name(art) or "Offline Library",
                "album": "Liked Songs",
                "duration": 0,
                "local_path": fp,
                "cover": cov or f"local://{fp}",
                "local_cover": cov,
                "source": "offline",
                "starred": True,
                "official_badge": "OFFLINE",
            })
    except Exception:
        pass
    return out


def list_liked_streams() -> list[dict]:
    """Return all online/official liked stream tracks stored in SQLite."""
    out = []
    try:
        conn = sqlite3.connect(DB_PATH, timeout=5)
        rows = conn.cursor().execute(
            "SELECT track_key, title, liked_at, COALESCE(meta, '') FROM liked_tracks ORDER BY liked_at DESC"
        ).fetchall()
        conn.close()
        for tkey, title, _ts, meta_raw in rows:
            m = {}
            if meta_raw:
                try:
                    m = json.loads(meta_raw) or {}
                except Exception:
                    m = {}
            raw_t = m.get("title") or title or "Liked Track"
            art, clean_t = split_track_title(raw_t)
            artist = m.get("artist") or _humanize_name(art) or "Official Audio"
            url = m.get("url") or (tkey if str(tkey).startswith(("http://", "https://")) else "")
            if not url and not m.get("direct_url"):
                continue
            cov = m.get("cover") or m.get("thumb") or ""
            out.append({
                "id": m.get("id") or tkey,
                "title": m.get("title") or clean_t or raw_t,
                "raw_title": m.get("raw_title") or raw_t,
                "artist": artist,
                "album": m.get("album") or "Liked Songs",
                "duration": int(m.get("duration") or 0),
                "url": url,
                "direct_url": m.get("direct_url") or "",
                "cover": cov,
                "thumb": cov,
                "source": m.get("source") or "official",
                "official_badge": m.get("official_badge") or "STUDIO",
                "is_official": bool(m.get("is_official", True)),
                "starred": True,
            })
    except Exception:
        pass
    return out

def split_track_title(title: str):
    t = re.sub(r'\(.*?\)|\[.*?\]|【.*?】', ' ', title)
    t = re.split(r'\s*[|•]\s*', t)[0]
    t = re.sub(
        r'(?i)\b(official\s+(?:music\s+)?(?:video|audio|lyric\s*video)|lyric\s*video|lyrical(?:\s+(?:video|song))?|'
        r'video\s+song|audio\s+song|full\s+(?:video|song|audio)|promo(?:\s+song)?|teaser|lyrics?|'
        r'visuali[sz]er|tamil|hindi|telugu|malayalam|kannada|4k|hd|hq)\b',
        ' ', t,
    )
    t = re.sub(r'\s+', ' ', t).strip(' -–—')
    artist, track = "", t
    parts = re.split(r'\s[-–—]\s', t, maxsplit=1)
    if len(parts) == 2:
        artist, track = parts[0].strip(), parts[1].strip()
    track = re.sub(r'(?i)\s+(ft\.?|feat\.?|featuring)\s+.*$', '', track).strip()
    artist = re.sub(r'(?i)\s*-?\s*(topic|vevo)$', '', artist).lstrip('@').strip()
    return artist, track


def extract_title_hints(raw_title: str) -> list:
    """Pull artist/composer/film tokens after `|` or inside brackets for lyrics scoring."""
    noise = re.compile(
        r'(?i)^(lyric\s+video|lyrical|video\s+song|audio\s+song|official|music\s+video|'
        r'full\s+song|full\s+video|4k|hd|hq|tamil|hindi|telugu|malayalam|kannada)$'
    )
    parts = re.split(r'\s*[|•]\s*', raw_title or '')
    hints = []
    for seg in parts[1:]:
        s = re.sub(r'\(.*?\)|\[.*?\]', ' ', seg).strip(' -–—@')
        if s and not noise.match(s) and len(s) >= 2:
            hints.append(s)
    return hints


def _humanize_name(name: str) -> str:
    s = (name or '').lstrip('@').replace('_', ' ').strip()
    s = re.sub(r'(?<=[a-z])(?=[A-Z])', ' ', s)
    return re.sub(r'\s+', ' ', s).strip()


def is_instrumental_or_funk(title: str, artist: str = "", raw_title: str = "") -> bool:
    """Return True for phonk / funk / beat / instrumental tracks that do not use standard vocal lyrics."""
    hay = f"{title} {artist} {raw_title}".lower()
    return bool(re.search(
        r'\b(phonk|funk|montagem|krushfunk|drift\s+phonk|brazilian\s+funk|funk\s+br|'
        r'type\s+beat|instrumental|karaoke|bgm)\b',
        hay,
    ))

# -------------------------------------------------------------------------
# GOOGLE PIXEL STYLE ADAPTIVE LOGO ICON
# -------------------------------------------------------------------------
def draw_oxygen_emblem(painter: QPainter, rect: QRectF, on_light: bool = True, sync_col: QColor = None):
    """Google Pixel style mark: 4-arc Material O-ring cradling a rounded Play triangle (harmonizes when synced)."""
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    s = min(rect.width(), rect.height())
    cx, cy = rect.center().x(), rect.center().y()

    # Google Pixel / song-synced 4 arcs forming an iconic tilted "O" ring
    ring_r = s * 0.34
    stroke_w = max(2.2, s * 0.135)
    arc_rect = QRectF(cx - ring_r, cy - ring_r, ring_r * 2.0, ring_r * 2.0)
    if sync_col is not None and QColor(sync_col).isValid():
        sc = QColor(sync_col)
        sh, ss, sv, _ = sc.getHsvF()
        if sh < 0.0 or ss < 0.14:
            segments = (
                (56, 88, QColor("#334155")),
                (166, 62, QColor("#64748b")),
                (250, 70, QColor("#1e293b")),
                (-18, 52, QColor("#94a3b8")),
            )
        else:
            c_top = QColor.fromHsvF((sh - 0.03) % 1.0, min(1.0, max(0.65, ss)), min(0.95, max(0.75, sv)))
            c_left = QColor.fromHsvF((sh + 0.03) % 1.0, min(1.0, max(0.55, ss * 0.88)), min(0.98, max(0.84, sv * 1.12)))
            c_bot = sc.darker(118)
            c_right = QColor.fromHsvF((sh + 0.07) % 1.0, min(1.0, max(0.62, ss)), min(0.95, max(0.78, sv)))
            segments = ((56, 88, c_top), (166, 62, c_left), (250, 70, c_bot), (-18, 52, c_right))
    else:
        segments = (
            (56, 88, QColor("#EA4335")),    # Google Red (top)
            (166, 62, QColor("#FBBC04")),   # Google Yellow (left)
            (250, 70, QColor("#34A853")),   # Google Green (bottom)
            (-18, 52, QColor("#4285F4")),   # Google Blue (right)
        )
    painter.setBrush(Qt.BrushStyle.NoBrush)
    for start_deg, span_deg, col in segments:
        pen = QPen(col, stroke_w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap)
        painter.setPen(pen)
        painter.drawArc(arc_rect, int(start_deg * 16), int(span_deg * 16))

    # Centered bold rounded Material Play triangle (optically nudged slightly right)
    tri_r = s * 0.185
    ox = cx + tri_r * 0.14
    p0 = QPointF(ox - tri_r * 0.68, cy - tri_r * 0.88)
    p1 = QPointF(ox + tri_r * 0.96, cy)
    p2 = QPointF(ox - tri_r * 0.68, cy + tri_r * 0.88)

    def _lerp(a: QPointF, b: QPointF, t: float) -> QPointF:
        return QPointF(a.x() + (b.x() - a.x()) * t, a.y() + (b.y() - a.y()) * t)

    rnd = 0.24
    tri = QPainterPath()
    tri.moveTo(_lerp(p0, p1, rnd))
    tri.lineTo(_lerp(p1, p0, rnd))
    tri.quadTo(p1, _lerp(p1, p2, rnd))
    tri.lineTo(_lerp(p2, p1, rnd))
    tri.quadTo(p2, _lerp(p2, p0, rnd))
    tri.lineTo(_lerp(p0, p2, rnd))
    tri.quadTo(p0, _lerp(p0, p1, rnd))
    tri.closeSubpath()

    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(QColor("#202124") if on_light else QColor("#F8F9FA"))
    painter.drawPath(tri)
    painter.restore()


def create_app_icon():
    size = 128
    pixmap = QPixmap(size, size)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)

    # Pure circular Google Pixel adaptive silhouette with subtle Material elevation shadow & rim
    r = QRectF(7.0, 7.0, size - 14.0, size - 14.0)
    sh = QRadialGradient(QPointF(r.center().x(), r.center().y() + 2.5), r.width() * 0.56)
    sh.setColorAt(0.75, QColor(0, 0, 0, 48))
    sh.setColorAt(1.0, QColor(0, 0, 0, 0))
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(QBrush(sh))
    painter.drawEllipse(r.adjusted(-4.0, -2.0, 4.0, 6.0))

    circle_grad = QLinearGradient(r.topLeft(), r.bottomRight())
    circle_grad.setColorAt(0.0, QColor("#FFFFFF"))
    circle_grad.setColorAt(0.65, QColor("#F5F7FB"))
    circle_grad.setColorAt(1.0, QColor("#E8EEF7"))
    painter.setBrush(QBrush(circle_grad))
    painter.setPen(QPen(QColor(32, 33, 36, 36), 1.6))
    painter.drawEllipse(r)

    draw_oxygen_emblem(painter, r.adjusted(10.0, 10.0, -10.0, -10.0), on_light=True)
    painter.end()
    return QIcon(pixmap)

# -------------------------------------------------------------------------
# FULL MPRIS V2 D-BUS SERVER (Exact D-Bus types for Quickshell / end4-pC / Waybar / playerctl)
# -------------------------------------------------------------------------
_MPRIS_INTROSPECT_XML = """<node>
  <interface name="org.mpris.MediaPlayer2">
    <method name="Quit"/>
    <method name="Raise"/>
    <property name="CanQuit" type="b" access="read"/>
    <property name="CanRaise" type="b" access="read"/>
    <property name="HasTrackList" type="b" access="read"/>
    <property name="Identity" type="s" access="read"/>
    <property name="DesktopEntry" type="s" access="read"/>
    <property name="SupportedUriSchemes" type="as" access="read"/>
    <property name="SupportedMimeTypes" type="as" access="read"/>
  </interface>
  <interface name="org.mpris.MediaPlayer2.Player">
    <method name="PlayPause"/>
    <method name="Play"/>
    <method name="Pause"/>
    <method name="Stop"/>
    <method name="Next"/>
    <method name="Previous"/>
    <method name="Seek"><arg name="Offset" type="x" direction="in"/></method>
    <method name="SetPosition"><arg name="TrackId" type="o" direction="in"/><arg name="Position" type="x" direction="in"/></method>
    <signal name="Seeked"><arg name="Position" type="x"/></signal>
    <property name="PlaybackStatus" type="s" access="read"/>
    <property name="LoopStatus" type="s" access="readwrite"/>
    <property name="Shuffle" type="b" access="readwrite"/>
    <property name="Volume" type="d" access="readwrite"/>
    <property name="Rate" type="d" access="read"/>
    <property name="MinimumRate" type="d" access="read"/>
    <property name="MaximumRate" type="d" access="read"/>
    <property name="Position" type="x" access="read"/>
    <property name="CanGoNext" type="b" access="read"/>
    <property name="CanGoPrevious" type="b" access="read"/>
    <property name="CanPlay" type="b" access="read"/>
    <property name="CanPause" type="b" access="read"/>
    <property name="CanSeek" type="b" access="read"/>
    <property name="CanControl" type="b" access="read"/>
    <property name="Metadata" type="a{sv}" access="read"/>
  </interface>
  <interface name="org.freedesktop.DBus.Properties">
    <method name="Get">
      <arg name="interface_name" type="s" direction="in"/>
      <arg name="property_name" type="s" direction="in"/>
      <arg name="value" type="v" direction="out"/>
    </method>
    <method name="Set">
      <arg name="interface_name" type="s" direction="in"/>
      <arg name="property_name" type="s" direction="in"/>
      <arg name="value" type="v" direction="out"/>
    </method>
    <method name="GetAll">
      <arg name="interface_name" type="s" direction="in"/>
      <arg name="properties" type="a{sv}" direction="out"/>
    </method>
    <signal name="PropertiesChanged">
      <arg name="interface_name" type="s"/>
      <arg name="changed_properties" type="a{sv}"/>
      <arg name="invalidated_properties" type="as"/>
    </signal>
  </interface>
  <interface name="org.freedesktop.DBus.Introspectable">
    <method name="Introspect"><arg name="xml_data" type="s" direction="out"/></method>
  </interface>
</node>"""


class MprisBridge(QObject):
    """Main-thread MPRIS2 D-Bus bridge (pumped by Qt's GLib dispatcher) with exact D-Bus types."""
    sig_play_pause = pyqtSignal()
    sig_play = pyqtSignal()
    sig_pause = pyqtSignal()
    sig_stop = pyqtSignal()
    sig_next = pyqtSignal()
    sig_prev = pyqtSignal()
    sig_seek_rel_ms = pyqtSignal(int)
    sig_set_pos_ms = pyqtSignal(int)
    sig_set_loop = pyqtSignal(str)
    sig_set_shuffle = pyqtSignal(bool)
    sig_set_volume = pyqtSignal(float)
    sig_raise = pyqtSignal()
    sig_quit = pyqtSignal()

    def __init__(self, service_name: str = "org.mpris.MediaPlayer2.oxygenmusic", parent=None):
        super().__init__(parent)
        self.service_name = service_name
        self._obj = None
        self._bus_name = None
        self._state = {
            "status": "Stopped",
            "title": "No track loaded",
            "artist": "OxygenMusic",
            "album": "OxygenMusic",
            "length_us": 0,
            "pos_us": 0,
            "art_url": "",
            "loop": "None",
            "shuffle": False,
            "volume": 0.85,
        }

    def set_position_us(self, pos_us: int):
        self._state["pos_us"] = max(0, int(pos_us))

    def emit_seeked(self, pos_us: int):
        self._state["pos_us"] = max(0, int(pos_us))
        try:
            if self._obj is not None:
                self._obj.Seeked(dbus.Int64(self._state["pos_us"]))
        except Exception:
            pass

    def push_state(self, **kwargs):
        if not kwargs:
            return
        self._state.update(kwargs)
        self._emit_props_idle(set(kwargs.keys()))

    def _emit_props_idle(self, keys: set):
        try:
            if self._obj is None:
                return
            changed = {}
            if "status" in keys:
                changed["PlaybackStatus"] = self._obj._get_status()
            if "loop" in keys:
                changed["LoopStatus"] = self._obj._get_loop()
            if "shuffle" in keys:
                changed["Shuffle"] = dbus.Boolean(bool(self._state["shuffle"]))
            if "volume" in keys:
                changed["Volume"] = dbus.Double(float(self._state["volume"]))
            if keys & {"title", "artist", "album", "length_us", "art_url"}:
                changed["Metadata"] = self._obj._build_metadata()
            if changed:
                self._obj.PropertiesChanged(
                    "org.mpris.MediaPlayer2.Player",
                    dbus.Dictionary(changed, signature="sv"),
                    dbus.Array([], signature="s"),
                )
        except Exception:
            pass

    def stop_loop(self):
        try:
            if self._obj is not None:
                self._obj.remove_from_connection()
                self._obj = None
            self._bus_name = None
        except Exception:
            pass

    def wait(self, _ms: int = 0):
        return True

    def start(self):
        if not HAS_DBUS:
            return
        try:
            DBusGMainLoop(set_as_default=True)
            bus = dbus.SessionBus()
            try:
                self._bus_name = dbus.service.BusName(
                    self.service_name, bus, allow_replacement=True, replace_existing=True
                )
            except Exception:
                self._bus_name = dbus.service.BusName(
                    f"{self.service_name}.pid{os.getpid()}", bus
                )
            bridge = self

            class _MprisObj(dbus.service.Object):
                @dbus.service.method("org.freedesktop.DBus.Introspectable", out_signature="s")
                def Introspect(self):
                    return _MPRIS_INTROSPECT_XML

                def _get_status(self):
                    return dbus.String(bridge._state.get("status", "Stopped"))

                def _get_loop(self):
                    return dbus.String(bridge._state.get("loop", "None"))

                def _build_metadata(self):
                    st = bridge._state
                    title = str(st.get("title") or "No track loaded")
                    artist = str(st.get("artist") or "OxygenMusic")
                    album = str(st.get("album") or "OxygenMusic")
                    seed = hashlib.md5(f"{title}|{artist}|{album}".encode("utf-8")).hexdigest()[:12]
                    d = {
                        "mpris:trackid": dbus.ObjectPath(f"/org/oxygenmusic/track/{seed}"),
                        "xesam:title": dbus.String(title),
                        "xesam:artist": dbus.Array([dbus.String(artist)], signature="s"),
                        "xesam:album": dbus.String(album),
                        "mpris:length": dbus.Int64(max(0, int(st.get("length_us", 0)))),
                    }
                    art = str(st.get("art_url") or "")
                    if art:
                        d["mpris:artUrl"] = dbus.String(art)
                    return dbus.Dictionary(d, signature="sv")

                def _root_props(self):
                    return {
                        "CanQuit": dbus.Boolean(True),
                        "CanRaise": dbus.Boolean(True),
                        "HasTrackList": dbus.Boolean(False),
                        "Identity": dbus.String("OxygenMusic"),
                        "DesktopEntry": dbus.String("oxygenmusic"),
                        "SupportedUriSchemes": dbus.Array(["file", "http", "https"], signature="s"),
                        "SupportedMimeTypes": dbus.Array(
                            ["audio/mpeg", "audio/flac", "audio/mp4", "audio/ogg", "audio/wav"],
                            signature="s",
                        ),
                    }

                def _player_props(self):
                    st = bridge._state
                    return {
                        "PlaybackStatus": self._get_status(),
                        "LoopStatus": self._get_loop(),
                        "Shuffle": dbus.Boolean(bool(st.get("shuffle", False))),
                        "Volume": dbus.Double(float(st.get("volume", 0.85))),
                        "Rate": dbus.Double(1.0),
                        "MinimumRate": dbus.Double(1.0),
                        "MaximumRate": dbus.Double(1.0),
                        "Position": dbus.Int64(max(0, int(st.get("pos_us", 0)))),
                        "CanGoNext": dbus.Boolean(True),
                        "CanGoPrevious": dbus.Boolean(True),
                        "CanPlay": dbus.Boolean(True),
                        "CanPause": dbus.Boolean(True),
                        "CanSeek": dbus.Boolean(True),
                        "CanControl": dbus.Boolean(True),
                        "Metadata": self._build_metadata(),
                    }

                @dbus.service.method("org.freedesktop.DBus.Properties", in_signature="ss", out_signature="v")
                def Get(self, iface, prop):
                    props = self._root_props() if iface == "org.mpris.MediaPlayer2" else self._player_props()
                    return props[prop]

                @dbus.service.method("org.freedesktop.DBus.Properties", in_signature="ssv")
                def Set(self, iface, prop, val):
                    if iface == "org.mpris.MediaPlayer2.Player":
                        if prop == "LoopStatus":
                            bridge.sig_set_loop.emit(str(val))
                        elif prop == "Shuffle":
                            bridge.sig_set_shuffle.emit(bool(val))
                        elif prop == "Volume":
                            bridge.sig_set_volume.emit(float(val))

                @dbus.service.method("org.freedesktop.DBus.Properties", in_signature="s", out_signature="a{sv}")
                def GetAll(self, iface):
                    props = self._root_props() if iface == "org.mpris.MediaPlayer2" else self._player_props()
                    return dbus.Dictionary(props, signature="sv")

                @dbus.service.signal("org.freedesktop.DBus.Properties", signature="sa{sv}as")
                def PropertiesChanged(self, iface, changed, invalidated):
                    pass

                @dbus.service.signal("org.mpris.MediaPlayer2.Player", signature="x")
                def Seeked(self, pos_us):
                    pass

                @dbus.service.method("org.mpris.MediaPlayer2")
                def Quit(self):
                    bridge.sig_quit.emit()

                @dbus.service.method("org.mpris.MediaPlayer2")
                def Raise(self):
                    bridge.sig_raise.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def PlayPause(self):
                    bridge.sig_play_pause.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def Play(self):
                    bridge.sig_play.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def Pause(self):
                    bridge.sig_pause.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def Stop(self):
                    bridge.sig_stop.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def Next(self):
                    bridge.sig_next.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player")
                def Previous(self):
                    bridge.sig_prev.emit()

                @dbus.service.method("org.mpris.MediaPlayer2.Player", in_signature="x")
                def Seek(self, offset_us):
                    bridge.sig_seek_rel_ms.emit(int(offset_us // 1000))

                @dbus.service.method("org.mpris.MediaPlayer2.Player", in_signature="ox")
                def SetPosition(self, _track_id, pos_us):
                    bridge.sig_set_pos_ms.emit(max(0, int(pos_us // 1000)))

            self._obj = _MprisObj(bus, "/org/mpris/MediaPlayer2")
        except Exception:
            pass

# -------------------------------------------------------------------------
# APPLE REALISTIC LIQUID GLASS PAINTER
# -------------------------------------------------------------------------
GLASS_PHASE = 0.0                    # advanced by a timer in the main window -> animates the light
GLASS_LOW_DETAIL = [False]          # True while a panel is being dragged / animated: cheap drawing keeps it fluid
_NOISE_PIXMAP = None
_MOTTLE_PIXMAP = None
_STREAK_PIXMAP = None
_SPARKLE_PIXMAP = None

def draw_sf_icon(painter: QPainter, kind: str, center: QPointF, size: float, color: QColor, filled: bool = False):
    """Crisp, SF-Symbol-inspired vector icons painted smoothly (no broken Unicode glyphs)."""
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    s = size / 18.0
    cx, cy = center.x(), center.y()
    painter.translate(cx, cy)
    painter.scale(s, s)
    pen = QPen(color, 1.75, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)

    if kind == "home":
        house = QPainterPath()
        house.moveTo(-6.5, -0.8)
        house.lineTo(0.0, -6.8)
        house.lineTo(6.5, -0.8)
        house.lineTo(6.5, 5.5)
        house.quadTo(6.5, 6.8, 5.2, 6.8)
        house.lineTo(2.0, 6.8)
        house.lineTo(2.0, 2.2)
        house.lineTo(-2.0, 2.2)
        house.lineTo(-2.0, 6.8)
        house.lineTo(-5.2, 6.8)
        house.quadTo(-6.5, 6.8, -6.5, 5.5)
        house.closeSubpath()
        if filled:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(color)
        else:
            painter.setPen(pen)
            painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawPath(house)
    elif kind == "search":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawEllipse(QPointF(-1.4, -1.4), 5.0, 5.0)
        painter.drawLine(QPointF(2.4, 2.4), QPointF(6.5, 6.5))
    elif kind == "now":
        painter.setPen(pen)
        painter.setBrush(color if filled else Qt.BrushStyle.NoBrush)
        painter.drawEllipse(QPointF(-3.8, 4.2), 2.3, 1.9)
        painter.drawEllipse(QPointF(3.6, 2.8), 2.3, 1.9)
        painter.drawLine(QPointF(-1.7, 3.8), QPointF(-1.7, -5.2))
        painter.drawLine(QPointF(5.7, 2.4), QPointF(5.7, -6.5))
        painter.drawLine(QPointF(-1.7, -5.2), QPointF(5.7, -6.5))
    elif kind == "discover":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawEllipse(QPointF(0.0, 0.0), 6.6, 6.6)
        dia = QPainterPath()
        dia.moveTo(2.9, -2.9)
        dia.lineTo(0.8, 1.4)
        dia.lineTo(-2.9, 2.9)
        dia.lineTo(-0.8, -1.4)
        dia.closeSubpath()
        painter.setBrush(color if filled else Qt.BrushStyle.NoBrush)
        painter.drawPath(dia)
    elif kind == "heart":
        h = QPainterPath()
        h.moveTo(0.0, 5.8)
        h.cubicTo(-9.5, -1.2, -4.8, -7.8, 0.0, -2.8)
        h.cubicTo(4.8, -7.8, 9.5, -1.2, 0.0, 5.8)
        if filled:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(color)
        else:
            painter.setPen(pen)
            painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawPath(h)
    elif kind == "note":
        painter.setPen(pen)
        painter.setBrush(color)
        painter.drawEllipse(QPointF(-2.0, 4.0), 2.5, 2.0)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawLine(QPointF(0.3, 3.6), QPointF(0.3, -5.8))
        flag = QPainterPath()
        flag.moveTo(0.3, -5.8)
        flag.quadTo(5.0, -4.2, 4.8, -0.5)
        painter.drawPath(flag)
    elif kind == "playlists":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawLine(QPointF(-6.0, -4.2), QPointF(6.0, -4.2))
        painter.drawLine(QPointF(-6.0, 0.0), QPointF(6.0, 0.0))
        painter.drawLine(QPointF(-6.0, 4.2), QPointF(2.0, 4.2))
    elif kind == "albums":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawRoundedRect(QRectF(-6.0, -6.0, 12.0, 12.0), 3.0, 3.0)
        painter.drawEllipse(QPointF(0.0, 0.0), 2.3, 2.3)
    elif kind == "artists":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawEllipse(QPointF(0.0, -3.0), 2.8, 2.8)
        arc = QPainterPath()
        arc.moveTo(-5.5, 5.8)
        arc.quadTo(0.0, 1.0, 5.5, 5.8)
        painter.drawPath(arc)
    elif kind == "offline":
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawLine(QPointF(0.0, -5.5), QPointF(0.0, 2.5))
        painter.drawLine(QPointF(-3.2, -0.5), QPointF(0.0, 2.8))
        painter.drawLine(QPointF(3.2, -0.5), QPointF(0.0, 2.8))
        painter.drawLine(QPointF(-5.5, 5.5), QPointF(5.5, 5.5))
    painter.restore()

def glass_fx_for(widget):
    """Per-widget local hover/press state drives highlights without laggy global click glow."""
    return None

def _glass_noise_pixmap() -> QPixmap:
    """Subtle frosted ColorOS 17 micro-grain texture tiled inside glass panes."""
    global _NOISE_PIXMAP
    if _NOISE_PIXMAP is not None and not _NOISE_PIXMAP.isNull():
        return _NOISE_PIXMAP
    sz = 128
    rng = np.random.default_rng(17)
    vals = rng.integers(180, 256, size=(sz, sz), dtype=np.uint8)
    alphas = rng.integers(3, 13, size=(sz, sz), dtype=np.uint8)
    rgba = np.zeros((sz, sz, 4), dtype=np.uint8)
    rgba[..., 0] = vals
    rgba[..., 1] = vals
    rgba[..., 2] = vals
    rgba[..., 3] = alphas
    img = QImage(rgba.data, sz, sz, sz * 4, QImage.Format.Format_RGBA8888).copy()
    _NOISE_PIXMAP = QPixmap.fromImage(img)
    return _NOISE_PIXMAP


def draw_glass_bevel_rim(painter: QPainter, rect: QRectF, radius: float, is_dark: bool = True,
                         width: float = 1.6, alpha_mul: float = 1.0, tint: QColor = None,
                         fx=None, chromatic: float = 1.0):
    """Disabled in Pure Material 3 Pixel UI (zero glass specular rims or translucent borders)."""
    return


def draw_liquid_glass_lens_fx(painter: QPainter, rect: QRectF, radius: float, is_dark: bool = True,
                              fx=None, hover: float = 0.0, press: float = 0.0, tint: QColor = None):
    """Disabled in Pure Material 3 Pixel UI (zero glass top meniscus or lens glare)."""
    return


_GLASS_DISP_CACHE = {}

def _sdf_edge_field(sw: int, sh: int, radius_s: float, bezel_s: float):
    """Cached rounded-rect SDF displacement & smooth gradient normals (zero diagonal seams)."""
    key = (sw, sh, round(radius_s, 1), round(bezel_s, 1))
    cached = _GLASS_DISP_CACHE.get(key)
    if cached is not None:
        return cached
    xs = np.arange(sw, dtype=np.float32) + 0.5 - sw * 0.5
    ys = np.arange(sh, dtype=np.float32) + 0.5 - sh * 0.5
    gx, gy = np.meshgrid(xs, ys)
    rad = max(2.0, min(radius_s, min(sw, sh) * 0.48))
    bx = max(1.0, sw * 0.5 - rad)
    by = max(1.0, sh * 0.5 - rad)
    qx = np.abs(gx) - bx
    qy = np.abs(gy) - by
    out_len = np.hypot(np.maximum(qx, 0.0), np.maximum(qy, 0.0))
    in_d = np.minimum(np.maximum(qx, qy), 0.0)
    sdf = out_len + in_d - rad

    # Smooth SDF gradient normal everywhere (continuous across corners & center, zero X-seam)
    ny_g, nx_g = np.gradient(sdf)
    gn = np.maximum(np.hypot(nx_g, ny_g), 1e-4)
    nx = nx_g / gn
    ny = ny_g / gn

    inside = sdf <= 0.5
    edge_w = np.clip(np.exp(sdf / max(2.8, bezel_s)), 0.0, 1.0) * inside
    light_dot = (-0.7071 * nx) + (-0.7071 * ny)
    rim_mask = np.exp(-np.abs(sdf + 0.9) * 1.15) * (sdf <= 1.0)
    hi_tl = np.clip((light_dot + 0.25) / 1.25, 0.0, 1.0) ** 1.4
    hi_br = np.clip((-light_dot - 0.15) / 0.85, 0.0, 1.0) ** 1.6
    res = (sdf, nx, ny, edge_w, rim_mask, hi_tl, hi_br, inside)
    if len(_GLASS_DISP_CACHE) > 28:
        _GLASS_DISP_CACHE.clear()
    _GLASS_DISP_CACHE[key] = res
    return res


def render_liquid_glass_refraction(w: int, h: int, radius: float, is_dark: bool,
                                   bd_rgb: np.ndarray, box_norm: tuple) -> QPixmap:
    """Render true optical edge-refracted Liquid Glass panel over the live backdrop RGB buffer."""
    scale = 0.5 if max(w, h) <= 900 else 0.36
    sw = max(36, int(round(w * scale)))
    sh = max(36, int(round(h * scale)))
    rs = (radius if radius > 0.0 else 30.0) * scale
    bezel = max(5.5, 22.0 * scale)
    sdf, nx, ny, edge_w, rim_mask, hi_tl, hi_br, _inside = _sdf_edge_field(sw, sh, rs, bezel)

    bh, bw_img = bd_rgb.shape[0], bd_rgb.shape[1]
    u0, v0, uw, vh = box_norm

    # Smooth continuous center magnification + curved bezel optical refraction
    disp_amp = max(7.0, min(bw_img, bh) * 0.055) * (edge_w ** 1.65)
    cx_m = ((np.arange(sw, dtype=np.float32) + 0.5) / sw - 0.5)[None, :]
    cy_m = ((np.arange(sh, dtype=np.float32) + 0.5) / sh - 0.5)[:, None]
    lens_pull = 1.0 - 0.055 * (1.0 - edge_w)
    ux_base = (u0 + (0.5 + cx_m * lens_pull) * uw) * (bw_img - 1) - nx * disp_amp
    vy_base = (v0 + (0.5 + cy_m * lens_pull) * vh) * (bh - 1) - ny * disp_amp

    chrom = 3.2 * (edge_w ** 1.65)
    def sample_chan(dx_off: float, dy_off: float, ch: int):
        sx = np.clip(np.rint(ux_base + nx * dx_off).astype(np.int32), 0, bw_img - 1)
        sy = np.clip(np.rint(vy_base + ny * dy_off).astype(np.int32), 0, bh - 1)
        return bd_rgb[sy, sx, ch].astype(np.float32)

    r_ch = sample_chan(chrom, chrom, 0)
    g_ch = sample_chan(0.0, 0.0, 1)
    b_ch = sample_chan(-chrom, -chrom, 2)

    # Smooth diagonal sheen across panel interior (C-infinity continuous, zero seam)
    diag_sheen = np.clip(0.5 - cx_m * 0.65 - cy_m * 0.65, 0.0, 1.0) ** 1.8

    if is_dark:
        # Warm obsidian-slate translucency that melts softly into backdrop bokeh without blue tint
        atten = 0.28 + 0.18 * (edge_w ** 1.35)
        glaze = 6.0 + 4.5 * diag_sheen + 4.5 * (edge_w ** 1.45)
        r_ch = np.clip(r_ch * atten + glaze + 2.0, 0.0, 255.0)
        g_ch = np.clip(g_ch * atten + glaze + 1.0, 0.0, 255.0)
        b_ch = np.clip(b_ch * atten + glaze, 0.0, 255.0)
        caustic = rim_mask * (22.0 * hi_tl + 12.0 * hi_br + 2.0)
    else:
        # Cool glacial frosted glass (no blinding paper-white washout)
        glaze = 24.0 + 12.0 * diag_sheen + 11.0 * edge_w
        r_ch = np.clip(r_ch * 0.64 + glaze, 0.0, 255.0)
        g_ch = np.clip(g_ch * 0.64 + glaze + 2.0, 0.0, 255.0)
        b_ch = np.clip(b_ch * 0.64 + glaze + 7.0, 0.0, 255.0)
        caustic = rim_mask * (92.0 * hi_tl + 54.0 * hi_br + 10.0)

    r_ch = np.clip(r_ch + caustic, 0.0, 255.0)
    g_ch = np.clip(g_ch + caustic, 0.0, 255.0)
    b_ch = np.clip(b_ch + caustic, 0.0, 255.0)

    alpha = np.where(sdf <= 0.0, 255.0, np.clip((1.0 - sdf) * 255.0, 0.0, 255.0))
    rgba = np.empty((sh, sw, 4), dtype=np.uint8)
    rgba[..., 0] = r_ch.astype(np.uint8)
    rgba[..., 1] = g_ch.astype(np.uint8)
    rgba[..., 2] = b_ch.astype(np.uint8)
    rgba[..., 3] = alpha.astype(np.uint8)

    qi = QImage(rgba.data, sw, sh, sw * 4, QImage.Format.Format_RGBA8888)
    scaled = QPixmap.fromImage(qi).scaled(w, h, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)

    out = QPixmap(w, h)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    r = radius if radius > 0.0 else 30.0
    clip = QPainterPath()
    clip.addRoundedRect(QRectF(0.0, 0.0, float(w), float(h)), r, r)
    p.setClipPath(clip)
    p.drawPixmap(0, 0, scaled)
    p.setClipping(False)
    draw_glass_bevel_rim(p, QRectF(0.0, 0.0, float(w), float(h)), r, is_dark=is_dark, width=1.05, alpha_mul=0.40 if is_dark else 0.62, chromatic=0.40)
    p.end()
    return out


def draw_apple_liquid_glass(painter: QPainter, rect: QRectF, radius: float = 28.0, is_dark: bool = True, fx=None,
                            veil: float = 1.0, hover: float = 0.0, press: float = 0.0):
    """Pure Material 3 opaque tonal surface container (zero frosted blur or glass rims)."""
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    r = float(radius) if radius > 0.0 else 24.0
    tok = m3_tokens(is_dark)
    col = tok["surface_container_highest"] if hover > 0.25 else tok["surface_container_high"]
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(col)
    painter.drawRoundedRect(rect, r, r)
    painter.restore()


class LiquidGlassButton(QPushButton):
    """Curved QPainter iOS 27 Liquid Glass push button with cursor optical lens, chromatic rim & ripple."""
    def __init__(self, text: str = "", variant: str = "glass", compact: bool = False, subtle: bool = False, parent=None):
        super().__init__(text, parent)
        self._variant = variant
        self._compact = bool(compact)
        self._subtle = bool(subtle)
        self._hv = 0.0
        self._goal = 0.0
        self._pr = 0.0
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def set_variant(self, variant: str):
        self._variant = variant
        self.update()

    def setObjectName(self, name: str):
        super().setObjectName(name)
        if name == "primaryGlassBtn":
            self._variant = "primary"
        elif name == "dangerGlassBtn":
            self._variant = "danger"
        self.update()

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.26
        pr_g = 1.0 if self.isDown() else 0.0
        self._pr += (pr_g - self._pr) * 0.35
        if abs(self._goal - self._hv) < 0.015 and abs(pr_g - self._pr) < 0.015:
            self._hv = self._goal
            self._pr = pr_g
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().mouseReleaseEvent(event)

    def sizeHint(self) -> QSize:
        pt = 8.4 if self._compact else 9.4
        f = QFont(FONT_FAMILY)
        f.setPointSizeF(pt)
        f.setWeight(QFont.Weight.Black)
        tw = QFontMetrics(f).horizontalAdvance(self.text().replace("&", ""))
        pad_x = 24 if self._compact else 34
        h = 30 if self._compact else 36
        return QSize(max(52 if self._compact else 76, tw + pad_x), max(h, super().minimumHeight()))

    def minimumSizeHint(self) -> QSize:
        return self.sizeHint()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        if w < 4.0 or h < 4.0:
            return
        hv = self._hv if self.isEnabled() else 0.0
        pr = self._pr if self.isEnabled() else 0.0
        ins = 1.0 + 0.8 * pr
        r = QRectF(ins, ins, w - 2.0 * ins, h - 2.0 * ins)
        rad = min(r.height() * 0.5, 22.0)
        dark = bool(SETTINGS.get("dark", True))
        var = self._variant
        checked = self.isCheckable() and self.isChecked()
        en_a = 1.0 if self.isEnabled() else 0.44

        bg = QLinearGradient(r.topLeft(), r.bottomRight())
        tok = m3_tokens(dark)
        if var in ("primary", "accent") or checked:
            pcol = tok["primary"]
            c0 = pcol.lighter(106) if hv > 0.05 else pcol
            c0.setAlpha(int((255 if self.isEnabled() else 120)))
            bg.setColorAt(0.0, c0)
            bg.setColorAt(1.0, c0)
            fg = _with_alpha(tok["on_primary"], int(255 * en_a))
            pen_use = Qt.PenStyle.NoPen
        elif var == "danger":
            bg_d = QColor(140, 38, 48, int(230 * en_a)) if dark else QColor(248, 214, 218)
            bg.setColorAt(0.0, bg_d.lighter(int(100 + 12 * hv)))
            bg.setColorAt(1.0, bg_d)
            fg = QColor("#FFDAD8") if dark else QColor("#8C1D18")
            pen_use = Qt.PenStyle.NoPen
        else:
            sc_use = tok["surface_container_highest"] if hv > 0.25 else tok["surface_container_high"]
            sc_mix = QColor(
                int(tok["surface_container_high"].red() + (tok["surface_container_highest"].red() - tok["surface_container_high"].red()) * hv),
                int(tok["surface_container_high"].green() + (tok["surface_container_highest"].green() - tok["surface_container_high"].green()) * hv),
                int(tok["surface_container_high"].blue() + (tok["surface_container_highest"].blue() - tok["surface_container_high"].blue()) * hv),
            )
            bg.setColorAt(0.0, sc_mix)
            bg.setColorAt(1.0, sc_mix)
            fg = _with_alpha(tok["on_surface"], int(255 * en_a))
            pen_use = QPen(tok["outline_variant"], 1.0) if (var == "pill" and not self._subtle) else Qt.PenStyle.NoPen

        p.setPen(pen_use)
        p.setBrush(bg)
        p.drawRoundedRect(r, rad, rad)

        f = QFont(FONT_FAMILY)
        f.setPointSizeF(8.3 if self._compact else 9.2)
        f.setWeight(QFont.Weight.Black)
        p.setFont(f)
        p.setPen(fg)
        txt = QFontMetrics(f).elidedText(self.text(), Qt.TextElideMode.ElideRight, max(8, int(r.width() - (16 if self._compact else 20))))
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, txt)


class LiquidGlassCapsuleFrame(QFrame):
    """Curved iOS 27 optical Liquid Glass container capsule with live cursor lens reflection."""
    def __init__(self, radius: float = 17.0, veil: float = 1.0, parent=None):
        super().__init__(parent)
        self.radius = float(radius)
        self.veil = float(veil)
        self.setMouseTracking(True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        if w < 4.0 or h < 4.0:
            return
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = min(self.radius, r.height() * 0.5)
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_high"])
        p.drawRoundedRect(r, rad, rad)


class LiquidGlassMenu(QMenu):
    """Translucent iOS 27 Liquid Glass context & options menu with cursor-lit pill highlights."""
    def __init__(self, title: str = "", parent=None):
        if isinstance(title, QWidget) and parent is None:
            parent = title
            title = ""
        super().__init__(title, parent)
        self.setWindowFlags(
            Qt.WindowType.Popup
            | Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.NoDropShadowWindowHint
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setMouseTracking(True)
        self._apply_glass_qss()

    def _apply_glass_qss(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        fg = tok["on_surface"].name()
        sel_fg = tok["on_primary"].name()
        dis_fg = _with_alpha(tok["on_surface_variant"], 100).name()
        sep = tok["outline_variant"].name()
        self.setStyleSheet(
            f"QMenu {{ background: transparent; border: none; padding: 8px 6px; color: {fg}; font-weight: 800; }} "
            f"QMenu::item {{ background: transparent; color: {fg}; padding: 8px 24px 8px 18px; border-radius: 14px; font-weight: 800; }} "
            f"QMenu::item:selected {{ background: transparent; color: {sel_fg}; }} "
            f"QMenu::item:disabled {{ color: {dis_fg}; }} "
            f"QMenu::separator {{ height: 1px; background: {sep}; margin: 5px 10px; }}"
        )

    def showEvent(self, event):
        self._apply_glass_qss()
        super().showEvent(event)

    def addMenu(self, *args):
        if len(args) == 1 and isinstance(args[0], str):
            sub = LiquidGlassMenu(args[0], self)
            super().addMenu(sub)
            return sub
        if len(args) == 2 and isinstance(args[1], str):
            sub = LiquidGlassMenu(args[1], self)
            sub.setIcon(args[0])
            super().addMenu(sub)
            return sub
        return super().addMenu(*args)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        if w > 4.0 and h > 4.0:
            dark = bool(SETTINGS.get("dark", True))
            tok = m3_tokens(dark)
            r = QRectF(1.5, 1.5, w - 3.0, h - 3.0)
            rad = min(20.0, min(r.width(), r.height()) * 0.42)
            p.setPen(QPen(tok["outline_variant"], 1.0))
            p.setBrush(tok["surface_container_high"])
            p.drawRoundedRect(r, rad, rad)
            act = self.activeAction()
            if act is not None and act.isEnabled() and not act.isSeparator():
                ar = QRectF(self.actionGeometry(act)).adjusted(4.0, 1.5, -4.0, -1.5)
                if ar.width() > 6.0 and ar.height() > 6.0:
                    arad = min(14.0, ar.height() * 0.5)
                    p.setPen(Qt.PenStyle.NoPen)
                    p.setBrush(tok["primary"])
                    p.drawRoundedRect(ar, arad, arad)
        p.end()
        super().paintEvent(event)

# -------------------------------------------------------------------------
# MEDIA SERVER CLIENTS - Navidrome / Subsonic / OpenSubsonic and Jellyfin
# (all network calls are blocking: the UI always runs them in a worker thread)
# -------------------------------------------------------------------------
class ServerError(Exception):
    pass

def _as_list(x):
    if x is None:
        return []
    return x if isinstance(x, list) else [x]

def normalize_server_url(url: str) -> str:
    url = (url or "").strip().rstrip("/")
    if url and not re.match(r"^https?://", url, re.I):
        local = re.match(r"^(localhost|\d{1,3}(\.\d{1,3}){3}|[^/]*:\d+)", url)
        url = ("http://" if local else "https://") + url
    return url

class SubsonicClient:
    """Navidrome, Gonic, Airsonic, ... (Subsonic / OpenSubsonic REST API, token auth)."""
    kind = "subsonic"
    ALBUM_SORTS = {"name": "alphabeticalByName", "newest": "newest", "random": "random",
                   "frequent": "frequent", "recent": "recent"}

    def __init__(self, url, user, token="", salt=""):
        self.url = normalize_server_url(url)
        self.user = user
        self.token = token
        self.salt = salt
        self.session = requests.Session()

    @classmethod
    def login(cls, url, user, password):
        salt = secrets.token_hex(8)
        token = hashlib.md5((password + salt).encode("utf-8")).hexdigest()   # protocol token; password is not kept
        client = cls(url, user, token, salt)
        client.ping()
        return client

    def export(self):
        return {"type": self.kind, "url": self.url, "user": self.user, "token": self.token, "salt": self.salt}

    def _params(self, extra=None):
        p = {"u": self.user, "t": self.token, "s": self.salt, "v": "1.16.1", "c": "OxygenMusic", "f": "json"}
        if extra:
            p.update(extra)
        return p

    def _get(self, endpoint, **params):
        try:
            r = self.session.get(f"{self.url}/rest/{endpoint}.view", params=self._params(params), timeout=15)
        except requests.RequestException as e:
            raise ServerError(f"Could not reach the server ({e.__class__.__name__})")
        if r.status_code != 200:
            raise ServerError(f"The server answered HTTP {r.status_code}")
        try:
            body = r.json()["subsonic-response"]
        except Exception:
            raise ServerError("That does not look like a Subsonic / Navidrome server")
        if body.get("status") != "ok":
            raise ServerError((body.get("error") or {}).get("message") or "The server refused the request")
        return body

    # --- normalised records -------------------------------------------------
    @staticmethod
    def _song(s):
        cover = s.get("coverArt") or (str(s["albumId"]) if s.get("albumId") else None)
        return {"id": str(s.get("id")), "title": s.get("title") or s.get("name") or "Unknown title",
                "artist": s.get("artist") or "", "album": s.get("album") or "",
                "album_id": str(s.get("albumId") or ""), "duration": int(s.get("duration") or 0),
                "track": int(s.get("track") or 0), "year": int(s.get("year") or 0), "cover": cover,
                "starred": bool(s.get("starred"))}

    @staticmethod
    def _album(a):
        return {"id": str(a.get("id")), "name": a.get("name") or a.get("title") or "Unknown album",
                "artist": a.get("artist") or "", "artist_id": str(a.get("artistId") or ""),
                "year": int(a.get("year") or 0), "songs": int(a.get("songCount") or 0),
                "cover": a.get("coverArt") or (str(a.get("id")) if a.get("id") else None)}

    @staticmethod
    def _artist(a):
        return {"id": str(a.get("id")), "name": a.get("name") or "Unknown artist",
                "albums": int(a.get("albumCount") or 0), "cover": a.get("coverArt")}

    @staticmethod
    def _playlist(p):
        return {"id": str(p.get("id")), "name": p.get("name") or "Playlist",
                "songs": int(p.get("songCount") or 0), "cover": p.get("coverArt")}

    # --- API ---------------------------------------------------------------
    def ping(self):
        self._get("ping")
        return True

    def albums(self, kind="name", offset=0, size=60):
        body = self._get("getAlbumList2", type=self.ALBUM_SORTS.get(kind, "alphabeticalByName"), size=size, offset=offset)
        return [self._album(a) for a in _as_list((body.get("albumList2") or {}).get("album"))]

    def artists(self):
        body = self._get("getArtists")
        out = []
        for idx in _as_list((body.get("artists") or {}).get("index")):
            out.extend(self._artist(a) for a in _as_list(idx.get("artist")))
        return out

    def artist(self, artist_id):
        a = self._get("getArtist", id=artist_id).get("artist") or {}
        return self._artist(a), [self._album(x) for x in _as_list(a.get("album"))]

    def album(self, album_id):
        a = self._get("getAlbum", id=album_id).get("album") or {}
        return self._album(a), [self._song(s) for s in _as_list(a.get("song"))]

    def playlists(self):
        body = self._get("getPlaylists")
        return [self._playlist(p) for p in _as_list((body.get("playlists") or {}).get("playlist"))]

    def playlist(self, playlist_id):
        p = self._get("getPlaylist", id=playlist_id).get("playlist") or {}
        return self._playlist(p), [self._song(s) for s in _as_list(p.get("entry"))]

    def search(self, query):
        r = self._get("search3", query=query, artistCount=12, albumCount=24, songCount=40).get("searchResult3") or {}
        return {"artists": [self._artist(a) for a in _as_list(r.get("artist"))],
                "albums": [self._album(a) for a in _as_list(r.get("album"))],
                "songs": [self._song(s) for s in _as_list(r.get("song"))]}

    def favorites(self):
        r = self._get("getStarred2").get("starred2") or {}
        return [self._song(s) for s in _as_list(r.get("song"))]

    def set_favorite(self, song_id, on=True):
        self._get("star" if on else "unstar", id=song_id)

    def stream_url(self, song_id):
        p = self._params({"id": song_id})
        p.pop("f", None)
        return f"{self.url}/rest/stream.view?{urlencode(p)}"

    def cover_url(self, cover_id, size=300):
        p = self._params({"id": cover_id, "size": size})
        p.pop("f", None)
        return f"{self.url}/rest/getCoverArt.view?{urlencode(p)}"

    def scrobble(self, song_id):
        try:
            self._get("scrobble", id=song_id, submission="true")
        except ServerError:
            pass


class JellyfinClient:
    kind = "jellyfin"
    SORTS = {"name": ("SortName", "Ascending"), "newest": ("DateCreated", "Descending"),
             "random": ("Random", "Ascending"), "frequent": ("PlayCount", "Descending"),
             "recent": ("DatePlayed", "Descending")}

    def __init__(self, url, user="", token="", user_id="", device_id=""):
        self.url = normalize_server_url(url)
        self.user = user
        self.token = token
        self.user_id = user_id
        self.device_id = device_id or ("oxygenmusic-" + uuid.uuid4().hex[:12])
        self.session = requests.Session()

    @property
    def _auth(self):
        v = f'MediaBrowser Client="OxygenMusic", Device="Linux", DeviceId="{self.device_id}", Version="1.0"'
        if self.token:
            v += f', Token="{self.token}"'
        return v

    def _request(self, method, path, params=None, json_body=None):
        headers = {"Authorization": self._auth, "X-Emby-Authorization": self._auth, "Accept": "application/json"}
        if self.token:
            headers["X-Emby-Token"] = self.token
        try:
            r = self.session.request(method, f"{self.url}/{path}", params=params, json=json_body, headers=headers, timeout=15)
        except requests.RequestException as e:
            raise ServerError(f"Could not reach the server ({e.__class__.__name__})")
        if r.status_code in (401, 403):
            raise ServerError("The server rejected the login (wrong username or password?)")
        if r.status_code != 200:
            raise ServerError(f"The server answered HTTP {r.status_code}")
        try:
            return r.json()
        except Exception:
            raise ServerError("That does not look like a Jellyfin server")

    @classmethod
    def login(cls, url, user, password):
        client = cls(url, user)
        data = client._request("POST", "Users/AuthenticateByName", json_body={"Username": user, "Pw": password})
        client.token = data.get("AccessToken") or ""
        client.user_id = (data.get("User") or {}).get("Id") or ""
        if not client.token or not client.user_id:
            raise ServerError("Jellyfin did not return a login token")
        return client

    def export(self):
        return {"type": self.kind, "url": self.url, "user": self.user, "token": self.token,
                "user_id": self.user_id, "device_id": self.device_id}

    def ping(self):
        self._request("GET", "System/Info")
        return True

    def _items(self, path="Items", **params):
        base = {"userId": self.user_id}
        base.update(params)
        return self._request("GET", path, params=base)

    @staticmethod
    def _has_img(i):
        return bool((i.get("ImageTags") or {}).get("Primary"))

    def _album(self, i):
        artists = i.get("AlbumArtists") or []
        return {"id": i.get("Id"), "name": i.get("Name") or "Unknown album",
                "artist": i.get("AlbumArtist") or (artists[0].get("Name") if artists else "") or "",
                "artist_id": (artists[0].get("Id") if artists else "") or "",
                "year": int(i.get("ProductionYear") or 0), "songs": int(i.get("ChildCount") or 0),
                "cover": i.get("Id") if self._has_img(i) else None}

    def _artist(self, i):
        return {"id": i.get("Id"), "name": i.get("Name") or "Unknown artist", "albums": 0,
                "cover": i.get("Id") if self._has_img(i) else None}

    def _playlist(self, i):
        return {"id": i.get("Id"), "name": i.get("Name") or "Playlist", "songs": int(i.get("ChildCount") or 0),
                "cover": i.get("Id") if self._has_img(i) else None}

    def _song(self, i):
        artists = i.get("Artists") or []
        cover = i.get("AlbumId") if i.get("AlbumPrimaryImageTag") else (i.get("Id") if self._has_img(i) else None)
        return {"id": i.get("Id"), "title": i.get("Name") or "Unknown title",
                "artist": (artists[0] if artists else i.get("AlbumArtist")) or "", "album": i.get("Album") or "",
                "album_id": i.get("AlbumId") or "", "duration": int((i.get("RunTimeTicks") or 0) / 10000000),
                "track": int(i.get("IndexNumber") or 0), "year": int(i.get("ProductionYear") or 0), "cover": cover,
                "starred": bool((i.get("UserData") or {}).get("IsFavorite"))}

    def favorites(self):
        data = self._items(IncludeItemTypes="Audio", Recursive="true", Filters="IsFavorite", SortBy="SortName", Limit=500)
        return [self._song(i) for i in _as_list(data.get("Items"))]

    def set_favorite(self, song_id, on=True):
        self._request("POST" if on else "DELETE", f"Users/{self.user_id}/FavoriteItems/{song_id}")

    def albums(self, kind="name", offset=0, size=60):
        sort, order = self.SORTS.get(kind, self.SORTS["name"])
        extra = {"Filters": "IsPlayed"} if kind == "recent" else {}
        data = self._items(IncludeItemTypes="MusicAlbum", Recursive="true", SortBy=sort, SortOrder=order,
                           StartIndex=offset, Limit=size, Fields="ChildCount", **extra)
        return [self._album(i) for i in _as_list(data.get("Items"))]

    def artists(self):
        data = self._items("Artists/AlbumArtists", SortBy="SortName", SortOrder="Ascending", Limit=3000)
        return [self._artist(i) for i in _as_list(data.get("Items"))]

    def artist(self, artist_id):
        data = self._items(IncludeItemTypes="MusicAlbum", Recursive="true", AlbumArtistIds=artist_id,
                           SortBy="ProductionYear,SortName", SortOrder="Descending", Fields="ChildCount")
        return {"id": artist_id, "name": ""}, [self._album(i) for i in _as_list(data.get("Items"))]

    def _item(self, item_id):
        items = _as_list(self._items(Ids=item_id, Fields="ChildCount").get("Items"))
        return items[0] if items else {"Id": item_id}

    def album(self, album_id):
        songs = self._items(ParentId=album_id, IncludeItemTypes="Audio", Recursive="true",
                            SortBy="ParentIndexNumber,IndexNumber,SortName")
        return self._album(self._item(album_id)), [self._song(i) for i in _as_list(songs.get("Items"))]

    def playlists(self):
        data = self._items(IncludeItemTypes="Playlist", Recursive="true", SortBy="SortName", Fields="ChildCount")
        return [self._playlist(i) for i in _as_list(data.get("Items"))]

    def playlist(self, playlist_id):
        songs = self._items(f"Playlists/{playlist_id}/Items")
        return self._playlist(self._item(playlist_id)), [self._song(i) for i in _as_list(songs.get("Items"))]

    def search(self, query):
        songs = self._items(SearchTerm=query, IncludeItemTypes="Audio", Recursive="true", Limit=40)
        albums = self._items(SearchTerm=query, IncludeItemTypes="MusicAlbum", Recursive="true", Limit=24)
        artists = self._items("Artists", searchTerm=query, Limit=12)
        return {"artists": [self._artist(i) for i in _as_list(artists.get("Items"))],
                "albums": [self._album(i) for i in _as_list(albums.get("Items"))],
                "songs": [self._song(i) for i in _as_list(songs.get("Items"))]}

    def stream_url(self, song_id):
        q = urlencode({"static": "true", "api_key": self.token, "DeviceId": self.device_id})
        return f"{self.url}/Audio/{song_id}/stream?{q}"

    def cover_url(self, cover_id, size=300):
        q = urlencode({"maxHeight": size, "quality": 90, "api_key": self.token})
        return f"{self.url}/Items/{cover_id}/Images/Primary?{q}"

    def scrobble(self, song_id):
        pass


def next_queue_position(i: int, n: int, shuffle: bool, repeat: str, rng=random):
    """Index of the song that follows position i, or None when playback should stop."""
    if n <= 0:
        return None
    if repeat == "one":
        return i if 0 <= i < n else 0
    if shuffle and n > 1:
        j = rng.randrange(n - 1)
        return j + 1 if j >= i else j          # any song except the current one
    if i + 1 < n:
        return i + 1
    return 0 if repeat == "all" else None

def make_client(cfg):
    """Rebuild a client from the saved login (no password involved)."""
    if not cfg or not cfg.get("url"):
        return None
    if cfg.get("type") == "jellyfin":
        return JellyfinClient(cfg["url"], cfg.get("user", ""), cfg.get("token", ""), cfg.get("user_id", ""), cfg.get("device_id", ""))
    return SubsonicClient(cfg["url"], cfg.get("user", ""), cfg.get("token", ""), cfg.get("salt", ""))

class VideoUrlWorker(QThread):
    """Finds a lightweight video-only stream (<= 720p H.264 <= 30fps) so playback stays fluid without stalls."""
    ready = pyqtSignal(str, int)

    def __init__(self, query: str, token: int, audio_seconds: float = 0.0, page_url: str = ""):
        super().__init__()
        self.query, self.token, self.audio_seconds = query, token, float(audio_seconds)
        self.page_url = page_url              # the exact YouTube page of the song -> perfectly matching video

    @staticmethod
    def duration_fits(video_s: int, audio_s: float) -> bool:
        """Reject compilations / loops: the video must be about as long as the song."""
        if audio_s <= 0 or video_s <= 0:
            return True
        return 0.6 * audio_s <= video_s <= 1.6 * audio_s + 30

    @staticmethod
    def _pick_light_video_url(info) -> str:
        if not info:
            return ""
        if info.get('url') and (info.get('height') or 0) <= 720 and (info.get('fps') or 30) <= 31:
            return info['url']
        vids = [f for f in (info.get('formats') or [])
                if f.get('vcodec') not in (None, 'none') and f.get('url')]
        if vids:
            def score(f):
                h = f.get('height') or 0
                fps = f.get('fps') or 30
                vc = str(f.get('vcodec') or '')
                proto = str(f.get('protocol') or '')
                in_res = 1 if 360 <= h <= 720 else (0 if h > 0 and h <= 720 else -1)
                low_fps = 1 if fps <= 31 else 0
                is_avc = 1 if vc.startswith('avc1') else 0
                direct = 1 if 'm3u8' not in proto else 0
                return (in_res, low_fps, direct, is_avc, h if h <= 720 else -h)
            return max(vids, key=score)['url']
        return info.get('url') or ""

    def run(self):
        try:
            import yt_dlp
            fmt = (
                'bestvideo[height<=720][fps<=30][vcodec^=avc1][protocol!=m3u8_native][protocol!=m3u8]/'
                'bestvideo[height<=720][vcodec^=avc1]/'
                'bestvideo[height<=720][fps<=30]/'
                'bestvideo[height<=720]/bestvideo[height<=480]/worst'
            )
            opts = {'quiet': True, 'no_warnings': True, 'skip_download': True, 'noplaylist': True, 'format': fmt}
            with yt_dlp.YoutubeDL(opts) as ydl:
                if self.page_url:                                 # the very video this audio came from: same timeline
                    try:
                        one = ydl.extract_info(self.page_url, download=False)
                        url = self._pick_light_video_url(one)
                        if url:
                            self.ready.emit(url, self.token)
                            return
                    except Exception:
                        pass                                      # fall back to searching
                info = ydl.extract_info(f"ytsearch3:{self.query}", download=False)
                for e in (info.get('entries') or []):
                    if not e:
                        continue
                    url = self._pick_light_video_url(e)
                    if url and self.duration_fits(int(e.get('duration') or 0), self.audio_seconds):
                        self.ready.emit(url, self.token)
                        return
            self.ready.emit("", self.token)
        except Exception:
            self.ready.emit("", self.token)

_DOT_CURSORS = {}
_DOT_CURSOR_PM = {}


def _rounded_poly_path(pts: list[QPointF], radii: list[float]) -> QPainterPath:
    """Build a closed QPainterPath with per-vertex quadratic corner rounding."""
    n = len(pts)
    path = QPainterPath()
    if n < 3:
        return path
    anchors = []
    for i in range(n):
        p_prev = pts[(i - 1) % n]
        p_curr = pts[i]
        p_next = pts[(i + 1) % n]
        rad = float(radii[i]) if i < len(radii) else 1.0
        v1 = p_prev - p_curr
        v2 = p_next - p_curr
        l1 = math.hypot(v1.x(), v1.y()) or 1.0
        l2 = math.hypot(v2.x(), v2.y()) or 1.0
        d1 = min(rad, l1 * 0.42)
        d2 = min(rad, l2 * 0.42)
        in_pt = QPointF(p_curr.x() + v1.x() / l1 * d1, p_curr.y() + v1.y() / l1 * d1)
        out_pt = QPointF(p_curr.x() + v2.x() / l2 * d2, p_curr.y() + v2.y() / l2 * d2)
        anchors.append((in_pt, p_curr, out_pt))
    path.moveTo(anchors[0][2])
    for i in range(1, n):
        in_pt, ctrl, out_pt = anchors[i]
        path.lineTo(in_pt)
        path.quadTo(ctrl, out_pt)
    path.lineTo(anchors[0][0])
    path.quadTo(anchors[0][1], anchors[0][2])
    path.closeSubpath()
    return path


def render_m3_cursor_pixmap(kind: str = "normal", hover_q: int = 0, press_q: int = 0, speed_q: int = 0, angle_q: int = 0) -> tuple[QPixmap, QPointF]:
    """Render 2x HiDPI Material 3 Pixel Cursor pixmap + logical hotspot (Pointer, Squircle Halo, Playhead, Grip, I-Beam, M3 Arc, Scrollbar Pill)."""
    dark = bool(SETTINGS.get("dark", True))
    tok = m3_tokens(dark)
    prim = tok["primary"]
    ang_q = int(angle_q) % 24 if kind == "sync" else 0
    hq = max(0, min(4, int(hover_q)))
    pq = max(0, min(4, int(press_q)))
    key = (str(kind), hq, pq, 0, ang_q, dark, int(ACCENT.rgb()))
    if key in _DOT_CURSOR_PM:
        return _DOT_CURSOR_PM[key]
    if len(_DOT_CURSOR_PM) > 512:
        for _ in range(96):
            try:
                _DOT_CURSOR_PM.pop(next(iter(_DOT_CURSOR_PM)))
            except StopIteration:
                break

    logical = 48
    dpr = 2.0
    pm = QPixmap(int(logical * dpr), int(logical * dpr))
    pm.setDevicePixelRatio(dpr)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing, True)

    cx, cy = logical / 2.0, logical / 2.0
    c = QPointF(cx, cy)
    hv, pr = hq / 4.0, pq / 4.0

    # Adaptive Material 3 Pixel cursor colors seeded from active tok["primary"]
    p_hi = QColor(
        min(255, int(prim.red() * 0.45 + 255 * 0.55)),
        min(255, int(prim.green() * 0.45 + 252 * 0.55)),
        min(255, int(prim.blue() * 0.45 + 245 * 0.55)),
    )
    p_edge = QColor(prim.darker(118))
    ink_dark = QColor(24, 18, 14, 215)

    # ------------------------------------------------------------------
    # 05 · Text · Pixel I-Beam
    # ------------------------------------------------------------------
    if kind == "text":
        h_half = 11.4
        cap_w = 4.8
        stem_w = 1.3
        cap_h = 1.8
        neck_y = h_half - cap_h - 1.6

        ibeam = QPainterPath()
        ibeam.moveTo(cx - cap_w + 0.9, cy - h_half)
        ibeam.lineTo(cx + cap_w - 0.9, cy - h_half)
        ibeam.quadTo(QPointF(cx + cap_w, cy - h_half), QPointF(cx + cap_w, cy - h_half + cap_h * 0.5))
        ibeam.quadTo(QPointF(cx + cap_w, cy - h_half + cap_h), QPointF(cx + cap_w - 0.9, cy - h_half + cap_h))
        ibeam.cubicTo(QPointF(cx + stem_w + 1.2, cy - h_half + cap_h), QPointF(cx + stem_w, cy - neck_y), QPointF(cx + stem_w, cy - neck_y + 1.0))
        ibeam.lineTo(cx + stem_w, cy + neck_y - 1.0)
        ibeam.cubicTo(QPointF(cx + stem_w, cy + neck_y), QPointF(cx + stem_w + 1.2, cy + h_half - cap_h), QPointF(cx + cap_w - 0.9, cy + h_half - cap_h))
        ibeam.quadTo(QPointF(cx + cap_w, cy + h_half - cap_h), QPointF(cx + cap_w, cy + h_half - cap_h * 0.5))
        ibeam.quadTo(QPointF(cx + cap_w, cy + h_half), QPointF(cx + cap_w - 0.9, cy + h_half))
        ibeam.lineTo(cx - cap_w + 0.9, cy + h_half)
        ibeam.quadTo(QPointF(cx - cap_w, cy + h_half), QPointF(cx - cap_w, cy + h_half - cap_h * 0.5))
        ibeam.quadTo(QPointF(cx - cap_w, cy + h_half - cap_h), QPointF(cx - cap_w + 0.9, cy + h_half - cap_h))
        ibeam.cubicTo(QPointF(cx - stem_w - 1.2, cy + h_half - cap_h), QPointF(cx - stem_w, cy + neck_y), QPointF(cx - stem_w, cy + neck_y - 1.0))
        ibeam.lineTo(cx - stem_w, cy - neck_y + 1.0)
        ibeam.cubicTo(QPointF(cx - stem_w, cy - neck_y), QPointF(cx - stem_w - 1.2, cy - h_half + cap_h), QPointF(cx - cap_w + 0.9, cy - h_half + cap_h))
        ibeam.quadTo(QPointF(cx - cap_w, cy - h_half + cap_h), QPointF(cx - cap_w, cy - h_half + cap_h * 0.5))
        ibeam.quadTo(QPointF(cx - cap_w, cy - h_half), QPointF(cx - cap_w + 0.9, cy - h_half))
        ibeam.closeSubpath()

        p.save()
        p.translate(0.0, 0.7)
        p.setPen(QPen(QColor(0, 0, 0, 95), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.setBrush(QColor(0, 0, 0, 65))
        p.drawPath(ibeam)
        p.restore()

        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(_with_alpha(prim, 72 if dark else 54), 3.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(ibeam)

        fill_g = QLinearGradient(QPointF(cx, cy - h_half), QPointF(cx, cy + h_half))
        fill_g.setColorAt(0.0, p_hi if dark else prim)
        fill_g.setColorAt(0.5, prim)
        fill_g.setColorAt(1.0, p_edge if not dark else prim)
        p.setBrush(QBrush(fill_g))
        p.setPen(QPen(ink_dark if not dark else QColor(28, 22, 18, 175), 1.05, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(ibeam)

        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 07 · Scrollbar ("Line Guider") · Slim Curve-Edged Capsule Pill
    # ------------------------------------------------------------------
    if kind in ("scrollbar_v", "scrollbar_h"):
        is_h = (kind == "scrollbar_h")
        pw = 24.0 if is_h else (4.6 - 0.6 * pr)
        ph = (4.6 - 0.6 * pr) if is_h else 24.0
        pr_rect = QRectF(cx - pw * 0.5, cy - ph * 0.5, pw, ph)
        cr = min(pw, ph) * 0.5
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(_with_alpha(prim, 64 if dark else 48))
        p.drawRoundedRect(pr_rect.adjusted(-2.2, -2.2, 2.2, 2.2), cr + 2.2, cr + 2.2)
        p.setBrush(prim)
        p.setPen(QPen(QColor(24, 18, 14, 175) if dark else QColor(44, 25, 4, 140), 0.9))
        p.drawRoundedRect(pr_rect, cr, cr)
        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 03 · Scrub · Expressive Playhead (vertical pill + < > micro-chevrons)
    # ------------------------------------------------------------------
    if kind == "scrub":
        nh = 12.2 - 0.8 * pr
        nw = 2.25
        rod = QRectF(cx - nw, cy - nh, nw * 2.0, nh * 2.0)

        # Micro chevrons < > flanking the vertical pill playhead
        for sgn in (-1.0, 1.0):
            tip_x = cx + sgn * 10.6
            mid_x = cx + sgn * 7.2
            chev = QPainterPath()
            chev.moveTo(mid_x, cy - 3.6)
            chev.lineTo(tip_x, cy)
            chev.lineTo(mid_x, cy + 3.6)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.setPen(QPen(QColor(0, 0, 0, 105), 3.1, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawPath(chev)
            p.setPen(QPen(prim, 1.85, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawPath(chev)

        # Warm Expressive halo + crisp solid tonal pill
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(_with_alpha(prim, 56))
        p.drawRoundedRect(rod.adjusted(-2.2, -2.0, 2.2, 2.0), nw + 2.2, nw + 2.2)

        p.save()
        p.translate(0.0, 0.8)
        p.setBrush(QColor(0, 0, 0, 95))
        p.drawRoundedRect(rod.adjusted(-0.5, -0.5, 0.5, 0.5), nw + 0.5, nw + 0.5)
        p.restore()

        pg = QLinearGradient(rod.topLeft(), rod.bottomLeft())
        pg.setColorAt(0.0, p_hi)
        pg.setColorAt(0.5, prim)
        pg.setColorAt(1.0, p_edge)
        p.setBrush(QBrush(pg))
        p.setPen(QPen(QColor(22, 18, 15, 195), 0.9))
        p.drawRoundedRect(rod, nw, nw)

        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 04 · Drag · Tactile Grip (outer ring, center prim dot, 4 arrowheads)
    # ------------------------------------------------------------------
    if kind in ("drag", "resize"):
        rg = 13.0 - 0.9 * pr

        p.setPen(QPen(QColor(0, 0, 0, 82), 2.4))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawEllipse(QPointF(cx, cy + 0.7), rg, rg)

        p.setBrush(_with_alpha(tok["surface_container"], 175 if dark else 210))
        p.setPen(QPen(_with_alpha(prim, 210), 1.35))
        p.drawEllipse(c, rg, rg)

        # 4 outward cardinal arrowheads (↑ ↓ ← →) inside the grip ring
        for dx, dy in ((1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0)):
            px, py = -dy, dx
            tip = QPointF(cx + dx * (rg - 2.3), cy + dy * (rg - 2.3))
            b1 = QPointF(cx + dx * (rg - 6.0) + px * 2.5, cy + dy * (rg - 6.0) + py * 2.5)
            b2 = QPointF(cx + dx * (rg - 6.0) - px * 2.5, cy + dy * (rg - 6.0) - py * 2.5)
            tri = QPainterPath()
            tri.moveTo(tip); tri.lineTo(b1); tri.lineTo(b2); tri.closeSubpath()
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor(0, 0, 0, 110))
            p.drawPath(tri.translated(0.0, 0.5))
            p.setBrush(p_hi if dark else tok["on_surface"])
            p.drawPath(tri)

        # Bold tactile primary center dot
        dot_r = 4.1 - 0.4 * pr
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(_with_alpha(prim, 75))
        p.drawEllipse(c, dot_r + 2.4, dot_r + 2.4)
        p.setBrush(prim)
        p.setPen(QPen(QColor(22, 18, 15, 190), 0.8))
        p.drawEllipse(c, dot_r, dot_r)

        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 06 · Sync · M3 Expressive Arc (thick 270° rotating arc + center dot)
    # ------------------------------------------------------------------
    if kind == "sync":
        rs = 10.6
        ang_deg = float(ang_q) * 15.0
        arc_box = QRectF(-rs, -rs, rs * 2.0, rs * 2.0)

        p.save()
        p.translate(cx, cy)
        p.rotate(ang_deg)

        arc_p = QPainterPath()
        arc_p.arcMoveTo(arc_box, 20.0)
        arc_p.arcTo(arc_box, 20.0, 265.0)

        # Soft M3 glow aura + dark contrast backing
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(_with_alpha(prim, 64), 6.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawPath(arc_p)
        p.setPen(QPen(QColor(0, 0, 0, 105), 4.6, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawPath(arc_p)
        p.setPen(QPen(prim, 3.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawPath(arc_p)

        # Solid center dot
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(prim)
        p.drawEllipse(QPointF(0.0, 0.0), 2.35, 2.35)
        p.restore()

        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 02 · Hover · Material Pill Halo (rounded squircle contour + peach glow)
    # ------------------------------------------------------------------
    if kind == "hover" or hv > 0.05:
        hv_eff = max(0.35, hv) if kind == "hover" else hv
        sq_half = 10.6 + 1.8 * hv_eff - 1.6 * pr
        sq_r = QRectF(cx - sq_half, cy - sq_half, sq_half * 2.0, sq_half * 2.0)
        sq_rad = sq_half * 0.64

        p.setBrush(Qt.BrushStyle.NoBrush)
        for w_g, a_g in ((6.2, int(44 * hv_eff)), (4.0, int(86 * hv_eff))):
            p.setPen(QPen(_with_alpha(prim, a_g), w_g, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawRoundedRect(sq_r, sq_rad, sq_rad)

        p.setBrush(_with_alpha(prim, int(18 * hv_eff)))
        p.setPen(QPen(QColor(0, 0, 0, int(92 * hv_eff)), 2.8))
        p.drawRoundedRect(sq_r, sq_rad, sq_rad)

        rim_g = QLinearGradient(sq_r.topLeft(), sq_r.bottomRight())
        rim_g.setColorAt(0.0, _with_alpha(p_hi, int(245 * hv_eff)))
        rim_g.setColorAt(0.55, _with_alpha(prim, int(238 * hv_eff)))
        rim_g.setColorAt(1.0, _with_alpha(p_edge, int(225 * hv_eff)))
        p.setPen(QPen(QBrush(rim_g), 1.85))
        p.drawRoundedRect(sq_r, sq_rad, sq_rad)

        p.end()
        res = (pm, QPointF(logical * 0.5, logical * 0.5))
        _DOT_CURSOR_PM[key] = res
        return res

    # ------------------------------------------------------------------
    # 01 · Default · Pixel Tonal Pointer (crisp ivory-cream + peach accent rim)
    # ------------------------------------------------------------------
    ox, oy = 12.0, 8.0
    arrow_pts = [
        QPointF(ox, oy),                  # sharp-rounded tip
        QPointF(ox + 0.8, oy + 18.0),     # bottom-left wing corner
        QPointF(ox + 5.7, oy + 13.7),     # inner left notch
        QPointF(ox + 9.2, oy + 20.5),     # swallowtail left bottom
        QPointF(ox + 12.6, oy + 18.9),    # swallowtail right bottom
        QPointF(ox + 9.0, oy + 12.1),     # inner right notch
        QPointF(ox + 15.5, oy + 11.2),    # right wing corner
    ]
    arrow = _rounded_poly_path(arrow_pts, [0.45, 1.35, 0.95, 1.25, 1.25, 0.95, 1.35])

    # Contact drop shadow
    p.save()
    p.translate(0.6, 1.45)
    p.setPen(QPen(QColor(0, 0, 0, 74 if dark else 60), 2.3, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
    p.setBrush(QColor(0, 0, 0, 76 if dark else 58))
    p.drawPath(arrow)
    p.restore()

    # Soft peach tonal outer halo
    p.setBrush(Qt.BrushStyle.NoBrush)
    p.setPen(QPen(_with_alpha(prim, 66 if dark else 48), 3.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
    p.drawPath(arrow)

    # Crisp Pixel cream/peach fill + dark contrast contour
    body_g = QLinearGradient(QPointF(ox, oy), QPointF(ox + 14.0, oy + 19.0))
    body_g.setColorAt(0.0, QColor(255, 253, 249))
    body_g.setColorAt(0.58, p_hi)
    body_g.setColorAt(1.0, QColor(
        min(255, int(prim.red() * 0.72 + 255 * 0.28)),
        min(255, int(prim.green() * 0.72 + 255 * 0.28)),
        min(255, int(prim.blue() * 0.72 + 255 * 0.28)),
    ))
    p.setBrush(QBrush(body_g))
    p.setPen(QPen(QColor(22, 16, 12, 232), 1.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
    p.drawPath(arrow)

    # Subtle inner primary rim sheen along top-left blade
    p.save()
    p.setClipPath(arrow)
    p.setPen(QPen(_with_alpha(prim, 145), 1.25, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
    p.drawLine(QPointF(ox + 1.5, oy + 2.4), QPointF(ox + 1.9, oy + 15.6))
    p.restore()

    p.end()
    res = (pm, QPointF(ox, oy))
    _DOT_CURSOR_PM[key] = res
    return res


def dot_cursor(kind: str = "normal", hover_q: int = 0, press_q: int = 0, speed_q: int = 0, angle_q: int = 0) -> QCursor:
    """Cached native QCursor built from the Material 3 Pixel cursor renderer."""
    dark = bool(SETTINGS.get("dark", True))
    ang_q = int(angle_q) % 24 if kind == "sync" else 0
    key = (str(kind), max(0, min(4, int(hover_q))), max(0, min(4, int(press_q))), 0, ang_q, dark, int(ACCENT.rgb()))
    if key in _DOT_CURSORS:
        return _DOT_CURSORS[key]
    pm, hs = render_m3_cursor_pixmap(kind, hover_q, press_q, speed_q, angle_q)
    cur = QCursor(pm, int(hs.x()), int(hs.y()))
    _DOT_CURSORS[key] = cur
    return cur


def dot_cursor_morph(from_state: str, to_state: str, step_q: int, angle_q: int = 0, steps: int = 5) -> QCursor:
    """Cached hardware-composited crossfade morph cursor frame with locked hotspot alignment."""
    step_q = max(0, min(steps, int(step_q)))
    if from_state == to_state or step_q >= steps:
        hq = 4 if to_state == "hover" else 0
        return dot_cursor(to_state, hover_q=hq, press_q=0, angle_q=angle_q)
    if step_q <= 0:
        hq = 4 if from_state == "hover" else 0
        return dot_cursor(from_state, hover_q=hq, press_q=0, angle_q=angle_q)
    dark = bool(SETTINGS.get("dark", True))
    ang_q = int(angle_q) % 24 if (to_state == "sync" or from_state == "sync") else 0
    app_inst = QApplication.instance()
    dpr = max(1.0, min(2.0, float(app_inst.devicePixelRatio() if app_inst is not None else 1.0)))
    key = ("morph", str(from_state), str(to_state), step_q, ang_q, dark, int(ACCENT.rgb()), int(round(dpr * 10)))
    if key in _DOT_CURSORS:
        return _DOT_CURSORS[key]
    t = step_q / float(steps)
    e = 1.0 - (1.0 - t) ** 4
    pm0, hs0 = render_m3_cursor_pixmap(from_state, hover_q=(4 if from_state == "hover" else 0), press_q=0, angle_q=ang_q)
    pm1, hs1 = render_m3_cursor_pixmap(to_state, hover_q=(4 if to_state == "hover" else 0), press_q=0, angle_q=ang_q)
    logical = 48
    pm = QPixmap(int(logical * dpr), int(logical * dpr))
    pm.setDevicePixelRatio(dpr)
    pm.fill(Qt.GlobalColor.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    cx = logical * 0.5
    cy = logical * 0.5
    for sub_pm, sub_hs, alpha, sc in (
        (pm0, hs0, (1.0 - e) ** 1.15, 1.0 - 0.22 * e),
        (pm1, hs1, e, 0.78 + 0.22 * e),
    ):
        if alpha <= 0.02:
            continue
        p.save()
        p.setOpacity(max(0.0, min(1.0, alpha)))
        p.translate(cx, cy)
        p.scale(sc, sc)
        p.translate(-sub_hs.x(), -sub_hs.y())
        p.drawPixmap(QPointF(0.0, 0.0), sub_pm)
        p.restore()
    p.end()
    cur = QCursor(pm, int(round(cx)), int(round(cy)))
    if len(_DOT_CURSORS) >= 320:
        _DOT_CURSORS.clear()
    _DOT_CURSORS[key] = cur
    return cur


class M3CursorOverlay(QWidget):
    """Floating hardware-composited Material 3 Pixel cursor overlay with smooth 200ms spring morph transitions."""
    LOGICAL_W = 80
    HALF = 40.0

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_NoSystemBackground, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setFixedSize(self.LOGICAL_W, self.LOGICAL_W)
        self._state = "normal"
        self._from_state = "normal"
        self._morph_t = 1.0
        self._hover_t = 0.0
        self._press_t = 0.0
        self._press_goal = 0.0
        self._ang_q = 0
        self._local_pos = QPointF(-200.0, -200.0)
        self._last_ts = time.monotonic()
        self._anim_timer = QTimer(self)
        self._anim_timer.setInterval(16)
        self._anim_timer.timeout.connect(self._step)
        self.hide()

    def set_preview_state(self, state: str, from_state: str | None = None, morph_t: float = 1.0, press_t: float = 0.0):
        """Deterministic state helper for offscreen testing & inspection."""
        self._from_state = str(from_state or state)
        self._state = str(state)
        self._morph_t = max(0.0, min(1.0, float(morph_t)))
        self._press_t = max(0.0, min(1.0, float(press_t)))
        self.update()

    def set_pointer_state(self, state: str, pressed: bool, local_pos: QPointF | None = None, ang_q: int = 0):
        state = str(state or "normal")
        dirty = False
        if state != self._state:
            self._from_state = self._state if self._morph_t >= 0.45 else self._from_state
            self._state = state
            self._morph_t = 0.0
            dirty = True
        pg = 1.0 if pressed else 0.0
        if abs(pg - self._press_goal) > 0.01:
            self._press_goal = pg
            dirty = True
        if state == "sync" and ang_q != self._ang_q:
            self._ang_q = int(ang_q)
            dirty = True
        if local_pos is not None:
            self._local_pos = QPointF(local_pos)
            self._sync_geometry()
        if dirty or state == "sync":
            self._last_ts = time.monotonic()
            if not self._anim_timer.isActive():
                self._anim_timer.start()
            self.update()

    def _current_hotspot(self, st: str) -> QPointF:
        return QPointF(12.0, 8.0) if st == "normal" else QPointF(24.0, 24.0)

    def _sync_geometry(self):
        # Always pin overlay center (HALF, HALF) directly over the true mouse coordinate
        # so pointer tips and centered shapes align seamlessly without hotspot drift during morphs.
        x = int(round(self._local_pos.x() - self.HALF))
        y = int(round(self._local_pos.y() - self.HALF))
        if self.x() != x or self.y() != y:
            self.move(x, y)

    def _step(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_ts))
        self._last_ts = now
        active = False
        if self._morph_t < 1.0:
            self._morph_t = min(1.0, self._morph_t + dt * 5.6)  # ~180ms smooth M3 expressive spring
            active = True
        dp = self._press_goal - self._press_t
        if abs(dp) > 0.008:
            self._press_t += dp * (1.0 - math.exp(-dt * 26.0))
            active = True
        else:
            self._press_t = self._press_goal
        if self._state == "sync":
            self._ang_q = int((now * 26.0) % 24)
            active = True
        self._sync_geometry()
        self.update()
        if not active:
            self._anim_timer.stop()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        # Smooth cubic-bezier(0.22, 1, 0.36, 1)-like ease-out with ultra-subtle spring settle
        t = self._morph_t
        e = 1.0 - (1.0 - t) ** 4
        press_sc = 1.0 - 0.14 * self._press_t

        def _draw_layer(st: str, alpha: float, sc: float):
            if alpha <= 0.015:
                return
            hq = 4 if st == "hover" else 0
            pm, hs = render_m3_cursor_pixmap(st, hover_q=hq, press_q=0, angle_q=self._ang_q)
            p.save()
            p.setOpacity(max(0.0, min(1.0, alpha)))
            p.translate(self.HALF, self.HALF)
            p.scale(sc * press_sc, sc * press_sc)
            p.translate(-hs.x(), -hs.y())
            p.drawPixmap(QPointF(0.0, 0.0), pm)
            p.restore()

        if self._from_state != self._state and t < 0.995:
            _draw_layer(self._from_state, (1.0 - e) ** 1.15, 1.0 - 0.24 * e)
            _draw_layer(self._state, e, 0.76 + 0.24 * e)
        else:
            _draw_layer(self._state, 1.0, 1.0)


def _read_local_cover_image(source: str = "", image_url: str = "") -> QImage:
    """Shared local sidecar / folder / ffmpeg embedded cover extractor (no duplication)."""
    img = None
    if image_url:
        try:
            resp = requests.get(image_url, timeout=7)
            if resp.ok and resp.content:
                cand = QImage.fromData(resp.content)
                if not cand.isNull():
                    img = cand
        except Exception:
            pass
    if img is None and source and not str(source).startswith(("http://", "https://")) and os.path.exists(source):
        base = os.path.splitext(source)[0]
        for ext in (".jpg", ".jpeg", ".png", ".webp"):
            p = base + ext
            if os.path.exists(p):
                cand = QImage(p)
                if not cand.isNull():
                    return cand
        folder = os.path.dirname(source)
        for name in ("cover.jpg", "cover.png", "folder.jpg", "folder.png"):
            p = os.path.join(folder, name)
            if os.path.exists(p):
                cand = QImage(p)
                if not cand.isNull():
                    return cand
        try:
            proc = subprocess.run(
                ['ffmpeg', '-nostats', '-loglevel', 'quiet', '-i', source,
                 '-an', '-vcodec', 'png', '-frames:v', '1', '-f', 'image2pipe', '-'],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, timeout=4,
                **_subproc_run_kwargs()
            )
            if proc.returncode == 0 and proc.stdout:
                cand = QImage.fromData(proc.stdout)
                if not cand.isNull():
                    return cand
        except Exception:
            pass
    return img


class CoverArtWorker(QThread):
    """Fetches stream cover art from a URL or extracts embedded/sidecar cover art from local audio files."""
    ready = pyqtSignal(object, int)

    def __init__(self, source: str, token: int, image_url: str = ""):
        super().__init__()
        self.source = source or ""
        self.token = int(token)
        self.image_url = image_url or ""

    def run(self):
        img = None
        try:
            img = _read_local_cover_image(self.source, self.image_url)
        except Exception:
            img = None
        self.ready.emit(img, self.token)


class AudioAnalysisWorker(QThread):
    analysis_ready = pyqtSignal(object)

    def __init__(self, source_uri: str, num_bars: int = 48):
        super().__init__()
        self.source_uri = source_uri
        self.num_bars = num_bars
        self._is_stopped = False
        self.proc = None

    def stop(self):
        self._is_stopped = True
        _kill_proc(self.proc)

    def run(self):
        try:
            cmd = ['ffmpeg', '-nostats', '-loglevel', 'quiet']
            if str(self.source_uri).startswith(('http://', 'https://')):
                cmd += ['-reconnect', '1', '-reconnect_streamed', '1', '-reconnect_delay_max', '2']
            cmd += [
                '-i', self.source_uri,
                '-t', '900', '-f', 'wav', '-ac', '1', '-ar', '16000', '-'
            ]
            self.proc = subprocess.Popen(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL,
                **_subproc_popen_kwargs()
            )
            raw_audio, _ = self.proc.communicate()

            if self._is_stopped or not raw_audio or len(raw_audio) < 1000:
                self.analysis_ready.emit(None)
                return

            sr, samples = wavfile.read(BytesIO(raw_audio))
            if samples.dtype != np.float32:
                peak = float(np.max(np.abs(samples)))
                samples = samples.astype(np.float32) / max(1.0, peak)

            hop = max(1, int(sr * 0.040))
            win_len = 2048
            total_chunks = len(samples) // hop
            if total_chunks == 0 or self._is_stopped:
                self.analysis_ready.emit(None)
                return

            padded = np.pad(samples, (win_len // 2, win_len // 2), mode='constant')
            hann = np.hanning(win_len).astype(np.float32)
            freqs = np.fft.rfftfreq(win_len, 1.0 / sr)
            centers = np.logspace(np.log10(35.0), np.log10(min(7200.0, sr * 0.46)), self.num_bars)
            hi = np.clip(np.searchsorted(freqs, centers), 1, len(freqs) - 1)
            lo = hi - 1
            denom = np.maximum(freqs[hi] - freqs[lo], 1e-6)
            alpha = ((centers - freqs[lo]) / denom).astype(np.float32)
            tilt = np.linspace(0.62, 2.35, self.num_bars, dtype=np.float32)

            spectrogram = np.zeros((total_chunks, self.num_bars), dtype=np.float32)
            offsets = np.arange(win_len)[None, :]
            block = 256
            for start in range(0, total_chunks, block):
                if self._is_stopped:
                    return
                end = min(total_chunks, start + block)
                idx = np.arange(start, end)[:, None] * hop + offsets
                frames = padded[idx] * hann
                mag = np.abs(np.fft.rfft(frames, axis=1))
                spectrogram[start:end] = (mag[:, lo] * (1.0 - alpha) + mag[:, hi] * alpha) * tilt

            spectrogram = spectrogram ** 0.58
            kernel = np.array([0.18, 0.64, 0.18], dtype=np.float32)
            for i in range(total_chunks):
                spectrogram[i] = np.convolve(spectrogram[i], kernel, mode='same')

            max_val = float(np.percentile(spectrogram, 97.5))
            if max_val > 1e-6:
                spectrogram = np.clip(spectrogram / max_val, 0.0, 1.0)

            if not self._is_stopped:
                self.analysis_ready.emit(spectrogram)
        except Exception:
            if not self._is_stopped:
                self.analysis_ready.emit(None)

_STREAM_HTTP = requests.Session()
_STREAM_HTTP.headers.update({
    "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/130.0.0.0 Safari/537.36",
})
try:
    from requests.adapters import HTTPAdapter
    _adapter = HTTPAdapter(pool_connections=16, pool_maxsize=32)
    _STREAM_HTTP.mount("https://", _adapter)
    _STREAM_HTTP.mount("http://", _adapter)
except Exception:
    pass

_RESOLVED_URL_CACHE: dict[str, dict] = {}
_RESOLVED_URL_LOCK = threading.Lock()
_YTMUSIC_CLIENT = None
_YTMUSIC_LOCK = threading.Lock()


def _get_ytmusic():
    global _YTMUSIC_CLIENT
    with _YTMUSIC_LOCK:
        if _YTMUSIC_CLIENT is None:
            from ytmusicapi import YTMusic
            _YTMUSIC_CLIENT = YTMusic()
        return _YTMUSIC_CLIENT


def saavn_decrypt_url(enc: str, hi320: bool = True) -> str:
    """Decrypt JioSaavn studio CDN encrypted_media_url locally via single-DES (3DES K*3)."""
    if not enc:
        return ""
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, modes
        from cryptography.hazmat.decrepit.ciphers import algorithms
        from cryptography.hazmat.primitives import padding

        raw = base64.b64decode(enc)
        key = b"38346591" * 3
        dec = Cipher(algorithms.TripleDES(key), modes.ECB()).decryptor()
        pt = dec.update(raw) + dec.finalize()
        unp = padding.PKCS7(64).unpadder()
        url = (unp.update(pt) + unp.finalize()).decode("utf-8").strip()
        if "_96.mp4" in url:
            return url.replace("_96.mp4", "_320.mp4" if hi320 else "_160.mp4")
        if "_160.mp4" in url and hi320:
            return url.replace("_160.mp4", "_320.mp4")
        return url
    except Exception:
        return ""


def _parse_dur_seconds(val) -> int:
    if isinstance(val, (int, float)):
        return max(0, int(val))
    s = str(val or "").strip()
    if not s:
        return 0
    if ":" in s:
        try:
            parts = [int(float(p)) for p in s.split(":")]
            return sum(p * (60 ** k) for k, p in enumerate(reversed(parts)))
        except Exception:
            return 0
    try:
        return max(0, int(float(s)))
    except Exception:
        return 0


def _token_relevance(query: str, hay: str) -> int:
    ql = (query or "").lower()
    hl = (hay or "").lower()
    q_tokens = [tok for tok in re.findall(r"[a-z0-9]+", ql) if len(tok) >= 2]
    if not q_tokens:
        return 0
    whole_words = set(re.findall(r"[a-z0-9]+", hl))
    hits = 0.0
    for tok in q_tokens:
        if tok in whole_words:
            hits += 1.0
        elif tok in hl:
            hits += 0.45
    return int(52 * (hits / float(len(q_tokens))))


def _is_video_noise(title: str, channel: str = "", query: str = "") -> bool:
    tl = (title or "").lower()
    cl = (channel or "").lower()
    ql = (query or "").lower()
    vid_terms = (
        "video song", "full video", "official video", "official music video", "lyric video",
        "lyrical video", "making of", "behind the scenes", "jukebox", "whatsapp status",
        "reaction", "trailer", "teaser", "interview", "status video", "shorts", "8d audio",
        "slowed", "reverb", "nightcore", "karaoke", "tutorial", "piano cover", "guitar cover",
    )
    return any((k in tl or k in cl) and (k not in ql) for k in vid_terms)


_EDITION_KW_RE = re.compile(
    r"\b(remix|lofi|lo-fi|slowed|reverb|unplugged|acoustic|instrumental|karaoke|bgm|mashup|reprise|sped\s*up|8d|live)\b",
    re.IGNORECASE,
)
_MOVIE_TAG_RE = re.compile(
    r"\s*(?:[\(\[]\s*(?:from\s+[^)\]]+|original\s+motion\s+picture[^)\]]*|motion\s+picture[^)\]]*|ost|"
    r"soundtrack[^)\]]*|tamil|hindi|telugu|malayalam|kannada|punjabi|feat\.?[^)\]]*|ft\.?[^)\]]*|"
    r"official[^)\]]*|lyric[^)\]]*|audio|video[^)\]]*|full\s*(?:song|audio|video)|4k|hd|hq|remastered)\s*[\)\]]"
    r"|\s+-\s*from\s+[\"']?[^-|\[\]]+$)",
    re.IGNORECASE,
)
_ARTIST_STOP_WORDS = {"artist", "official", "various", "audio", "studio", "music", "topic", "offline", "unknown", "track"}


def _phonetic_norm(text: str) -> str:
    """Fold Tamil/Hindi/English transliteration spelling variants into a canonical phonetic key."""
    s = re.sub(r"[^a-z0-9]+", " ", (text or "").lower()).strip()
    if not s:
        return ""
    for pat, rep in (
        ("dh", "d"), ("th", "t"), ("bh", "b"), ("kh", "k"), ("gh", "g"), ("ph", "p"), ("sh", "s"),
        ("aa", "a"), ("ae", "e"), ("ai", "e"), ("ea", "e"), ("ee", "i"), ("oo", "u"), ("ou", "u"), ("y", "i"),
    ):
        s = s.replace(pat, rep)
    words = [re.sub(r"(.)\1+", r"\1", w) for w in s.split() if w]
    return " ".join(words)


def _canonical_title_and_edition(raw_title: str) -> tuple[str, str]:
    t = html.unescape(str(raw_title or "")).strip()
    if not t:
        return "", ""
    editions = sorted({m.group(1).lower().replace("-", "").replace(" ", "") for m in _EDITION_KW_RE.finditer(t)})
    stripped = _CLEAN_TAG_RE.sub("", t)
    stripped = _MOVIE_TAG_RE.sub("", stripped)
    # Remove any leftover parenthetical edition/movie suffixes from title core for phonetic comparison
    core = re.sub(r"\s*[\(\[][^)\]]*[\)\]]", "", stripped).strip(" -|–")
    if len(core) < 3:
        core = stripped.strip(" -|–") or t
    return _phonetic_norm(core), "|".join(editions)


def _artist_token_set(artist: str) -> set[str]:
    low = html.unescape(str(artist or "")).lower()
    raw_parts = re.split(r"[,&/]|\bfeat\.?\b|\bft\.?\b|\bx\b", low)
    toks = set()
    for part in raw_parts:
        for w in re.findall(r"[a-z0-9]+", part):
            if len(w) >= 3 and w not in _ARTIST_STOP_WORDS:
                toks.add(_phonetic_norm(w) or w)
    return toks


def _tracks_are_duplicate(a: dict, b: dict) -> bool:
    if a is b:
        return True
    aid = str(a.get("id") or "").strip()
    bid = str(b.get("id") or "").strip()
    if aid and bid and aid == bid:
        return True
    alp = str(a.get("local_path") or "").strip()
    blp = str(b.get("local_path") or "").strip()
    if alp and blp and alp == blp:
        return True
    au = str(a.get("url") or "").strip()
    bu = str(b.get("url") or "").strip()
    if au and bu and au == bu:
        return True

    ca, eda = _canonical_title_and_edition(a.get("title") or a.get("raw_title") or "")
    cb, edb = _canonical_title_and_edition(b.get("title") or b.get("raw_title") or "")
    if not ca or ca != cb or eda != edb:
        return False

    arta = _artist_token_set(a.get("artist") or "")
    artb = _artist_token_set(b.get("artist") or "")
    if arta and artb and (arta & artb):
        return True

    da = int(a.get("duration") or 0)
    db = int(b.get("duration") or 0)
    if (not arta or not artb) or da == 0 or db == 0 or abs(da - db) <= 15:
        return True
    return False


def _track_dedup_priority(tr: dict) -> int:
    score = int(tr.get("official_score") or 0)
    src = str(tr.get("source") or "").lower()
    if src == "jiosaavn":
        score += 24
    elif src == "ytmusic":
        score += 14
    if tr.get("direct_url"):
        score += 45
    if tr.get("is_official"):
        score += 18
    if int(tr.get("duration") or 0) > 0:
        score += 12
    if tr.get("cover") or tr.get("thumb") or tr.get("local_cover"):
        score += 10
    title = str(tr.get("title") or "")
    if "(from " not in title.lower():
        score += 18
    return score


def dedupe_tracks(tracks: list[dict], existing: list[dict] | None = None, preserve_idx: int = -1) -> tuple[list[dict], int]:
    """Deduplicate tracks across title/movie tags/transliteration/lyricist variants, returning (unique_list, mapped_idx)."""
    seen_buckets: dict[tuple[str, str], list[dict]] = {}
    out: list[dict] = []
    mapped_idx = 0

    def _bucket_add(item: dict):
        key = _canonical_title_and_edition(item.get("title") or item.get("raw_title") or "")
        seen_buckets.setdefault(key, []).append(item)

    for ex in (existing or []):
        if isinstance(ex, dict):
            _bucket_add(ex)

    preserve_obj = tracks[preserve_idx] if (0 <= preserve_idx < len(tracks)) else None
    for idx, tr in enumerate(tracks or []):
        if not isinstance(tr, dict):
            continue
        key = _canonical_title_and_edition(tr.get("title") or tr.get("raw_title") or "")
        cands = seen_buckets.get(key) or []
        dup_of = next((c for c in cands if _tracks_are_duplicate(tr, c)), None)
        if dup_of is not None:
            # If this duplicate happens to be the user's clicked index in `out`, keep pointing to it
            if tr is preserve_obj:
                for oi, o in enumerate(out):
                    if o is dup_of:
                        mapped_idx = oi
                        break
            # Upgrade stored copy's playable/art fields if the incoming duplicate is richer (and came from same input list)
            elif existing is None:
                try:
                    oi = out.index(dup_of)
                    if _track_dedup_priority(tr) > _track_dedup_priority(dup_of) and preserve_obj is not dup_of:
                        out[oi] = tr
                        idx_b = cands.index(dup_of)
                        cands[idx_b] = tr
                except ValueError:
                    pass
            continue
        _bucket_add(tr)
        if tr is preserve_obj:
            mapped_idx = len(out)
        out.append(tr)
    return out, max(0, min(mapped_idx, max(0, len(out) - 1)))


def _saavn_item_to_track(item: dict, idx: int = 1, fallback_album: str = "", fallback_artist: str = "", query: str = "") -> dict | None:
    """Normalize a JioSaavn track object into an OxygenMusic playable song dict."""
    if not isinstance(item, dict):
        return None
    mi = item.get("more_info") or {}
    enc = mi.get("encrypted_media_url") or item.get("encrypted_media_url") or ""
    hi320 = str(mi.get("320kbps", item.get("320kbps", ""))).lower() == "true"
    direct = saavn_decrypt_url(enc, hi320=hi320) if enc else ""
    if not direct:
        return None
    raw_title = html.unescape(str(item.get("title") or item.get("song") or "")).strip()
    if not raw_title:
        return None
    if query and _is_video_noise(raw_title, "", query):
        return None
    clean_t = _CLEAN_TAG_RE.sub("", raw_title).strip(" -|") or raw_title
    sub_raw = html.unescape(str(item.get("subtitle") or "")).strip()
    amap = (mi.get("artistMap") or {}).get("primary_artists") or []
    artist = ", ".join(html.unescape(str(a.get("name") or "")).strip() for a in amap[:3] if a.get("name"))
    if not artist and " - " in sub_raw:
        artist = sub_raw.split(" - ", 1)[0].strip()
    if not artist:
        artist = html.unescape(str(mi.get("music") or item.get("primary_artists") or item.get("singers") or fallback_artist or "Studio Artist")).strip()
    album = html.unescape(str(mi.get("album") or item.get("album") or fallback_album or "")).strip() or clean_t
    dur = _parse_dur_seconds(mi.get("duration") or item.get("duration"))
    cov = str(item.get("image") or "").strip()
    if cov:
        cov = cov.replace("150x150", "500x500").replace("50x50", "500x500")
    rel = _token_relevance(query, f"{clean_t} {artist} {album}") if query else 20
    if dur and 75 <= dur <= 540:
        rel += 16
    elif dur and dur < 45:
        rel -= 50
    if query and ("(live" in raw_title.lower() or "live at" in raw_title.lower()) and "live" not in query.lower():
        rel -= 28
    return {
        "id": f"saavn:{item.get('id') or direct}",
        "track": idx,
        "title": clean_t,
        "raw_title": raw_title,
        "artist": artist or "Official Studio",
        "channel": html.unescape(str(mi.get("label") or "Studio Release")).strip(),
        "album": album,
        "duration": dur,
        "url": str(item.get("perma_url") or item.get("url") or direct),
        "direct_url": direct,
        "cover": cov,
        "thumb": cov,
        "source": "official",
        "is_official": True,
        "official_badge": "STUDIO 320K" if hi320 else "STUDIO AUDIO",
        "official_score": 152 + rel,
        "_orig_idx": idx,
    }


def _search_jiosaavn_official(query: str, limit: int = 25) -> list[dict]:
    """Query JioSaavn studio catalog for verified label-licensed 320 kbps original MP4/MP3 tracks."""
    out = []
    try:
        r = _STREAM_HTTP.get(
            "https://www.jiosaavn.com/api.php",
            params={
                "__call": "search.getResults",
                "_format": "json",
                "_marker": "0",
                "api_version": "4",
                "ctx": "web6dot0",
                "q": query,
                "n": str(min(30, max(10, limit))),
                "p": "1",
            },
            timeout=6,
        )
        if not r.ok:
            return []
        results = (r.json() or {}).get("results") or []
        for idx, item in enumerate(results, 1):
            tr = _saavn_item_to_track(item, idx=idx, query=query)
            if tr:
                out.append(tr)
    except Exception:
        return []
    return out


def _search_ytmusic_official_songs(query: str, limit: int = 20) -> list[dict]:
    """Query YouTube Music Song Shelf (filter='songs') for official Art Tracks without video uploads."""
    out = []
    try:
        ytm = _get_ytmusic()
        items = ytm.search(query, filter="songs", limit=min(25, max(8, limit))) or []
        for idx, item in enumerate(items, 1):
            if not isinstance(item, dict):
                continue
            vid = item.get("videoId") or ""
            raw_title = str(item.get("title") or "").strip()
            if not vid or not raw_title:
                continue
            artists = [str(a.get("name") or "").strip() for a in (item.get("artists") or []) if isinstance(a, dict) and a.get("name")]
            artist = ", ".join(artists[:3]) or "Official Artist"
            if _is_video_noise(raw_title, artist, query):
                continue
            clean_t = _CLEAN_TAG_RE.sub("", raw_title).strip(" -|") or raw_title
            alb_d = item.get("album") or {}
            album = str(alb_d.get("name") or "Official Audio").strip() if isinstance(alb_d, dict) else "Official Audio"
            dur = _parse_dur_seconds(item.get("duration_seconds") or item.get("duration"))
            thumbs = item.get("thumbnails") or []
            cov = str(thumbs[-1].get("url") or "") if thumbs else ""
            if "googleusercontent.com" in cov:
                cov = re.sub(r"=w\d+-h\d+", "=w544-h544", cov)
            elif not cov:
                cov = f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
            url = f"https://music.youtube.com/watch?v={vid}"
            rel = _token_relevance(query, f"{clean_t} {artist} {album}")
            if dur and 75 <= dur <= 540:
                rel += 16
            elif dur and dur < 45:
                rel -= 50
            out.append({
                "id": url,
                "track": idx,
                "title": clean_t,
                "raw_title": raw_title,
                "artist": artist,
                "channel": artist,
                "album": album,
                "duration": dur,
                "url": url,
                "direct_url": "",
                "cover": cov,
                "thumb": cov,
                "source": "official",
                "is_official": True,
                "official_badge": "OFFICIAL",
                "official_score": 148 + rel,
                "_orig_idx": idx,
            })
    except Exception:
        return []
    return out


def _ytm_best_thumb(thumbs: list | None, size: int = 544) -> str:
    cov = str(thumbs[-1].get("url") or "") if thumbs else ""
    if "googleusercontent.com" in cov:
        cov = re.sub(r"=w\d+-h\d+", f"=w{size}-h{size}", cov)
    return cov


def _search_ytmusic_artists(query: str, limit: int = 10) -> list[dict]:
    out = []
    try:
        ytm = _get_ytmusic()
        items = ytm.search(query, filter="artists", limit=limit) or []
        for idx, item in enumerate(items):
            if not isinstance(item, dict):
                continue
            name = str(item.get("artist") or item.get("name") or "").strip()
            bid = str(item.get("browseId") or "").strip()
            if not name or not bid:
                continue
            cov = _ytm_best_thumb(item.get("thumbnails"), 480)
            rel = _token_relevance(query, name)
            if name.lower().startswith(query.strip().lower()):
                rel += 25
            out.append({
                "id": f"ytm_artist:{bid}",
                "browse_id": bid,
                "name": name,
                "artist": "Artist",
                "albums": 0,
                "cover": cov,
                "source": "ytmusic",
                "kind": "artist",
                "_score": 110 + rel - idx * 2,
            })
    except Exception:
        return []
    return out


def _search_jiosaavn_artists(query: str, limit: int = 10) -> list[dict]:
    out = []
    try:
        r = _STREAM_HTTP.get(
            "https://www.jiosaavn.com/api.php",
            params={"__call": "search.getArtistResults", "_format": "json", "_marker": "0",
                    "api_version": "4", "ctx": "web6dot0", "q": query, "n": str(limit), "p": "1"},
            timeout=6,
        )
        if not r.ok:
            return []
        for idx, item in enumerate((r.json() or {}).get("results") or []):
            if not isinstance(item, dict):
                continue
            name = html.unescape(str(item.get("name") or "")).strip()
            sid = str(item.get("id") or "").strip()
            perma = str(item.get("perma_url") or "").strip()
            tok = perma.rstrip("/").split("/")[-1] if perma else ""
            if not name or not (sid or tok):
                continue
            cov = str(item.get("image") or "").strip()
            if cov:
                cov = cov.replace("50x50", "500x500").replace("150x150", "500x500")
            if "artist-default" in cov:
                cov = ""
            rel = _token_relevance(query, name)
            if name.lower().startswith(query.strip().lower()):
                rel += 25
            out.append({
                "id": f"saavn_artist:{sid or tok}",
                "saavn_id": sid,
                "saavn_token": tok,
                "perma_url": perma,
                "name": name,
                "artist": html.unescape(str(item.get("role") or "Artist")).strip(),
                "albums": 0,
                "cover": cov,
                "source": "saavn",
                "kind": "artist",
                "_score": 100 + rel - idx * 2,
            })
    except Exception:
        return []
    return out


def _search_ytmusic_albums(query: str, limit: int = 14) -> list[dict]:
    out = []
    try:
        ytm = _get_ytmusic()
        items = ytm.search(query, filter="albums", limit=limit) or []
        for idx, item in enumerate(items):
            if not isinstance(item, dict):
                continue
            title = str(item.get("title") or "").strip()
            bid = str(item.get("browseId") or "").strip()
            if not title or not bid:
                continue
            artists = [str(a.get("name") or "").strip() for a in (item.get("artists") or []) if isinstance(a, dict) and a.get("name")]
            art_s = ", ".join(artists[:3]) or "Album"
            try:
                yr = int(str(item.get("year") or "0")[:4] or 0)
            except Exception:
                yr = 0
            cov = _ytm_best_thumb(item.get("thumbnails"), 544)
            is_album = str(item.get("type") or "Album").lower() == "album"
            rel = _token_relevance(query, f"{title} {art_s}") + (14 if is_album else 0)
            out.append({
                "id": f"ytm_album:{bid}",
                "browse_id": bid,
                "playlist_id": str(item.get("playlistId") or "").strip(),
                "name": title,
                "title": title,
                "artist": art_s,
                "year": yr,
                "songs": 0,
                "cover": cov,
                "source": "ytmusic",
                "kind": "album",
                "_score": 115 + rel - idx * 2,
            })
    except Exception:
        return []
    return out


def _search_jiosaavn_albums(query: str, limit: int = 12) -> list[dict]:
    out = []
    try:
        r = _STREAM_HTTP.get(
            "https://www.jiosaavn.com/api.php",
            params={"__call": "search.getAlbumResults", "_format": "json", "_marker": "0",
                    "api_version": "4", "ctx": "web6dot0", "q": query, "n": str(limit), "p": "1"},
            timeout=6,
        )
        if not r.ok:
            return []
        for idx, item in enumerate((r.json() or {}).get("results") or []):
            if not isinstance(item, dict):
                continue
            title = html.unescape(str(item.get("title") or "")).strip()
            aid = str(item.get("id") or "").strip()
            if not title or not aid:
                continue
            mi = item.get("more_info") or {}
            amap = (mi.get("artistMap") or {}).get("primary_artists") or []
            art_s = ", ".join(html.unescape(str(a.get("name") or "")).strip() for a in amap[:3] if a.get("name"))
            if not art_s:
                art_s = html.unescape(str(mi.get("music") or item.get("subtitle") or "Album")).strip()
            try:
                yr = int(str(item.get("year") or "0")[:4] or 0)
            except Exception:
                yr = 0
            try:
                scnt = int(mi.get("song_count") or 0)
            except Exception:
                scnt = 0
            cov = str(item.get("image") or "").strip().replace("150x150", "500x500").replace("50x50", "500x500")
            rel = _token_relevance(query, f"{title} {art_s}") + (12 if scnt >= 3 else 0)
            out.append({
                "id": f"saavn_album:{aid}",
                "saavn_id": aid,
                "perma_url": str(item.get("perma_url") or "").strip(),
                "name": title,
                "title": title,
                "artist": art_s,
                "year": yr,
                "songs": scnt,
                "cover": cov,
                "source": "saavn",
                "kind": "album",
                "_score": 112 + rel - idx * 2,
            })
    except Exception:
        return []
    return out


def _search_online_collections(query: str, limit: int = 12) -> tuple[list[dict], list[dict]]:
    """Concurrently search official online Artists and Albums across YTMusic + JioSaavn."""
    with ThreadPoolExecutor(max_workers=4) as pool:
        f_ya = pool.submit(_search_ytmusic_artists, query, limit)
        f_sa = pool.submit(_search_jiosaavn_artists, query, limit)
        f_yal = pool.submit(_search_ytmusic_albums, query, limit)
        f_sal = pool.submit(_search_jiosaavn_albums, query, limit)
        ya = f_ya.result(timeout=7)
        sa = f_sa.result(timeout=7)
        yal = f_yal.result(timeout=7)
        sal = f_sal.result(timeout=7)

    artists, seen_art = [], {}
    for a in sorted((ya or []) + (sa or []), key=lambda x: -int(x.get("_score", 0))):
        k = re.sub(r"[^a-z0-9]+", " ", (a.get("name") or "").lower()).strip()
        if not k:
            continue
        if k in seen_art:
            cur = seen_art[k]
            if not cur.get("cover") and a.get("cover"):
                cur["cover"] = a["cover"]
            if not cur.get("browse_id") and a.get("browse_id"):
                cur["browse_id"] = a["browse_id"]
            if not cur.get("saavn_token") and a.get("saavn_token"):
                cur["saavn_token"] = a["saavn_token"]
            continue
        seen_art[k] = a
        artists.append(a)

    albums, seen_alb = [], {}
    for al in sorted((yal or []) + (sal or []), key=lambda x: -int(x.get("_score", 0))):
        nt = re.sub(r"[^a-z0-9]+", " ", re.sub(r"\([^)]*\)|\[[^\]]*\]", "", (al.get("name") or "")).lower()).strip()
        na = re.sub(r"[^a-z0-9]+", " ", (al.get("artist") or "").split(",")[0].lower()).strip()[:16]
        k = (nt, na) if nt else (al.get("id"), "")
        if k in seen_alb:
            cur = seen_alb[k]
            if not cur.get("cover") and al.get("cover"):
                cur["cover"] = al["cover"]
            if not cur.get("songs") and al.get("songs"):
                cur["songs"] = al["songs"]
            if not cur.get("saavn_id") and al.get("saavn_id"):
                cur["saavn_id"] = al["saavn_id"]
            continue
        seen_alb[k] = al
        albums.append(al)
    return artists[:limit], albums[:limit]


def _fetch_online_album_tracks(entry: dict) -> tuple[dict, list[dict]]:
    """Fetch complete metadata & playable tracks for a YTMusic or JioSaavn album."""
    info = dict(entry or {})
    tracks = []
    sid = str(info.get("saavn_id") or "")
    bid = str(info.get("browse_id") or "")
    if not sid and str(info.get("id") or "").startswith("saavn_album:"):
        sid = str(info["id"]).split(":", 1)[1]
    if not bid and str(info.get("id") or "").startswith("ytm_album:"):
        bid = str(info["id"]).split(":", 1)[1]

    if sid:
        try:
            r = _STREAM_HTTP.get(
                "https://www.jiosaavn.com/api.php",
                params={"__call": "content.getAlbumDetails", "_format": "json", "_marker": "0",
                        "api_version": "4", "ctx": "web6dot0", "albumid": sid},
                timeout=8,
            )
            if r.ok:
                data = r.json() or {}
                info["name"] = html.unescape(str(data.get("title") or info.get("name") or "Album")).strip()
                cov = str(data.get("image") or info.get("cover") or "").replace("150x150", "500x500").replace("50x50", "500x500")
                if cov:
                    info["cover"] = cov
                yr = str(data.get("year") or info.get("year") or "")[:4]
                if yr.isdigit():
                    info["year"] = int(yr)
                mi = data.get("more_info") or {}
                amap = (mi.get("artistMap") or {}).get("primary_artists") or []
                art = ", ".join(html.unescape(str(a.get("name") or "")).strip() for a in amap[:3] if a.get("name"))
                if art:
                    info["artist"] = art
                for idx, it in enumerate(data.get("list") or [], 1):
                    tr = _saavn_item_to_track(it, idx=idx, fallback_album=info["name"], fallback_artist=info.get("artist", ""))
                    if tr:
                        tracks.append(tr)
        except Exception:
            pass

    if not tracks and bid:
        try:
            ytm = _get_ytmusic()
            data = ytm.get_album(bid) or {}
            info["name"] = str(data.get("title") or info.get("name") or "Album").strip()
            cov = _ytm_best_thumb(data.get("thumbnails"), 544) or info.get("cover") or ""
            if cov:
                info["cover"] = cov
            artists = [str(a.get("name") or "").strip() for a in (data.get("artists") or []) if isinstance(a, dict) and a.get("name")]
            if artists:
                info["artist"] = ", ".join(artists[:3])
            yr = str(data.get("year") or info.get("year") or "")[:4]
            if yr.isdigit():
                info["year"] = int(yr)
            for idx, it in enumerate(data.get("tracks") or [], 1):
                if not isinstance(it, dict):
                    continue
                vid = str(it.get("videoId") or "").strip()
                title = str(it.get("title") or "").strip()
                if not vid or not title:
                    continue
                t_arts = [str(a.get("name") or "").strip() for a in (it.get("artists") or []) if isinstance(a, dict) and a.get("name")]
                t_art = ", ".join(t_arts[:3]) or info.get("artist") or "Artist"
                t_cov = _ytm_best_thumb(it.get("thumbnails"), 544) or cov or f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
                url = f"https://music.youtube.com/watch?v={vid}"
                tracks.append({
                    "id": url,
                    "track": int(it.get("trackNumber") or idx),
                    "title": title,
                    "raw_title": title,
                    "artist": t_art,
                    "album": info["name"],
                    "duration": _parse_dur_seconds(it.get("duration_seconds") or it.get("duration")),
                    "url": url,
                    "direct_url": "",
                    "cover": t_cov,
                    "thumb": t_cov,
                    "source": "official",
                    "is_official": True,
                    "official_badge": "OFFICIAL",
                })
        except Exception:
            pass
    tracks = dedupe_tracks(tracks)[0]
    info["songs"] = len(tracks)
    return info, tracks


def _fetch_online_artist_detail(entry: dict) -> tuple[dict, list[dict], list[dict]]:
    """Fetch Artist profile, Discography albums, and Top Songs for any online artist."""
    info = dict(entry or {})
    name = str(info.get("name") or "").strip()
    bid = str(info.get("browse_id") or "")
    tok = str(info.get("saavn_token") or "")
    if not bid and str(info.get("id") or "").startswith("ytm_artist:"):
        bid = str(info["id"]).split(":", 1)[1]
    if not tok and str(info.get("id") or "").startswith("saavn_artist:") and info.get("perma_url"):
        tok = str(info["perma_url"]).rstrip("/").split("/")[-1]

    if not bid and name:
        found = _search_ytmusic_artists(name, limit=1)
        if found:
            bid = found[0].get("browse_id") or ""
            if not info.get("cover") and found[0].get("cover"):
                info["cover"] = found[0]["cover"]

    albums, songs = [], []
    if bid:
        try:
            ytm = _get_ytmusic()
            data = ytm.get_artist(bid) or {}
            info["name"] = str(data.get("name") or name or "Artist").strip()
            cov = _ytm_best_thumb(data.get("thumbnails"), 544) or info.get("cover") or ""
            if cov:
                info["cover"] = cov
            for idx, it in enumerate((data.get("songs") or {}).get("results") or [], 1):
                if not isinstance(it, dict):
                    continue
                vid = str(it.get("videoId") or "").strip()
                t = str(it.get("title") or "").strip()
                if not vid or not t:
                    continue
                t_arts = [str(a.get("name") or "").strip() for a in (it.get("artists") or []) if isinstance(a, dict) and a.get("name")]
                alb = (it.get("album") or {}).get("name") if isinstance(it.get("album"), dict) else "Top Track"
                t_cov = _ytm_best_thumb(it.get("thumbnails"), 544) or cov or f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
                url = f"https://music.youtube.com/watch?v={vid}"
                songs.append({
                    "id": url,
                    "track": idx,
                    "title": t,
                    "raw_title": t,
                    "artist": ", ".join(t_arts[:3]) or info["name"],
                    "album": str(alb or "Top Track"),
                    "duration": _parse_dur_seconds(it.get("duration_seconds") or it.get("duration")),
                    "url": url,
                    "direct_url": "",
                    "cover": t_cov,
                    "thumb": t_cov,
                    "source": "official",
                    "is_official": True,
                    "official_badge": "OFFICIAL",
                })
            for sec_key in ("albums", "singles"):
                for al in (data.get(sec_key) or {}).get("results") or []:
                    abid = str(al.get("browseId") or "").strip()
                    atitle = str(al.get("title") or "").strip()
                    if not abid or not atitle:
                        continue
                    try:
                        yr = int(str(al.get("year") or "0")[:4] or 0)
                    except Exception:
                        yr = 0
                    acov = _ytm_best_thumb(al.get("thumbnails"), 544) or cov
                    albums.append({
                        "id": f"ytm_album:{abid}",
                        "browse_id": abid,
                        "name": atitle,
                        "title": atitle,
                        "artist": info["name"],
                        "year": yr,
                        "songs": 0,
                        "cover": acov,
                        "source": "ytmusic",
                        "kind": "album",
                    })
        except Exception:
            pass

    if (not albums or not songs) and (tok or name):
        try:
            if not tok and name:
                sa = _search_jiosaavn_artists(name, limit=1)
                tok = (sa[0].get("saavn_token") or "") if sa else ""
                if sa and not info.get("cover") and sa[0].get("cover"):
                    info["cover"] = sa[0]["cover"]
            if tok:
                r = _STREAM_HTTP.get(
                    "https://www.jiosaavn.com/api.php",
                    params={"__call": "webapi.get", "token": tok, "type": "artist",
                            "_format": "json", "_marker": "0", "api_version": "4", "ctx": "web6dot0"},
                    timeout=7,
                )
                if r.ok:
                    data = r.json() or {}
                    cov = str(data.get("image") or "").replace("150x150", "500x500").replace("50x50", "500x500")
                    if cov and not info.get("cover"):
                        info["cover"] = cov
                    if not songs:
                        for idx, it in enumerate(data.get("topSongs") or [], 1):
                            tr = _saavn_item_to_track(it, idx=idx, fallback_artist=info.get("name", name))
                            if tr:
                                songs.append(tr)
                    seen_al = {re.sub(r"[^a-z0-9]+", "", (a.get("name") or "").lower()) for a in albums}
                    for al in data.get("topAlbums") or []:
                        aid = str(al.get("id") or "").strip()
                        atitle = html.unescape(str(al.get("title") or "")).strip()
                        nk = re.sub(r"[^a-z0-9]+", "", atitle.lower())
                        if not aid or not atitle or nk in seen_al:
                            continue
                        seen_al.add(nk)
                        try:
                            yr = int(str(al.get("year") or "0")[:4] or 0)
                        except Exception:
                            yr = 0
                        acov = str(al.get("image") or cov or "").replace("150x150", "500x500").replace("50x50", "500x500")
                        albums.append({
                            "id": f"saavn_album:{aid}",
                            "saavn_id": aid,
                            "name": atitle,
                            "title": atitle,
                            "artist": info.get("name", name),
                            "year": yr,
                            "songs": 0,
                            "cover": acov,
                            "source": "saavn",
                            "kind": "album",
                        })
        except Exception:
            pass

    if not songs and name:
        songs = _search_jiosaavn_official(name, limit=24) or _search_ytmusic_official_songs(name, limit=24)
    songs = dedupe_tracks(songs)[0]
    for ni, tr in enumerate(songs, 1):
        tr["track"] = ni
    return info, albums, songs


class _StreamBufferEntry:
    """Progressive background HTTP stream downloader feeding RAM + disk cache simultaneously."""
    def __init__(self, key: str, remote_url: str, ext: str = "m4a", headers: dict | None = None):
        self.key = key
        self.remote_url = remote_url
        self.ext = (ext or "m4a").lstrip(".").lower()
        self.headers = dict(headers or {})
        self.cond = threading.Condition()
        self.data = bytearray()
        self.total_len: int | None = None
        self.content_type = self._mime_for(self.ext)
        self.done = False
        self.err = ""
        self._started = False
        self.cache_path = STREAM_CACHE_DIR / f"{self.key}.{self.ext}"

    @staticmethod
    def _mime_for(ext: str) -> str:
        return {
            "mp3": "audio/mpeg",
            "m4a": "audio/mp4",
            "mp4": "audio/mp4",
            "aac": "audio/aac",
            "flac": "audio/flac",
            "ogg": "audio/ogg",
            "opus": "audio/ogg",
            "webm": "audio/webm",
            "wav": "audio/wav",
        }.get(ext, "audio/mp4")

    def start(self):
        with self.cond:
            if self._started:
                return
            self._started = True
        t = threading.Thread(target=self._run, daemon=True)
        t.start()

    def _run(self):
        try:
            STREAM_CACHE_DIR.mkdir(parents=True, exist_ok=True)
            req_headers = dict(self.headers)
            resp = _STREAM_HTTP.get(self.remote_url, headers=req_headers, stream=True, timeout=(6, 18))
            resp.raise_for_status()
            ct = (resp.headers.get("Content-Type") or "").split(";")[0].strip()
            cl = resp.headers.get("Content-Length")
            with self.cond:
                if (ct and "audio" in ct) or ct == "application/octet-stream":
                    self.content_type = ct if "audio" in ct else self.content_type
                if cl and cl.isdigit():
                    self.total_len = int(cl)
                self.cond.notify_all()
            for chunk in resp.iter_content(chunk_size=65536):
                if not chunk:
                    continue
                with self.cond:
                    self.data.extend(chunk)
                    self.cond.notify_all()
            raw_bytes = bytes(self.data)
            if len(raw_bytes) > 8192:
                tmp = STREAM_CACHE_DIR / f"{self.key}.{self.ext}.part"
                tmp.write_bytes(raw_bytes)
                tmp.replace(self.cache_path)
                # Keep cache bounded to 24 most recent streamed tracks
                try:
                    files = sorted(
                        [p for p in STREAM_CACHE_DIR.iterdir() if p.is_file() and not p.name.endswith(".part")],
                        key=lambda p: p.stat().st_mtime, reverse=True,
                    )
                    for old in files[24:]:
                        old.unlink(missing_ok=True)
                except Exception:
                    pass
            with self.cond:
                self.total_len = len(raw_bytes)
                self.done = True
                self.cond.notify_all()
        except Exception as e:
            with self.cond:
                self.err = str(e)
                self.done = True
                self.cond.notify_all()

    def wait_until_complete(self, timeout: float = 12.0, stop_cb=None) -> bool:
        deadline = time.monotonic() + timeout
        with self.cond:
            while not self.done:
                if stop_cb and stop_cb():
                    return False
                rem = deadline - time.monotonic()
                if rem <= 0:
                    return False
                self.cond.wait(min(0.25, rem))
            return not self.err and len(self.data) > 4096


class _LocalProxyHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, format, *args):
        return

    def _handle(self, send_body: bool):
        path = (self.path or "").split("?", 1)[0]
        stem = os.path.splitext(os.path.basename(path))[0]
        proxy = getattr(self.server, "proxy_ref", None)
        entry = proxy.get_entry(stem) if proxy is not None else None
        if entry is None:
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return

        # Wait briefly for first chunk / headers (~200ms)
        deadline = time.monotonic() + 12.0
        with entry.cond:
            while not entry.data and not entry.done:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                entry.cond.wait(rem)
            if entry.err and not entry.data:
                self.send_response(502)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            total = entry.total_len
            ctype = entry.content_type

        rng_hdr = self.headers.get("Range") or ""
        start = 0
        end = (total - 1) if total is not None else None
        is_partial = False
        m = re.match(r"bytes=(\d+)-(\d*)", rng_hdr.strip())
        if m:
            is_partial = True
            start = int(m.group(1))
            if m.group(2):
                end = int(m.group(2))
            if total is not None and end is not None:
                end = min(end, total - 1)

        # Wait until requested offset is buffered
        with entry.cond:
            wait_end = time.monotonic() + 15.0
            while len(entry.data) <= start and not entry.done:
                rem = wait_end - time.monotonic()
                if rem <= 0:
                    break
                entry.cond.wait(rem)
            if is_partial and total is not None and start >= total:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{total}")
                self.send_header("Content-Length", "0")
                self.end_headers()
                return

        if is_partial and total is not None and end is not None:
            self.send_response(206)
            clen = max(0, end - start + 1)
            self.send_header("Content-Range", f"bytes {start}-{end}/{total}")
            self.send_header("Content-Length", str(clen))
            self.send_header("Accept-Ranges", "bytes")
        else:
            self.send_response(200)
            if total is not None and start == 0:
                self.send_header("Content-Length", str(total))
            self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Type", ctype)
        self.send_header("Connection", "close")
        self.end_headers()
        if not send_body:
            return

        pos = start
        try:
            while True:
                with entry.cond:
                    while len(entry.data) <= pos and not entry.done:
                        entry.cond.wait(0.5)
                    avail = len(entry.data)
                    lim = (end + 1) if (end is not None) else avail
                    to_read = min(avail, lim)
                    chunk = bytes(entry.data[pos:to_read]) if to_read > pos else b""
                    finished = entry.done
                if chunk:
                    self.wfile.write(chunk)
                    pos += len(chunk)
                elif finished or (end is not None and pos > end):
                    break
            self.wfile.flush()
        except Exception:
            pass

    def do_HEAD(self):
        self._handle(send_body=False)

    def do_GET(self):
        self._handle(send_body=True)


class LocalStreamProxy:
    """In-process localhost HTTP range + progressive SSD cache server for Spotify-speed playback."""
    def __init__(self):
        self._lock = threading.Lock()
        self._entries: dict[str, _StreamBufferEntry] = {}
        self._srv = None
        self.port = 0

    def ensure_started(self) -> int:
        with self._lock:
            if self._srv is None:
                srv = ThreadingHTTPServer(("127.0.0.1", 0), _LocalProxyHandler)
                srv.daemon_threads = True
                srv.proxy_ref = self
                self._srv = srv
                self.port = int(srv.server_address[1])
                threading.Thread(target=srv.serve_forever, daemon=True).start()
            return self.port

    def get_entry(self, key: str) -> _StreamBufferEntry | None:
        with self._lock:
            return self._entries.get(key)

    def find_cached_file(self, key: str) -> str:
        if not STREAM_CACHE_DIR.exists():
            return ""
        for p in sorted(STREAM_CACHE_DIR.glob(f"{key}.*"), key=lambda x: x.stat().st_mtime, reverse=True):
            if p.is_file() and p.stat().st_size > 16384 and not p.name.endswith((".part", ".ytdl")):
                return str(p)
        return ""

    def ensure_entry(self, key: str, remote_url: str, ext: str = "m4a", headers: dict | None = None) -> _StreamBufferEntry:
        self.ensure_started()
        with self._lock:
            ent = self._entries.get(key)
            if ent is None or (ent.err and not ent.data) or ent.remote_url != remote_url:
                ent = _StreamBufferEntry(key, remote_url, ext=ext, headers=headers)
                self._entries[key] = ent
                if len(self._entries) > 24:
                    oldest_k = next(iter(self._entries))
                    if oldest_k != key:
                        self._entries.pop(oldest_k, None)
        ent.start()
        return ent

    def play_url_for(self, key: str, remote_url: str, ext: str = "m4a", headers: dict | None = None) -> str:
        cached = self.find_cached_file(key)
        if cached:
            return cached
        port = self.ensure_started()
        self.ensure_entry(key, remote_url, ext=ext, headers=headers)
        clean_ext = (ext or "m4a").lstrip(".").lower()
        return f"http://127.0.0.1:{port}/stream/{key}.{clean_ext}"

    def wait_until_cached(self, url_or_key: str, timeout: float = 14.0, stop_cb=None) -> str:
        stem = os.path.splitext(os.path.basename(str(url_or_key).split("?", 1)[0]))[0]
        cached = self.find_cached_file(stem)
        if cached:
            return cached
        ent = self.get_entry(stem)
        if ent is not None and ent.wait_until_complete(timeout=timeout, stop_cb=stop_cb):
            if ent.cache_path.exists():
                return str(ent.cache_path)
        return ""


_STREAM_PROXY = None
_STREAM_PROXY_LOCK = threading.Lock()


def get_stream_proxy() -> LocalStreamProxy:
    global _STREAM_PROXY
    with _STREAM_PROXY_LOCK:
        if _STREAM_PROXY is None:
            _STREAM_PROXY = LocalStreamProxy()
        return _STREAM_PROXY


def resolve_audio_stream(url: str, direct_url: str = "", title: str = "", artist: str = "", cover: str = "") -> tuple[bool, str, str, str, str, str]:
    """Resolve and progressively start buffering audio URL in <300ms (JioSaavn/Archive) or cached YTMusic."""
    proxy = get_stream_proxy()
    src_key_str = direct_url or url
    key = hashlib.md5(src_key_str.encode("utf-8")).hexdigest()[:16]

    cached = proxy.find_cached_file(key)
    if cached:
        return True, cached, title or "Online Stream", cover, artist, ""

    if direct_url:
        ext = os.path.splitext(direct_url.split("?")[0])[1].lstrip(".").lower() or "m4a"
        play_target = proxy.play_url_for(key, direct_url, ext=ext)
        return True, play_target, title or "Studio Audio", cover, artist, ""

    # Check 2-hour resolved CDN URL cache before calling yt-dlp
    now = time.monotonic()
    with _RESOLVED_URL_LOCK:
        hit = _RESOLVED_URL_CACHE.get(url)
        if hit and (now - hit["ts"]) < 7200:
            play_target = proxy.play_url_for(key, hit["direct_url"], ext=hit["ext"], headers=hit.get("headers"))
            return True, play_target, hit["title"] or title, hit["thumb"] or cover, hit["artist"] or artist, ""

    try:
        import yt_dlp
        opts = {
            "format": "bestaudio[ext=m4a]/bestaudio[ext=webm]/bestaudio/best",
            "quiet": True,
            "no_warnings": True,
            "noplaylist": True,
            "skip_download": True,
        }
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False)
            if not info:
                return False, "", "", "", "", "Could not resolve audio stream."
            audio_url = info.get("url") or ""
            if not audio_url:
                fmts = [f for f in (info.get("formats") or []) if f.get("acodec") != "none" and f.get("url")]
                if fmts:
                    audio_url = fmts[-1]["url"]
            if not audio_url:
                return False, "", "", "", "", "No playable audio format found."
            ext = str(info.get("ext") or "m4a").lower()
            hdrs = dict(info.get("http_headers") or {})
            r_title = str(info.get("title") or title or "Official Audio")
            r_thumb = str(info.get("thumbnail") or cover or "")
            if not r_thumb and info.get("thumbnails"):
                r_thumb = str(info["thumbnails"][-1].get("url") or "")
            r_artist = str(info.get("artist") or info.get("creator") or info.get("uploader") or artist or "")
            with _RESOLVED_URL_LOCK:
                _RESOLVED_URL_CACHE[url] = {
                    "direct_url": audio_url, "ext": ext, "headers": hdrs,
                    "title": r_title, "thumb": r_thumb, "artist": r_artist, "ts": time.monotonic(),
                }
            play_target = proxy.play_url_for(key, audio_url, ext=ext, headers=hdrs)
            return True, play_target, r_title, r_thumb, r_artist, ""
    except Exception as e:
        return False, "", "", "", "", str(e)


class SearchWorker(QThread):
    results_signal = pyqtSignal(bool, list, str)

    def __init__(self, query: str):
        super().__init__()
        self.query = query

    def run(self):
        try:
            saavn = _search_jiosaavn_official(self.query, limit=10)
            results = []
            for x in saavn[:10]:
                dur_s = int(x.get("duration") or 0)
                dur_str = f"{dur_s//60}:{dur_s%60:02d}" if dur_s else "--:--"
                results.append({
                    "title": f"{x['title']} - {x['artist']}".strip(" -"),
                    "url": x["url"],
                    "direct_url": x.get("direct_url", ""),
                    "cover": x.get("cover", ""),
                    "artist": x.get("artist", ""),
                    "duration": dur_str,
                })
            if len(results) < 5:
                for x in _search_ytmusic_official_songs(self.query, limit=8):
                    dur_s = int(x.get("duration") or 0)
                    dur_str = f"{dur_s//60}:{dur_s%60:02d}" if dur_s else "--:--"
                    results.append({
                        "title": f"{x['title']} - {x['artist']}".strip(" -"),
                        "url": x["url"],
                        "direct_url": "",
                        "cover": x.get("cover", ""),
                        "artist": x.get("artist", ""),
                        "duration": dur_str,
                    })
                    if len(results) >= 10:
                        break
            self.results_signal.emit(True, results, "")
        except Exception as e:
            self.results_signal.emit(False, [], str(e))

DL_FORMATS = [
    ("MP3 320 kbps", "mp3_320", "mp3", "320"),
    ("FLAC Lossless", "flac", "flac", "0"),
    ("M4A Best AAC", "m4a", "m4a", "0"),
]


_OFFICIAL_LABELS = (
    "vevo", "official", "t-series", "sony music", "think music", "aditya music",
    "zee music", "saregama", "lahari", "warner music", "universal music", "divo music",
    "muzik 247", "sun pictures", "yrf", "tips official", "tips music", "eros now",
    "anand audio", "junglee music", "speed records",
)
_NOISE_PENALTIES = (
    "reaction", "review", "interview", "trailer", "teaser", "whatsapp", "status",
    "shorts", "behind the scenes", "making of", "8d audio", "bass boosted",
    "slowed", "reverb", "nightcore", "karaoke", "tutorial", "piano cover", "guitar cover",
)
_CLEAN_TAG_RE = re.compile(
    r"\s*[\(\[]\s*(?:official\s*(?:music\s*)?(?:audio|video|lyric\s*video|lyrics?|mv)|"
    r"lyric\s*video|lyrics?|full\s*(?:song|audio|video)|4k|hd|hq|audio)\s*[\)\]]",
    re.IGNORECASE,
)


def score_official_search_entry(raw_title: str, channel: str, query: str, source: str, dur_s: int):
    """Detect Official studio/Topic tracks, strip redundant brackets, and return (clean_title, is_official, badge, score)."""
    rt = str(raw_title or "").strip()
    ch = str(channel or "").strip()
    ql = (query or "").lower().strip()
    tl = rt.lower()
    cl = ch.lower()

    is_topic = cl.endswith(" - topic")
    is_official_chan = (
        is_topic
        or ("vevo" in cl)
        or ("official" in cl)
        or any(lbl in cl for lbl in _OFFICIAL_LABELS)
    )
    has_official_title = any(k in tl for k in ("official audio", "official music video", "official lyric", "official video", "provided to youtube"))
    noise_hit = any((kw in tl or kw in cl) and (kw not in ql) for kw in _NOISE_PENALTIES)

    is_official = (source in ("youtube", "soundcloud")) and not noise_hit and (is_topic or is_official_chan or has_official_title)
    if source == "archive":
        is_official = True

    score = 0
    if is_topic:
        score += 130
    elif is_official and ("official audio" in tl or "vevo" in cl):
        score += 105
    elif is_official:
        score += 78
    if noise_hit:
        score -= 95
    if dur_s and 75 <= dur_s <= 540:
        score += 18
    elif dur_s and dur_s < 45:
        score -= 60
    # Token query match bonus
    q_tokens = [tok for tok in re.findall(r"[a-z0-9]+", ql) if len(tok) >= 2]
    if q_tokens:
        hay = f"{tl} {cl}"
        hits = sum(1 for tok in q_tokens if tok in hay)
        score += int(42 * (hits / float(len(q_tokens))))

    clean = _CLEAN_TAG_RE.sub("", rt).strip(" -|") or rt
    badge = "OFFICIAL" if is_official else ("FLAC" if source == "archive" else ("SOUNDCLOUD" if source == "soundcloud" else ""))
    if is_topic and ch:
        clean_artist = ch[:-8].strip()
    else:
        clean_artist = ""
    return clean, clean_artist, bool(is_official), badge, int(score)


class DiscoverSearchWorker(QThread):
    """Searches official studio audio catalogs (JioSaavn 320k, YTMusic Art Tracks, SoundCloud, Internet Archive) + Artists & Albums."""
    results_signal = pyqtSignal(bool, list, str)
    collections_signal = pyqtSignal(list, list)  # artists, albums

    def __init__(self, query: str, source: str = "official", limit: int = 35, include_collections: bool = False):
        super().__init__()
        self.query = (query or "").strip()
        self.source = source or "official"
        if self.source == "youtube":
            self.source = "official"
        self.limit = max(10, min(50, int(limit or 35)))
        self.include_collections = bool(include_collections)

    def run(self):
        try:
            col_future = None
            col_pool = None
            if self.include_collections and self.source in ("all", "official", "youtube"):
                col_pool = ThreadPoolExecutor(max_workers=1)
                col_future = col_pool.submit(_search_online_collections, self.query, 12)
            if self.source == "archive":
                self._search_archive()
            elif self.source == "soundcloud":
                self._search_ytdlp()
            else:
                self._search_official_studio()
            if col_future is not None:
                try:
                    arts, albs = col_future.result(timeout=8)
                except Exception:
                    arts, albs = [], []
                finally:
                    if col_pool is not None:
                        col_pool.shutdown(wait=False)
                self.collections_signal.emit(arts or [], albs or [])
        except Exception as e:
            self.results_signal.emit(False, [], str(e))

    def _search_official_studio(self):
        with ThreadPoolExecutor(max_workers=2) as pool:
            headroom = min(40, self.limit + 16)
            f_saavn = pool.submit(_search_jiosaavn_official, self.query, min(30, headroom))
            f_ytm = pool.submit(_search_ytmusic_official_songs, self.query, min(28, headroom))
            try:
                saavn_list = f_saavn.result(timeout=7) or []
            except Exception:
                saavn_list = []
            try:
                ytm_list = f_ytm.result(timeout=8) or []
            except Exception:
                ytm_list = []

        if not (saavn_list or ytm_list):
            # Emergency strict audio-only topic fallback
            self._search_ytdlp(strict_audio_only=True)
            return

        # Rank best studio quality first, then canonical phonetic deduplication (strips movie tags & lyricist swaps)
        combined = sorted(
            saavn_list + ytm_list,
            key=lambda x: (-int(x.get("official_score", 0)), 0 if x.get("direct_url") else 1, int(x.get("_orig_idx", 0))),
        )
        merged = dedupe_tracks(combined)[0]
        for ni, tr in enumerate(merged[: self.limit], 1):
            tr["track"] = ni
        self.results_signal.emit(True, merged[: self.limit], "")

    def _search_ytdlp(self, strict_audio_only: bool = False):
        import yt_dlp
        prefix = f"scsearch{self.limit}:" if self.source == "soundcloud" else f"ytsearch{self.limit}:"
        q_term = f"{self.query} official audio" if strict_audio_only and "audio" not in self.query.lower() else self.query
        src_label = "SoundCloud" if self.source == "soundcloud" else "Official Audio"
        opts = {'quiet': True, 'extract_flat': True, 'skip_download': True, 'no_warnings': True}
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(f"{prefix}{q_term}", download=False)
            entries = (info or {}).get('entries') or []
            out = []
            for idx, item in enumerate(entries, 1):
                if not item:
                    continue
                raw_title = item.get('title') or 'Unknown Title'
                vid = item.get('id') or ""
                url = item.get('webpage_url') or item.get('url')
                if not url and vid and self.source != "soundcloud":
                    url = f"https://music.youtube.com/watch?v={vid}"
                if not url:
                    continue
                channel = item.get('channel') or item.get('uploader') or item.get('artist') or ""
                if strict_audio_only and _is_video_noise(raw_title, channel, self.query):
                    continue
                dur = int(item.get('duration') or 0)
                cleaned_raw, topic_artist, is_off, off_badge, off_score = score_official_search_entry(
                    raw_title, channel, self.query, "soundcloud" if self.source == "soundcloud" else "youtube", dur
                )
                a, clean_t = split_track_title(cleaned_raw)
                thumb = item.get('thumbnail') or ""
                if not thumb and item.get('thumbnails'):
                    thumb = item['thumbnails'][-1].get('url') or ""
                if not thumb and vid and self.source != "soundcloud":
                    thumb = f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg"
                final_artist = topic_artist or a or channel or src_label
                out.append({
                    'id': url,
                    'track': idx,
                    'title': clean_t or cleaned_raw or raw_title,
                    'raw_title': raw_title,
                    'artist': final_artist,
                    'channel': channel,
                    'album': ("Official Art Track" if channel.lower().endswith(" - topic") else ("Official Audio" if is_off else src_label)),
                    'duration': dur,
                    'url': url,
                    'direct_url': '',
                    'cover': thumb,
                    'thumb': thumb,
                    'source': self.source,
                    'is_official': is_off,
                    'official_badge': off_badge,
                    'official_score': off_score,
                    '_orig_idx': idx,
                })
            out.sort(key=lambda x: (-int(x.get('official_score', 0)), int(x.get('_orig_idx', 0))))
            out = dedupe_tracks(out)[0]
            for ni, tr in enumerate(out, 1):
                tr['track'] = ni
            self.results_signal.emit(True, out, "")

    def _search_archive(self):
        params = {
            "q": f"({self.query}) AND mediatype:(audio)",
            "fl[]": ["identifier", "title", "creator"],
            "rows": "12",
            "output": "json",
        }
        r = requests.get("https://archive.org/advancedsearch.php", params=params, timeout=10)
        r.raise_for_status()
        docs = ((r.json().get("response") or {}).get("docs")) or []
        out = []
        idx = 1
        for d in docs:
            ident = d.get("identifier")
            if not ident:
                continue
            creator = d.get("creator")
            if isinstance(creator, list):
                creator = ", ".join(str(x) for x in creator if x)
            try:
                mr = requests.get(f"https://archive.org/metadata/{ident}", timeout=8)
                meta = mr.json() if mr.ok else {}
            except Exception:
                continue
            files = meta.get("files") or []
            picked = {}
            for f in files:
                name = str(f.get("name") or "")
                fmt = str(f.get("format") or "")
                if not name or name.startswith("_"):
                    continue
                if name.lower().endswith(".flac") or "Flac" in fmt:
                    stem = os.path.splitext(name)[0]
                    picked[stem] = f
                elif name.lower().endswith(".mp3") or "MP3" in fmt:
                    stem = os.path.splitext(name)[0]
                    if stem not in picked:
                        picked[stem] = f
            cover_url = f"https://archive.org/services/img/{ident}"
            item_title = d.get("title") or ident
            for stem, f in list(picked.items())[:8]:
                name = f.get("name") or ""
                ext = os.path.splitext(name)[1].upper().lstrip(".") or "AUDIO"
                t_name = str(f.get("title") or os.path.basename(stem)).replace("_", " ").strip()
                dur_raw = f.get("length")
                dur_s = 0
                if isinstance(dur_raw, str) and ":" in dur_raw:
                    try:
                        parts = [int(float(p)) for p in dur_raw.split(":")]
                        dur_s = sum(p * (60 ** k) for k, p in enumerate(reversed(parts)))
                    except Exception:
                        dur_s = 0
                elif dur_raw:
                    try:
                        dur_s = int(float(dur_raw))
                    except Exception:
                        dur_s = 0
                file_url = f"https://archive.org/download/{ident}/{quote(name)}"
                out.append({
                    'id': file_url,
                    'track': idx,
                    'title': t_name,
                    'raw_title': t_name,
                    'artist': str(f.get("artist") or f.get("creator") or creator or "Internet Archive"),
                    'album': f"Archive.org · {ext}",
                    'duration': dur_s,
                    'url': file_url,
                    'direct_url': file_url,
                    'cover': cover_url,
                    'thumb': cover_url,
                    'source': 'archive',
                    'is_official': True,
                    'official_badge': ext,
                })
                idx += 1
        self.results_signal.emit(True, out, "")


class StreamUrlWorker(QThread):
    stream_ready = pyqtSignal(bool, str, str, str)
    cover_meta = pyqtSignal(str, str)

    def __init__(self, url: str, direct_url: str = "", title: str = "", artist: str = "", cover: str = ""):
        super().__init__()
        self.url = url
        self.direct_url = direct_url or ""
        self.meta_title = title or ""
        self.meta_artist = artist or ""
        self.meta_cover = cover or ""

    def run(self):
        ok, play_target, r_title, r_thumb, r_artist, err = resolve_audio_stream(
            self.url, self.direct_url, self.meta_title, self.meta_artist, self.meta_cover
        )
        if ok:
            self.cover_meta.emit(r_thumb, r_artist)
            self.stream_ready.emit(True, play_target, r_title, "")
        else:
            self.stream_ready.emit(False, "", "", err or "Could not load stream audio.")


class DownloadWorker(QThread):
    finished_signal = pyqtSignal(bool, str, str)

    def __init__(self, url: str, dl_format: str = "mp3_320", custom_title: str = "",
                 cover_url: str = "", direct_url: str = ""):
        super().__init__()
        self.url = url
        self.dl_format = dl_format or SETTINGS.get("dl_format", "mp3_320")
        self.custom_title = custom_title or ""
        self.cover_url = cover_url or ""
        self.direct_url = direct_url or ""

    def _fmt_spec(self):
        for _lbl, key, ext, qual in DL_FORMATS:
            if key == self.dl_format:
                return ext, qual
        return "mp3", "320"

    def run(self):
        ext, qual = self._fmt_spec()
        APP_DIR.mkdir(parents=True, exist_ok=True)
        if self.direct_url:
            self._download_direct(ext, qual)
            return
        import yt_dlp
        output_template = str(APP_DIR / "%(title)s.%(ext)s")
        try:
            pp = {'key': 'FFmpegExtractAudio', 'preferredcodec': ext}
            if ext == "mp3":
                pp['preferredquality'] = qual
            ydl_opts = {
                'format': 'bestaudio/best',
                'outtmpl': output_template,
                'quiet': True,
                'no_warnings': True,
                'windowsfilenames': IS_WINDOWS,
                'postprocessors': [pp, {'key': 'FFmpegMetadata'}],
            }
            ff_bin = shutil.which("ffmpeg")
            if ff_bin:
                ydl_opts['ffmpeg_location'] = os.path.dirname(ff_bin)
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                info = ydl.extract_info(self.url, download=True)
                filename = ydl.prepare_filename(info)
                audio_path = os.path.splitext(filename)[0] + f".{ext}"
                if not os.path.exists(audio_path):
                    audio_path = filename
                thumb = self.cover_url or info.get('thumbnail') or ""
                if thumb and os.path.exists(audio_path):
                    try:
                        r = requests.get(thumb, timeout=6)
                        if r.ok and r.content:
                            sidecar = os.path.splitext(audio_path)[0] + ".jpg"
                            Path(sidecar).write_bytes(r.content)
                    except Exception:
                        pass
                title = info.get('title', 'Unknown Title')
                self.finished_signal.emit(True, audio_path, title)
        except Exception as e:
            self.finished_signal.emit(False, str(e), "")

    def _download_direct(self, target_ext: str, qual: str):
        try:
            safe = re.sub(r'[\\/:*?"<>|]+', '_', self.custom_title or "Track").strip() or "Track"
            src_ext = os.path.splitext(self.direct_url.split("?")[0])[1].lstrip(".").lower() or target_ext
            tmp_src = str(APP_DIR / f"{safe}.{src_ext}")
            out_path = str(APP_DIR / f"{safe}.{target_ext}")
            key = hashlib.md5((self.direct_url or self.url).encode("utf-8")).hexdigest()[:16]
            cached = get_stream_proxy().find_cached_file(key)
            if cached and os.path.exists(cached):
                shutil.copy2(cached, tmp_src)
                src_ext = os.path.splitext(cached)[1].lstrip(".").lower() or src_ext
            else:
                with _STREAM_HTTP.get(self.direct_url, stream=True, timeout=25) as r:
                    r.raise_for_status()
                    with open(tmp_src, "wb") as f:
                        for chunk in r.iter_content(chunk_size=65536):
                            if chunk:
                                f.write(chunk)
            if src_ext != target_ext:
                cmd = ['ffmpeg', '-y', '-nostats', '-loglevel', 'quiet', '-i', tmp_src, '-vn']
                if target_ext == 'mp3':
                    cmd += ['-c:a', 'libmp3lame', '-b:a', f'{qual}k']
                elif target_ext == 'flac':
                    cmd += ['-c:a', 'flac']
                else:
                    cmd += ['-c:a', 'aac', '-b:a', '256k']
                cmd.append(out_path)
                proc = subprocess.run(
                    cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL,
                    timeout=60, **_subproc_run_kwargs()
                )
                if proc.returncode == 0 and os.path.exists(out_path):
                    try:
                        os.remove(tmp_src)
                    except Exception:
                        pass
                else:
                    out_path = tmp_src
            if self.cover_url and os.path.exists(out_path):
                try:
                    r = requests.get(self.cover_url, timeout=6)
                    if r.ok and r.content:
                        Path(os.path.splitext(out_path)[0] + ".jpg").write_bytes(r.content)
                except Exception:
                    pass
            self.finished_signal.emit(True, out_path, self.custom_title or safe)
        except Exception as e:
            self.finished_signal.emit(False, str(e), "")


class UpdateCheckWorker(QThread):
    """Checks GitHub releases, git tags & PKGBUILD for the newest OxygenMusic version."""
    checked = pyqtSignal(bool, dict, str)

    def run(self):
        hdrs = {
            "User-Agent": f"OxygenMusic/{APP_VERSION}",
            "Accept": "application/vnd.github+json",
            "Cache-Control": "no-cache",
            "Pragma": "no-cache",
        }
        latest_ver = APP_VERSION
        tag_name = f"v{APP_VERSION}"
        notes = ""
        pkg_asset_url = ""
        tar_url = ""
        html_url = f"https://github.com/{GITHUB_REPO}"
        got_any = False
        cb = int(time.time())

        try:
            r_rel = requests.get(
                f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest",
                headers=hdrs, timeout=6,
            )
            if r_rel.ok:
                rel = r_rel.json() or {}
                t = str(rel.get("tag_name") or "").strip()
                if t:
                    got_any = True
                    latest_ver = t.lstrip("vV")
                    tag_name = t
                    notes = str(rel.get("body") or "").strip()
                    tar_url = str(rel.get("tarball_url") or rel.get("zipball_url") or "")
                    html_url = str(rel.get("html_url") or html_url)
                    for a in (rel.get("assets") or []):
                        nm = str(a.get("name") or "").lower()
                        if nm.endswith((".pkg.tar.zst", ".pkg.tar.xz")):
                            pkg_asset_url = str(a.get("browser_download_url") or "")
                            break
        except Exception:
            pass

        try:
            r_tags = requests.get(
                f"https://api.github.com/repos/{GITHUB_REPO}/tags?per_page=10",
                headers=hdrs, timeout=6,
            )
            if r_tags.ok:
                tags = r_tags.json() or []
                for tg in tags:
                    tn = str((tg or {}).get("name") or "").strip()
                    if not tn:
                        continue
                    got_any = True
                    v = tn.lstrip("vV")
                    if _is_newer_version(v, latest_ver) or not tar_url:
                        if _is_newer_version(v, latest_ver) or (not notes and v == latest_ver):
                            if _is_newer_version(v, latest_ver):
                                pkg_asset_url = ""
                            latest_ver = v
                            tag_name = tn
                            tar_url = str(tg.get("tarball_url") or tg.get("zipball_url") or tar_url)
        except Exception:
            pass

        try:
            r_pkg = requests.get(
                f"https://raw.githubusercontent.com/{GITHUB_REPO}/main/PKGBUILD?cb={cb}",
                headers={"User-Agent": hdrs["User-Agent"], "Cache-Control": "no-cache", "Pragma": "no-cache"},
                timeout=6,
            )
            if r_pkg.ok:
                got_any = True
                m = re.search(r"(?m)^pkgver=([^\s#]+)", r_pkg.text)
                if m:
                    pv = m.group(1).strip().strip('"\'')
                    if _is_newer_version(pv, latest_ver):
                        latest_ver = pv
                        tag_name = f"v{pv}"
                        pkg_asset_url = ""
                        tar_url = f"https://github.com/{GITHUB_REPO}/archive/refs/heads/main.tar.gz?cb={cb}"
        except Exception:
            pass

        if not got_any:
            self.checked.emit(False, {}, "Could not reach GitHub update servers.")
            return

        if not tar_url:
            tar_url = f"https://github.com/{GITHUB_REPO}/archive/refs/tags/{quote(tag_name)}.tar.gz"

        info = {
            "current_version": APP_VERSION,
            "latest_version": latest_ver,
            "tag": tag_name,
            "has_update": _is_newer_version(latest_ver, APP_VERSION),
            "notes": notes or f"Official release {tag_name} from github.com/{GITHUB_REPO}",
            "pkg_asset_url": pkg_asset_url,
            "source_tar_url": tar_url,
            "html_url": html_url,
        }
        self.checked.emit(True, info, "")


def _read_app_version_from_file(py_path: Path) -> str:
    """Parse APP_VERSION directly from an installed or extracted oxygen_music.py file."""
    try:
        head = Path(py_path).read_text(encoding="utf-8", errors="ignore")[:24000]
        m = re.search(r'(?m)^APP_VERSION\s*=\s*["\']([^"\']+)["\']', head)
        return m.group(1).strip() if m else ""
    except Exception:
        return ""


class UpdateDownloadWorker(QThread):
    """Downloads release archive/package, verifies APP_VERSION + syntax & builds Arch .pkg.tar.zst."""
    progress = pyqtSignal(int, str)
    finished_update = pyqtSignal(bool, dict, str)

    def __init__(self, info: dict):
        super().__init__()
        self.info = dict(info or {})

    def run(self):
        try:
            ver = str(self.info.get("latest_version") or "latest")
            stage_dir = UPDATE_CACHE_DIR / f"v{ver}"
            if stage_dir.exists():
                shutil.rmtree(stage_dir, ignore_errors=True)
            stage_dir.mkdir(parents=True, exist_ok=True)

            pkg_asset = str(self.info.get("pkg_asset_url") or "").strip()
            tar_url = str(self.info.get("source_tar_url") or "").strip()
            hdrs = {"User-Agent": f"OxygenMusic/{APP_VERSION}", "Cache-Control": "no-cache"}
            built_pkg = ""
            src_dir = ""

            if pkg_asset:
                self.progress.emit(12, f"Downloading Arch package v{ver}…")
                dest = stage_dir / os.path.basename(pkg_asset.split("?")[0])
                with requests.get(pkg_asset, headers=hdrs, stream=True, timeout=25) as r:
                    r.raise_for_status()
                    tot = int(r.headers.get("Content-Length") or 0)
                    got = 0
                    with open(dest, "wb") as f:
                        for chunk in r.iter_content(65536):
                            if not chunk:
                                continue
                            f.write(chunk)
                            got += len(chunk)
                            if tot > 0:
                                self.progress.emit(min(92, 12 + int(80 * got / tot)), f"Downloading package ({got // 1024} KB)…")
                built_pkg = str(dest)
            elif tar_url:
                self.progress.emit(12, f"Downloading OxygenMusic v{ver} source…")
                arc = stage_dir / "source.tar.gz"
                with requests.get(tar_url, headers=hdrs, stream=True, timeout=25) as r:
                    r.raise_for_status()
                    tot = int(r.headers.get("Content-Length") or 0)
                    got = 0
                    with open(arc, "wb") as f:
                        for chunk in r.iter_content(65536):
                            if not chunk:
                                continue
                            f.write(chunk)
                            got += len(chunk)
                            if tot > 0:
                                self.progress.emit(min(55, 12 + int(43 * got / tot)), f"Downloading v{ver} ({got // 1024} KB)…")
                self.progress.emit(60, "Extracting & verifying files…")
                ext_dir = stage_dir / "extracted"
                ext_dir.mkdir(parents=True, exist_ok=True)
                with tarfile.open(arc, "r:*") as tf:
                    for member in tf.getmembers():
                        p = (ext_dir / member.name).resolve()
                        if ext_dir.resolve() in p.parents or p == ext_dir.resolve():
                            tf.extract(member, ext_dir)
                cand = [d for d in ext_dir.iterdir() if d.is_dir()]
                src_p = cand[0] if cand else ext_dir
                src_dir = str(src_p)
                py_main = src_p / "oxygen_music.py"
                py_srv = src_p / "oxygencloud_server.py"
                if not py_main.exists():
                    raise RuntimeError("Downloaded archive missing oxygen_music.py")
                dl_ver = _read_app_version_from_file(py_main)
                if _is_newer_version(ver, APP_VERSION) and dl_ver and not _is_newer_version(dl_ver, APP_VERSION):
                    raise RuntimeError(f"Downloaded archive is still v{dl_ver} (expected v{ver}); retry shortly.")
                chk = subprocess.run(
                    [sys.executable, "-m", "py_compile", str(py_main)] + ([str(py_srv)] if py_srv.exists() else []),
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=20, **_subproc_run_kwargs()
                )
                if chk.returncode != 0:
                    raise RuntimeError(f"Package syntax check failed: {chk.stderr[:160]}")

                if shutil.which("makepkg") and (src_p / "PKGBUILD").exists():
                    self.progress.emit(75, "Building verified Arch Linux package…")
                    mk_env = dict(os.environ)
                    mk_env["PKGDEST"] = src_dir
                    mk = subprocess.run(
                        ["makepkg", "-fc"], cwd=src_dir, env=mk_env,
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=120, **_subproc_run_kwargs()
                    )
                    if mk.returncode == 0:
                        pkgs = sorted(src_p.glob("*.pkg.tar.zst"), key=lambda x: x.stat().st_mtime, reverse=True)
                        if pkgs:
                            built_pkg = str(pkgs[0])
                    elif not os.access(str(Path(__file__).resolve().parent), os.W_OK):
                        raise RuntimeError(f"Package build failed: {(mk.stderr or mk.stdout or 'makepkg error').strip()[:160]}")
            else:
                raise RuntimeError("No downloadable release archive found.")

            self.progress.emit(100, f"OxygenMusic v{ver} downloaded and ready to install.")
            self.finished_update.emit(True, {"version": ver, "pkg_path": built_pkg, "src_dir": src_dir}, "")
        except Exception as e:
            self.finished_update.emit(False, {}, str(e))


class UpdateInstallWorker(QThread):
    """Applies verified downloaded update via writable copy, Polkit `pkexec`, or interactive `sudo -S`, then verifies disk APP_VERSION."""
    finished_install = pyqtSignal(bool, bool, str)  # ok, needs_restart, message
    needs_auth = pyqtSignal(dict, str)              # artifact, reason

    def __init__(self, artifact: dict, sudo_password: str = ""):
        super().__init__()
        self.artifact = dict(artifact or {})
        self._sudo_password = str(sudo_password or "")

    def run(self):
        pw = self._sudo_password
        self._sudo_password = ""
        try:
            ver = str(self.artifact.get("version") or "latest")
            pkg_path = str(self.artifact.get("pkg_path") or "")
            src_dir = str(self.artifact.get("src_dir") or "")
            cur_file = Path(__file__).resolve()
            cur_dir = cur_file.parent

            # User-writable install (e.g. git workspace / portable folder) -> update directly in place
            if src_dir and os.access(str(cur_dir), os.W_OK):
                s_p = Path(src_dir)
                for fn in ("oxygen_music.py", "oxygencloud_server.py", "oxygenmusic.desktop", "oxygenmusic.svg"):
                    sp = s_p / fn
                    if sp.exists():
                        shutil.copy2(sp, cur_dir / fn)
                disk_ver = _read_app_version_from_file(cur_file)
                if _is_newer_version(ver, APP_VERSION) and disk_ver and _parse_semver(disk_ver) < _parse_semver(ver):
                    self.finished_install.emit(False, False, f"Copy completed but disk version is still v{disk_ver}.")
                    return
                self.finished_install.emit(True, True, f"Updated directly to v{disk_ver or ver}. Click Restart App to launch.")
                return

            # System Arch Linux package -> elevate via root, sudo -S (when prompted), or pkexec
            if pkg_path and os.path.exists(pkg_path) and shutil.which("pacman"):
                kw = _subproc_run_kwargs()
                if os.geteuid() == 0:
                    proc = subprocess.run(["pacman", "-U", "--noconfirm", pkg_path],
                                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180, **kw)
                elif pw and shutil.which("sudo"):
                    proc = subprocess.run(["sudo", "-S", "-k", "pacman", "-U", "--noconfirm", pkg_path],
                                          input=pw + "\n", stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180, **kw)
                elif shutil.which("pkexec"):
                    proc = subprocess.run(["pkexec", "pacman", "-U", "--noconfirm", pkg_path],
                                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180, **kw)
                    err_low = ((proc.stderr or "") + " " + (proc.stdout or "")).lower()
                    if proc.returncode != 0 and shutil.which("sudo") and (
                        proc.returncode in (126, 127)
                        or "authentication agent" in err_low
                        or "dismissed" in err_low
                        or "not authorized" in err_low
                    ):
                        self.needs_auth.emit(dict(self.artifact), "Enter administrator password to complete installation.")
                        return
                elif shutil.which("sudo"):
                    self.needs_auth.emit(dict(self.artifact), "Enter administrator password to complete installation.")
                    return
                else:
                    self.finished_install.emit(False, False, f"Package ready at:\n{pkg_path}\nRun: sudo pacman -U \"{pkg_path}\"")
                    return

                if proc.returncode == 0:
                    disk_ver = _read_app_version_from_file(cur_file)
                    if _is_newer_version(ver, APP_VERSION) and (not disk_ver or _parse_semver(disk_ver) <= _parse_semver(APP_VERSION)):
                        self.finished_install.emit(
                            False, False,
                            f"pacman exited cleanly but {cur_file} is still v{disk_ver or APP_VERSION}.\nPackage kept at: {pkg_path}",
                        )
                        return
                    self.finished_install.emit(True, True, f"Verified OxygenMusic v{disk_ver or ver} installed! Click Restart App now.")
                else:
                    err_txt = (proc.stderr or proc.stdout or "").strip()
                    if pw and ("incorrect password" in err_txt.lower() or "sorry, try again" in err_txt.lower()):
                        self.needs_auth.emit(dict(self.artifact), "Incorrect password — try again or cancel to install manually.")
                        return
                    self.finished_install.emit(
                        False, False,
                        f"Install failed ({err_txt[:120] or 'permission canceled'}).\nPackage ready: {pkg_path}",
                    )
                return

            self.finished_install.emit(False, False, "No writable app path or Arch package found to install.")
        except Exception as e:
            self.finished_install.emit(False, False, str(e))
        finally:
            pw = ""

# -------------------------------------------------------------------------
# CUSTOM DRAWN CIRCLED DOWNLOAD BUTTON
# -------------------------------------------------------------------------
class CircledDownloadButton(QAbstractButton):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(34, 34)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.hover_scale = 1.0
        self.setMouseTracking(True)

    def enterEvent(self, event):
        self.hover_scale = 1.12
        self.update()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self.hover_scale = 1.0
        self.update()
        super().leaveEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        center = QPointF(w / 2.0, h / 2.0)
        radius = 15.0 * self.hover_scale

        is_hovered = self.underMouse()
        bg_color = accent() if is_hovered else QColor(255, 255, 255, 18)
        border_color = accent() if is_hovered else QColor(255, 255, 255, 50)

        painter.setBrush(bg_color)
        painter.setPen(QPen(border_color, 1.4))
        painter.drawEllipse(center, radius, radius)

        arrow_color = QColor(255, 255, 255) if is_hovered else QColor(220, 225, 235)
        painter.setPen(QPen(arrow_color, 2.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        
        cx, cy = center.x(), center.y()
        painter.drawLine(QPointF(cx, cy - 5.5), QPointF(cx, cy + 3.5))
        painter.drawLine(QPointF(cx - 3.5, cy + 0.5), QPointF(cx, cy + 4.5))
        painter.drawLine(QPointF(cx + 3.5, cy + 0.5), QPointF(cx, cy + 4.5))

class SearchResultItemWidget(QWidget):
    download_clicked = pyqtSignal(str)

    def __init__(self, title: str, duration: str, url: str, is_dark: bool = True, parent=None):
        super().__init__(parent)
        self.url = url
        layout = QHBoxLayout(self)
        layout.setContentsMargins(18, 12, 18, 12)
        layout.setSpacing(16)
        
        text_color = "#e2e8f0" if is_dark else "#1d1d1f"
        self.lbl_title = QLabel(f"{title}  ({duration})")
        self.lbl_title.setWordWrap(True)
        self.lbl_title.setStyleSheet(f"color: {text_color}; font-size: 10.5pt; font-weight: 500; background: transparent;")
        
        self.btn_download = CircledDownloadButton()
        self.btn_download.setToolTip("Download to Library")
        self.btn_download.clicked.connect(lambda: self.download_clicked.emit(self.url))

        layout.addWidget(self.lbl_title, 1)
        layout.addWidget(self.btn_download, 0)

class _LiveSpectrumAnalyzer:
    """Zero-latency live PCM -> 48-band log FFT extractor fed by QAudioBufferOutput."""

    def __init__(self, fft_size: int = 2048, num_bands: int = 48):
        self.fft_size = int(fft_size)
        self.num_bands = int(num_bands)
        self._window = np.hanning(self.fft_size).astype(np.float32)
        self._fft_scale = float(2.0 / max(1e-6, float(np.sum(self._window))))
        self._ring = np.zeros(self.fft_size, dtype=np.float32)
        self._band_cache = {}
        self.last_sr = 0

    def reset(self):
        self._ring.fill(0.0)
        self.last_sr = 0

    def _band_edges(self, sample_rate: int):
        sr = max(8000, int(sample_rate))
        cached = self._band_cache.get(sr)
        if cached is not None:
            return cached
        freqs = np.fft.rfftfreq(self.fft_size, 1.0 / float(sr))
        hi_hz = min(7200.0, float(sr) * 0.45)
        edges = np.geomspace(35.0, max(120.0, hi_hz), self.num_bands + 1)
        pairs = []
        n_bins = len(freqs)
        for bi in range(self.num_bands):
            lo_k = int(np.searchsorted(freqs, edges[bi], side="left"))
            hi_k = int(np.searchsorted(freqs, edges[bi + 1], side="right"))
            lo_k = max(1, min(n_bins - 1, lo_k))
            hi_k = max(lo_k + 1, min(n_bins, hi_k))
            pairs.append((lo_k, hi_k))
        self._band_cache[sr] = pairs
        return pairs

    def _decode_mono(self, buf):
        if not HAS_AUDIO_BUFFER or buf is None or not buf.isValid():
            return None, -1.0, 0
        fmt = buf.format()
        sr = int(fmt.sampleRate())
        ch = max(1, int(fmt.channelCount()))
        fc = int(buf.frameCount())
        nbytes = int(buf.byteCount())
        if sr <= 0 or fc <= 0 or nbytes <= 0:
            return None, -1.0, 0

        sf = fmt.sampleFormat()
        if sf == QAudioFormat.SampleFormat.Float:
            dtype, div = np.float32, 1.0
        elif sf == QAudioFormat.SampleFormat.Int16:
            dtype, div = np.int16, 32768.0
        elif sf == QAudioFormat.SampleFormat.Int32:
            dtype, div = np.int32, 2147483648.0
        elif sf == QAudioFormat.SampleFormat.UInt8:
            dtype, div = np.uint8, 128.0
        else:
            return None, -1.0, 0

        need = fc * ch * np.dtype(dtype).itemsize
        if nbytes < need:
            return None, -1.0, 0
        raw = buf.data()
        mv = memoryview(raw)
        if mv.nbytes < need:
            raw.setsize(nbytes)
            mv = memoryview(raw)
        arr = np.frombuffer(mv, dtype=dtype, count=fc * ch)
        if sf == QAudioFormat.SampleFormat.UInt8:
            pcm = (arr.astype(np.float32) - 128.0) / div
        else:
            pcm = arr.astype(np.float32)
            if div != 1.0:
                pcm *= (1.0 / div)
        if ch > 1:
            pcm = pcm.reshape(fc, ch).mean(axis=1)
        start_us = int(buf.startTime())
        start_ms = (start_us / 1000.0) if start_us >= 0 else -1.0
        return pcm, start_ms, sr

    def process(self, buf, fallback_pos_ms: float = 0.0):
        """Decode one QAudioBuffer and return list of (pos_ms, bands_48, rms)."""
        pcm, start_ms, sr = self._decode_mono(buf)
        if pcm is None or len(pcm) == 0:
            return []
        self.last_sr = int(sr)
        base_ms = start_ms if start_ms >= 0.0 else float(fallback_pos_ms)
        pairs = self._band_edges(sr)
        frames = []
        hop = 1024
        n_total = len(pcm)
        offset = 0
        while offset < n_total:
            blk = pcm[offset:offset + hop]
            nb = len(blk)
            if nb >= self.fft_size:
                self._ring[:] = blk[-self.fft_size:]
            else:
                self._ring[:-nb] = self._ring[nb:]
                self._ring[-nb:] = blk
            rms = float(math.sqrt(float(np.mean(blk * blk))))
            spec = np.abs(np.fft.rfft(self._ring * self._window)) * self._fft_scale
            bands = np.fromiter(
                (float(np.max(spec[lo:hi])) for lo, hi in pairs),
                dtype=np.float32,
                count=self.num_bands,
            )
            t_ms = base_ms + (offset * 1000.0 / float(sr))
            frames.append((t_ms, bands, rms))
            offset += hop
        return frames


# -------------------------------------------------------------------------
# PURE VISUALIZER STAGE WITH WIDER GAP & HIGH-DENSITY MIRRORED BARS
# -------------------------------------------------------------------------
class PureVisualizerStage(QWidget):
    video_tint_changed = pyqtSignal(object)

    def __init__(self, is_dark=True, parent=None):
        super().__init__(parent)
        self.is_dark = is_dark
        self.corner_radius = 24.0
        self.num_bars_half = 96
        self._bar_x = np.linspace(0.0, 1.0, self.num_bars_half, dtype=np.float32)
        self._eq_lift = np.linspace(1.04, 1.32, self.num_bars_half, dtype=np.float32)
        self._sync_pos_ms = 0.0
        self._sync_ts = time.monotonic()
        self.current_heights = np.zeros(self.num_bars_half, dtype=np.float32)
        self.target_heights = np.zeros(self.num_bars_half, dtype=np.float32)
        self.smooth_targets = np.zeros(self.num_bars_half, dtype=np.float32)
        self.spectrum_data = None
        self._live_frames = deque(maxlen=96)
        self._live_rx_ts = 0.0
        self._live_agc = 0.24
        self._live_pos_fn = None
        self._smooth_kernel = np.array([0.16, 0.68, 0.16], dtype=np.float32)
        self._band_xp_cache = {}
        self.spatial_phase = 0.0
        # customization (set from the Customize dialog)
        self.viz_style = "aurora"    # aurora / wave / peaks / bars / dots
        self.viz_color = "sync"      # sync / accent / rainbow / mono
        self.viz_gain = 1.0
        self.show_bars = True
        self.has_search = True
        self.peak_heights = np.zeros(self.num_bars_half, dtype=np.float32)
        self.tint = None             # colour taken from the album art (None = song/accent color)
        self.cover_pm = None
        self._blur_cache = QPixmap()
        self._blur_key = None
        self.cover_in = 1.0          # 0..1 entrance of a new cover (fade + gentle scale)
        self.video_img = None        # legacy unused
        self.video_alpha = 0.0
        self.video_target = 0.0
        self.bg_dim = 62
        self.show_cover = True
        self.playing = False
        self._last_tick = time.monotonic()

        # music-sync color & beat telemetry
        self._video_tint_target = None
        self._video_tint = None
        self._bg_tint = None
        self._had_cover = False
        self._emitted_vid_tint = None
        self._vid_tint_sample_ts = 0.0
        self._vid_tint_emit_ts = 0.0
        self._prev_bass = 0.0
        self._beat_pulse = 0.0
        self._e_bass = 0.0
        self._e_mid = 0.0
        self._e_high = 0.0
        self._e_energy = 0.0
        self._e_centroid = 0.4
        self._music_hue_phase = 0.0
        self._onset_times = deque(maxlen=12)
        self._last_onset_ts = 0.0
        self.live_bpm = 0

        self.anim_timer = QTimer(self)
        self.anim_timer.timeout.connect(self.physics_tick)

    def _wake_anim(self):
        self._last_tick = time.monotonic()
        if not self.isVisible():
            return
        if not self.anim_timer.isActive():
            self.anim_timer.start(16)  # smooth 60 Hz synced to display vsync

    def set_playing(self, playing: bool):
        self.playing = bool(playing)
        if self.playing:
            self._sync_ts = time.monotonic()
        self._wake_anim()

    def set_spectrum(self, spectrum):
        self.spectrum_data = spectrum
        if spectrum is None and not self.playing:
            self.target_heights.fill(0.0)
        self._wake_anim()

    def clear_live_spectrum(self, reset_bpm: bool = False):
        self._live_frames.clear()
        self._live_rx_ts = 0.0
        self._live_agc = 0.24
        if reset_bpm:
            self._onset_times.clear()
            self._last_onset_ts = 0.0
            self.live_bpm = 0

    def push_live_spectrum(self, pos_ms: float, mag_48: np.ndarray, rms: float = 0.0):
        now = time.monotonic()
        self._live_rx_ts = now
        if rms < 0.0022:
            norm = np.zeros(len(mag_48), dtype=np.float32)
        else:
            comp = np.power(np.maximum(mag_48, 0.0), 0.48).astype(np.float32)
            lvl = 0.78 * float(np.percentile(comp, 90)) + 0.22 * float(np.max(comp))
            if lvl > self._live_agc:
                self._live_agc += (lvl - self._live_agc) * 0.32
            else:
                self._live_agc = max(0.05, self._live_agc * 0.978)
            norm = np.clip(comp / max(self._live_agc, 0.05), 0.0, 1.0).astype(np.float32)
        if self._live_frames and (
            pos_ms < self._live_frames[-1][0] - 80.0
            or pos_ms > self._live_frames[-1][0] + 600.0
        ):
            self._live_frames.clear()
        self._live_frames.append((float(pos_ms), norm))
        if self.playing and not self.anim_timer.isActive():
            self._wake_anim()

    def gap_width(self, w: float) -> float:
        return max(160.0, min(340.0, (w - 60.0) * 0.34))

    def _current_playback_ms(self, now: float) -> float:
        if self._live_pos_fn is not None:
            try:
                p = float(self._live_pos_fn())
                if abs(p - self._sync_pos_ms) > 18.0:
                    self._sync_pos_ms = p
                    self._sync_ts = now
            except Exception:
                pass
        return self._sync_pos_ms + min(550.0, max(0.0, (now - self._sync_ts) * 1000.0))

    def _select_live_bands(self, target_ms: float):
        frames = self._live_frames
        if not frames:
            return None
        t_first = frames[0][0]
        t_last = frames[-1][0]
        if target_ms <= t_first:
            return frames[-1][1] if (t_first - target_ms) > 2000.0 else frames[0][1]
        if target_ms >= t_last:
            return frames[-1][1]
        for idx in range(len(frames) - 1, 0, -1):
            t1, b1 = frames[idx]
            t0, b0 = frames[idx - 1]
            if t0 <= target_ms <= t1:
                span = t1 - t0
                if span <= 0.5:
                    return b1
                f = (target_ms - t0) / span
                return b0 * (1.0 - f) + b1 * f
        return frames[-1][1]

    def sync_to_timestamp(self, pos_ms: int):
        self._sync_pos_ms = float(pos_ms)
        self._sync_ts = time.monotonic()
        if self.playing:
            self._update_live_targets(self._sync_ts)

    def _apply_raw_bands(self, raw: np.ndarray):
        n_raw = len(raw)
        xp = self._band_xp_cache.get(n_raw)
        if xp is None:
            xp = np.linspace(0.0, 1.0, n_raw, dtype=np.float32)
            self._band_xp_cache[n_raw] = xp
        interp = np.interp(self._bar_x, xp, raw).astype(np.float32)
        padded = np.pad(interp, 1, mode='edge')
        smoothed = np.convolve(padded, self._smooth_kernel, mode='valid').astype(np.float32)
        if float(np.max(smoothed)) < 0.015:
            self.target_heights = smoothed * 0.5
        else:
            self.target_heights = np.maximum(smoothed, 0.018).astype(np.float32)

    def _update_live_targets(self, now: float):
        if not self.playing:
            return
        cur_ms = self._current_playback_ms(now)
        if self._live_frames and (now - self._live_rx_ts) <= 0.45:
            raw = self._select_live_bands(cur_ms + 14.0)
            if raw is not None:
                self._apply_raw_bands(raw)
                return

        spec = self.spectrum_data
        if spec is not None and len(spec) > 0:
            f_idx = max(0.0, cur_ms / 40.0)
            i0 = int(f_idx)
            if i0 < len(spec):
                frac = f_idx - i0
                r0 = spec[i0]
                r1 = spec[min(i0 + 1, len(spec) - 1)]
                raw = r0 if frac < 1e-4 else (r0 * (1.0 - frac) + r1 * frac)
                self._apply_raw_bands(raw)
            else:
                self.target_heights *= 0.90
        else:
            # Reactive rhythmic warmup motion during initial stream buffering before decoded PCM arrives
            x = self._bar_x * (math.pi * 3.0)
            ph = self.spatial_phase * 2.8
            pulse_env = 0.65 + 0.35 * math.sin(ph * 0.85)
            bass_env = np.exp(-((self._bar_x - 0.12) / 0.24) ** 2) * (0.28 + 0.16 * abs(math.sin(ph * 1.15)))
            wave = (0.14 + 0.12 * np.sin(x - ph) + 0.08 * np.cos(x * 1.7 + ph * 1.3)) * pulse_env + bass_env
            self.target_heights = np.clip(wave, 0.06, 0.48).astype(np.float32)

    def physics_tick(self):
        if not self.isVisible():
            self.anim_timer.stop()
            return
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        if self.playing:
            self.spatial_phase += dt * (0.28 + 1.85 * self._e_energy + 2.60 * self._beat_pulse)
        else:
            self.spatial_phase += dt * 0.12
        self.video_alpha = 0.0
        if self.cover_in < 1.0:
            self.cover_in = min(1.0, self.cover_in + dt * 2.8)
        if self.playing:
            self._update_live_targets(now)
        else:
            self.target_heights *= math.exp(-dt * 14.0)
            self.target_heights[self.target_heights < 1e-3] = 0.0

        t_k = 1.0 - math.exp(-dt * 34.0)
        up_k = 1.0 - math.exp(-dt * 42.0)
        dn_k = 1.0 - math.exp(-dt * 11.5)
        self.smooth_targets += (self.target_heights - self.smooth_targets) * t_k
        rise = self.smooth_targets > self.current_heights
        self.current_heights = np.where(
            rise,
            self.current_heights + (self.smooth_targets - self.current_heights) * up_k,
            self.current_heights - (self.current_heights - self.smooth_targets) * dn_k,
        )
        # Smooth graceful falling peak caps synced tightly with music beats
        self.peak_heights = np.maximum(self.peak_heights - dt * 0.34, self.current_heights)
        if not self.playing:
            self.current_heights[self.current_heights < 1e-4] = 0.0
            self.peak_heights[self.peak_heights < 1e-4] = 0.0

        # Audio-reactive beat, band energy, and harmonic color phase
        h = self.current_heights
        n = len(h)
        b_end = max(1, n // 5)
        m_end = max(b_end + 1, (n * 3) // 5)
        bass = float(np.mean(h[:b_end]))
        mid = float(np.mean(h[b_end:m_end]))
        high = float(np.mean(h[m_end:]))
        energy = float(np.mean(h))
        wsum = float(np.sum(h))
        centroid = float(np.sum(np.arange(len(h)) * h) / (wsum * max(1, len(h) - 1))) if wsum > 1e-4 else 0.4

        beat_flux = max(0.0, bass - self._prev_bass)
        self._prev_bass = bass
        instant_pulse = min(1.0, beat_flux * 7.5 + max(0.0, bass - 0.42) * 0.95)
        self._beat_pulse = max(self._beat_pulse * math.exp(-dt * 8.0), instant_pulse)
        if (self.playing and bass > 0.055
                and (beat_flux > 0.042 or (bass > 0.34 and beat_flux > 0.022))
                and (now - self._last_onset_ts) >= 0.25):
            if self._last_onset_ts > 0.0 and (now - self._last_onset_ts) > 2.4:
                self._onset_times.clear()
            self._last_onset_ts = now
            self._onset_times.append(now)
            if len(self._onset_times) >= 4:
                intervals = []
                ts_list = list(self._onset_times)
                for k_i in range(1, len(ts_list)):
                    iv = ts_list[k_i] - ts_list[k_i - 1]
                    while iv < 0.34:
                        iv *= 2.0
                    while iv > 0.92:
                        iv *= 0.5
                    if 0.34 <= iv <= 0.92:
                        intervals.append(iv)
                if len(intervals) >= 3:
                    intervals.sort()
                    med_iv = intervals[len(intervals) // 2]
                    bpm_est = int(round(60.0 / med_iv))
                    if self.live_bpm == 0 or abs(bpm_est - self.live_bpm) >= 2:
                        self.live_bpm = bpm_est

        ek = 1.0 - math.exp(-dt * 7.5)
        self._e_bass += (bass - self._e_bass) * ek
        self._e_mid += (mid - self._e_mid) * ek
        self._e_high += (high - self._e_high) * ek
        self._e_energy += (energy - self._e_energy) * ek
        self._e_centroid += (centroid - self._e_centroid) * (1.0 - math.exp(-dt * 4.5))
        if self.playing:
            self._music_hue_phase += dt * (0.45 + 1.45 * self._e_energy + 1.2 * self._beat_pulse)

        # Smoothly blend background color toward active song tint
        goal_tint = self._active_tint()
        bg_settling = False
        if self._bg_tint is None:
            self._bg_tint = QColor(goal_tint)
        else:
            dr = goal_tint.red() - self._bg_tint.red()
            dg = goal_tint.green() - self._bg_tint.green()
            db = goal_tint.blue() - self._bg_tint.blue()
            if abs(dr) + abs(dg) + abs(db) > 2:
                ck = 1.0 - math.exp(-dt * 6.8)
                self._bg_tint = QColor(
                    int(round(self._bg_tint.red() + dr * ck)),
                    int(round(self._bg_tint.green() + dg * ck)),
                    int(round(self._bg_tint.blue() + db * ck)),
                )
                bg_settling = True
            else:
                self._bg_tint = QColor(goal_tint)

        if GLASS_LOW_DETAIL[0]:
            if (now - getattr(self, "_last_drag_draw", 0.0)) >= 0.032:
                self._last_drag_draw = now
                self.update()
        else:
            self.update()
        if getattr(self, "_sync_widgets", None) and self.playing:
            for sw in list(self._sync_widgets):
                try:
                    if sw.isVisible() and not getattr(sw, "_block_rects", None):
                        sw.update()
                except Exception:
                    pass
        if getattr(self, "_theme_widgets", None) and bg_settling:
            for tw in list(self._theme_widgets):
                try:
                    if tw.isVisible():
                        tw.update()
                except Exception:
                    pass
        if (not self.playing and not bg_settling and self.cover_in >= 1.0
                and self._beat_pulse < 1e-3
                and float(self.current_heights.max()) == 0.0
                and float(self.peak_heights.max()) == 0.0):
            self.anim_timer.stop()

    # ------------------------- music-sync palette & visualizer styles -------------------------
    def _active_tint(self) -> QColor:
        if self.tint is not None and SETTINGS.get("dynamic_color", True):
            return QColor(self.tint)
        return accent()

    def _sync_band_color(self, norm_f: float, intensity: float = 0.5, alpha: int = 230) -> QColor:
        a = max(0, min(255, int(alpha)))
        if self.viz_color == "rainbow":
            hue = (norm_f * 0.85 + self._music_hue_phase * 0.09) % 1.0
            sat = min(1.0, 0.74 + 0.18 * self._beat_pulse)
            val = 0.96 if self.is_dark else 0.84
            return QColor.fromHsvF(hue, sat, val, a / 255.0)
        if self.viz_color == "mono":
            base_v = 248 if self.is_dark else 38
            c = QColor(base_v, base_v + 2, base_v + 6 if self.is_dark else base_v + 8)
            c.setAlpha(a)
            return c
        base = self._bg_tint if self._bg_tint is not None else self._active_tint()
        if self.viz_color == "accent":
            c = QColor(base)
            if self.is_dark and intensity > 0.6:
                c = c.lighter(int(100 + 25 * (intensity - 0.6)))
            c.setAlpha(a)
            return c
        # Default "sync": lock visualizer strictly to the static song hue (zero hue-rotate/beat hue drift)
        ah, asat, aval, _ = base.getHsvF()
        if ah < 0.0 or asat < 0.14:
            # Monochrome / grayscale / black-and-white cover art: keep clean silver-slate sync, never fake hue
            sat = min(0.08, max(0.0, asat * 0.55))
            val = min(1.0, (0.78 + 0.22 * intensity) if self.is_dark else (0.36 + 0.24 * intensity))
            return QColor.fromHsvF(0.60, sat, val, a / 255.0)
        val = min(1.0, (0.78 + 0.22 * intensity) if self.is_dark else (0.58 + 0.24 * intensity))
        return QColor.fromHsvF(ah, max(0.24 if self.is_dark else 0.34, min(0.92, asat)), val, a / 255.0)

    def set_cover(self, pm):
        if pm is not None and pm is not self.cover_pm:
            self.cover_in = 0.0
            if not self._had_cover and self.tint is not None:
                self._had_cover = True
                self._bg_tint = QColor(self.tint)
                for tw in getattr(self, "_theme_widgets", ()) or ():
                    try:
                        tw.update()
                    except Exception:
                        pass
        self.cover_pm = pm
        self._wake_anim()
        self.update()

    def set_video_frame(self, img):
        self.video_img = None
        self.video_alpha = 0.0
        self.video_target = 0.0

    def _draw_bottom_bars(self, painter, w, h, heights_l, peaks_l, style: str, cap_col: QColor, max_h_px: float = 0.0):
        """Draw crisp full-width mirrored bottom bars + floating peak dots."""
        pad_x = 22.0
        span_w = max(40.0, float(w) - pad_x * 2.0)
        bot_y = float(h) - 10.0
        max_bot_h = float(max_h_px) if max_h_px > 8.0 else (float(h) * 0.48)
        if style == "aurora":
            max_bot_h = min(max_bot_h, float(h) * 0.145, 92.0)
            pad_x = 18.0
            span_w = max(40.0, float(w) - pad_x * 2.0)
            bot_y = float(h) - 10.0
        dark_mode = self.is_dark

        m = max(32, min(72, int(round(span_w / 17.5))))
        if m % 2 == 0:
            m += 1
        bar_w = max(7.0, min(11.5, (span_w / float(m)) * 0.58))
        step_p = (span_w - bar_w) / float(max(1, m - 1))

        u_arr = np.linspace(0.0, 1.0, m, dtype=np.float32)
        nf_arr = np.clip(np.abs(2.0 * u_arr - 1.0), 0.0, 1.0).astype(np.float32)

        grid_x = np.linspace(0.0, 1.0, len(heights_l), dtype=np.float32)
        v_arr = np.interp(nf_arr, grid_x, heights_l).astype(np.float32)
        p_arr = np.interp(nf_arr, grid_x, peaks_l).astype(np.float32)

        # Smooth balanced bass emphasis without creating an artificial sharp spike in the middle
        center_punch = 1.0 + 0.10 * np.exp(-((u_arr - 0.5) / 0.24) ** 2)
        v_arr = np.clip(v_arr * center_punch, 0.0, 1.32)
        p_arr = np.clip(p_arr * center_punch, 0.0, 1.32)

        # Light 3-tap smoothing keeps peaks sharp and musical
        k_sm = np.array([0.14, 0.72, 0.14], dtype=np.float32)
        if m >= 5:
            v_arr = np.convolve(np.pad(v_arr, 1, mode='edge'), k_sm, mode='valid')
            p_arr = np.convolve(np.pad(p_arr, 1, mode='edge'), k_sm, mode='valid')

        if style in ("wave", "aurora"):
            # True 1:1 non-mirrored optical Gaussian-feathered atmospheric mist wave silhouettes
            # (soft rolling color mist plumes across lower ~38% behind lyrics, ZERO sharp contour lines).
            wf, hf = float(w), float(h)
            dim = max(wf, hf)
            raw_h = np.clip(self.current_heights * max(0.95, float(self.viz_gain) * 0.62 + 0.48), 0.0, 1.25)
            nb = max(1, len(raw_h))

            mw, mh = 192, 76
            cache_m = getattr(self, "_mist_grid_cache", None)
            if cache_m is None or cache_m[0] != nb:
                u_w = np.linspace(0.0, 1.0, mw, dtype=np.float32)
                v_y = np.linspace(0.0, 1.0, mh, dtype=np.float32)[:, None]
                xp_full = np.linspace(0.0, 1.0, nb, dtype=np.float32)
                buf_rgba = np.empty((mh, mw, 4), dtype=np.uint8)
                cache_m = (nb, u_w, v_y, xp_full, buf_rgba)
                self._mist_grid_cache = cache_m
            _, u_w, v_y, xp_full, buf_rgba = cache_m

            # Left -> right 1:1 asymmetric spectrum across full width (NEVER halved/duplicated)
            h_fine = np.interp(u_w, xp_full, raw_h).astype(np.float32)
            # Separable multi-pass smooth along x so wave peaks have zero jagged segments
            for _ in range(5):
                hl = np.empty_like(h_fine); hl[0] = h_fine[0]; hl[1:] = h_fine[:-1]
                hr = np.empty_like(h_fine); hr[-1] = h_fine[-1]; hr[:-1] = h_fine[1:]
                h_fine = 0.25 * hl + 0.50 * h_fine + 0.25 * hr
            h_broad = h_fine.copy()
            for _ in range(18):
                hl = np.empty_like(h_broad); hl[0] = h_broad[0]; hl[1:] = h_broad[:-1]
                hr = np.empty_like(h_broad); hr[-1] = h_broad[-1]; hr[:-1] = h_broad[1:]
                h_broad = 0.25 * hl + 0.50 * h_broad + 0.25 * hr

            s_bass = float(np.mean(raw_h[:max(1, nb // 3)]))
            s_mid = float(np.mean(raw_h[max(1, nb // 3):max(2, (nb * 2) // 3)]))
            s_high = float(np.mean(raw_h[max(2, (nb * 2) // 3):]))
            e_all = float(min(1.0, self._e_energy * 1.45 + self._beat_pulse * 0.35))
            p_drive = (0.45 + 0.55 * e_all) if self.playing else 0.22

            tok_m = m3_tokens(dark_mode)
            base_col = tok_m["primary"] if (SETTINGS.get("dynamic_color", True) and self.tint is not None) else (self._bg_tint if self._bg_tint is not None else self._active_tint())
            mh_col = QColor(base_col)
            ch_h, ch_s, ch_v, _ = mh_col.getHsvF()
            if dark_mode and ch_h >= 0.0 and ch_s >= 0.14:
                mist_deep = QColor.fromHsvF(ch_h, min(0.92, max(0.56, ch_s * 0.98)), min(0.62, max(0.36, ch_v * 0.62)))
                mist_hi = QColor.fromHsvF(ch_h, min(0.88, max(0.52, ch_s * 0.92)), min(0.82, max(0.50, ch_v * 0.84)))
            else:
                mist_deep = QColor.fromHsvF(max(0.0, ch_h), min(0.88, max(0.45, ch_s)), min(0.70, max(0.40, ch_v * 0.80)))
                mist_hi = QColor(mh_col)

            ph = float(self.spatial_phase)
            painter.save()
            painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)
            painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform, True)
            painter.setPen(Qt.PenStyle.NoPen)

            # 1) Subtle asymmetric smoky backdrop pockets matching album-art diffusion in recording
            for cx_f, cy_f, rad_f, ev, base_a, poff in (
                (0.70, 0.68, 0.50, s_bass * 0.6 + e_all * 0.4, 42 if dark_mode else 28, 0.0),
                (0.84, 0.28, 0.40, s_high * 0.6 + s_mid * 0.4, 28 if dark_mode else 18, 2.3),
            ):
                cx_p = (cx_f + 0.03 * math.sin(ph * 0.34 + poff)) * wf
                cy_p = (cy_f + 0.03 * math.cos(ph * 0.28 + poff)) * hf
                r_p = dim * rad_f * (0.90 + 0.16 * (ev if self.playing else 0.0))
                ap = int(base_a * (0.58 + 0.68 * ev if self.playing else 0.42))
                rg = QRadialGradient(QPointF(cx_p, cy_p), r_p)
                rg.setColorAt(0.0, QColor(mist_hi.red(), mist_hi.green(), mist_hi.blue(), ap))
                rg.setColorAt(0.55, QColor(mist_deep.red(), mist_deep.green(), mist_deep.blue(), int(ap * 0.36)))
                rg.setColorAt(1.0, QColor(mist_deep.red(), mist_deep.green(), mist_deep.blue(), 0))
                painter.setBrush(QBrush(rg))
                painter.drawRect(QRectF(0.0, 0.0, wf, hf))

            # 2) Feathered multi-layer optical mist silhouettes inside lower ~42% box (zero sharp contours)
            box_h = hf * 0.44
            wave_specs = (
                # (src_arr, max_rel, fl_rel, freq_k, spd_k, ph_off, feath_v, weight, is_hi, idle_rel)
                (h_broad, 0.82, 0.14, 2.0, -0.38, 0.0, 0.14, 0.44 if dark_mode else 0.30, False, 0.20),
                (h_fine,  0.68, 0.10, 2.7,  0.48, 1.7, 0.10, 0.48 if dark_mode else 0.34, True,  0.14),
                (h_broad * 0.58 + 0.42 * np.clip(s_bass + 0.16 * e_all, 0.0, 1.0),
                 0.48, 0.06, 2.3, -0.58, 3.2, 0.09, 0.36 if dark_mode else 0.24, True,  0.09),
            )
            acc_a = np.zeros((mh, mw), dtype=np.float32)
            acc_r = np.zeros((mh, mw), dtype=np.float32)
            acc_g = np.zeros((mh, mw), dtype=np.float32)
            acc_b = np.zeros((mh, mw), dtype=np.float32)

            dr, dg, db = mist_deep.red() / 255.0, mist_deep.green() / 255.0, mist_deep.blue() / 255.0
            hr, hg, hb = mist_hi.red() / 255.0, mist_hi.green() / 255.0, mist_hi.blue() / 255.0

            for h_src, max_r, fl_r, freq_k, spd_k, ph_off, feath_v, weight, is_hi, idle_r in wave_specs:
                if self.playing:
                    sway = 0.72 + 0.28 * np.sin(u_w * math.pi * freq_k + ph * spd_k + ph_off)
                    swell = np.clip((fl_r * p_drive + (max_r - fl_r) * h_src) * sway, 0.04, 0.88)
                else:
                    sway = 0.68 + 0.32 * np.sin(u_w * math.pi * freq_k + ph * 0.20 + ph_off)
                    swell = np.clip(idle_r * sway, 0.04, 0.45)

                crest_y = (1.0 - swell)[None, :]
                sd = v_y - crest_y
                t_e = np.clip((sd + feath_v) / (2.0 * feath_v), 0.0, 1.0)
                edge = t_e * t_e * (3.0 - 2.0 * t_e)
                # Natural vertical shading: warm crest plume softening downward into deep ambient floor
                v_body = 0.68 + 0.32 * (1.0 - np.clip(sd * 1.15, 0.0, 1.0))
                layer_a = edge * v_body * weight

                if is_hi:
                    crest_bloom = np.exp(-((sd - 0.03) / (feath_v * 1.35)) ** 2)
                    lr = dr + (hr - dr) * (0.35 + 0.65 * crest_bloom)
                    lg = dg + (hg - dg) * (0.35 + 0.65 * crest_bloom)
                    lb = db + (hb - db) * (0.35 + 0.65 * crest_bloom)
                else:
                    lr, lg, lb = dr, dg, db

                # Soft Porter-Duff over blending into float field
                inv = 1.0 - layer_a
                acc_r = lr * layer_a + acc_r * inv
                acc_g = lg * layer_a + acc_g * inv
                acc_b = lb * layer_a + acc_b * inv
                acc_a = layer_a + acc_a * inv

            # Optical separable blur pass in y & x eliminating any remaining slope aliasing
            for arr_f in (acc_r, acc_g, acc_b, acc_a):
                arr_f[1:-1, :] = 0.25 * arr_f[:-2, :] + 0.50 * arr_f[1:-1, :] + 0.25 * arr_f[2:, :]
                arr_f[:, 1:-1] = 0.25 * arr_f[:, :-2] + 0.50 * arr_f[:, 1:-1] + 0.25 * arr_f[:, 2:]

            max_a = 0.78 if dark_mode else 0.56
            acc_a = np.clip(acc_a, 0.0, max_a)
            # Note: acc_r/g/b already premultiplied by over-blend
            scale_a = np.where(acc_a > 1e-4, np.minimum(1.0, max_a / np.maximum(acc_a, 1e-4)), 1.0)
            b_u8 = np.clip(acc_b * scale_a * 255.0, 0.0, 255.0).astype(np.uint8)
            g_u8 = np.clip(acc_g * scale_a * 255.0, 0.0, 255.0).astype(np.uint8)
            r_u8 = np.clip(acc_r * scale_a * 255.0, 0.0, 255.0).astype(np.uint8)
            a_u8 = np.clip(acc_a * 255.0, 0.0, 255.0).astype(np.uint8)
            # Little-endian Format_ARGB32_Premultiplied memory layout is [B, G, R, A]
            buf_rgba[..., 0] = b_u8
            buf_rgba[..., 1] = g_u8
            buf_rgba[..., 2] = r_u8
            buf_rgba[..., 3] = a_u8
            mist_img = QImage(buf_rgba.data, mw, mh, mw * 4, QImage.Format.Format_ARGB32_Premultiplied)
            painter.drawImage(QRectF(0.0, hf - box_h, wf, box_h), mist_img)

            painter.restore()
            return

        if style == "dots":
            painter.save()
            painter.setPen(Qt.PenStyle.NoPen)
            dm = max(28, min(68, int(round(span_w / 18.0))))
            d = 6.2
            d_step = 11.2
            step_d = (span_w - d) / float(max(1, dm - 1))
            for kd in range(dm):
                k = min(m - 1, int(round(kd * (m - 1) / float(max(1, dm - 1)))))
                val, peak_v, nf = float(v_arr[k]), float(p_arr[k]), float(nf_arr[k])
                rest_a = 0.28 + 0.72 * min(1.0, max(val, peak_v) / 0.032)
                up_d = max(d, val * max_bot_h)
                cnt = max(1, int(up_d // d_step))
                bx = pad_x + kd * step_d + d * 0.5
                col_base = self._sync_band_color(nf, val, 235)
                for di in range(cnt):
                    c = QColor(col_base)
                    c.setAlpha(int((120 + 130 * (di / float(cnt))) * rest_a))
                    painter.setBrush(c)
                    painter.drawEllipse(QPointF(bx, bot_y - (d * 0.5 + di * d_step)), d * 0.5, d * 0.5)
            painter.restore()
            return

        # "peaks" (default — thick bold bars) & "bars"
        is_peaks = (style == "peaks")
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        painter.setPen(Qt.PenStyle.NoPen)

        for k in range(m):
            val = float(v_arr[k])
            peak_v = float(p_arr[k])
            nf = float(nf_arr[k])

            bar_h = max(4.2, val * max_bot_h)
            bar_x = pad_x + k * step_p
            bar_top_y = bot_y - bar_h

            is_idle = (val < 0.015 and peak_v < 0.015)
            rest_a = 0.28 if is_idle else (0.36 + 0.64 * min(1.0, max(val, peak_v) / 0.04))
            body_a = int((232 if dark_mode else 224) * rest_a)
            col = self._sync_band_color(nf, val, body_a)

            # Soft upward halo bloom behind active thick bars
            if bar_h > 10.0 and dark_mode:
                halo_h = min(max_bot_h - 2.0, bar_h + 16.0)
                halo = QColor(col)
                halo.setAlpha(int(26 * min(1.0, val * 1.6)))
                painter.fillRect(QRectF(bar_x - 1.5, bot_y - halo_h, bar_w + 3.0, halo_h), halo)

            # Thick rounded column
            painter.setBrush(col)
            cap_r = min(bar_w * 0.45, bar_h * 0.40)
            painter.drawRoundedRect(QRectF(bar_x, bar_top_y, bar_w, bar_h), cap_r, cap_r)

            # Luminous top tip highlight
            if bar_h > 8.0:
                tip_h = min(3.6, bar_h * 0.20)
                tip_col = col.lighter(128) if dark_mode else col.darker(118)
                tip_col.setAlpha(min(255, body_a + 32))
                painter.setBrush(tip_col)
                painter.drawRoundedRect(QRectF(bar_x, bar_top_y, bar_w, tip_h), cap_r, cap_r)

            # Floating thick peak cap hovering cleanly above the bar
            if is_peaks and peak_v > 0.008:
                peak_h = max(bar_h, peak_v * max_bot_h) + 6.5
                cap_y = bot_y - min(peak_h, max_bot_h - 2.0)
                if cap_y < bar_top_y - 2.5:
                    ca = int((242 if dark_mode else 230) * min(1.0, peak_v / 0.028))
                    cc = QColor(col)
                    if self.viz_color == "mono":
                        cc = QColor(cap_col)
                    else:
                        cc = cc.lighter(128) if dark_mode else cc.darker(120)
                    cc.setAlpha(ca)
                    painter.setBrush(cc)
                    painter.drawRoundedRect(QRectF(bar_x, cap_y, bar_w, 3.6), cap_r, cap_r)

        painter.restore()

    def draw_visualizer(self, painter, w, h):
        if not self.show_bars:
            return
        heights_l = np.clip(self.current_heights * (self.viz_gain * self._eq_lift), 0.0, 1.38)
        peaks_l = np.clip(self.peak_heights * (self.viz_gain * self._eq_lift), 0.0, 1.38)
        cap_col = QColor(255, 255, 255, 235) if self.is_dark else QColor(28, 30, 38, 235)
        # Soar past half the screen (> 58% stage height) across the full background canvas
        max_h_px = max(140.0, float(h) * 0.62)
        self._draw_bottom_bars(painter, w, h, heights_l, peaks_l, self.viz_style, cap_col, max_h_px=max_h_px)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        if w <= 0 or h <= 0:
            return
        r = float(self.corner_radius)
        dst = QRectF(0.0, 0.0, float(w), float(h))
        is_windowed_card = r > 0.5

        painter.save()
        if r > 0.5:
            clip = QPainterPath()
            clip.addRoundedRect(dst, r, r)
            painter.setClipPath(clip)

        # 100% Opaque Pixel Material 3 tonal canvas + diffused full-aspect cover aura (never half-duplicated)
        tok = m3_tokens(self.is_dark)
        tint = self._bg_tint if self._bg_tint is not None else self._active_tint()
        cov_key = int(self.cover_pm.cacheKey()) if (self.cover_pm is not None and not self.cover_pm.isNull()) else 0
        bkey = (tint.rgb() if SETTINGS.get("dynamic_color", True) else 0, cov_key, w, h, self.is_dark, is_windowed_card)
        if self._blur_key != bkey or self._blur_cache.isNull():
            stage_bg = QPixmap(w, h)
            stage_bg.fill(tok["surface_container_low"])
            bp = QPainter(stage_bg)
            bp.setRenderHint(QPainter.RenderHint.Antialiasing)
            bp.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            if cov_key and SETTINGS.get("dynamic_color", True):
                # Heavily diffused original-aspect album backdrop matching the smoky pockets behind recording lyrics
                tiny = self.cover_pm.scaled(28, 28, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                diffused = tiny.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                sx = max(0, (diffused.width() - w) // 2)
                sy = max(0, (diffused.height() - h) // 2)
                bp.save()
                bp.setOpacity(0.32 if self.is_dark else 0.15)
                bp.drawPixmap(0, 0, diffused, sx, sy, w, h)
                bp.restore()
                # Subtle dark velvet readability wash keeping Material 3 surface tone dominant
                veil_col = QColor(tok["surface_container_low"])
                veil_col.setAlpha(132 if self.is_dark else 188)
                bp.fillRect(0, 0, w, h, veil_col)
            if SETTINGS.get("dynamic_color", True):
                wt = QColor(tint)
                wt.setAlpha(46 if self.is_dark else 36)
                rg = QRadialGradient(QPointF(w * 0.28, h * 0.44), max(w, h) * 0.65)
                rg.setColorAt(0.0, wt)
                rg.setColorAt(1.0, QColor(wt.red(), wt.green(), wt.blue(), 0))
                bp.fillRect(0, 0, w, h, QBrush(rg))
            bp.end()
            self._blur_cache = stage_bg
            self._blur_key = bkey

        if self._blur_cache.width() == w and self._blur_cache.height() == h:
            painter.drawPixmap(0, 0, self._blur_cache)
        else:
            painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            painter.drawPixmap(0, 0, w, h, self._blur_cache)

        self.draw_visualizer(painter, w, h)
        painter.restore()


def draw_liquid_glass_thumb(painter: QPainter, cx: float, cy: float, half_w: float, half_h: float,
                            is_dark: bool, hover_t: float = 0.0):
    """Draw a genuinely see-through iOS 27 Liquid Glass refractive oval lens capsule."""
    painter.save()
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    if hover_t > 0.02:
        glow = QRadialGradient(QPointF(cx, cy), max(half_w, half_h) * 2.1)
        glow.setColorAt(0.0, accent(int(105 * hover_t)))
        glow.setColorAt(1.0, accent(0))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(QBrush(glow))
        painter.drawEllipse(QPointF(cx, cy), half_w * 2.1, half_h * 2.1)

    pill = QRectF(cx - half_w, cy - half_h, half_w * 2.0, half_h * 2.0)
    pr = min(half_w, half_h)
    # Soft elevation shadow beneath lens capsule
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(QColor(0, 0, 0, 62 if is_dark else 36))
    painter.drawRoundedRect(pill.translated(0.0, 1.4).adjusted(-0.7, -0.3, 0.7, 0.7), pr + 0.7, pr + 0.7)

    # Ultra-clear optical center so colored progress/volume track refracts visibly inside the lens!
    body = QRadialGradient(pill.center(), max(half_w, half_h) * 1.05)
    if is_dark:
        body.setColorAt(0.0, QColor(255, 255, 255, 42))
        body.setColorAt(0.68, QColor(235, 244, 255, 118))
        body.setColorAt(1.0, QColor(255, 255, 255, 215))
    else:
        body.setColorAt(0.0, QColor(255, 255, 255, 76))
        body.setColorAt(0.68, QColor(246, 250, 255, 168))
        body.setColorAt(1.0, QColor(255, 255, 255, 240))
    painter.setBrush(QBrush(body))
    # Prismatic optical bezel + cursor-clear crystal lens interior
    rim_disp = QLinearGradient(pill.topLeft(), pill.bottomRight())
    rim_disp.setColorAt(0.0, QColor(255, 214, 198, 252))
    rim_disp.setColorAt(0.35, QColor(214, 246, 255, 220))
    rim_disp.setColorAt(0.70, QColor(186, 224, 255, 210))
    rim_disp.setColorAt(1.0, QColor(255, 206, 235, 248))
    painter.setPen(QPen(QBrush(rim_disp), 2.0))
    painter.drawRoundedRect(pill, pr, pr)

    rim = QLinearGradient(pill.topLeft(), pill.bottomRight())
    rim.setColorAt(0.0, QColor(255, 255, 255, 255))
    rim.setColorAt(0.50, QColor(220, 238, 255, 195))
    rim.setColorAt(1.0, QColor(255, 255, 255, 245))
    painter.setPen(QPen(QBrush(rim), 1.45))
    painter.drawRoundedRect(pill.adjusted(0.6, 0.6, -0.6, -0.6), max(1.0, pr - 0.6), max(1.0, pr - 0.6))

    # Upper-left sharp specular glint inside lens curve
    glint = QRectF(pill.left() + 2.6, pill.top() + 1.8, max(4.0, pill.width() * 0.52), max(1.8, pill.height() * 0.30))
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(QColor(255, 255, 255, 200))
    painter.drawRoundedRect(glint, glint.height() * 0.5, glint.height() * 0.5)
    painter.restore()


class Fluid120HzProgressBar(QWidget):
    position_seek = pyqtSignal(int)
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedHeight(22)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.duration_ms, self.target_pos_ms, self.render_pos_ms = 1, 0.0, 0.0
        self.is_hovered, self.is_dragging = False, False
        self.hover_t = 0.0
        self._last_tick = time.monotonic()
        self._stage_ref = None
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.frame_tick)

    def _wake(self):
        if not self.timer.isActive():
            self._last_tick = time.monotonic()
            self.timer.start(16)

    def set_duration(self, dur_ms: int):
        self.duration_ms = max(1, dur_ms)
        self.update()

    def sync_hardware_pos(self, pos_ms: int):
        if not self.is_dragging:
            self.target_pos_ms = float(pos_ms)
            self._wake()

    def frame_tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        k_pos = 1.0 - math.exp(-dt * 20.0)
        k_hov = 1.0 - math.exp(-dt * 18.0)
        dirty = False
        if not self.is_dragging:
            diff = self.target_pos_ms - self.render_pos_ms
            if abs(diff) > 0.35:
                self.render_pos_ms += diff * k_pos
                dirty = True
            elif self.render_pos_ms != self.target_pos_ms:
                self.render_pos_ms = self.target_pos_ms
                dirty = True
        goal_h = 1.0 if (self.is_hovered or self.is_dragging) else 0.0
        if abs(goal_h - self.hover_t) > 0.006:
            self.hover_t += (goal_h - self.hover_t) * k_hov
            dirty = True
        elif self.hover_t != goal_h:
            self.hover_t = goal_h
            dirty = True
        if dirty:
            self.update()
        else:
            self.timer.stop()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        if w <= 4:
            return
        ht = self.hover_t
        track_h = 4.5 + 2.2 * ht
        track_y = (h - track_h) / 2.0
        progress_frac = max(0.0, min(1.0, self.render_pos_ms / float(self.duration_ms)))
        progress_w = progress_frac * w
        dark = bool(SETTINGS.get("dark", True))

        track_bg = QColor(255, 255, 255, 34) if dark else QColor(0, 0, 0, 26)
        painter.setBrush(track_bg)
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(QRectF(0, track_y, w, track_h), track_h / 2.0, track_h / 2.0)

        if progress_w > 0:
            grad = QLinearGradient(0, 0, progress_w, 0)
            grad.setColorAt(0.0, accent())
            grad.setColorAt(1.0, accent_light())
            painter.setBrush(grad)
            painter.drawRoundedRect(QRectF(0, track_y, max(track_h, progress_w), track_h), track_h / 2.0, track_h / 2.0)

        hw = 9.5 + 3.2 * ht
        hh = 5.8 + 1.6 * ht
        thumb_x = max(hw + 1.5, min(w - hw - 1.5, progress_frac * w))
        thumb_y = h / 2.0
        draw_liquid_glass_thumb(painter, thumb_x, thumb_y, hw, hh, dark, ht)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.is_dragging = True
            self.seek(event.position().x())

    def mouseMoveEvent(self, event):
        if self.is_dragging:
            self.seek(event.position().x())

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.is_dragging = False
            self.seek(event.position().x())
            self._wake()

    def seek(self, x):
        pos = int(max(0.0, min(1.0, x / float(max(1, self.width())))) * self.duration_ms)
        self.target_pos_ms, self.render_pos_ms = float(pos), float(pos)
        self.position_seek.emit(pos)
        self.update()

    def enterEvent(self, event):
        self.is_hovered = True
        self._wake()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self.is_hovered = False
        self._wake()
        super().leaveEvent(event)


class WavyProgressBar(Fluid120HzProgressBar):
    """Calm, sculptural iOS 27 wavy progress capsule with luminous wave & vertical glass needle."""
    def __init__(self, parent=None, capsule: bool = False, mini_wave: bool = False):
        super().__init__(parent)
        self.capsule = bool(capsule)
        self.mini_wave = bool(mini_wave)
        self.setFixedHeight(36 if self.capsule else 26)
        self.is_playing = False
        self._wave_phase = 0.0
        self._wave_amp = 0.0

    def set_playing(self, playing: bool):
        self.is_playing = bool(playing)
        self._wake()
        self.update()

    def frame_tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        k_pos = 1.0 - math.exp(-dt * 20.0)
        k_hov = 1.0 - math.exp(-dt * 18.0)
        dirty = False
        if not self.is_dragging:
            diff = self.target_pos_ms - self.render_pos_ms
            if abs(diff) > 0.35:
                self.render_pos_ms += diff * k_pos
                dirty = True
            elif self.render_pos_ms != self.target_pos_ms:
                self.render_pos_ms = self.target_pos_ms
                dirty = True
        goal_h = 1.0 if (self.is_hovered or self.is_dragging) else 0.0
        if abs(goal_h - self.hover_t) > 0.006:
            self.hover_t += (goal_h - self.hover_t) * k_hov
            dirty = True
        elif self.hover_t != goal_h:
            self.hover_t = goal_h
            dirty = True

        # Smooth, steady phase wrap (1:1 modulo math.tau) & smoothly damped wave amplitude
        if self.is_playing and not GLASS_LOW_DETAIL[0]:
            if self.capsule:
                amp_goal = 5.0 + 1.0 * self.hover_t
            elif self.mini_wave:
                amp_goal = 3.4 + 0.7 * self.hover_t
            else:
                amp_goal = 2.55 + 0.55 * self.hover_t
            self._wave_phase = (self._wave_phase + dt * 1.65) % math.tau
            dirty = True
        else:
            amp_goal = 0.0
        amp_k = 1.0 - math.exp(-dt * (10.0 if amp_goal > 0.0 else 8.0))
        if abs(amp_goal - self._wave_amp) > 0.015:
            self._wave_amp += (amp_goal - self._wave_amp) * amp_k
            dirty = True
        else:
            self._wave_amp = amp_goal

        if dirty:
            self.update()
        else:
            self.timer.stop()

    @staticmethod
    def _build_wave_path(x0: float, x1: float, y_fn) -> QPainterPath:
        """Build a silky quadratic Bezier spline for a horizontal wave segment."""
        span = max(0.5, float(x1) - float(x0))
        n = max(12, int(round(span / 1.5)))
        pts = [QPointF(x0 + (i / float(n)) * span, y_fn(x0 + (i / float(n)) * span)) for i in range(n + 1)]
        path = QPainterPath()
        path.moveTo(pts[0])
        for i in range(1, len(pts)):
            mid = QPointF((pts[i - 1].x() + pts[i].x()) * 0.5, (pts[i - 1].y() + pts[i].y()) * 0.5)
            path.quadTo(pts[i - 1], mid)
        path.lineTo(pts[-1])
        return path

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        if w <= 12:
            return
        cy = h / 2.0
        ht = self.hover_t
        dark = bool(SETTINGS.get("dark", True))
        frac = max(0.0, min(1.0, self.render_pos_ms / float(self.duration_ms)))

        st = getattr(self, "_stage_ref", None)
        t_col = getattr(st, "_bg_tint", None) if st is not None else None
        atmo_hi = _atmosphere_highlight(t_col, dark=dark) if (t_col is not None and SETTINGS.get("dynamic_color", True)) else None
        tok = m3_tokens(dark)
        prim = tok["primary"]
        un_col = QColor(255, 255, 255, 58) if dark else QColor(36, 30, 26, 54)

        # Material 3 Expressive wavy progress slider (matches clean reference):
        # Soft primary sinusoidal played wave on left, clean gap around vertical rounded pill thumb,
        # straight flat subtle unplayed track on right ending in a tiny circular end-stop dot.
        pad = 7.0
        span = max(1.0, float(w) - 2.0 * pad)
        cur_x = pad + frac * span
        gap = 7.0 if self.capsule else 5.5

        # Unplayed flat straight track right of playhead + crisp end-stop dot
        track_w = (3.0 if self.capsule else 2.6) + 0.4 * ht
        un_col = _with_alpha(tok["on_surface"], 44 if dark else 48)
        right_start = min(w - pad, cur_x + gap)
        if w - pad - right_start > 2.5:
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.setPen(QPen(un_col, track_w, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            painter.drawLine(QPointF(right_start, cy), QPointF(w - pad, cy))
        # Tiny crisp end-stop dot at the right terminus
        dot_r = (2.0 if self.capsule else 1.75) + 0.3 * ht
        if cur_x < w - pad - 4.0:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(_with_alpha(tok["on_surface"], 215 if dark else 195))
            painter.drawEllipse(QPointF(w - pad, cy), dot_r, dot_r)

        # Harmonious muted primary tone for clean, non-neon Material 3 look
        wave_col = QColor(prim)
        if dark and _SONG_SYNC_ACCENT is not None:
            wh, ws, wv, _ = wave_col.getHsvF()
            if wh >= 0.0:
                wave_col = QColor.fromHsvF(wh, min(0.68, max(0.30, ws * 0.78)), min(0.86, max(0.60, wv * 0.88)))

        # Played sinusoidal wave left of thumb (with clean gap before thumb)
        left_end = max(pad, cur_x - gap)
        played_w = left_end - pad
        if played_w > 2.0:
            amp = self._wave_amp if self._wave_amp > 0.03 else 0.0
            if self.capsule:
                amp = min(3.8, amp * 0.68)
                wl = 42.0
            elif self.mini_wave:
                amp = min(3.0, amp * 0.72)
                wl = 40.0
            else:
                amp = min(2.6, amp)
                wl = 38.0
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.setPen(QPen(wave_col, (3.4 if self.capsule else 2.8) + 0.5 * ht,
                                Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            if amp <= 0.05:
                painter.drawLine(QPointF(pad, cy), QPointF(left_end, cy))
            else:
                phase = self._wave_phase

                def _wave_y(px_val: float) -> float:
                    d_edge = min(px_val - pad, left_end - px_val)
                    taper = 0.5 * (1.0 - math.cos(min(1.0, max(0.0, d_edge) / 14.0) * math.pi))
                    return cy + amp * taper * math.sin(((px_val - pad) / wl) * math.tau - phase)

                left_p = self._build_wave_path(pad, left_end, _wave_y)
                painter.drawPath(left_p)

        # Clean vertical rounded pill thumb (no harsh outline or neon halo)
        bar_w = (3.8 if self.capsule else 3.4) + 0.7 * ht
        bar_h = (19.0 if self.capsule else 15.5) + 2.4 * ht
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(wave_col)
        painter.drawRoundedRect(QRectF(cur_x - bar_w * 0.5, cy - bar_h * 0.5, bar_w, bar_h), bar_w * 0.5, bar_w * 0.5)


class FluidVolumeSlider(QWidget):
    """iOS 27 Control Center capsule volume slider (replaces boxy Linux QSlider handle)."""
    valueChanged = pyqtSignal(int)

    def __init__(self, initial: int = 85, parent=None):
        super().__init__(parent)
        self.setFixedSize(102, 22)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._val = max(0, min(100, int(initial)))
        self._render_val = float(self._val)
        self._hover_t = 0.0
        self._hovered = False
        self._dragging = False
        self._timer = QTimer(self)
        self._timer.timeout.connect(self._tick)

    def value(self) -> int:
        return self._val

    def setValue(self, v: int):
        v = max(0, min(100, int(v)))
        if v != self._val:
            self._val = v
            self.valueChanged.emit(v)
        self._ensure_timer()

    def _ensure_timer(self):
        if not self._timer.isActive():
            self._timer.start(16)

    def _tick(self):
        dirty = False
        dv = self._val - self._render_val
        if abs(dv) > 0.12:
            self._render_val += dv * 0.16
            dirty = True
        elif self._render_val != self._val:
            self._render_val = float(self._val)
            dirty = True
        goal = 1.0 if (self._hovered or self._dragging) else 0.0
        dh = goal - self._hover_t
        if abs(dh) > 0.01:
            self._hover_t += dh * 0.15
            dirty = True
        elif self._hover_t != goal:
            self._hover_t = goal
            dirty = True
        if dirty:
            self.update()
        else:
            self._timer.stop()

    def _set_from_x(self, x: float):
        pad = 7.0
        span = max(1.0, self.width() - 2 * pad)
        frac = max(0.0, min(1.0, (x - pad) / span))
        self.setValue(int(round(frac * 100)))

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = True
            self._set_from_x(event.position().x())
            self._ensure_timer()

    def mouseMoveEvent(self, event):
        if self._dragging:
            self._set_from_x(event.position().x())

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = False
            self._set_from_x(event.position().x())
            self._ensure_timer()

    def wheelEvent(self, event):
        step = 5 if event.angleDelta().y() > 0 else -5
        self.setValue(self._val + step)
        event.accept()

    def enterEvent(self, event):
        self._hovered = True
        self._ensure_timer()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hovered = False
        self._ensure_timer()
        super().leaveEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        ht = self._hover_t
        track_h = 6.2 + 2.0 * ht
        track_y = (h - track_h) / 2.0
        pad = 6.0
        inner_w = w - 2.0 * pad
        frac = max(0.0, min(1.0, self._render_val / 100.0))
        fill_w = frac * inner_w
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        prim = tok["primary"]

        # capsule well
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(QColor(255, 255, 255, 42) if dark else QColor(28, 22, 18, 32))
        painter.drawRoundedRect(QRectF(pad, track_y, inner_w, track_h), track_h / 2.0, track_h / 2.0)

        # filled Pixel M3 primary capsule
        if fill_w > 0.5:
            painter.setBrush(prim)
            painter.drawRoundedRect(QRectF(pad, track_y, max(track_h, fill_w), track_h), track_h / 2.0, track_h / 2.0)

        # Material 3 Expressive vertical capsule pill thumb
        pw = 4.6 + 1.0 * ht
        ph = 15.5 + 2.2 * ht
        tx = max(pad + pw * 0.6, min(w - pad - pw * 0.6, pad + fill_w))
        ty = h / 2.0
        if ht > 0.04:
            painter.setBrush(_with_alpha(prim, int(52 * ht)))
            painter.drawRoundedRect(QRectF(tx - pw * 1.15, ty - ph * 0.6, pw * 2.3, ph * 1.2), pw, pw)
        painter.setBrush(prim)
        painter.setPen(QPen(QColor(22, 16, 12, 165 if dark else 105), 0.9))
        painter.drawRoundedRect(QRectF(tx - pw * 0.5, ty - ph * 0.5, pw, ph), pw * 0.5, pw * 0.5)


class AnimatedPlayPauseButton(QAbstractButton):
    def __init__(self, parent=None, glass_pill=False, mini_pill=False):
        super().__init__(parent)
        self.glass_pill = bool(glass_pill)
        self.mini_pill = bool(mini_pill)
        self.setFixedSize(*( (46, 46) if self.mini_pill else ((58, 54) if self.glass_pill else (52, 52)) ))
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self.is_playing, self.morph_ratio, self.hover_scale = False, 0.0, 1.0
        self._last_tick = time.monotonic()
        self._stage_ref = None
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.animate_tick)

    def _wake(self):
        if not self.timer.isActive():
            self._last_tick = time.monotonic()
            self.timer.start(16)

    def set_playing(self, p: bool):
        if self.is_playing != p:
            self.is_playing = p
            self._wake()

    def enterEvent(self, event):
        self._wake()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._wake()
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        self._wake()
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        self._wake()
        super().mouseReleaseEvent(event)

    def animate_tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        km = 1.0 - math.exp(-dt * 18.0)
        ks = 1.0 - math.exp(-dt * 20.0)
        dirty = False
        target_m = 1.0 if self.is_playing else 0.0
        dm = target_m - self.morph_ratio
        if abs(dm) > 0.004:
            self.morph_ratio += dm * km
            dirty = True
        elif self.morph_ratio != target_m:
            self.morph_ratio = target_m
            dirty = True
        target_scale = 0.90 if self.isDown() else (1.08 if self.underMouse() else 1.00)
        ds = target_scale - self.hover_scale
        if abs(ds) > 0.002:
            self.hover_scale += ds * ks
            dirty = True
        elif self.hover_scale != target_scale:
            self.hover_scale = target_scale
            dirty = True
        if dirty:
            self.update()
        else:
            self.timer.stop()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        center = QPointF(w / 2.0, h / 2.0)
        dark_ui = bool(SETTINGS.get("dark", True))
        if self.glass_pill:
            # 100% Pure Pixel Material 3 Expressive 16px squircle Play/Pause button (solid primary, zero glass bloom)
            tok = m3_tokens(dark_ui)
            d = (38.0 if self.mini_pill else 44.0) * self.hover_scale
            t_sq = max(0.0, min(1.0, float(self.morph_ratio)))
            r_paused = (14.5 if self.mini_pill else 16.0) * self.hover_scale
            r_playing = (12.0 if self.mini_pill else 14.0) * self.hover_scale
            sq_r = r_paused + (r_playing - r_paused) * t_sq
            pr = QRectF(center.x() - d * 0.5, center.y() - d * 0.5, d, d)
            prim = tok["primary"]
            glyph = tok["on_primary"]
            fill_c = prim.lighter(106) if self.underMouse() else prim
            painter.setBrush(fill_c)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(pr, sq_r, sq_r)
        else:
            radius = 23.0 * self.hover_scale
            white = bool(SETTINGS.get("play_white", True))
            if white:
                top, bottom = (QColor(255, 255, 255), QColor(222, 226, 234)) if dark_ui else (QColor(34, 36, 44), QColor(10, 11, 14))
                glyph = QColor(12, 13, 18) if dark_ui else QColor(255, 255, 255)
                glow_base = QColor(255, 255, 255) if dark_ui else QColor(0, 0, 0)
            else:
                top, bottom = accent(245), accent_dark(255)
                glyph, glow_base = _contrast_on(top, 252), accent()

            glow_a = int(max(0, min(255, 25 + 45 * self.morph_ratio + (self.hover_scale - 1.0) * 400)))
            glow = QRadialGradient(center, 26.0)
            gc = QColor(glow_base)
            gc.setAlpha(glow_a)
            glow.setColorAt(0.55, gc)
            gc = QColor(glow_base)
            gc.setAlpha(0)
            glow.setColorAt(1.0, gc)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QBrush(glow))
            painter.drawEllipse(center, 26.0, 26.0)

            grad = QLinearGradient(0, 0, w, h)
            grad.setColorAt(0.0, top)
            grad.setColorAt(1.0, bottom)
            painter.setBrush(grad)
            painter.setPen(Qt.PenStyle.NoPen if white else QPen(QColor(255, 255, 255, 180), 1.2))
            painter.drawEllipse(center, radius, radius)

            glint = self.morph_ratio * (0.0 if SETTINGS.get("glass_fx", "full") == "off" else 1.0)
            if glint > 0.03:                    # a specular glint orbiting the button while music plays
                ring_c = accent_light() if not white else (QColor(255, 255, 255) if dark_ui else QColor(60, 64, 80))
                cg = QConicalGradient(center, (GLASS_PHASE * 55.0) % 360.0)
                for at, a in ((0.0, 0), (0.05, 190), (0.13, 0), (0.55, 0), (0.62, 90), (0.70, 0), (1.0, 0)):
                    col = QColor(ring_c)
                    col.setAlpha(int(a * glint))
                    cg.setColorAt(at, col)
                painter.setBrush(Qt.BrushStyle.NoBrush)
                painter.setPen(QPen(QBrush(cg), 1.8))
                painter.drawEllipse(center, radius + 3.0, radius + 3.0)

            if not white:                       # glass gloss on the upper half (accent style only)
                painter.save()
                clip = QPainterPath()
                clip.addEllipse(center, radius, radius)
                painter.setClipPath(clip)
                gloss = QLinearGradient(center.x(), center.y() - radius, center.x(), center.y())
                gloss.setColorAt(0.0, QColor(255, 255, 255, 110))
                gloss.setColorAt(1.0, QColor(255, 255, 255, 0))
                painter.fillRect(QRectF(0, center.y() - radius, w, radius), QBrush(gloss))
                painter.restore()

        m = self.morph_ratio
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(glyph)
        if m > 0.03:
            painter.setOpacity(float(m))
            p1_w, p1_h = 3.8 + (0.6 * (1.0 - m)), 15.0 - (3.0 * (1.0 - m))
            p1_x = center.x() - (6.5 - 1.5 * m)
            painter.drawRoundedRect(QRectF(p1_x, center.y() - p1_h / 2.0, p1_w, p1_h), 1.8, 1.8)
            painter.drawRoundedRect(QRectF(center.x() + (2.8 * m), center.y() - p1_h / 2.0, p1_w, p1_h), 1.8, 1.8)
            painter.setOpacity(1.0)
        if m < 0.97:
            painter.setOpacity(float(1.0 - m))
            play_tip = QPainterPath()
            play_tip.moveTo(center.x() - 4.2, center.y() - 7.6)
            play_tip.lineTo(center.x() + 8.4, center.y())
            play_tip.lineTo(center.x() - 4.2, center.y() + 7.6)
            play_tip.closeSubpath()
            painter.drawPath(play_tip)
            painter.setOpacity(1.0)

class AnimatedVolumeIcon(QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(32, 32)
        self.current_volume = 85
        self.pulse_val = 0.0
        self.timer = QTimer(self)
        self.timer.timeout.connect(self.tick)

    def set_volume_level(self, vol: int):
        self.current_volume = vol
        self.pulse_val = 1.0
        if not self.timer.isActive():
            self.timer.start(16)
        self.update()

    def tick(self):
        if self.pulse_val > 0.0:
            self.pulse_val -= 0.032
            if self.pulse_val <= 0.0:
                self.pulse_val = 0.0
                self.timer.stop()
            self.update()
        else:
            self.timer.stop()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        cy = h / 2.0
        
        scale_factor = 1.0 + (self.pulse_val * 0.2)
        painter.translate(6, cy)
        painter.scale(scale_factor, scale_factor)
        painter.translate(-6, -cy)

        dark_ui = bool(SETTINGS.get("dark", True))
        base_col = QColor(175, 180, 192, 215) if dark_ui else QColor(48, 52, 62, 220)
        painter.setPen(Qt.PenStyle.NoPen)
        color_val = accent() if self.pulse_val > 0 else base_col
        painter.setBrush(color_val)

        spk = QPainterPath()
        spk.moveTo(2, cy - 3)
        spk.lineTo(6, cy - 3)
        spk.lineTo(11, cy - 8)
        spk.lineTo(11, cy + 8)
        spk.lineTo(6, cy + 3)
        spk.lineTo(2, cy + 3)
        painter.drawPath(spk)

        painter.setBrush(Qt.BrushStyle.NoBrush)
        arc_base = QColor(175, 180, 192, 185) if dark_ui else QColor(48, 52, 62, 190)
        pen_color = color_val if self.pulse_val > 0 else arc_base
        painter.setPen(QPen(pen_color, 1.6, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))

        vol = self.current_volume
        if vol > 0:
            painter.drawArc(QRectF(13, cy - 4, 5, 8), -50 * 16, 100 * 16)
        if vol > 35:
            painter.drawArc(QRectF(13, cy - 7, 8, 14), -50 * 16, 100 * 16)
        if vol > 70:
            painter.drawArc(QRectF(13, cy - 10, 11, 20), -50 * 16, 100 * 16)

class SlidingPanel(QWidget):
    """Side panel (library on the left, queue on the right) whose width follows the mouse seamlessly.

    Width is 100% continuous from 0 up to the free space in the window - no jumping, no detents.
    Below `_min_content` the compact rail keeps its layout width and slides smoothly out of view.
    `opened_changed` fires whenever the panel goes from hidden to visible or back, however that
    happened (drag, double-click, shortcut, animation), so saved settings can never go stale.
    """
    MIN_CONTENT = 72
    HANDLE_W = 14
    opened_changed = pyqtSignal(bool)
    width_changed = pyqtSignal(int)

    def __init__(self, content: QWidget, full_width: int = 280, parent=None, reserve=None, min_content: int = 72,
                 max_cap: int = 380, min_center: int = 560):
        super().__init__(parent)
        self.last_width = full_width
        self._min_content = max(1, int(min_content))
        self._max_cap = max(240, int(max_cap))
        self._min_center = max(360, int(min_center))
        self.reserve = reserve              # callable -> pixels that belong to the panel on the other side
        self.content = content
        content.setParent(self)
        self._target_open = full_width > 0
        self.sliding = False                # True while the open/close glide runs
        self._slide_w = full_width          # the width the content keeps during the glide
        self.setFixedWidth(full_width)

        self.anim = QVariantAnimation(self)
        self.anim.setEasingCurve(QEasingCurve.Type.InOutCubic)
        self.anim.valueChanged.connect(lambda v: self.set_width(float(v)))
        self.anim.finished.connect(self._anim_done)

    def _anim_done(self):
        self.sliding = False
        self._layout_content()
        GLASS_LOW_DETAIL[0] = False
        self.width_changed.emit(self.width())          # now (and only now) the layout may adapt to the final width
        self.window().update()

    def _layout_content(self):
        if self.sliding:                               # glide: the content keeps its final size and just slides
            cw = max(self._slide_w, self._min_content)
        else:
            cw = max(self.width(), self._min_content)
        self.content.setGeometry(self.width() - cw, 0, cw, self.height())

    def is_open(self) -> bool:
        return self.width() > 0

    def max_width(self) -> int:
        """Keep center content wide and non-overlapping (capped cleanly around 380px / leaving center room)."""
        win_w = max(480, self.window().width())
        other = int(self.reserve()) if self.reserve else 0
        keep_center = min(self._min_center, max(360, int(win_w * 0.56)))
        avail = max(0, win_w - self.HANDLE_W - other - keep_center)
        return min(self._max_cap, avail)

    def set_width(self, w):
        was_open = self.width() > 0
        w = int(max(0, min(self.max_width(), round(w))))
        if w != self.width():
            self.setFixedWidth(w)
            self.width_changed.emit(w)
        now_open = w > 0
        self.content.setVisible(now_open)     # a hidden panel must not keep keyboard focus / shortcuts
        if now_open != was_open:
            self.opened_changed.emit(now_open)

    def user_set_width(self, w):
        """Direct mouse drag: cancels any running animation and becomes the new wanted state."""
        self.anim.stop()
        self.sliding = False
        self._target_open = w > 0
        self.set_width(w)
        self._layout_content()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._layout_content()

    def set_open(self, want: bool, animate: bool = True):
        want = bool(want)
        if want == self._target_open:
            return
        self._target_open = want
        self.anim.stop()
        start = self.width()
        if not want and start >= 48:
            self.last_width = start
        end = min(self.last_width, self.max_width()) if want else 0
        if not animate or start == end:
            self.set_width(end)
            return
        dist = max(0.35, abs(end - start) / 280.0)
        if want:       # opening: fluid springy deceleration
            self.anim.setEasingCurve(QEasingCurve.Type.OutQuart)
            self.anim.setDuration(max(240, int(360 * dist)))
        else:          # closing: crisp deceleration
            self.anim.setEasingCurve(QEasingCurve.Type.OutQuart)
            self.anim.setDuration(max(200, int(300 * dist)))
        self.anim.setStartValue(float(start))
        self.anim.setEndValue(float(end))
        self._slide_w = max(start, end, self._min_content)
        self.sliding = True
        self._layout_content()
        GLASS_LOW_DETAIL[0] = True          # cheap glass while the panel glides: no stutter
        self.anim.start()

    def toggle(self):
        """Animated open/close (shortcut, double-click on the handle). Safe to call mid-animation."""
        self.set_open(not self._target_open, True)

class SidebarResizeHandle(QWidget):
    """Glass grab-pill on the panel's right edge: drag with the mouse to resize smoothly 1:1.
    It grows on hover, stretches + glows while dragging and springs back on release."""
    def __init__(self, panel: SlidingPanel, parent=None):
        super().__init__(parent)
        self.panel = panel
        self.setFixedWidth(SlidingPanel.HANDLE_W)
        self.setCursor(Qt.CursorShape.SplitHCursor)
        self.setMouseTracking(True)
        self.setToolTip("Drag to resize  •  double-click to show / hide")
        self.dragging = False
        self.hover_t = 0.0
        self.press_t = 0.0
        self.start_x = 0.0
        self.start_w = 0
        self._pending = None
        self._drag_timer = QTimer(self)
        self._drag_timer.timeout.connect(self._drag_tick)

        self.hover_anim = QVariantAnimation(self)
        self.hover_anim.valueChanged.connect(self._set_hover)
        self.press_anim = QVariantAnimation(self)
        self.press_anim.valueChanged.connect(self._set_press)

    def _set_hover(self, v):
        self.hover_t = float(v)
        self.update()

    def _set_press(self, v):
        self.press_t = float(v)
        self.update()

    def _run(self, anim, start, end, ms, curve):
        anim.stop()
        anim.setStartValue(float(start))
        anim.setEndValue(float(end))
        anim.setDuration(ms)
        anim.setEasingCurve(curve)
        anim.start()

    def enterEvent(self, event):
        self._run(self.hover_anim, self.hover_t, 1.0, 180, QEasingCurve.Type.OutCubic)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._run(self.hover_anim, self.hover_t, 0.0, 260, QEasingCurve.Type.OutCubic)
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.panel.anim.stop()
            self.panel.sliding = False
            self.dragging = True
            self.start_x = event.globalPosition().x()
            self.start_w = self.panel.width()
            self._pending = float(self.start_w)
            GLASS_LOW_DETAIL[0] = True
            self._drag_timer.start(16)
            self._run(self.press_anim, self.press_t, 1.0, 140, QEasingCurve.Type.OutCubic)

    def mouseMoveEvent(self, event):
        if self.dragging:
            raw = self.start_w + (event.globalPosition().x() - self.start_x)
            self._pending = max(0.0, min(float(self.panel.max_width()), raw))

    def _drag_tick(self):
        """Follow the cursor continuously without sudden jumps."""
        if self._pending is None:
            self._drag_timer.stop()
            return
        cur, goal = float(self.panel.width()), float(self._pending)
        if abs(goal - cur) < 0.8:
            if int(round(goal)) != self.panel.width():
                self.panel.user_set_width(goal)
            if not self.dragging:                  # released and settled
                self._drag_timer.stop()
                self._pending = None
                GLASS_LOW_DETAIL[0] = False
                if self.panel.width() >= 48:
                    self.panel.last_width = self.panel.width()
                win = self.panel.window()
                if hasattr(win, "_layout_overlay"):
                    win._layout_overlay()
                win.update()
            return
        self.panel.user_set_width(cur + (goal - cur) * 0.62)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.dragging = False                   # only close cleanly if left as a <20px sliver; no other jumps
            if self._pending is not None and 0.0 < self._pending < 20.0:
                self._pending = 0.0
            self._run(self.press_anim, self.press_t, 0.0, 520, QEasingCurve.Type.OutBack)

    def mouseDoubleClickEvent(self, event):
        self._drag_timer.stop()
        self.dragging = False
        self._pending = None
        GLASS_LOW_DETAIL[0] = False
        self.panel.toggle()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = self.width(), self.height()
        cx, cy = w / 2.0, h / 2.0
        hv, pr = self.hover_t, self.press_t
        glow = max(hv * 0.55, pr)

        def clamp(v):
            return int(max(0, min(255, v)))

        pw = max(3.5, 4.0 + 1.8 * hv + 1.5 * pr)
        ph = max(28.0, 44.0 + 14.0 * hv + 24.0 * pr)
        rect = QRectF(cx - pw / 2.0, cy - ph / 2.0, pw, ph)

        dark = bool(SETTINGS.get("dark", True))
        if pr > 0.05:
            col = accent_light(clamp(160 + 80 * pr))
        elif dark:
            col = QColor(255, 255, 255, clamp(42 + 125 * hv))
        else:
            col = QColor(0, 0, 0, clamp(34 + 90 * hv))

        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(col)
        painter.drawRoundedRect(rect, pw / 2.0, pw / 2.0)

class SkipButton(QAbstractButton):
    """Previous / next icon drawn by hand: perfectly centred, glass hover + press animation."""
    def __init__(self, forward: bool, parent=None):
        super().__init__(parent)
        self.forward = forward
        self.setFixedSize(44, 44)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self._t = 0.0
        self.anim = QVariantAnimation(self)
        self.anim.valueChanged.connect(self._set_t)

    def _set_t(self, v):
        self._t = float(v)
        self.update()

    def _go(self, end, ms, easing=QEasingCurve.Type.OutCubic):
        self.anim.stop()
        self.anim.setStartValue(float(self._t))
        self.anim.setEndValue(float(end))
        self.anim.setDuration(ms)
        self.anim.setEasingCurve(easing)
        self.anim.start()

    def enterEvent(self, event):
        self._go(1.0, 220, QEasingCurve.Type.OutBack)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._go(0.0, 240)
        super().leaveEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        cx, cy = self.width() / 2.0, self.height() / 2.0
        t = max(0.0, min(1.0, self._t))
        scale = 0.88 if self.isDown() else 1.0 + 0.06 * t

        if t > 0.01:
            tok = m3_tokens(bool(SETTINGS.get("dark", True)))
            r = 18.0 * scale
            orb_r = QRectF(cx - r, cy - r, r * 2.0, r * 2.0)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(_with_alpha(tok["surface_container_highest"], int(255 * t)))
            painter.drawEllipse(orb_r)

        # icon (mirrored horizontally for "next")
        dark = bool(SETTINGS.get("dark", True))
        painter.translate(cx, cy)
        painter.scale(-scale if self.forward else scale, scale)
        painter.setPen(Qt.PenStyle.NoPen)
        idle_c = QColor(226, 232, 240) if dark else QColor(42, 46, 56)
        hot_c = QColor(255, 255, 255) if dark else QColor(15, 16, 22)
        painter.setBrush(hot_c if t > 0.5 else idle_c)
        painter.drawRoundedRect(QRectF(-7.5, -7.5, 2.8, 15.0), 1.2, 1.2)
        tri = QPainterPath()
        tri.moveTo(7.5, -7.5)
        tri.lineTo(-4.0, 0.0)
        tri.lineTo(7.5, 7.5)
        tri.closeSubpath()
        painter.drawPath(tri)

ATMOS_PROFILES = [
    ("music",     "Music Spatial 3D",       "360° soundstage width, warm sub-depth & crisp overhead shimmer"),
    ("headphone", "Headphone Binaural",     "Bauer HRTF crossfeed + out-of-head spatial imaging for headphones"),
    ("cinema",    "Cinema Dome Surround",   "Expansive theater dome acoustics, deep LFE rumble & vocal clarity"),
    ("live",      "Arena Concert Hall",     "Wide stage reflections, air sparkle & live venue presence"),
]


class EqRenderWorker(QThread):
    """Applies Adaptive AI Audio Enhancement, Dolby Atmos Spatial 3D DSP & 10-band EQ via ffmpeg."""
    done = pyqtSignal(str, int)

    def __init__(self, source: str, gains, token: int, reverb: bool = False,
                 atmos_cfg: dict = None, ai_cfg: dict = None):
        super().__init__()
        self.source = source
        self.gains = [float(g) for g in gains]
        self.token = token
        self.reverb = bool(reverb)
        self.atmos_cfg = dict(atmos_cfg or {})
        self.ai_cfg = dict(ai_cfg or {})
        self.proc = None
        self._stopped = False

    def stop(self):
        self._stopped = True
        _kill_proc(self.proc)

    @staticmethod
    def _probe_audio_metrics(src_input: str) -> dict:
        """Analyze track RMS loudness & headroom over a 12s window so AI mastering adapts per song."""
        metrics = {"rms_db": -16.0, "peak_db": -1.5, "needs_gain": 0.0}
        try:
            cmd = [
                "ffmpeg", "-nostats", "-hide_banner", "-i", src_input, "-t", "12",
                "-af", "astats=metadata=0:reset=0", "-f", "null", "-"
            ]
            res = subprocess.run(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                text=True, timeout=6, **_subproc_popen_kwargs()
            )
            txt = res.stderr or ""
            m_rms = re.findall(r"RMS level dB:\s*([-\d.]+)", txt)
            m_pk = re.findall(r"Peak level dB:\s*([-\d.]+)", txt)
            if m_rms:
                rms = float(m_rms[-1])
                metrics["rms_db"] = max(-40.0, min(-4.0, rms))
                if rms < -17.5:
                    metrics["needs_gain"] = min(4.5, (-14.5 - rms) * 0.45)
            if m_pk:
                metrics["peak_db"] = max(-30.0, min(0.0, float(m_pk[-1])))
        except Exception:
            pass
        return metrics

    @staticmethod
    def build_filter(gains, safe: bool = False, reverb: bool = False, atmos_cfg: dict = None,
                     ai_cfg: dict = None, ai_metrics: dict = None) -> str:
        """Build combined AI Audio Enhance + Dolby Atmos 3D spatial DSP + 10-band EQ + limiter chain."""
        parts = []
        aic = ai_cfg or {}
        ai_on = bool(aic.get("on", False))
        if ai_on:
            prof = str(aic.get("profile") or "studio")
            k = max(0.25, min(1.0, float(aic.get("strength", 0.72))))
            met = ai_metrics or {}
            rms_db = float(met.get("rms_db", -16.0))
            parts.append("highpass=f=28")
            if prof == "vocal":
                parts.append(f"equalizer=f=250:width_type=q:width=1.4:g={-2.2 * k:.2f}")
                parts.append(f"equalizer=f=2400:width_type=q:width=1.1:g={3.2 * k:.2f}")
                parts.append(f"equalizer=f=4800:width_type=q:width=1.2:g={2.0 * k:.2f}")
                parts.append(f"equalizer=f=7200:width_type=q:width=2.0:g={-1.2 * k:.2f}")
                if not safe:
                    parts.append(f"acompressor=threshold=-18dB:ratio={1.6 + 0.9 * k:.2f}:attack=10:release=120:makeup={1.3 + 0.5 * k:.2f}")
            elif prof == "bass":
                parts.append(f"equalizer=f=58:width_type=q:width=0.9:g={3.6 * k:.2f}")
                parts.append(f"equalizer=f=105:width_type=q:width=1.2:g={2.4 * k:.2f}")
                parts.append(f"equalizer=f=310:width_type=q:width=1.3:g={-1.6 * k:.2f}")
                parts.append(f"equalizer=f=11000:width_type=q:width=0.8:g={1.8 * k:.2f}")
                if not safe:
                    parts.append(f"acompressor=threshold=-16dB:ratio={1.8 + 0.8 * k:.2f}:attack=8:release=110:makeup={1.2 + 0.5 * k:.2f}")
            elif prof == "hires":
                if not safe:
                    parts.append("aresample=48000:resampler=soxr:precision=28")
                parts.append(f"equalizer=f=70:width_type=q:width=0.8:g={1.4 * k:.2f}")
                parts.append(f"equalizer=f=260:width_type=q:width=1.3:g={-1.0 * k:.2f}")
                parts.append(f"equalizer=f=9500:width_type=q:width=0.9:g={2.2 * k:.2f}")
                parts.append(f"equalizer=f=14000:width_type=q:width=0.8:g={2.6 * k:.2f}")
                parts.append(f"extrastereo=m={1.0 + 0.22 * k:.2f}:c=1")
            else:  # studio master
                if not safe:
                    parts.append("aresample=48000:resampler=soxr:precision=24")
                mud_cut = -1.6 * k
                air_boost = (2.8 if rms_db < -17.0 else 2.2) * k
                parts.append(f"equalizer=f=65:width_type=q:width=0.9:g={1.9 * k:.2f}")
                parts.append(f"equalizer=f=245:width_type=q:width=1.3:g={mud_cut:.2f}")
                parts.append(f"equalizer=f=2800:width_type=q:width=1.1:g={2.0 * k:.2f}")
                parts.append(f"equalizer=f=12000:width_type=q:width=0.8:g={air_boost:.2f}")
                if not safe:
                    mk = 1.2 + min(1.8, float(met.get("needs_gain", 0.0))) * k
                    parts.append(f"acompressor=threshold=-16dB:ratio={1.7 + 0.8 * k:.2f}:attack=12:release=140:makeup={mk:.2f}")

        ac = atmos_cfg or {}
        atmos_on = bool(ac.get("on", False))
        if atmos_on:
            prof = str(ac.get("profile") or "music")
            w = max(1.0, min(1.8, float(ac.get("width", 1.35))))
            el = max(0.0, min(1.0, float(ac.get("elevation", 0.60))))
            bass_on = bool(ac.get("bass", True))

            if prof == "headphone" and not safe:
                parts.append("bs2b=profile=jmeier")
            if bass_on and not safe:
                parts.append("virtualbass=cutoff=140:strength=0.65")

            if prof == "headphone":
                parts.append(f"extrastereo=m={min(1.65, w):.2f}:c=1")
                if el > 0.05:
                    d1, d2 = 0.12 + 0.14 * el, 0.07 + 0.10 * el
                    parts.append(f"aecho=0.90:0.88:12|22:{d1:.2f}|{d2:.2f}")
                parts.append(f"treble=g={1.8 + 1.4 * el:.2f}:f=11000:width_type=q:width=0.7")
            elif prof == "cinema":
                parts.append(f"extrastereo=m={min(1.85, w * 1.10):.2f}:c=1")
                if el > 0.05:
                    d1, d2, d3 = 0.18 + 0.18 * el, 0.13 + 0.13 * el, 0.08 + 0.10 * el
                    parts.append(f"aecho=0.84:0.86:22|44|72:{d1:.2f}|{d2:.2f}|{d3:.2f}")
                parts.append("bass=g=2.6:f=75:width_type=q:width=0.8")
                parts.append(f"treble=g={1.4 + 1.6 * el:.2f}:f=9500:width_type=q:width=0.7")
            elif prof == "live":
                parts.append(f"extrastereo=m={w:.2f}:c=1")
                if el > 0.05:
                    d1, d2, d3 = 0.22 + 0.20 * el, 0.16 + 0.14 * el, 0.10 + 0.10 * el
                    parts.append(f"aecho=0.82:0.84:32|64|108:{d1:.2f}|{d2:.2f}|{d3:.2f}")
                parts.append(f"treble=g={2.0 + 1.5 * el:.2f}:f=9800:width_type=q:width=0.7")
            else:  # music
                parts.append(f"extrastereo=m={w:.2f}:c=1")
                if el > 0.05:
                    d1, d2, d3 = 0.14 + 0.14 * el, 0.09 + 0.10 * el, 0.05 + 0.07 * el
                    parts.append(f"aecho=0.88:0.86:16|29|44:{d1:.2f}|{d2:.2f}|{d3:.2f}")
                parts.append("bass=g=1.8:f=85:width_type=q:width=0.8")
                parts.append(f"treble=g={1.6 + 1.8 * el:.2f}:f=10500:width_type=q:width=0.7")

        for f, g in zip(EQ_BANDS, gains):
            if abs(g) > 0.05:
                parts.append(f"equalizer=f={f}:width_type=q:width=1.2:g={g:.1f}")
        if reverb:
            parts.append("aecho=0.8:0.86:55:0.30" if safe else "aecho=0.8:0.86:48|76:0.32|0.20")
        peak = max([g for g in gains] + [0.0])
        if ai_on or atmos_on or peak > 0.05:
            trim_db = -1.6 if ((ai_on or atmos_on) and peak <= 0.05) else (-0.35 * peak - (1.2 if (ai_on or atmos_on) else 0.0))
            if safe:
                parts.append(f"volume={min(-1.5, trim_db * 1.4):.2f}dB")
            else:
                parts.append(f"volume={trim_db:.2f}dB")
                parts.append("alimiter=limit=0.96:level=disabled")
        return ",".join(parts) if parts else "anull"

    def run(self):
        out = None
        try:
            src_input = str(self.source or "")
            if src_input.startswith("http://127.0.0.1:"):
                cached = get_stream_proxy().wait_until_cached(
                    src_input, timeout=24.0, stop_cb=lambda: self._stopped
                )
                if self._stopped:
                    return
                if cached and os.path.exists(cached):
                    src_input = cached
            ai_metrics = self._probe_audio_metrics(src_input) if self.ai_cfg.get("on") else None
            EQ_CACHE_DIR.mkdir(parents=True, exist_ok=True)
            out = EQ_CACHE_DIR / f"eq_{self.token}_{int(time.time() * 1000)}.wav"
            sr = "48000" if (self.atmos_cfg.get("on") or self.ai_cfg.get("on")) else "44100"
            for safe in (False, True):          # second pass fallback only if an optional filter fails
                af = self.build_filter(self.gains, safe, self.reverb, self.atmos_cfg, self.ai_cfg, ai_metrics)
                cmd = ['ffmpeg', '-y', '-nostats', '-loglevel', 'error', '-i', src_input, '-vn',
                       '-af', af, '-ar', sr, '-ac', '2', '-c:a', 'pcm_s16le', str(out)]
                self.proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                             stdin=subprocess.DEVNULL, **_subproc_popen_kwargs())
                self.proc.wait()
                if self._stopped or self.proc.returncode == 0:
                    break
            if self._stopped or self.proc.returncode != 0 or not out.exists() or out.stat().st_size < 2000:
                try:
                    out.unlink()
                except Exception:
                    pass
                self.done.emit("", self.token)
                return
            self.done.emit(str(out), self.token)
        except Exception:
            self.done.emit("", self.token)

class GearButton(QAbstractButton):
    """Small gear that opens the Customize dialog (turns a notch on hover)."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(30, 30)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("Customize  (Ctrl+,)")
        self._t = 0.0
        self.anim = QVariantAnimation(self)
        self.anim.valueChanged.connect(self._set_t)

    def _set_t(self, v):
        self._t = float(v)
        self.update()

    def _go(self, end, ms):
        self.anim.stop()
        self.anim.setStartValue(float(self._t))
        self.anim.setEndValue(float(end))
        self.anim.setDuration(ms)
        self.anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self.anim.start()

    def enterEvent(self, event):
        self._go(1.0, 320)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._go(0.0, 320)
        super().leaveEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        dark = bool(SETTINGS.get("dark", True))
        hov = self.underMouse()
        if hov or self._t > 0.05:
            tok = m3_tokens(dark)
            orb = QRectF(1.0, 1.0, float(self.width()) - 2.0, float(self.height()) - 2.0)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"] if hov else _with_alpha(tok["surface_container_highest"], int(220 * self._t)))
            painter.drawEllipse(orb)
        painter.translate(self.width() / 2.0, self.height() / 2.0)
        painter.rotate(45.0 * self._t)
        painter.setPen(Qt.PenStyle.NoPen)
        idle = QColor(220, 225, 235) if dark else QColor(72, 76, 88)
        hot = accent_light() if dark else accent()
        painter.setBrush(hot if hov else idle)
        for k in range(8):
            painter.save()
            painter.rotate(k * 45.0)
            painter.drawRoundedRect(QRectF(-1.9, -10.0, 3.8, 5.0), 1.0, 1.0)
            painter.restore()
        ring = QPainterPath()
        ring.addEllipse(QPointF(0, 0), 7.2, 7.2)
        ring.addEllipse(QPointF(0, 0), 3.0, 3.0)
        ring.setFillRule(Qt.FillRule.OddEvenFill)
        painter.drawPath(ring)

class AuthClient:
    """Real OxygenCloud account HTTP client with automatic local loopback DB fallback."""
    def __init__(self, url: str = "", token: str = "", user: dict = None):
        raw = (url or "").strip().rstrip("/")
        if raw and raw != "local" and "://" not in raw:
            raw = "http://" + raw
        self.url = raw or "local"
        self.token = token or ""
        self.user = dict(user) if isinstance(user, dict) else {}

    def _is_loopback_target(self) -> bool:
        if self.url in ("", "local"):
            return True
        low = self.url.lower()
        return low.startswith(("http://127.0.0.1", "http://localhost", "http://0.0.0.0"))

    def _headers(self) -> dict:
        h = {"Content-Type": "application/json"}
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        return h

    def _local_dispatch(self, method: str, path: str, body: dict = None) -> tuple[int, dict]:
        if not (HAS_CLOUD and oxygencloud_server is not None):
            raise RuntimeError("OxygenCloud server module is unavailable")
        d = body or {}
        if path == "/api/auth/register":
            return oxygencloud_server.auth_register(
                username=str(d.get("username") or ""),
                password=str(d.get("password") or ""),
                email=str(d.get("email") or ""),
                display_name=str(d.get("display_name") or ""),
                device_name=str(d.get("device_name") or "OxygenMusic Desktop"),
                avatar_color=str(d.get("avatar_color") or "#eb0029"),
            )
        if path == "/api/auth/login":
            return oxygencloud_server.auth_login(
                identifier=str(d.get("identifier") or ""),
                password=str(d.get("password") or ""),
                device_name=str(d.get("device_name") or "OxygenMusic Desktop"),
            )
        if path == "/api/auth/me":
            return oxygencloud_server.auth_verify_token(self.token)
        if path == "/api/auth/logout":
            return oxygencloud_server.auth_logout(self.token)
        if path == "/api/auth/profile":
            return oxygencloud_server.auth_update_profile(self.token, d)
        if path == "/api/auth/password":
            return oxygencloud_server.auth_change_password(
                self.token,
                current_password=str(d.get("current_password") or ""),
                new_password=str(d.get("new_password") or ""),
            )
        raise RuntimeError(f"Unknown auth endpoint: {path}")

    def _request(self, method: str, path: str, body: dict = None) -> dict:
        if self.url == "local":
            st, data = self._local_dispatch(method, path, body)
        else:
            try:
                if method == "GET":
                    r = requests.get(f"{self.url}{path}", headers=self._headers(), timeout=8)
                else:
                    r = requests.post(f"{self.url}{path}", headers=self._headers(), json=(body or {}), timeout=10)
                st = r.status_code
                try:
                    data = r.json()
                except Exception:
                    data = {"ok": False, "error": f"Server returned HTTP {st}"}
            except requests.RequestException as exc:
                if self._is_loopback_target() and HAS_CLOUD and oxygencloud_server is not None:
                    st, data = self._local_dispatch(method, path, body)
                else:
                    raise RuntimeError(f"Cannot reach OxygenCloud server ({self.url}): {exc}")
        if not data.get("ok") or st >= 400:
            raise RuntimeError(data.get("error") or f"Authentication failed ({st})")
        return data

    def register(self, username: str, password: str, email: str = "", display_name: str = "",
                 avatar_color: str = "#eb0029") -> dict:
        data = self._request("POST", "/api/auth/register", {
            "username": username,
            "password": password,
            "email": email,
            "display_name": display_name,
            "avatar_color": avatar_color,
            "device_name": f"{os.uname().nodename if hasattr(os, 'uname') else 'Desktop'} · OxygenMusic",
        })
        self.token = data.get("token", "")
        self.user = data.get("user") or {}
        return data

    def login(self, identifier: str, password: str) -> dict:
        data = self._request("POST", "/api/auth/login", {
            "identifier": identifier,
            "password": password,
            "device_name": f"{os.uname().nodename if hasattr(os, 'uname') else 'Desktop'} · OxygenMusic",
        })
        self.token = data.get("token", "")
        self.user = data.get("user") or {}
        return data

    def me(self) -> dict:
        data = self._request("GET", "/api/auth/me")
        self.user = data.get("user") or self.user
        return data

    def logout(self) -> dict:
        try:
            return self._request("POST", "/api/auth/logout", {})
        except Exception:
            return {"ok": True}

    def update_profile(self, **fields) -> dict:
        data = self._request("POST", "/api/auth/profile", fields)
        if data.get("user"):
            self.user = data["user"]
        return data

    def change_password(self, current_password: str, new_password: str) -> dict:
        return self._request("POST", "/api/auth/password", {
            "current_password": current_password,
            "new_password": new_password,
        })

    def fetch_avatar_bytes(self, user_id: str) -> bytes | None:
        if not user_id:
            return None
        if self.url == "local":
            res = oxygencloud_server.auth_get_avatar(user_id) if (HAS_CLOUD and oxygencloud_server is not None) else None
            return res[0] if res else None
        try:
            r = requests.get(f"{self.url}/api/auth/avatar/{quote(user_id)}", timeout=6)
            if r.status_code == 200 and r.content:
                return r.content
        except Exception:
            if self._is_loopback_target() and HAS_CLOUD and oxygencloud_server is not None:
                res = oxygencloud_server.auth_get_avatar(user_id)
                return res[0] if res else None
        return None

    def export(self) -> dict:
        return {"url": self.url, "token": self.token, "user": self.user}


class LiquidToggleSwitch(QAbstractButton):
    """Smooth animated iOS 27 Liquid Glass pill toggle switch."""
    def __init__(self, checked: bool = False, parent=None):
        super().__init__(parent)
        self.setCheckable(True)
        self.setChecked(bool(checked))
        self.setFixedSize(50, 28)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self._pos = 1.0 if checked else 0.0
        self._anim = QVariantAnimation(self)
        self._anim.setDuration(185)
        self._anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self._anim.valueChanged.connect(self._on_step)
        self.toggled.connect(self._animate_to)

    def _on_step(self, v):
        self._pos = float(v)
        self.update()

    def _animate_to(self, checked: bool):
        self._anim.stop()
        self._anim.setStartValue(float(self._pos))
        self._anim.setEndValue(1.0 if checked else 0.0)
        self._anim.start()

    def setChecked(self, checked: bool):
        super().setChecked(bool(checked))
        if not self.isVisible():
            self._pos = 1.0 if checked else 0.0
            self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        rad = (h - 2.0) * 0.5
        rect = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        dark = bool(SETTINGS.get("dark", True))
        t = max(0.0, min(1.0, self._pos))

        off_c = QColor(255, 255, 255, 34) if dark else QColor(28, 34, 48, 38)
        on_c = accent()
        track_c = QColor(
            int(off_c.red() + (on_c.red() - off_c.red()) * t),
            int(off_c.green() + (on_c.green() - off_c.green()) * t),
            int(off_c.blue() + (on_c.blue() - off_c.blue()) * t),
            int(off_c.alpha() + (238 - off_c.alpha()) * t),
        )
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(track_c)
        p.drawRoundedRect(rect, rad, rad)
        fx = glass_fx_for(self)
        draw_liquid_glass_lens_fx(p, rect, rad, is_dark=dark, fx=fx, hover=1.0 if self.underMouse() else 0.0, tint=on_c if t > 0.5 else None)
        draw_glass_bevel_rim(p, rect, rad, is_dark=dark, width=1.35, alpha_mul=0.88 if self.underMouse() else 0.72, fx=fx)

        knob_d = h - 6.0
        kx = 3.0 + (w - 6.0 - knob_d) * t
        krect = QRectF(kx, 3.0, knob_d, knob_d)
        p.setBrush(QColor(0, 0, 0, 55 if dark else 34))
        p.drawEllipse(krect.translated(0.0, 1.2))
        knob_grad = QLinearGradient(krect.topLeft(), krect.bottomRight())
        knob_grad.setColorAt(0.0, QColor(255, 255, 255, 252))
        knob_grad.setColorAt(1.0, QColor(232, 238, 248, 245))
        p.setBrush(knob_grad)
        p.setPen(QPen(QColor(255, 255, 255, 210), 1.0))
        p.drawEllipse(krect)


def _user_initials(user: dict) -> str:
    name = (user or {}).get("display_name") or (user or {}).get("username") or ""
    parts = [p for p in re.split(r"\s+", name.strip()) if p]
    if len(parts) >= 2:
        return (parts[0][0] + parts[1][0]).upper()
    if parts:
        return parts[0][:2].upper()
    return "?"


def draw_user_avatar_circle(p: QPainter, rect: QRectF, user: dict | None, pm: QPixmap | None,
                            dark: bool = True, show_badge: bool = True, hovered: bool = False):
    """Render a circular Liquid Glass avatar photo, radiant initials orb, or guest glyph."""
    s = float(min(rect.width(), rect.height()))
    signed_in = bool(user and user.get("username"))
    clip = QPainterPath()
    clip.addEllipse(rect)
    p.save()
    p.setClipPath(clip)
    if signed_in and pm is not None and not pm.isNull():
        sc = pm.scaled(
            max(1, int(s)), max(1, int(s)),
            Qt.AspectRatioMode.KeepAspectRatioByExpanding,
            Qt.TransformationMode.SmoothTransformation,
        )
        sx = max(0, (sc.width() - int(s)) // 2)
        sy = max(0, (sc.height() - int(s)) // 2)
        p.drawPixmap(rect, sc, QRectF(sx, sy, s, s))
    elif signed_in:
        if SETTINGS.get("dynamic_color", True) and _SONG_SYNC_ACCENT is not None:
            base = accent()
        else:
            base = QColor((user or {}).get("avatar_color") or accent().name())
            if not base.isValid():
                base = accent()
        grad = QRadialGradient(rect.center() - QPointF(s * 0.16, s * 0.18), s * 0.72)
        grad.setColorAt(0.0, base.lighter(135))
        grad.setColorAt(1.0, base.darker(128))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(grad)
        p.drawRect(rect)
        p.setPen(QColor(255, 255, 255, 245))
        p.setFont(QFont(FONT_FAMILY, max(8, int(s * 0.34)), QFont.Weight.Black))
        p.drawText(rect, Qt.AlignmentFlag.AlignCenter, _user_initials(user))
    else:
        tok_av = m3_tokens(dark)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok_av["surface_container_highest"] if hovered else tok_av["surface_container_high"])
        p.drawRect(rect)
        fg = tok_av["primary"] if hovered else tok_av["on_surface_variant"]
        p.setBrush(fg)
        cx, cy = rect.center().x(), rect.center().y()
        p.drawEllipse(QPointF(cx, cy - s * 0.11), s * 0.16, s * 0.16)
        p.drawEllipse(QPointF(cx, cy + s * 0.32), s * 0.28, s * 0.22)
    p.restore()
    tok_rim = m3_tokens(dark)
    p.setBrush(Qt.BrushStyle.NoBrush)
    p.setPen(QPen(tok_rim["primary"] if hovered else tok_rim["outline_variant"], 1.5 if hovered else 1.2))
    p.drawEllipse(rect)
    if signed_in and show_badge and s >= 26:
        bd = max(7.0, min(12.0, s * 0.25))
        bx, by = rect.right() - bd + 1.0, rect.bottom() - bd + 1.0
        p.setPen(QPen(tok_rim["surface_container"], 1.5))
        p.setBrush(tok_rim["ready_fg"])
        p.drawEllipse(QRectF(bx, by, bd, bd))


class AccountAvatarView(QWidget):
    """Circular Liquid Glass user avatar showing uploaded photo, colored initials, or guest silhouette."""
    def __init__(self, size: int = 44, parent=None):
        super().__init__(parent)
        self._sz = int(size)
        self.setFixedSize(self._sz, self._sz)
        self.user = None
        self.pixmap = None
        self.show_badge = True

    def set_user(self, user: dict | None, pm: QPixmap | None = None):
        self.user = dict(user) if isinstance(user, dict) else None
        self.pixmap = pm if (pm is not None and not pm.isNull()) else None
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        s = float(min(self.width(), self.height()))
        r = QRectF(1.5, 1.5, s - 3.0, s - 3.0)
        draw_user_avatar_circle(
            p, r, self.user, self.pixmap,
            dark=bool(SETTINGS.get("dark", True)), show_badge=self.show_badge,
        )


class AccountHeaderButton(QAbstractButton):
    """Compact 28x28 Liquid Glass account avatar button next to the Settings gear."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(28, 28)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("Sign in to OxygenCloud")
        self.user = None
        self.pixmap = None

    def set_user(self, user: dict | None, pm: QPixmap | None = None):
        self.user = dict(user) if isinstance(user, dict) else None
        self.pixmap = pm if (pm is not None and not pm.isNull()) else None
        if self.user and self.user.get("username"):
            self.setToolTip(f"{self.user.get('display_name') or self.user['username']} (@{self.user['username']}) — Account & Cloud")
        else:
            self.setToolTip("Sign in to OxygenCloud Account")
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        s = float(min(self.width(), self.height()))
        r = QRectF(1.5, 1.5, s - 3.0, s - 3.0)
        draw_user_avatar_circle(
            p, r, self.user, self.pixmap,
            dark=bool(SETTINGS.get("dark", True)), show_badge=True, hovered=self.underMouse(),
        )


class AvatarSwatchButton(QAbstractButton):
    """Pure QPainter circular accent/avatar swatch orb with white selection check (immune to QSS clipping)."""
    def __init__(self, hex_color: str, tooltip: str = "", size: int = 34, parent=None):
        super().__init__(parent)
        self.hex_color = hex_color
        self.setCheckable(True)
        self.setFixedSize(int(size), int(size))
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        if tooltip:
            self.setToolTip(tooltip)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        s = float(min(self.width(), self.height()))
        r = QRectF(2.5, 2.5, s - 5.0, s - 5.0)
        col = QColor(self.hex_color)
        grad = QRadialGradient(r.center() - QPointF(s * 0.16, s * 0.16), s * 0.65)
        grad.setColorAt(0.0, col.lighter(128))
        grad.setColorAt(1.0, col)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(grad)
        p.drawEllipse(r)
        if self.isChecked():
            p.setPen(QPen(QColor(255, 255, 255), 2.4))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(r.adjusted(-1.0, -1.0, 1.0, 1.0))
            cx, cy = r.center().x(), r.center().y()
            p.setPen(QPen(QColor(255, 255, 255), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawLine(QPointF(cx - s * 0.13, cy + s * 0.01), QPointF(cx - s * 0.03, cy + s * 0.12))
            p.drawLine(QPointF(cx - s * 0.03, cy + s * 0.12), QPointF(cx + s * 0.15, cy - s * 0.10))
        elif self.underMouse():
            p.setPen(QPen(QColor(255, 255, 255, 220), 2.0))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(r)
        else:
            p.setPen(QPen(QColor(255, 255, 255, 115), 1.3))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(r)


class RailProfileCard(QAbstractButton):
    """Fixed-height custom-painted user hero card inside the Settings left rail."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedHeight(68)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.user = None
        self.pixmap = None

    def set_user(self, user: dict | None, pm: QPixmap | None = None):
        self.user = dict(user) if isinstance(user, dict) else None
        self.pixmap = pm if (pm is not None and not pm.isNull()) else None
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        w, h = float(self.width()), float(self.height())
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        hov = self.underMouse()

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
        p.drawRoundedRect(r, 20.0, 20.0)

        av_r = QRectF(12.0, (h - 42.0) * 0.5, 42.0, 42.0)
        draw_user_avatar_circle(p, av_r, self.user, self.pixmap, dark=dark, show_badge=True)

        u = self.user
        signed_in = bool(u and u.get("username"))
        name_txt = (u.get("display_name") or u["username"]) if signed_in else "Sign In"
        sub_txt = f"@{u['username']} · Verified" if signed_in else "OxygenCloud Account"

        tx = 64.0
        tw = max(20.0, w - tx - 12.0)
        fg = tok["on_surface"]
        p.setPen(fg)
        fn = QFont(FONT_FAMILY, 10, QFont.Weight.Black)
        p.setFont(fn)
        elided_name = QFontMetrics(fn).elidedText(name_txt, Qt.TextElideMode.ElideRight, int(tw))
        p.drawText(QRectF(tx, 14.0, tw, 22.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, elided_name)

        sub_c = tok["ready_fg"] if signed_in else tok["on_surface_variant"]
        p.setPen(sub_c)
        fs = QFont(FONT_FAMILY, 8, QFont.Weight.Bold)
        p.setFont(fs)
        elided_sub = QFontMetrics(fs).elidedText(sub_txt, Qt.TextElideMode.ElideRight, int(tw))
        p.drawText(QRectF(tx, 35.0, tw, 18.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, elided_sub)


class SettingsGlassCard(QFrame):
    """Curved translucent iOS 27 Liquid Glass group card with structured setting rows."""
    def __init__(self, title: str = "", parent=None):
        super().__init__(parent)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self._title = title
        self._rows = 0
        self._vbox = QVBoxLayout(self)
        self._vbox.setContentsMargins(16, 14, 16, 14)
        self._vbox.setSpacing(10)
        if title:
            lbl = QLabel(title)
            lbl.setObjectName("sgCardTitle")
            self._title_lbl = lbl
            self._vbox.addWidget(lbl)
        else:
            self._title_lbl = None
        self.restyle()

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        if self._title_lbl is not None:
            col = tok["on_surface_variant"].name()
            self._title_lbl.setStyleSheet(
                f"font-size: 8.6pt; font-weight: 900; letter-spacing: 0.9px; color: {col}; background: transparent; border: none;"
            )
        div_col = tok["outline_variant"].name()
        for line in self.findChildren(QFrame, "sgDivider"):
            line.setStyleSheet(f"background: {div_col}; border: none;")
        self.update()

    def add_divider(self):
        line = QFrame()
        line.setFixedHeight(1)
        dark = bool(SETTINGS.get("dark", True))
        c = m3_tokens(dark)["outline_variant"].name()
        line.setStyleSheet(f"background: {c}; border: none;")
        line.setObjectName("sgDivider")
        self._vbox.addWidget(line)
        return line

    def add_row(self, title: str, subtitle: str = "", control: QWidget = None, add_divider: bool = True) -> QHBoxLayout:
        if self._rows > 0 and add_divider:
            self.add_divider()
        self._rows += 1
        row = QHBoxLayout()
        row.setContentsMargins(0, 2, 0, 2)
        row.setSpacing(12)
        txt = QVBoxLayout()
        txt.setSpacing(2)
        tl = QLabel(title)
        tl.setObjectName("sgRowTitle")
        tl.setWordWrap(True)
        txt.addWidget(tl)
        if subtitle:
            sl = QLabel(subtitle)
            sl.setObjectName("sgRowSub")
            sl.setWordWrap(True)
            txt.addWidget(sl)
        row.addLayout(txt, 1)
        if control is not None:
            row.addWidget(control, 0, Qt.AlignmentFlag.AlignVCenter)
        self._vbox.addLayout(row)
        return row

    def body_layout(self) -> QVBoxLayout:
        return self._vbox

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        if w < 4 or h < 4:
            return
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        rect = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = min(20.0, (min(w, h) - 2.0) * 0.45)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_high"])
        p.drawRoundedRect(rect, rad, rad)


class SettingsNavButton(QAbstractButton):
    """Thick-letter Liquid Glass sidebar rail pill with custom-drawn vector category glyphs."""
    def __init__(self, glyph: str, title: str, parent=None):
        super().__init__(parent)
        self.setCheckable(True)
        self.setFixedHeight(42)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self.glyph = glyph
        self.title_text = title

    def _draw_vector_icon(self, p: QPainter, box: QRectF, fg: QColor):
        p.save()
        cx, cy = box.center().x(), box.center().y()
        if self.glyph == "account":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawEllipse(QPointF(cx, cy - 3.2), 3.4, 3.4)
            p.drawRoundedRect(QRectF(cx - 5.6, cy + 1.4, 11.2, 5.2), 2.6, 2.6)
        elif self.glyph == "appearance":
            p.setPen(QPen(fg, 1.7))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(QRectF(cx - 6.5, cy - 6.5, 9.5, 9.5), 3.2, 3.2)
            p.setBrush(_with_alpha(fg, 120))
            p.drawRoundedRect(QRectF(cx - 2.0, cy - 2.0, 8.8, 8.8), 3.0, 3.0)
        elif self.glyph == "visualizer":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            heights = (5.5, 11.5, 15.0, 9.5, 6.0)
            for i, bh in enumerate(heights):
                bx = cx - 7.5 + i * 3.4
                p.drawRoundedRect(QRectF(bx, cy - bh * 0.5, 2.2, bh), 1.1, 1.1)
        elif self.glyph == "equalizer":
            p.setPen(QPen(fg, 1.6, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            for i, ky in enumerate((-2.5, 2.5, -1.0)):
                lx = cx - 4.8 + i * 4.8
                p.drawLine(QPointF(lx, cy - 6.2), QPointF(lx, cy + 6.2))
                p.setBrush(fg)
                p.drawEllipse(QPointF(lx, cy + ky), 2.1, 2.1)
        elif self.glyph == "ai":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            pts = [
                QPointF(cx, cy - 7.5), QPointF(cx + 2.1, cy - 2.1),
                QPointF(cx + 7.5, cy), QPointF(cx + 2.1, cy + 2.1),
                QPointF(cx, cy + 7.5), QPointF(cx - 2.1, cy + 2.1),
                QPointF(cx - 7.5, cy), QPointF(cx - 2.1, cy - 2.1),
            ]
            poly = QPainterPath()
            poly.moveTo(pts[0])
            for pt in pts[1:]:
                poly.lineTo(pt)
            poly.closeSubpath()
            p.drawPath(poly)
        elif self.glyph == "atmos":
            p.setPen(QPen(fg, 1.55))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(QPointF(cx, cy), 6.8, 6.8)
            p.drawEllipse(QPointF(cx, cy), 3.9, 3.9)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            p.drawEllipse(QPointF(cx, cy), 1.6, 1.6)
        elif self.glyph == "updates":
            p.setPen(QPen(fg, 1.75, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawLine(QPointF(cx, cy - 6.0), QPointF(cx, cy + 3.2))
            p.drawLine(QPointF(cx - 3.6, cy + 0.2), QPointF(cx, cy + 4.0))
            p.drawLine(QPointF(cx + 3.6, cy + 0.2), QPointF(cx, cy + 4.0))
            p.drawLine(QPointF(cx - 5.2, cy + 6.4), QPointF(cx + 5.2, cy + 6.4))
        else:  # layout
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(fg)
            for r in range(2):
                for c in range(2):
                    p.drawRoundedRect(QRectF(cx - 6.2 + c * 7.2, cy - 6.2 + r * 7.2, 5.4, 5.4), 1.8, 1.8)
        p.restore()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = min(19.0, (h - 2.0) * 0.48)
        dark = bool(SETTINGS.get("dark", True))
        checked = self.isChecked()
        hov = self.underMouse()

        if checked or hov:
            tok = m3_tokens(dark)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(tok["primary"] if checked else tok["surface_container_highest"])
            p.drawRoundedRect(r, rad, rad)

        tok = m3_tokens(dark)
        fg = tok["on_primary"] if checked else tok["on_surface"]
        self._draw_vector_icon(p, QRectF(14, 0, 24, h), fg)
        p.setPen(fg)
        p.setFont(QFont(FONT_FAMILY, 10, QFont.Weight.Black))
        p.drawText(QRectF(44, 0, w - 54, h), Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft, self.title_text)


class ThemePreviewCard(QAbstractButton):
    """Visual Dark Glass vs Light Frost selector preview card."""
    def __init__(self, title: str, subtitle: str, preview_dark: bool, parent=None):
        super().__init__(parent)
        self.setCheckable(True)
        self.setFixedHeight(106)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self.title_text = title
        self.sub_text = subtitle
        self.preview_dark = preview_dark

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        r = QRectF(2.0, 2.0, w - 4.0, h - 4.0)
        rad = 20.0
        app_dark = bool(SETTINGS.get("dark", True))
        sel = self.isChecked()
        hov = self.underMouse()

        # Card glass body
        bg = QLinearGradient(r.topLeft(), r.bottomRight())
        if self.preview_dark:
            bg.setColorAt(0.0, QColor(22, 26, 40, 232))
            bg.setColorAt(1.0, QColor(44, 24, 38, 224))
        else:
            bg.setColorAt(0.0, QColor(246, 249, 255, 242))
            bg.setColorAt(1.0, QColor(222, 232, 248, 235))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(bg)
        p.drawRoundedRect(r, rad, rad)

        # Miniature glass player mockup inside preview
        mini = QRectF(14, 14, w - 28, 44)
        p.setBrush(QColor(255, 255, 255, 26 if self.preview_dark else 190))
        p.drawRoundedRect(mini, 12.0, 12.0)
        draw_glass_bevel_rim(p, mini, 12.0, is_dark=self.preview_dark, width=1.0, alpha_mul=0.65)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(accent())
        p.drawEllipse(QRectF(mini.left() + 8, mini.top() + 8, 28, 28))
        bar_c = QColor(255, 255, 255, 195 if self.preview_dark else 160) if self.preview_dark else QColor(28, 34, 48, 170)
        p.setBrush(bar_c)
        p.drawRoundedRect(QRectF(mini.left() + 44, mini.top() + 11, mini.width() * 0.46, 8), 4.0, 4.0)
        bar_c2 = QColor(255, 255, 255, 95) if self.preview_dark else QColor(28, 34, 48, 75)
        p.setBrush(bar_c2)
        p.drawRoundedRect(QRectF(mini.left() + 44, mini.top() + 24, mini.width() * 0.30, 6), 3.0, 3.0)

        # Label + active ring
        fg = QColor(248, 250, 255) if self.preview_dark else QColor(20, 24, 34)
        sub_fg = QColor(210, 218, 235, 185) if self.preview_dark else QColor(62, 70, 90, 190)
        p.setPen(fg)
        p.setFont(QFont(FONT_FAMILY, 10, QFont.Weight.Black))
        p.drawText(QRectF(16, 62, w - 56, 20), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.title_text)
        p.setPen(sub_fg)
        p.setFont(QFont(FONT_FAMILY, 8, QFont.Weight.Bold))
        p.drawText(QRectF(16, 80, w - 56, 18), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.sub_text)

        # Check badge circle top-right
        cr = QRectF(w - 34, 68, 22, 22)
        if sel:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(accent())
            p.drawEllipse(cr)
            p.setPen(QPen(QColor(255, 255, 255), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            p.drawLine(QPointF(cr.left() + 6, cr.center().y()), QPointF(cr.center().x() - 1, cr.bottom() - 6))
            p.drawLine(QPointF(cr.center().x() - 1, cr.bottom() - 6), QPointF(cr.right() - 5, cr.top() + 6))
        else:
            p.setPen(QPen(QColor(255, 255, 255, 95) if self.preview_dark else QColor(30, 36, 52, 85), 1.6))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(cr)

        fx = glass_fx_for(self)
        draw_liquid_glass_lens_fx(p, r, rad, is_dark=self.preview_dark, fx=fx, hover=1.0 if hov else 0.0, tint=accent_light() if sel else None)
        if sel:
            p.setPen(QPen(accent_light() if app_dark else accent(), 2.6))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(r, rad, rad)
            draw_glass_bevel_rim(p, r, rad, is_dark=self.preview_dark, width=1.3, alpha_mul=0.75, fx=fx)
        else:
            draw_glass_bevel_rim(p, r, rad, is_dark=self.preview_dark, width=1.45, alpha_mul=0.98 if hov else 0.72, fx=fx)


class LiquidGlassDialog(QDialog):
    """Shared base class giving Settings & Auth dialogs live AmbientBackdrop Liquid Glass refraction."""
    def __init__(self, win, title: str, width: int, height: int):
        super().__init__(win)
        self.win = win
        self.setWindowTitle(title)
        self.resize(width, height)
        self.backdrop = AmbientBackdrop(self)
        self.backdrop.lower()
        self._sync_backdrop()

    def _sync_backdrop(self):
        dark = bool(SETTINGS.get("dark", True))
        self.backdrop.is_dark = dark
        src_bd = getattr(self.win, "backdrop", None) if self.win is not None else None
        if src_bd is not None and getattr(src_bd, "cover_pm", None) is not None and SETTINGS.get("dynamic_color", True):
            self.backdrop.set_cover(src_bd.cover_pm)
        else:
            self.backdrop._cache_key = None
        self.backdrop.update()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if hasattr(self, "backdrop"):
            self.backdrop.setGeometry(self.rect())

    def _dialog_qss(self) -> str:
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        fg = tok["on_surface"].name()
        sub = tok["on_surface_variant"].name()
        inp_bg = tok["surface_container_high"].name()
        inp_bd = tok["outline_variant"].name()
        prim = tok["primary"].name()
        on_prim = tok["on_primary"].name()
        return f"""
            QDialog {{ background: {tok["surface"].name()}; color: {fg}; }}
            QLabel {{ background: transparent; color: {fg}; font-weight: 800; }}
            QLabel#sgRowTitle {{ font-size: 10.2pt; font-weight: 900; color: {fg}; }}
            QLabel#sgRowSub {{ font-size: 8.5pt; font-weight: 700; color: {sub}; }}
            QLineEdit {{
                background: {inp_bg}; color: {fg};
                selection-background-color: {prim}; selection-color: {on_prim};
                border: 1.0px solid {inp_bd}; border-radius: 17px;
                padding: 7px 14px; font-size: 9.8pt; font-weight: 800; min-height: 22px;
            }}
            QLineEdit:focus {{ border: 1.6px solid {prim}; }}
            QSlider::groove:horizontal {{
                background: {tok["surface_container_highest"].name()};
                height: 6px; border-radius: 3px;
            }}
            QSlider::sub-page:horizontal {{
                background: {prim}; border-radius: 3px;
            }}
            QSlider::handle:horizontal {{
                background: {prim}; border: none;
                width: 6px; height: 16px; margin: -5px 0; border-radius: 3px;
            }}
            QSlider::groove:vertical {{
                background: {tok["surface_container_highest"].name()};
                width: 6px; border-radius: 3px;
            }}
            QSlider::sub-page:vertical {{
                background: {tok["surface_container_highest"].name()};
                border-radius: 3px;
            }}
            QSlider::add-page:vertical {{
                background: {prim}; border-radius: 3px;
            }}
            QSlider::handle:vertical {{
                background: {prim}; border: none;
                height: 12px; width: 16px; margin: 0 -5px; border-radius: 6px;
            }}
            QComboBox, QFontComboBox {{
                background: {inp_bg}; color: {fg};
                border: 1.0px solid {inp_bd}; border-radius: 16px;
                padding: 5px 14px; font-size: 9.4pt; font-weight: 800; min-height: 22px;
            }}
            QComboBox::drop-down, QFontComboBox::drop-down {{ border: none; width: 24px; }}
            QComboBox QAbstractItemView, QFontComboBox QAbstractItemView {{
                background: {inp_bg};
                color: {fg}; border: 1.2px solid {inp_bd}; border-radius: 14px; padding: 4px;
                selection-background-color: {prim}; selection-color: {on_prim};
            }}
            QPushButton {{
                background: {inp_bg}; color: {fg};
                border: 1.0px solid {inp_bd}; border-radius: 9999px;
                padding: 6px 16px; font-size: 9.4pt; font-weight: 900; min-height: 22px;
            }}
            QPushButton:hover {{ background: {tok["surface_container_highest"].name()}; border-color: {prim}; }}
            QPushButton:disabled {{ opacity: 0.55; }}
            QPushButton#primaryGlassBtn {{
                background: {prim};
                color: {on_prim}; border: none;
                border-radius: 9999px; padding: 7px 20px; font-size: 9.8pt; font-weight: 900;
            }}
            QPushButton#primaryGlassBtn:hover {{ background: {tok["primary"].lighter(108).name()}; }}
            QPushButton#dangerGlassBtn {{
                background: {"#4A1C22" if dark else "#FDE8EA"}; color: {"#FFB4AB" if dark else "#93000A"};
                border: none; border-radius: 9999px;
                padding: 6px 16px; font-weight: 900;
            }}
            QPushButton#dangerGlassBtn:hover {{ background: {"#6E242D" if dark else "#F9D0D4"}; }}
        """


class ChangePasswordDialog(LiquidGlassDialog):
    """Verified Password Rotation Dialog for signed-in OxygenCloud accounts."""
    def __init__(self, win, client: AuthClient):
        super().__init__(win, "Change Password", 420, 320)
        self.setMinimumSize(400, 300)
        self.client = client
        self.setStyleSheet(self._dialog_qss())

        root = QVBoxLayout(self)
        root.setContentsMargins(16, 16, 16, 16)
        panel = FrostedGlassFrame(radius=26.0, is_dark=bool(SETTINGS.get("dark", True)))
        pv = QVBoxLayout(panel)
        pv.setContentsMargins(20, 18, 20, 18)
        pv.setSpacing(10)

        t = QLabel("Update Password")
        t.setStyleSheet("font-size: 14pt; font-weight: 900;")
        pv.addWidget(t)
        s = QLabel("Changing your password revokes other signed-in devices.")
        s.setObjectName("sgRowSub")
        s.setWordWrap(True)
        pv.addWidget(s)

        self.ed_cur = QLineEdit()
        self.ed_cur.setEchoMode(QLineEdit.EchoMode.Password)
        self.ed_cur.setPlaceholderText("Current password")
        self.ed_new = QLineEdit()
        self.ed_new.setEchoMode(QLineEdit.EchoMode.Password)
        self.ed_new.setPlaceholderText("New password (min 6 characters)")
        self.ed_rep = QLineEdit()
        self.ed_rep.setEchoMode(QLineEdit.EchoMode.Password)
        self.ed_rep.setPlaceholderText("Confirm new password")
        for ed in (self.ed_cur, self.ed_new, self.ed_rep):
            pv.addWidget(ed)

        self.err_lbl = QLabel("")
        self.err_lbl.setWordWrap(True)
        self.err_lbl.setStyleSheet("color: #ff6b7d; font-size: 8.8pt; font-weight: 800;")
        self.err_lbl.hide()
        pv.addWidget(self.err_lbl)
        pv.addStretch(1)

        btns = QHBoxLayout()
        btn_cancel = LiquidGlassButton("Cancel")
        btn_cancel.clicked.connect(self.reject)
        self.btn_save = LiquidGlassButton("Update Password", variant="primary")
        self.btn_save.setObjectName("primaryGlassBtn")
        self.btn_save.clicked.connect(self._submit)
        btns.addWidget(btn_cancel)
        btns.addStretch(1)
        btns.addWidget(self.btn_save)
        pv.addLayout(btns)
        root.addWidget(panel)

    def _submit(self):
        cur, nw, rp = self.ed_cur.text(), self.ed_new.text(), self.ed_rep.text()
        if not cur:
            self._err("Enter your current password.")
            return
        if len(nw) < 6:
            self._err("New password must be at least 6 characters.")
            return
        if nw != rp:
            self._err("New passwords do not match.")
            return
        self.err_lbl.hide()
        self.btn_save.setEnabled(False)
        self.btn_save.setText("Updating…")
        self.win.run_api(
            lambda: self.client.change_password(cur, nw),
            self._on_ok,
            self._on_err,
        )

    def _err(self, msg: str):
        self.err_lbl.setText(msg)
        self.err_lbl.show()

    def _on_ok(self, _res):
        self.win.toast("Password updated across OxygenCloud")
        self.accept()

    def _on_err(self, msg: str):
        self.btn_save.setEnabled(True)
        self.btn_save.setText("Update Password")
        self._err(msg)


class AuthDialog(LiquidGlassDialog):
    """Real Cryptographic Sign-In & Registration Dialog for OxygenCloud Accounts."""
    def __init__(self, win, mode: str = "login"):
        is_reg_init = (mode == "register")
        super().__init__(win, "OxygenCloud Account", 490, 685 if is_reg_init else 545)
        self.setMinimumSize(440, 500)
        self.mode = mode if mode in ("login", "register") else "login"
        self.selected_color = SETTINGS.get("accent", "#eb0029")
        self.setStyleSheet(self._dialog_qss())

        root = QVBoxLayout(self)
        root.setContentsMargins(16, 16, 16, 16)
        panel = FrostedGlassFrame(radius=28.0, is_dark=bool(SETTINGS.get("dark", True)))
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(22, 20, 22, 18)
        lay.setSpacing(12)

        # Header hero
        top = QHBoxLayout()
        top.setSpacing(12)
        self.avatar_preview = AccountAvatarView(50)
        self.avatar_preview.set_user({"display_name": "OX", "username": "ox", "avatar_color": self.selected_color} if self.mode == "register" else None)
        self.avatar_preview.show_badge = False
        top.addWidget(self.avatar_preview)
        ht = QVBoxLayout()
        ht.setSpacing(2)
        self.hdr_title = QLabel("Sign In to OxygenMusic")
        self.hdr_title.setStyleSheet("font-size: 15.5pt; font-weight: 900; letter-spacing: -0.3px;")
        self.hdr_sub = QLabel("PBKDF2-SHA256 verified personal account & cloud sync")
        self.hdr_sub.setObjectName("sgRowSub")
        ht.addWidget(self.hdr_title)
        ht.addWidget(self.hdr_sub)
        top.addLayout(ht, 1)
        lay.addLayout(top)

        self.mode_chips = ChipBar([("Sign In", "login"), ("Create Account", "register")])
        self.mode_chips.select(self.mode, emit=False)
        self.mode_chips.restyle()
        self.mode_chips.changed.connect(self._set_mode)
        lay.addWidget(self.mode_chips)

        # Scrollable Form Stage
        scroll = SmoothScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        scroll.setStyleSheet(scroll_area_qss())
        scroll.viewport().setStyleSheet("background: transparent;")
        form_wrap = QWidget()
        form_wrap.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        fw_lay = QVBoxLayout(form_wrap)
        fw_lay.setContentsMargins(0, 0, 2, 0)
        fw_lay.setSpacing(10)

        card = SettingsGlassCard()
        v = card.body_layout()
        v.setSpacing(8)

        self.ed_user = QLineEdit()
        self.ed_user.setPlaceholderText("Username or email")
        self.ed_user.textChanged.connect(self._update_preview)
        v.addWidget(self._field_label("USERNAME OR EMAIL", "lbl_user"))
        v.addWidget(self.ed_user)

        self.reg_box = QWidget()
        rv = QVBoxLayout(self.reg_box)
        rv.setContentsMargins(0, 2, 0, 2)
        rv.setSpacing(7)
        rv.addWidget(self._field_label("DISPLAY NAME"))
        self.ed_display = QLineEdit()
        self.ed_display.setPlaceholderText("e.g. Chetham")
        self.ed_display.textChanged.connect(self._update_preview)
        rv.addWidget(self.ed_display)
        rv.addWidget(self._field_label("EMAIL (OPTIONAL · RECOVERY & SIGN-IN)"))
        self.ed_email = QLineEdit()
        self.ed_email.setPlaceholderText("you@example.com")
        rv.addWidget(self.ed_email)
        v.addWidget(self.reg_box)

        v.addWidget(self._field_label("PASSWORD"))
        pw_row = QHBoxLayout()
        pw_row.setSpacing(8)
        self.ed_pw = QLineEdit()
        self.ed_pw.setEchoMode(QLineEdit.EchoMode.Password)
        self.ed_pw.setPlaceholderText("Enter password (min 6 chars)")
        self.ed_pw.textChanged.connect(self._update_strength)
        self.ed_pw.returnPressed.connect(self.submit)
        self.btn_eye = LiquidGlassButton("Show", compact=True)
        self.btn_eye.setFixedSize(68, 36)
        self.btn_eye.setCheckable(True)
        self.btn_eye.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_eye.toggled.connect(self._toggle_pw_vis)
        pw_row.addWidget(self.ed_pw, 1)
        pw_row.addWidget(self.btn_eye)
        v.addLayout(pw_row)

        self.reg_pw2_box = QWidget()
        rpw2 = QVBoxLayout(self.reg_pw2_box)
        rpw2.setContentsMargins(0, 2, 0, 2)
        rpw2.setSpacing(7)
        self.strength_bar = QFrame()
        self.strength_bar.setFixedHeight(6)
        self.strength_bar.setStyleSheet("background: rgba(255,255,255,0.14); border-radius: 3px;")
        self.strength_lbl = QLabel("Strength: Enter at least 6 characters")
        self.strength_lbl.setObjectName("sgRowSub")
        rpw2.addWidget(self.strength_bar)
        rpw2.addWidget(self.strength_lbl)
        rpw2.addWidget(self._field_label("CONFIRM PASSWORD"))
        self.ed_pw2 = QLineEdit()
        self.ed_pw2.setEchoMode(QLineEdit.EchoMode.Password)
        self.ed_pw2.setPlaceholderText("Re-enter password")
        self.ed_pw2.returnPressed.connect(self.submit)
        rpw2.addWidget(self.ed_pw2)

        rpw2.addWidget(self._field_label("AVATAR TINT"))
        sw = QHBoxLayout()
        sw.setSpacing(10)
        self._swatches = []
        for name, hexv in ACCENT_PRESETS:
            b = AvatarSwatchButton(hexv, tooltip=name, size=28)
            b.clicked.connect(lambda _=False, h=hexv: self._pick_color(h))
            sw.addWidget(b)
            self._swatches.append((b, hexv))
        sw.addStretch(1)
        rpw2.addLayout(sw)
        v.addWidget(self.reg_pw2_box)

        # Collapsible OxygenCloud Server Endpoint selector
        self.btn_srv_toggle = QPushButton("Server: Local OxygenCloud ▾")
        self.btn_srv_toggle.setFlat(True)
        self.btn_srv_toggle.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_srv_toggle.setStyleSheet("QPushButton { background: transparent; border: none; text-align: left; padding: 2px 0; font-size: 8.6pt; font-weight: 800; opacity: 0.85; min-height: 0; }")
        self.btn_srv_toggle.clicked.connect(self._toggle_srv_row)
        v.addWidget(self.btn_srv_toggle)

        self.ed_server = QLineEdit()
        default_url = (SETTINGS.get("auth") or {}).get("url") or self.win.default_auth_url()
        self.ed_server.setText("" if default_url == "local" else default_url)
        self.ed_server.setPlaceholderText(self.win.cloud_base_url() or "http://127.0.0.1:8765 (blank = built-in cloud)")
        self.ed_server.hide()
        v.addWidget(self.ed_server)

        fw_lay.addWidget(card)
        fw_lay.addStretch(1)
        scroll.setWidget(form_wrap)
        lay.addWidget(scroll, 1)

        self.err_lbl = QLabel("")
        self.err_lbl.setWordWrap(True)
        self.err_lbl.setStyleSheet(
            "background: rgba(235, 38, 66, 0.22); border: 1.2px solid rgba(255, 92, 118, 0.55); "
            "border-radius: 14px; padding: 8px 12px; color: #ff94a3; font-size: 9pt; font-weight: 900;"
        )
        self.err_lbl.hide()
        lay.addWidget(self.err_lbl)

        btns = QHBoxLayout()
        btns.setSpacing(10)
        btn_cancel = LiquidGlassButton("Cancel")
        btn_cancel.clicked.connect(self.reject)
        self.btn_submit = LiquidGlassButton("Sign In", variant="primary")
        self.btn_submit.setObjectName("primaryGlassBtn")
        self.btn_submit.clicked.connect(self.submit)
        btns.addWidget(btn_cancel)
        btns.addStretch(1)
        btns.addWidget(self.btn_submit)
        lay.addLayout(btns)

        root.addWidget(panel)
        self._pick_color(self.selected_color)
        self._set_mode(self.mode)
        self.ed_user.setFocus()

    def _field_label(self, text: str, obj_name: str = "") -> QLabel:
        lbl = QLabel(text)
        if obj_name:
            lbl.setObjectName(obj_name)
        dark = bool(SETTINGS.get("dark", True))
        lbl.setStyleSheet(
            f"font-size: 7.8pt; font-weight: 900; letter-spacing: 0.7px; "
            f"color: {'rgba(218, 226, 244, 0.72)' if dark else 'rgba(54, 62, 84, 0.76)'};"
        )
        setattr(self, f"_{obj_name}", lbl) if obj_name else None
        return lbl

    def _toggle_srv_row(self):
        vis = not self.ed_server.isVisible()
        self.ed_server.setVisible(vis)
        self.btn_srv_toggle.setText("Server: Local OxygenCloud ▴" if vis else "Server: Local OxygenCloud ▾")

    def _toggle_pw_vis(self, checked: bool):
        mode = QLineEdit.EchoMode.Normal if checked else QLineEdit.EchoMode.Password
        self.ed_pw.setEchoMode(mode)
        self.ed_pw2.setEchoMode(mode)
        self.btn_eye.setText("Hide" if checked else "Show")

    def _pick_color(self, hexv: str):
        self.selected_color = hexv
        for b, h in self._swatches:
            b.setChecked(h.lower() == hexv.lower())
            b.update()
        self._update_preview()

    def _update_preview(self):
        if self.mode == "register":
            name = self.ed_display.text().strip() or self.ed_user.text().strip() or "New User"
            self.avatar_preview.set_user({"display_name": name, "username": name, "avatar_color": self.selected_color})
        else:
            self.avatar_preview.set_user(None)

    def _update_strength(self):
        pw = self.ed_pw.text()
        if not pw:
            self.strength_bar.setStyleSheet("background: rgba(255,255,255,0.14); border-radius: 3px;")
            self.strength_lbl.setText("Strength: Enter at least 6 characters")
            return
        score = 0
        if len(pw) >= 6:
            score += 1
        if len(pw) >= 10:
            score += 1
        if any(c.isdigit() for c in pw) and any(c.isalpha() for c in pw):
            score += 1
        if any(not c.isalnum() for c in pw):
            score += 1
        if score <= 1:
            col, txt = "#eb0029", "Strength: Weak — try 8+ chars with numbers"
        elif score == 2:
            col, txt = "#ff9f0a", "Strength: Fair — add symbols or capitals"
        else:
            col, txt = "#16c47f", "Strength: Strong PBKDF2 protection"
        self.strength_bar.setStyleSheet(f"background: {col}; border-radius: 3px;")
        self.strength_lbl.setText(txt)

    def _set_mode(self, mode: str):
        self.mode = mode
        is_reg = (mode == "register")
        self.reg_box.setVisible(is_reg)
        self.reg_pw2_box.setVisible(is_reg)
        self.err_lbl.hide()
        if hasattr(self, "_lbl_user"):
            self._lbl_user.setText("USERNAME (3–28 CHARS)" if is_reg else "USERNAME OR EMAIL")
        self.ed_user.setPlaceholderText("e.g. chetham" if is_reg else "Username or email")
        self.hdr_title.setText("Create OxygenCloud Account" if is_reg else "Sign In to OxygenMusic")
        self.btn_submit.setText("Create Account" if is_reg else "Sign In")
        self.resize(self.width(), 685 if is_reg else 545)
        self._update_preview()

    def _show_err(self, msg: str):
        self.err_lbl.setText(msg)
        self.err_lbl.show()

    def submit(self):
        ident = self.ed_user.text().strip()
        pw = self.ed_pw.text()
        srv_url = self.ed_server.text().strip() or self.win.default_auth_url()
        if not ident or not pw:
            self._show_err("Please enter your username/email and password.")
            return
        if self.mode == "register":
            if len(pw) < 6:
                self._show_err("Password must be at least 6 characters.")
                return
            if pw != self.ed_pw2.text():
                self._show_err("Passwords do not match.")
                return
            email = self.ed_email.text().strip()
            dname = self.ed_display.text().strip() or ident
        self.err_lbl.hide()
        self.btn_submit.setEnabled(False)
        self.btn_submit.setText("Signing in…" if self.mode == "login" else "Creating…")

        client = AuthClient(srv_url)

        def _work():
            if self.mode == "register":
                return client.register(ident, pw, email=email, display_name=dname, avatar_color=self.selected_color)
            return client.login(ident, pw)

        self.win.run_api(_work, lambda res: self._on_ok(client, res), self._on_err)

    def _on_ok(self, client: AuthClient, res: dict):
        self.win.set_auth_session(
            user=res.get("user"),
            token=res.get("token", ""),
            url=client.url,
            synced_settings=res.get("synced_settings"),
            stats=res.get("stats"),
            announce=f"Signed in as {(res.get('user') or {}).get('display_name') or 'User'}",
        )
        self.accept()

    def _on_err(self, msg: str):
        self.btn_submit.setEnabled(True)
        self.btn_submit.setText("Create Account" if self.mode == "register" else "Sign In")
        self._show_err(msg or "Authentication failed")


class CustomizeDialog(LiquidGlassDialog):
    """iOS 27 / macOS Tahoe Liquid Glass Settings: Account, Appearance, Visualizer, Equalizer & Layout."""
    VIZ_STYLES = [
        ("Mist + Thick Bars (Modern)", "aurora"),
        ("Waves", "wave"),
        ("Peaks (thick bars)", "peaks"),
        ("Bars", "bars"),
        ("Dots", "dots"),
    ]
    VIZ_COLORS = [("Music sync (beats & art)", "sync"), ("Theme accent", "accent"), ("Rainbow", "rainbow"), ("White / mono", "mono")]
    LAYOUT_ITEMS = [
        ("show_sidebar", "Offline library sidebar", "Collapsible Left Navigation & Library pane"),
        ("show_search", "Home search & discover bar", "Quick search bar across local, cloud, and online tracks"),
        ("show_center_cover", "Center album artwork", "Glowing vinyl/glass artwork above lyrics & waves"),
        ("show_visualizer", "Live 120 Hz visualizer", "Thick audio-reactive silk spectrum waves"),
        ("show_progress", "Playback progress & time", "Seek scrubber and elapsed/duration timestamps"),
        ("show_title", "Now Playing track title", "Track title and artist readout in the bottom bar"),
        ("show_volume", "Volume slider control", "Master volume mute toggle and capsule slider"),
        ("show_queue", "Up Next play queue (Ctrl+J)", "Right-side live queue and lyrics drawer"),
    ]
    SECTIONS = [
        ("account",    "account",    "Account & Cloud", "Sign in, profile avatar, cloud sync & security"),
        ("appearance", "appearance", "Appearance",      "Theme mode, accent color, font & glass optics"),
        ("visualizer", "visualizer", "Visualizer",      "Spectrum style, motion color mode & sensitivity"),
        ("ai",         "ai",         "AI Enhance",      "Adaptive neural mastering, vocal clarity & upscaling"),
        ("equalizer",  "equalizer",  "Equalizer",       "10-band studio frequency shaping & presets"),
        ("atmos",      "atmos",      "Dolby Atmos",     "3D spatial soundstage, binaural HRTF & overhead depth"),
        ("layout",     "layout",     "Layout & Audio",  "Workspace panels, playbar controls & audio quality"),
        ("updates",    "updates",    "Updates",         "Check GitHub for latest version, auto-update & release notes"),
    ]

    def __init__(self, win, section: str = ""):
        super().__init__(win, "OxygenMusic Settings", 900, 630)
        self.setMinimumSize(860, 560)
        self._cards = []

        root = QVBoxLayout(self)
        root.setContentsMargins(16, 16, 16, 16)
        root.setSpacing(0)

        shell = QHBoxLayout()
        shell.setSpacing(14)

        # ---- Left Liquid Glass Navigation Sidebar ----
        dark = bool(SETTINGS.get("dark", True))
        self.nav_glass = FrostedGlassFrame(radius=28.0, is_dark=dark)
        self.nav_glass.setFixedWidth(238)
        nv = QVBoxLayout(self.nav_glass)
        nv.setContentsMargins(14, 16, 14, 14)
        nv.setSpacing(8)

        # User Profile Hero Card inside Settings Rail
        self.rail_profile_card = RailProfileCard()
        self.rail_profile_card.clicked.connect(lambda: self.select_section("account"))
        nv.addWidget(self.rail_profile_card)

        nv.addSpacing(4)
        self._nav_buttons = {}
        for key, glyph, title, _desc in self.SECTIONS:
            btn = SettingsNavButton(glyph, title)
            btn.clicked.connect(lambda _=False, k=key: self.select_section(k))
            nv.addWidget(btn)
            self._nav_buttons[key] = btn

        nv.addStretch(1)
        self.btn_reset_all = LiquidGlassButton("Reset Defaults")
        self.btn_reset_all.clicked.connect(self.reset_all)
        nv.addWidget(self.btn_reset_all)
        shell.addWidget(self.nav_glass)

        # ---- Right Liquid Glass Content Stage ----
        self.detail_glass = FrostedGlassFrame(radius=28.0, is_dark=dark)
        dv = QVBoxLayout(self.detail_glass)
        dv.setContentsMargins(20, 18, 20, 16)
        dv.setSpacing(12)

        hdr = QHBoxLayout()
        hdr.setSpacing(12)
        ht_col = QVBoxLayout()
        ht_col.setSpacing(2)
        self.page_title = QLabel("Account & Cloud")
        self.page_title.setStyleSheet("font-size: 17pt; font-weight: 900; letter-spacing: -0.4px;")
        self.page_sub = QLabel("Manage your profile, cloud sync and servers")
        self.page_sub.setObjectName("sgRowSub")
        ht_col.addWidget(self.page_title)
        ht_col.addWidget(self.page_sub)
        hdr.addLayout(ht_col, 1)

        self.btn_done = LiquidGlassButton("Done", variant="primary")
        self.btn_done.setObjectName("primaryGlassBtn")
        self.btn_done.setDefault(True)
        self.btn_done.clicked.connect(self.accept)
        hdr.addWidget(self.btn_done)
        dv.addLayout(hdr)

        self.stack = QStackedWidget()
        self.stack.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self._section_index = {}
        builders = {
            "account": self._tab_account,
            "appearance": self._tab_appearance,
            "visualizer": self._tab_visualizer,
            "ai": self._tab_ai,
            "equalizer": self._tab_equalizer,
            "atmos": self._tab_atmos,
            "layout": self._tab_layout,
            "updates": self._tab_updates,
        }
        for idx, (key, _g, _t, _d) in enumerate(self.SECTIONS):
            self._section_index[key] = idx
            sc = SmoothScrollArea()
            sc.setWidgetResizable(True)
            sc.setFrameShape(QFrame.Shape.NoFrame)
            sc.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
            sc.setStyleSheet(scroll_area_qss())
            sc.viewport().setStyleSheet("background: transparent;")
            sc.setWidget(builders[key]())
            self.stack.addWidget(sc)

        dv.addWidget(self.stack, 1)
        shell.addWidget(self.detail_glass, 1)
        root.addLayout(shell)

        self.restyle()
        self.refresh_account_panel()
        self.select_section(section if section in self._section_index else "appearance")

    # ---------- Helpers & Re-theming ----------
    def _scroll_page(self):
        page = QWidget()
        page.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        v = QVBoxLayout(page)
        v.setContentsMargins(2, 2, 8, 8)
        v.setSpacing(12)
        return page, v

    def _register_card(self, card: SettingsGlassCard) -> SettingsGlassCard:
        self._cards.append(card)
        return card

    def select_section(self, key: str):
        if key not in self._section_index:
            return
        idx = self._section_index[key]
        self.stack.setCurrentIndex(idx)
        for k, btn in self._nav_buttons.items():
            btn.setChecked(k == key)
            btn.update()
        _, _, title, desc = self.SECTIONS[idx]
        self.page_title.setText(title)
        self.page_sub.setText(desc)

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        self._sync_backdrop()
        self.setStyleSheet(self._dialog_qss())
        for frame in (self.nav_glass, self.detail_glass):
            frame.is_dark = dark
            frame._glass_cache = None
            frame.update()
        self.rail_profile_card.update()
        for c in self._cards:
            c.restyle()
        self._update_accent_rings()
        self._update_theme_cards()
        if hasattr(self, "eq_deck_box"):
            tok_eq = m3_tokens(dark)
            fg = tok_eq["on_surface"].name()
            bay_bg = tok_eq["surface_container"].name()
            self.eq_deck_box.setStyleSheet(
                f"QFrame#eqDeckBox {{ background: {bay_bg}; border: none; border-radius: 18px; }} "
                f"QFrame#eqDeckBox QLabel {{ color: {fg}; border: none; background: transparent; }}"
            )
        for b in self._nav_buttons.values():
            b.update()
        for cmb_name in ("font_box", "combo_sync_mode", "combo_fx", "combo_viz", "combo_vcol", "combo_preset", "combo_atmos_profile", "combo_ai_profile", "combo_dl_fmt"):
            cmb = getattr(self, cmb_name, None)
            if cmb is not None and hasattr(cmb, "restyle"):
                cmb.restyle()

    def set_setting(self, key, value, appearance=False, visual=False):
        SETTINGS[key] = value
        save_settings()
        if appearance:
            self.win.apply_appearance()
            self.restyle()
        if visual:
            self.win.apply_visualizer_settings()

    # ---------- Account & Cloud Section ----------
    def _tab_account(self):
        page, v = self._scroll_page()

        # State A: Signed Out Card
        self.acct_logged_out_wrap = QWidget()
        lo = QVBoxLayout(self.acct_logged_out_wrap)
        lo.setContentsMargins(0, 0, 0, 0)
        lo.setSpacing(12)

        hero = self._register_card(SettingsGlassCard("OXYGENCLOUD ACCOUNT"))
        hv = hero.body_layout()
        row = QHBoxLayout()
        row.setSpacing(14)
        row.addWidget(AccountAvatarView(62))
        col = QVBoxLayout()
        col.setSpacing(4)
        t = QLabel("Sign in for Verified Profile & Cloud Sync")
        t.setStyleSheet("font-size: 13pt; font-weight: 900;")
        t.setWordWrap(True)
        s = QLabel("Authenticate with salted PBKDF2-SHA256 credentials, back up themes & equalizer settings, upload an avatar, and connect seamlessly with OxygenCloud.")
        s.setObjectName("sgRowSub")
        s.setWordWrap(True)
        col.addWidget(t)
        col.addWidget(s)
        row.addLayout(col, 1)
        hv.addLayout(row)

        cta_row = QHBoxLayout()
        cta_row.setSpacing(10)
        btn_si = LiquidGlassButton("Sign In", variant="primary")
        btn_si.setObjectName("primaryGlassBtn")
        btn_si.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_si.clicked.connect(lambda: self.win.open_auth_dialog("login"))
        btn_su = LiquidGlassButton("Create Account")
        btn_su.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_su.clicked.connect(lambda: self.win.open_auth_dialog("register"))
        cta_row.addWidget(btn_si)
        cta_row.addWidget(btn_su)
        cta_row.addStretch(1)
        hv.addLayout(cta_row)
        lo.addWidget(hero)
        v.addWidget(self.acct_logged_out_wrap)

        # State B: Signed In Views
        self.acct_logged_in_wrap = QWidget()
        li = QVBoxLayout(self.acct_logged_in_wrap)
        li.setContentsMargins(0, 0, 0, 0)
        li.setSpacing(12)

        prof = self._register_card(SettingsGlassCard("PROFILE & IDENTITY"))
        pv = prof.body_layout()
        top_p = QHBoxLayout()
        top_p.setSpacing(14)
        self.acct_big_avatar = AccountAvatarView(68)
        top_p.addWidget(self.acct_big_avatar)
        pinfo = QVBoxLayout()
        pinfo.setSpacing(3)
        self.acct_title_lbl = QLabel("User")
        self.acct_title_lbl.setStyleSheet("font-size: 14pt; font-weight: 900;")
        self.acct_meta_lbl = QLabel("@user · Verified Session")
        self.acct_meta_lbl.setObjectName("sgRowSub")
        av_btns = QHBoxLayout()
        av_btns.setSpacing(8)
        btn_up_av = LiquidGlassButton("Upload Photo…")
        btn_up_av.clicked.connect(self._upload_avatar)
        self.btn_clear_av = LiquidGlassButton("Remove Photo")
        self.btn_clear_av.clicked.connect(self._clear_avatar)
        av_btns.addWidget(btn_up_av)
        av_btns.addWidget(self.btn_clear_av)
        av_btns.addStretch(1)
        pinfo.addWidget(self.acct_title_lbl)
        pinfo.addWidget(self.acct_meta_lbl)
        pinfo.addLayout(av_btns)
        top_p.addLayout(pinfo, 1)
        pv.addLayout(top_p)

        prof.add_divider()
        grid = QGridLayout()
        grid.setHorizontalSpacing(12)
        grid.setVerticalSpacing(8)
        grid.addWidget(QLabel("Display Name"), 0, 0)
        self.ed_prof_name = QLineEdit()
        self.ed_prof_name.setPlaceholderText("Your display name")
        grid.addWidget(self.ed_prof_name, 0, 1)
        grid.addWidget(QLabel("Email Address"), 1, 0)
        self.ed_prof_email = QLineEdit()
        self.ed_prof_email.setPlaceholderText("Optional email")
        grid.addWidget(self.ed_prof_email, 1, 1)
        pv.addLayout(grid)

        save_r = QHBoxLayout()
        self.btn_save_prof = LiquidGlassButton("Save Profile Changes", variant="primary")
        self.btn_save_prof.setObjectName("primaryGlassBtn")
        self.btn_save_prof.clicked.connect(self._save_profile)
        save_r.addStretch(1)
        save_r.addWidget(self.btn_save_prof)
        pv.addLayout(save_r)
        li.addWidget(prof)

        sync_card = self._register_card(SettingsGlassCard("CLOUD SYNC & SECURITY"))
        self.acct_sync_sub = QLabel("")
        self.acct_sync_sub.setObjectName("sgRowSub")
        sync_row_btns = QWidget()
        sbh = QHBoxLayout(sync_row_btns)
        sbh.setContentsMargins(0, 0, 0, 0)
        sbh.setSpacing(8)
        btn_push = LiquidGlassButton("Backup Settings")
        btn_push.clicked.connect(lambda: self.win.sync_settings_to_cloud(silent=False))
        btn_pull = LiquidGlassButton("Restore")
        btn_pull.clicked.connect(self.win.restore_settings_from_cloud)
        sbh.addWidget(btn_push)
        sbh.addWidget(btn_pull)
        sync_card.add_row("Preferences Cloud Sync", "Backup dark mode, accent, equalizer & layout settings", sync_row_btns, add_divider=False)

        btn_chpw = LiquidGlassButton("Change Password…")
        btn_chpw.clicked.connect(self._open_change_pw)
        sync_card.add_row("Account Security", "PBKDF2-SHA256 verified credentials & session rotation", btn_chpw)

        btn_out = LiquidGlassButton("Sign Out", variant="danger")
        btn_out.setObjectName("dangerGlassBtn")
        btn_out.clicked.connect(self._sign_out)
        sync_card.add_row("Active Session", "Revoke current device bearer token on OxygenCloud", btn_out)
        li.addWidget(sync_card)
        v.addWidget(self.acct_logged_in_wrap)

        # Shared Server Card (always visible)
        srv_card = self._register_card(SettingsGlassCard("OXYGENCLOUD & MEDIA SERVERS"))
        self.srv_status_lbl = LiquidGlassButton("Manage Servers…")
        self.srv_status_lbl.clicked.connect(self.win.open_server_dialog)
        srv_card.add_row("Local Cloud & External Libraries", self._server_summary_text(), self.srv_status_lbl, add_divider=False)
        v.addWidget(srv_card)

        v.addStretch(1)
        return page

    def _server_summary_text(self) -> str:
        srv = getattr(self.win, "cloud_server", None)
        ext = self.win.client.url if getattr(self.win, "client", None) else "Offline"
        cloud = ", ".join(srv.urls()[:2]) if srv else "Local DB mode"
        return f"OxygenCloud: {cloud}  ·  Library source: {ext}"

    def refresh_account_panel(self):
        user = getattr(self.win, "auth_user", None)
        pm = getattr(self.win, "auth_avatar_pm", None)
        signed_in = bool(user and user.get("username"))
        self.rail_profile_card.set_user(user, pm)

        self.acct_logged_in_wrap.setVisible(signed_in)
        self.acct_logged_out_wrap.setVisible(not signed_in)
        if signed_in:
            self.acct_big_avatar.set_user(user, pm)
            self.acct_title_lbl.setText(user.get("display_name") or user.get("username"))
            stats = getattr(self.win, "auth_stats", None) or {}
            url = (SETTINGS.get("auth") or {}).get("url") or "local"
            self.acct_meta_lbl.setText(
                f"@{user['username']}  ·  {url}  ·  {stats.get('tracks', 0)} cloud tracks"
            )
            self.ed_prof_name.setText(user.get("display_name") or "")
            self.ed_prof_email.setText(user.get("email") or "")
            self.btn_clear_av.setVisible(bool(user.get("has_avatar")))

    def _upload_avatar(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Choose Profile Photo", str(Path.home()),
            "Images (*.png *.jpg *.jpeg *.webp)",
        )
        if not path:
            return
        try:
            raw = Path(path).read_bytes()
            if len(raw) > 2 * 1024 * 1024:
                self.win.toast("Image must be under 2 MB")
                return
            b64 = base64.b64encode(raw).decode("ascii")
        except Exception as exc:
            self.win.toast(f"Could not read image: {exc}")
            return
        client = self.win.make_auth_client()
        self.win.run_api(
            lambda: client.update_profile(avatar_b64=b64),
            lambda res: self.win.set_auth_session(res.get("user"), client.token, client.url, announce="Profile photo updated"),
        )

    def _clear_avatar(self):
        client = self.win.make_auth_client()
        self.win.run_api(
            lambda: client.update_profile(clear_avatar=True),
            lambda res: self.win.set_auth_session(res.get("user"), client.token, client.url, announce="Profile photo removed"),
        )

    def _save_profile(self):
        dname = self.ed_prof_name.text().strip()
        email = self.ed_prof_email.text().strip()
        if not dname:
            self.win.toast("Display name cannot be empty")
            return
        client = self.win.make_auth_client()
        self.win.run_api(
            lambda: client.update_profile(display_name=dname, email=email),
            lambda res: self.win.set_auth_session(res.get("user"), client.token, client.url, announce="Profile saved"),
        )

    def _open_change_pw(self):
        ChangePasswordDialog(self.win, self.win.make_auth_client()).exec()

    def _sign_out(self):
        self.win.logout_account()
        self.refresh_account_panel()

    # ---------- Appearance Section ----------
    def _tab_appearance(self):
        page, v = self._scroll_page()

        theme_card = self._register_card(SettingsGlassCard("APPEARANCE MODE"))
        tv = theme_card.body_layout()
        row = QHBoxLayout()
        row.setSpacing(12)
        self.card_dark = ThemePreviewCard("Dark Liquid Glass", "Deep spatial aurora  (Ctrl+T)", True)
        self.card_light = ThemePreviewCard("Light Frosted Glass", "Bright studio ice crystal", False)
        self.card_dark.clicked.connect(lambda: self._choose_dark(True))
        self.card_light.clicked.connect(lambda: self._choose_dark(False))
        row.addWidget(self.card_dark, 1)
        row.addWidget(self.card_light, 1)
        tv.addLayout(row)
        v.addWidget(theme_card)

        acc_card = self._register_card(SettingsGlassCard("ACCENT COLOR"))
        av = acc_card.body_layout()
        sw = QHBoxLayout()
        sw.setSpacing(10)
        self._accent_btns = []
        for name, hexv in ACCENT_PRESETS:
            b = AvatarSwatchButton(hexv, tooltip=name, size=34)
            b.clicked.connect(lambda _=False, h=hexv: self.set_setting("accent", h, appearance=True))
            sw.addWidget(b)
            self._accent_btns.append((b, hexv))
        btn_custom = LiquidGlassButton("Custom…")
        btn_custom.clicked.connect(self.pick_custom_accent)
        sw.addStretch(1)
        sw.addWidget(btn_custom)
        av.addLayout(sw)
        v.addWidget(acc_card)

        fx_card = self._register_card(SettingsGlassCard("TYPOGRAPHY & OPTICS"))
        fr_wrap = QWidget()
        fr = QHBoxLayout(fr_wrap)
        fr.setContentsMargins(0, 0, 0, 0)
        fr.setSpacing(8)
        self.font_box = GlassFontComboBox()
        self.font_box.setMinimumWidth(190)
        if SETTINGS["font"]:
            self.font_box.setCurrentFont(QFont(SETTINGS["font"]))
        self.font_box.currentFontChanged.connect(lambda f: self.set_setting("font", f.family(), appearance=True))
        btn_font_def = LiquidGlassButton("Default")
        btn_font_def.clicked.connect(lambda: self.set_setting("font", "", appearance=True))
        fr.addWidget(self.font_box, 1)
        fr.addWidget(btn_font_def)
        fx_card.add_row("Interface Font", "Bold rounded display typography", fr_wrap, add_divider=False)

        self.sw_dyn = LiquidToggleSwitch(SETTINGS["dynamic_color"])
        self.sw_dyn.toggled.connect(lambda c: (self.set_setting("dynamic_color", bool(c)), self.win.refresh_dynamic_color(), self._sync_backdrop()))
        fx_card.add_row("Song Colour Sync", "Lock app palette once per song from album thumbnail", self.sw_dyn)

        self.combo_sync_mode = GlassComboBox()
        for label, key in (
            ("Locked Cover Thumbnail (Recommended)", "auto"),
            ("Cover Thumbnail Only", "color"),
            ("Locked Song Audio Tone", "tone"),
        ):
            self.combo_sync_mode.addItem(label, key)
        self.combo_sync_mode.setCurrentIndex(max(0, self.combo_sync_mode.findData(SETTINGS.get("tone_sync_mode", "auto"))))
        self.combo_sync_mode.currentIndexChanged.connect(
            lambda _: (self.set_setting("tone_sync_mode", self.combo_sync_mode.currentData()), self.win.refresh_dynamic_color(), self._sync_backdrop())
        )
        fx_card.add_row("Sync Source Priority", "Choose cover artwork hue, audio tone spectrum, or smart auto", self.combo_sync_mode)

        self.sw_white = LiquidToggleSwitch(SETTINGS["play_white"])
        self.sw_white.toggled.connect(lambda c: (
            self.set_setting("play_white", bool(c)),
            self.win.btn_play.update(),
            hasattr(self.win, "np_btn_play") and self.win.np_btn_play.update(),
        ))
        fx_card.add_row("Pearl Play Button", "High-contrast white play orb instead of accent fill", self.sw_white)

        self.sw_dot = LiquidToggleSwitch(SETTINGS["dot_cursor"])
        self.sw_dot.toggled.connect(lambda c: (self.set_setting("dot_cursor", bool(c)), self.win.update_dot_cursor(force=True)))
        fx_card.add_row("Liquid Glass Cursor System", "6-state crystal cursor (Pointer, Halo, Scrub, Drag, I-Beam, Sync)", self.sw_dot)

        self.combo_fx = GlassComboBox()
        for label, key in (("Full 60/120 Hz Glass", "full"),
                           ("Balanced (30 fps)", "balanced"),
                           ("Static Minimal", "off")):
            self.combo_fx.addItem(label, key)
        self.combo_fx.setCurrentIndex(max(0, self.combo_fx.findData(SETTINGS["glass_fx"])))
        self.combo_fx.currentIndexChanged.connect(
            lambda _: (self.set_setting("glass_fx", self.combo_fx.currentData()), self.win.apply_backdrop_animation()))
        fx_card.add_row("Glass Motion Cadence", "Animation frame cadence for optical surfaces", self.combo_fx)

        v.addWidget(fx_card)
        v.addStretch(1)
        return page

    def _choose_dark(self, dark: bool):
        self.win.set_dark_mode(bool(dark))
        self.restyle()

    def _update_theme_cards(self):
        if hasattr(self, "card_dark"):
            dark = bool(SETTINGS.get("dark", True))
            self.card_dark.setChecked(dark)
            self.card_light.setChecked(not dark)
            self.card_dark.update()
            self.card_light.update()

    def _update_accent_rings(self):
        if not hasattr(self, "_accent_btns"):
            return
        cur = str(SETTINGS.get("accent", "#eb0029")).lower()
        for b, h in self._accent_btns:
            b.setChecked(h.lower() == cur)
            b.update()

    def pick_custom_accent(self):
        c = QColorDialog.getColor(QColor(SETTINGS["accent"]), self, "Pick an accent color")
        if c.isValid():
            self.set_setting("accent", c.name(), appearance=True)

    # ---------- Visualizer Section ----------
    def _tab_visualizer(self):
        page, v = self._scroll_page()

        card = self._register_card(SettingsGlassCard("SPECTRUM & COLORS"))
        self.sw_viz_show = LiquidToggleSwitch(SETTINGS["show_visualizer"])
        self.sw_viz_show.toggled.connect(lambda c: self.set_layout("show_visualizer", c))
        card.add_row("Show Visualizer Layer", "Render 120 Hz audio spectrum behind album artwork", self.sw_viz_show, add_divider=False)

        self.combo_viz = GlassComboBox()
        for label, key in self.VIZ_STYLES:
            self.combo_viz.addItem(label, key)
        self.combo_viz.setCurrentIndex(max(0, self.combo_viz.findData(SETTINGS["viz_style"])))
        self.combo_viz.currentIndexChanged.connect(
            lambda _: self.set_setting("viz_style", self.combo_viz.currentData(), visual=True))
        card.add_row("Waveform Style", "Choose aurora mist, thick bars, silk waves, or peaks", self.combo_viz)

        self.combo_vcol = GlassComboBox()
        for label, key in self.VIZ_COLORS:
            self.combo_vcol.addItem(label, key)
        self.combo_vcol.setCurrentIndex(max(0, self.combo_vcol.findData(SETTINGS["viz_color"])))
        self.combo_vcol.currentIndexChanged.connect(
            lambda _: self.set_setting("viz_color", self.combo_vcol.currentData(), visual=True))
        card.add_row("Color Palette", "Sync spectrum hue to artwork, theme accent, or rainbow", self.combo_vcol)
        v.addWidget(card)

        gain_card = self._register_card(SettingsGlassCard("SENSITIVITY"))
        gv = gain_card.body_layout()
        srow = QHBoxLayout()
        srow.setSpacing(12)
        self.sl_gain = QSlider(Qt.Orientation.Horizontal)
        self.sl_gain.setRange(50, 150)
        self.sl_gain.setValue(int(round(SETTINGS["viz_gain"] * 100)))
        self.lbl_gain = QLabel(f"{self.sl_gain.value()}%")
        self.lbl_gain.setFixedWidth(52)
        self.lbl_gain.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.lbl_gain.setStyleSheet("font-size: 11pt; font-weight: 900;")
        self.sl_gain.valueChanged.connect(self._on_gain)
        srow.addWidget(self.sl_gain, 1)
        srow.addWidget(self.lbl_gain)
        gv.addLayout(srow)
        sub_g = QLabel("Boost or tame bar excursion height across bass and treble peaks.")
        sub_g.setObjectName("sgRowSub")
        gv.addWidget(sub_g)
        v.addWidget(gain_card)

        v.addStretch(1)
        return page

    def _on_gain(self, val):
        self.lbl_gain.setText(f"{val}%")
        self.set_setting("viz_gain", val / 100.0, visual=True)

    # ---------- Equalizer Section ----------
    def _tab_equalizer(self):
        page, v = self._scroll_page()

        top_card = self._register_card(SettingsGlassCard("STUDIO EQUALIZER"))
        self.sw_eq = LiquidToggleSwitch(SETTINGS["eq_on"])
        self.sw_eq.toggled.connect(self.on_eq_toggled)
        top_card.add_row("Enable 10-Band Equalizer", "ffmpeg real-time EQ processing without losing playback position", self.sw_eq, add_divider=False)

        pr_wrap = QWidget()
        prh = QHBoxLayout(pr_wrap)
        prh.setContentsMargins(0, 0, 0, 0)
        prh.setSpacing(8)
        self.combo_preset = GlassComboBox()
        for name in EQ_PRESETS:
            self.combo_preset.addItem(name)
        self.combo_preset.addItem("Custom")
        self.combo_preset.setCurrentIndex(max(0, self.combo_preset.findText(SETTINGS["eq_preset"])))
        self.combo_preset.currentTextChanged.connect(self.on_preset)
        btn_flat = LiquidGlassButton("Reset Flat")
        btn_flat.clicked.connect(lambda: self.combo_preset.setCurrentText("Flat"))
        prh.addWidget(self.combo_preset)
        prh.addWidget(btn_flat)
        top_card.add_row("EQ Preset", "Instant sonic curves tailored for Phonk, Bass, Vocal & Rock", pr_wrap)
        v.addWidget(top_card)

        deck_card = self._register_card(SettingsGlassCard("FREQUENCY BANDS (dB)"))
        dv = deck_card.body_layout()
        self.eq_deck_box = QFrame()
        self.eq_deck_box.setObjectName("eqDeckBox")
        bands = QHBoxLayout(self.eq_deck_box)
        bands.setContentsMargins(12, 14, 12, 12)
        bands.setSpacing(6)
        self.eq_sliders, self.eq_value_labels = [], []
        for i, name in enumerate(EQ_BAND_LABELS):
            col = QVBoxLayout()
            col.setSpacing(6)
            val = QLabel("0")
            val.setAlignment(Qt.AlignmentFlag.AlignHCenter)
            val.setStyleSheet("font-size: 8.6pt; font-weight: 900; background: transparent;")
            sl = QSlider(Qt.Orientation.Vertical)
            sl.setRange(-12, 12)
            sl.setMinimumHeight(165)
            sl.valueChanged.connect(lambda value, i=i: self.on_eq_slider(i, value))
            lab = QLabel(name)
            lab.setAlignment(Qt.AlignmentFlag.AlignHCenter)
            lab.setStyleSheet("font-size: 8.4pt; font-weight: 800; background: transparent; opacity: 0.78;")
            col.addWidget(val)
            col.addWidget(sl, 1, Qt.AlignmentFlag.AlignHCenter)
            col.addWidget(lab)
            bands.addLayout(col, 1)
            self.eq_sliders.append(sl)
            self.eq_value_labels.append(val)
        dv.addWidget(self.eq_deck_box)
        self._sync_sliders()

        self.eq_status_lbl = QLabel(self.win.eq_status)
        self.eq_status_lbl.setObjectName("sgRowSub")
        dv.addWidget(self.eq_status_lbl)
        v.addWidget(deck_card)

        v.addStretch(1)
        return page

    def _sync_sliders(self):
        gains = SETTINGS["eq_gains"]
        for i, sl in enumerate(self.eq_sliders):
            sl.blockSignals(True)
            sl.setValue(int(round(gains[i])))
            sl.blockSignals(False)
            self.eq_value_labels[i].setText(f"{int(round(gains[i])):+d}" if int(round(gains[i])) else "0")

    def set_eq_status(self, text: str):
        self.eq_status_lbl.setText(text)

    def on_eq_toggled(self, checked):
        SETTINGS["eq_on"] = bool(checked)
        save_settings()
        self.win.request_eq_apply(100)

    def on_preset(self, text):
        if text not in EQ_PRESETS:
            return
        SETTINGS["eq_gains"] = list(EQ_PRESETS[text])
        SETTINGS["eq_preset"] = text
        save_settings()
        self._sync_sliders()
        if not SETTINGS["eq_on"] and text != "Flat":
            self.sw_eq.setChecked(True)
        else:
            self.win.request_eq_apply()

    def on_eq_slider(self, i, value):
        SETTINGS["eq_gains"][i] = int(value)
        self.eq_value_labels[i].setText(f"{value:+d}" if value else "0")
        name = next((n for n, g in EQ_PRESETS.items() if g == SETTINGS["eq_gains"]), "Custom")
        SETTINGS["eq_preset"] = name
        self.combo_preset.blockSignals(True)
        self.combo_preset.setCurrentText(name)
        self.combo_preset.blockSignals(False)
        save_settings()
        if not SETTINGS["eq_on"]:
            self.sw_eq.setChecked(True)
        else:
            self.win.request_eq_apply()

    # ---------- Dolby Atmos Spatial Section ----------
    def _tab_atmos(self):
        page, v = self._scroll_page()

        hero = self._register_card(SettingsGlassCard("DOLBY ATMOS SPATIAL ENGINE"))
        self.sw_atmos = LiquidToggleSwitch(SETTINGS.get("atmos_on", False))
        self.sw_atmos.toggled.connect(self._on_atmos_toggled)
        hero.add_row(
            "Dolby Atmos Spatial Audio",
            "Process 48 kHz 3D stereo expansion, binaural HRTF & overhead reflections live",
            self.sw_atmos,
            add_divider=False,
        )
        self.atmos_status_lbl = QLabel(
            "Active · 48 kHz Spatial Audio" if SETTINGS.get("atmos_on") else "Bypassed · Standard Stereo"
        )
        self.atmos_status_lbl.setObjectName("sgRowSub")
        hero.body_layout().addWidget(self.atmos_status_lbl)
        v.addWidget(hero)

        prof_card = self._register_card(SettingsGlassCard("SPATIAL ACOUSTIC PROFILE"))
        self.combo_atmos_profile = GlassComboBox()
        for key, title, _desc in ATMOS_PROFILES:
            self.combo_atmos_profile.addItem(title, key)
        self.combo_atmos_profile.setCurrentIndex(
            max(0, self.combo_atmos_profile.findData(SETTINGS.get("atmos_profile", "music")))
        )
        self.combo_atmos_profile.currentIndexChanged.connect(self._on_atmos_profile_changed)
        prof_card.add_row("Acoustic Stage", "Choose Music 3D, Binaural Headphones, Cinema Dome, or Arena Hall", self.combo_atmos_profile, add_divider=False)

        self.atmos_desc_lbl = QLabel(next((d for k, _, d in ATMOS_PROFILES if k == SETTINGS.get("atmos_profile", "music")), ""))
        self.atmos_desc_lbl.setObjectName("sgRowSub")
        self.atmos_desc_lbl.setWordWrap(True)
        prof_card.body_layout().addWidget(self.atmos_desc_lbl)
        v.addWidget(prof_card)

        tune = self._register_card(SettingsGlassCard("3D SOUNDSTAGE TUNING"))
        w_row = QWidget()
        wh = QHBoxLayout(w_row)
        wh.setContentsMargins(0, 0, 0, 0)
        wh.setSpacing(10)
        self.sl_atmos_width = QSlider(Qt.Orientation.Horizontal)
        self.sl_atmos_width.setMinimumWidth(160)
        self.sl_atmos_width.setRange(100, 180)
        self.sl_atmos_width.setValue(int(round(float(SETTINGS.get("atmos_width", 1.35)) * 100)))
        self.lbl_atmos_width = QLabel(f"{self.sl_atmos_width.value()}%")
        self.lbl_atmos_width.setFixedWidth(48)
        self.lbl_atmos_width.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.sl_atmos_width.valueChanged.connect(self._on_atmos_width)
        wh.addWidget(self.sl_atmos_width, 1)
        wh.addWidget(self.lbl_atmos_width)
        tune.add_row("Soundstage Width", "Widen left/right spatial panorama beyond speaker boundaries", w_row, add_divider=False)

        e_row = QWidget()
        eh = QHBoxLayout(e_row)
        eh.setContentsMargins(0, 0, 0, 0)
        eh.setSpacing(10)
        self.sl_atmos_elev = QSlider(Qt.Orientation.Horizontal)
        self.sl_atmos_elev.setMinimumWidth(160)
        self.sl_atmos_elev.setRange(0, 100)
        self.sl_atmos_elev.setValue(int(round(float(SETTINGS.get("atmos_elevation", 0.60)) * 100)))
        self.lbl_atmos_elev = QLabel(f"{self.sl_atmos_elev.value()}%")
        self.lbl_atmos_elev.setFixedWidth(48)
        self.lbl_atmos_elev.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.sl_atmos_elev.valueChanged.connect(self._on_atmos_elev)
        eh.addWidget(self.sl_atmos_elev, 1)
        eh.addWidget(self.lbl_atmos_elev)
        tune.add_row("3D Height & Air", "Control overhead dome reflections & high-frequency sparkle", e_row)

        self.sw_atmos_bass = LiquidToggleSwitch(SETTINGS.get("atmos_bass", True))
        self.sw_atmos_bass.toggled.connect(self._on_atmos_bass)
        tune.add_row("Psychoacoustic Deep Bass", "Generate warm low-end sub harmonics with peak-safe limiting", self.sw_atmos_bass)
        v.addWidget(tune)

        v.addStretch(1)
        return page

    def _on_atmos_toggled(self, checked: bool):
        self.win.set_atmos_enabled(bool(checked), announce=True)
        self._sync_atmos_labels()

    def _on_atmos_profile_changed(self):
        prof = self.combo_atmos_profile.currentData()
        SETTINGS["atmos_profile"] = prof
        save_settings()
        self.atmos_desc_lbl.setText(next((d for k, _, d in ATMOS_PROFILES if k == prof), ""))
        if not SETTINGS.get("atmos_on"):
            self.sw_atmos.setChecked(True)
        else:
            self.win._update_audio_badge()
            self.win.request_eq_apply(120)
        self._sync_atmos_labels()

    def _on_atmos_width(self, val: int):
        self.lbl_atmos_width.setText(f"{val}%")
        SETTINGS["atmos_width"] = round(val / 100.0, 2)
        save_settings()
        if SETTINGS.get("atmos_on"):
            self.win.request_eq_apply(450)

    def _on_atmos_elev(self, val: int):
        self.lbl_atmos_elev.setText(f"{val}%")
        SETTINGS["atmos_elevation"] = round(val / 100.0, 2)
        save_settings()
        if SETTINGS.get("atmos_on"):
            self.win.request_eq_apply(450)

    def _on_atmos_bass(self, checked: bool):
        SETTINGS["atmos_bass"] = bool(checked)
        save_settings()
        if SETTINGS.get("atmos_on"):
            self.win.request_eq_apply(150)

    def _sync_atmos_labels(self):
        if hasattr(self, "atmos_status_lbl"):
            on = bool(SETTINGS.get("atmos_on", False))
            pname = next((t for k, t, _ in ATMOS_PROFILES if k == SETTINGS.get("atmos_profile", "music")), "Music Spatial 3D")
            self.atmos_status_lbl.setText(f"Active | {pname} | 48 kHz Spatial Audio" if on else "Bypassed | Standard Stereo")

    # ---------- AI Audio Enhancement Section ----------
    def _tab_ai(self):
        page, v = self._scroll_page()

        hero = self._register_card(SettingsGlassCard("ADAPTIVE AI AUDIO MASTERING"))
        self.sw_ai_enh = LiquidToggleSwitch(SETTINGS.get("ai_enhance", False))
        self.sw_ai_enh.toggled.connect(self._on_ai_toggled)
        hero.add_row(
            "Enable AI Audio Enhancement",
            "Analyze per-track loudness & dynamics to apply adaptive studio mastering, vocal clarity & SoXR 48 kHz upscaling",
            self.sw_ai_enh,
            add_divider=False,
        )
        self.ai_status_lbl = QLabel("")
        self.ai_status_lbl.setObjectName("sgRowSub")
        hero.body_layout().addWidget(self.ai_status_lbl)
        v.addWidget(hero)

        prof_card = self._register_card(SettingsGlassCard("AI MASTERING PROFILE"))
        self.combo_ai_profile = GlassComboBox()
        for key, title, _desc in AI_ENHANCE_PROFILES:
            self.combo_ai_profile.addItem(title, key)
        self.combo_ai_profile.setCurrentIndex(
            max(0, self.combo_ai_profile.findData(SETTINGS.get("ai_profile", "studio")))
        )
        self.combo_ai_profile.currentIndexChanged.connect(self._on_ai_profile_changed)
        prof_card.add_row("Enhancement Profile", "Choose Studio Master, Vocal Clarity, Deep Punch, or Hi-Res Upscale", self.combo_ai_profile, add_divider=False)

        self.ai_desc_lbl = QLabel(next((d for k, _, d in AI_ENHANCE_PROFILES if k == SETTINGS.get("ai_profile", "studio")), ""))
        self.ai_desc_lbl.setObjectName("sgRowSub")
        self.ai_desc_lbl.setWordWrap(True)
        prof_card.body_layout().addWidget(self.ai_desc_lbl)

        s_row = QWidget()
        sh = QHBoxLayout(s_row)
        sh.setContentsMargins(0, 0, 0, 0)
        sh.setSpacing(10)
        self.sl_ai_strength = QSlider(Qt.Orientation.Horizontal)
        self.sl_ai_strength.setMinimumWidth(160)
        self.sl_ai_strength.setRange(25, 100)
        self.sl_ai_strength.setValue(int(round(float(SETTINGS.get("ai_strength", 0.72)) * 100)))
        self.lbl_ai_strength = QLabel(f"{self.sl_ai_strength.value()}%")
        self.lbl_ai_strength.setFixedWidth(48)
        self.lbl_ai_strength.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.sl_ai_strength.valueChanged.connect(self._on_ai_strength)
        sh.addWidget(self.sl_ai_strength, 1)
        sh.addWidget(self.lbl_ai_strength)
        prof_card.add_row("AI Processing Intensity", "Control dynamic harmonic boost & frequency shaping depth", s_row)
        v.addWidget(prof_card)

        self._sync_ai_labels()
        v.addStretch(1)
        return page

    def _on_ai_toggled(self, checked: bool):
        self.win.set_ai_enhance_enabled(bool(checked), announce=True)
        self._sync_ai_labels()

    def _on_ai_profile_changed(self):
        prof = self.combo_ai_profile.currentData()
        SETTINGS["ai_profile"] = prof
        save_settings()
        self.ai_desc_lbl.setText(next((d for k, _, d in AI_ENHANCE_PROFILES if k == prof), ""))
        if not SETTINGS.get("ai_enhance"):
            self.sw_ai_enh.setChecked(True)
        else:
            self.win._style_ai_pill()
            self.win._update_audio_badge()
            self.win.request_eq_apply(120)
        self._sync_ai_labels()

    def _on_ai_strength(self, val: int):
        self.lbl_ai_strength.setText(f"{val}%")
        SETTINGS["ai_strength"] = round(val / 100.0, 2)
        save_settings()
        if SETTINGS.get("ai_enhance"):
            self.win.request_eq_apply(400)

    def _sync_ai_labels(self):
        if hasattr(self, "ai_status_lbl"):
            on = bool(SETTINGS.get("ai_enhance", False))
            pname = next((t for k, t, _ in AI_ENHANCE_PROFILES if k == SETTINGS.get("ai_profile", "studio")), "AI Studio Master")
            self.ai_status_lbl.setText(f"Active | {pname} | 48 kHz SoXR Mastering" if on else "Off | Bit-perfect original output")

    # ---------- Layout & Audio Section ----------
    def _tab_layout(self):
        page, v = self._scroll_page()

        audio_card = self._register_card(SettingsGlassCard("DOWNLOAD & AUDIO FORMAT"))
        self.combo_dl_fmt = GlassComboBox()
        for lbl, key, _ext, _q in DL_FORMATS:
            self.combo_dl_fmt.addItem(lbl, key)
        self.combo_dl_fmt.setCurrentIndex(max(0, self.combo_dl_fmt.findData(SETTINGS.get("dl_format", "mp3_320"))))
        self.combo_dl_fmt.currentIndexChanged.connect(self._on_dl_fmt_changed)
        audio_card.add_row("Default Download Format", "Codec & bitrate used when saving tracks for offline play", self.combo_dl_fmt, add_divider=False)
        v.addWidget(audio_card)

        card = self._register_card(SettingsGlassCard("WORKSPACE PANELS"))
        self.layout_checks = {}
        for idx, (key, label, sub) in enumerate(self.LAYOUT_ITEMS):
            checked = self.win.sidebar_container.is_open() if key == "show_sidebar" else bool(SETTINGS[key])
            sw = LiquidToggleSwitch(checked)
            sw.toggled.connect(lambda c, k=key: self.set_layout(k, c))
            card.add_row(label, sub, sw, add_divider=(idx > 0))
            self.layout_checks[key] = sw

        foot = QHBoxLayout()
        btn_all = LiquidGlassButton("Show Everything")
        btn_all.clicked.connect(self.show_everything)
        foot.addStretch(1)
        foot.addWidget(btn_all)
        card.body_layout().addLayout(foot)
        v.addWidget(card)

        v.addStretch(1)
        return page

    def _on_dl_fmt_changed(self):
        fmt = self.combo_dl_fmt.currentData()
        self.set_setting("dl_format", fmt)
        if hasattr(self.win, "page_home") and hasattr(self.win.page_home, "sync_dl_format"):
            self.win.page_home.sync_dl_format(fmt)

    def set_layout(self, key, checked):
        SETTINGS[key] = bool(checked)
        save_settings()
        if key == "show_visualizer" and hasattr(self, "sw_viz_show"):
            self.sw_viz_show.blockSignals(True)
            self.sw_viz_show.setChecked(bool(checked))
            self.sw_viz_show.blockSignals(False)
        if key in self.layout_checks and self.layout_checks[key].isChecked() != bool(checked):
            self.layout_checks[key].blockSignals(True)
            self.layout_checks[key].setChecked(bool(checked))
            self.layout_checks[key].blockSignals(False)
        self.win.apply_layout_settings()

    def show_everything(self):
        for key, _, _ in self.LAYOUT_ITEMS:
            self.layout_checks[key].setChecked(True)

    # ---------- Updates & Auto-Update Section ----------
    def _tab_updates(self):
        page, v = self._scroll_page()

        hero = self._register_card(SettingsGlassCard("OXYGENMUSIC SOFTWARE UPDATE"))
        hero.add_row(
            f"Installed Version: v{APP_VERSION}",
            f"Source: github.com/{GITHUB_REPO}",
            None,
            add_divider=True,
        )
        ver_row = QWidget()
        vh = QHBoxLayout(ver_row)
        vh.setContentsMargins(0, 2, 0, 2)
        vh.setSpacing(10)
        self.upd_btn_check = GlassCapsuleButton("Check for Updates", variant="glass", height=34)
        self.upd_btn_check.clicked.connect(lambda: self.win.check_for_updates(manual=True))
        self.upd_btn_install = GlassCapsuleButton("Download & Install", variant="accent", height=34)
        self.upd_btn_install.clicked.connect(lambda: self.win.download_and_install_update())
        self.upd_btn_restart = GlassCapsuleButton("Restart App", variant="pearl", height=34)
        self.upd_btn_restart.clicked.connect(self.win.restart_application)
        self.upd_btn_restart.hide()
        vh.addWidget(self.upd_btn_check)
        vh.addWidget(self.upd_btn_install)
        vh.addWidget(self.upd_btn_restart)
        vh.addStretch(1)
        hero.layout().addWidget(ver_row)
        self.upd_status_lbl = QLabel("Click Check for Updates to fetch the latest release.")
        self.upd_status_lbl.setObjectName("sgRowSub")
        self.upd_status_lbl.setWordWrap(True)
        hero.body_layout().addWidget(self.upd_status_lbl)

        self.upd_prog = QProgressBar()
        self.upd_prog.setRange(0, 100)
        self.upd_prog.setValue(0)
        self.upd_prog.setTextVisible(False)
        self.upd_prog.setFixedHeight(8)
        self.upd_prog.setStyleSheet(
            f"QProgressBar {{ background: rgba(255,255,255,0.14); border: none; border-radius: 4px; }} "
            f"QProgressBar::chunk {{ background: {accent_hex()}; border-radius: 4px; }}"
        )
        self.upd_prog.hide()
        hero.body_layout().addWidget(self.upd_prog)

        self.upd_notes = QTextEdit()
        self.upd_notes.setReadOnly(True)
        self.upd_notes.setMaximumHeight(130)
        self.upd_notes.setStyleSheet("border-radius: 16px; font-size: 9pt; padding: 8px;")
        self.upd_notes.hide()
        hero.body_layout().addWidget(self.upd_notes)
        v.addWidget(hero)

        auto_card = self._register_card(SettingsGlassCard("AUTO-UPDATE PREFERENCES"))
        self.sw_upd_check = LiquidToggleSwitch(bool(SETTINGS.get("auto_update_check", True)))
        self.sw_upd_check.toggled.connect(lambda c: self.set_setting("auto_update_check", bool(c)))
        auto_card.add_row(
            "Auto-Check on Startup",
            "Automatically check GitHub for newer OxygenMusic versions in the background",
            self.sw_upd_check,
            add_divider=False,
        )
        self.sw_upd_dl = LiquidToggleSwitch(bool(SETTINGS.get("auto_download_update", False)))
        self.sw_upd_dl.toggled.connect(lambda c: self.set_setting("auto_download_update", bool(c)))
        auto_card.add_row(
            "Auto-Download Latest Release",
            "Automatically download & verify new packages when a newer version is released",
            self.sw_upd_dl,
        )
        v.addWidget(auto_card)

        self.sync_update_state()
        v.addStretch(1)
        return page

    def sync_update_state(self):
        if not hasattr(self, "upd_status_lbl"):
            return
        st = getattr(self.win, "_update_state", {}) or {}
        info = st.get("info") or {}
        busy = bool(st.get("busy", False))
        self.upd_btn_check.setEnabled(not busy)
        self.upd_btn_install.setEnabled(not busy)
        if st.get("status"):
            self.upd_status_lbl.setText(str(st["status"]))
        elif info:
            lv = info.get("latest_version") or APP_VERSION
            if info.get("has_update"):
                self.upd_status_lbl.setText(f"Update available: v{lv} (current v{APP_VERSION})")
            else:
                self.upd_status_lbl.setText(f"You are on the latest version (v{APP_VERSION})")
        if st.get("needs_restart"):
            lv = info.get("latest_version") or (st.get("artifact") or {}).get("version") or APP_VERSION
            self.upd_btn_install.setText(f"Installed v{lv}")
            self.upd_btn_install.setEnabled(False)
            self.upd_btn_restart.setText(f"Restart App (v{lv})")
            if hasattr(self.upd_btn_restart, "set_variant"):
                self.upd_btn_restart.set_variant("emerald")
        elif info.get("has_update"):
            lv = info.get("latest_version")
            art = st.get("artifact") or {}
            if art and str(art.get("version") or "") == str(lv or ""):
                self.upd_btn_install.setText(f"Install v{lv} Now")
            else:
                self.upd_btn_install.setText(f"Download & Install v{lv}")
        else:
            self.upd_btn_install.setText("Reinstall Latest Release")
        if info.get("notes"):
            self.upd_notes.setPlainText(str(info["notes"]))
            self.upd_notes.show()
        pct = int(st.get("progress", 0) or 0)
        if busy or pct > 0:
            self.upd_prog.setValue(pct)
            self.upd_prog.setVisible(busy or 0 < pct < 100)
        else:
            self.upd_prog.hide()
        self.upd_btn_restart.setVisible(bool(st.get("needs_restart", False)))

    def reset_all(self):
        ask = QMessageBox.question(self, "Reset", "Reset all customization to the defaults?",
                                   QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                                   QMessageBox.StandardButton.No)
        if ask != QMessageBox.StandardButton.Yes:
            return
        keep_server = SETTINGS.get("server") or {}
        keep_auth = SETTINGS.get("auth") or {}
        SETTINGS.clear()
        SETTINGS.update(json.loads(json.dumps(DEFAULT_SETTINGS)))
        SETTINGS["server"] = keep_server
        SETTINGS["auth"] = keep_auth
        save_settings()
        self.win.apply_everything()
        self.accept()

# -------------------------------------------------------------------------
# BROWSING UI (Feishin-style): cover loading, album grid, track table, detail + browse pages
# -------------------------------------------------------------------------
class ApiWorker(QThread):
    """Runs one blocking server call off the UI thread."""
    ok = pyqtSignal(object)
    failed = pyqtSignal(str)

    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def run(self):
        try:
            result = self.fn()
        except ServerError as e:
            self.failed.emit(str(e))
            return
        except Exception as e:
            self.failed.emit(f"{e.__class__.__name__}: {e}")
            return
        self.ok.emit(result)          # outside the try: a bug in a UI callback must never be reported as a server error

class _CoverSignals(QObject):
    done = pyqtSignal(str, object)

class _CoverTask(QRunnable):
    def __init__(self, key, url, size, signals):
        super().__init__()
        self.key, self.url, self.size, self.signals = key, url, size, signals

    def run(self):
        img = None
        try:
            u = str(self.url or "")
            if u.startswith("local://"):
                lp = u[8:]
                COVER_DIR.mkdir(parents=True, exist_ok=True)
                fp = COVER_DIR / (hashlib.sha1(f"loc|{lp}".encode("utf-8")).hexdigest() + ".img")
                qi = None
                if fp.exists() and fp.stat().st_size > 100:
                    qi = QImage.fromData(fp.read_bytes())
                if qi is None or qi.isNull():
                    qi = _read_local_cover_image(lp)
                    if qi is not None and not qi.isNull():
                        qi.save(str(fp), "JPEG", 90)
                if qi is not None and not qi.isNull():
                    qi = _trim_qimage_bars(qi)
                    big = qi.scaled(self.size, self.size, Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                                    Qt.TransformationMode.SmoothTransformation)
                    img = big.copy(max(0, (big.width() - self.size) // 2), max(0, (big.height() - self.size) // 2),
                                   self.size, self.size)
            else:
                COVER_DIR.mkdir(parents=True, exist_ok=True)
                ck_hash = hashlib.sha1((f"sq2|{self.key}" if ("ytimg" in u or "ggpht" in u) else self.key).encode("utf-8")).hexdigest()
                fp = COVER_DIR / (ck_hash + ".img")
                if fp.exists() and fp.stat().st_size > 100:
                    data = fp.read_bytes()
                else:
                    r = requests.get(u, timeout=12)
                    data = r.content if r.status_code == 200 else b""
                    if data:
                        fp.write_bytes(data)
                qi = QImage.fromData(data) if data else QImage()
                if not qi.isNull():
                    qi = _trim_qimage_bars(qi)
                    big = qi.scaled(self.size, self.size, Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                                    Qt.TransformationMode.SmoothTransformation)
                    img = big.copy(max(0, (big.width() - self.size) // 2), max(0, (big.height() - self.size) // 2),
                                   self.size, self.size)
        except Exception:
            img = None
        try:
            self.signals.done.emit(self.key, img)
        except RuntimeError:
            pass

class CoverLoader(QObject):
    """Downloads cover art in a small thread pool, caches it on disk and in memory."""
    def __init__(self):
        super().__init__()
        self.pool = QThreadPool()
        self.pool.setMaxThreadCount(6)
        self.signals = _CoverSignals()
        self.signals.done.connect(self._on_done)
        self.cache, self.waiting = {}, {}

    def request(self, key, url, size, callback):
        if key in self.cache:
            callback(self.cache[key])
            return
        if key in self.waiting:
            self.waiting[key].append(callback)
            return
        self.waiting[key] = [callback]
        self.pool.start(_CoverTask(key, url, size, self.signals))

    def _on_done(self, key, img):
        pm = QPixmap.fromImage(img) if img is not None else None
        if pm is not None:
            self.cache[key] = pm
            while len(self.cache) > 700:
                self.cache.pop(next(iter(self.cache)))
        for cb in self.waiting.pop(key, []):
            try:
                cb(pm)
            except RuntimeError:        # the widget / item was already deleted
                pass

def paint_cover_placeholder(p: QPainter, rect: QRectF):
    t = m3_tokens()
    g = QLinearGradient(rect.topLeft(), rect.bottomRight())
    g.setColorAt(0.0, t["primary_container"])
    g.setColorAt(0.55, t["tertiary_container"])
    g.setColorAt(1.0, t["surface_container_highest"])
    p.fillRect(rect, QBrush(g))
    glow = QRadialGradient(QPointF(rect.center().x() - rect.width() * 0.18, rect.center().y() - rect.height() * 0.2), rect.width() * 0.72)
    hc = QColor(t["primary"])
    hc.setAlpha(44)
    glow.setColorAt(0.0, hc)
    glow.setColorAt(1.0, QColor(hc.red(), hc.green(), hc.blue(), 0))
    p.fillRect(rect, QBrush(glow))
    draw_sf_icon(p, "note", rect.center(), max(16.0, rect.width() * 0.28), _with_alpha(t["on_primary_container"], 220))

def _trim_qimage_bars(qi: QImage) -> QImage:
    """Strip solid-color YouTube pillarbox/letterbox padding around square album covers on QImage."""
    if qi is None or qi.isNull() or qi.width() < 120 or qi.height() < 120:
        return qi
    try:
        img = qi.convertToFormat(QImage.Format.Format_RGB888)
        w, h = img.width(), img.height()
        bpl = img.bytesPerLine()
        buf = img.bits()
        buf.setsize(h * bpl)
        arr = np.frombuffer(buf, dtype=np.uint8).reshape((h, bpl))[:, :w * 3].reshape((h, w, 3)).astype(np.int16)

        def scan_strip(axis_is_col: bool, from_start: bool) -> int:
            n = w if axis_is_col else h
            limit = int(n * 0.34)
            edge_line = arr[:, 0, :] if (axis_is_col and from_start) else (
                arr[:, w - 1, :] if axis_is_col else (arr[0, :, :] if from_start else arr[h - 1, :, :])
            )
            ref = np.median(edge_line, axis=0)
            mid_lo, mid_hi = int(len(edge_line) * 0.15), int(len(edge_line) * 0.85)
            if float(np.max(np.std(edge_line[mid_lo:mid_hi], axis=0))) > 12.0:
                return 0
            cut = 0
            step = 1 if from_start else -1
            idx = 0 if from_start else n - 1
            for _ in range(limit):
                line = arr[mid_lo:mid_hi, idx, :] if axis_is_col else arr[idx, mid_lo:mid_hi, :]
                max_d = float(np.max(np.abs(line - ref)))
                mean_d = float(np.mean(np.abs(line - ref)))
                if max_d <= 26.0 and mean_d <= 10.0:
                    cut += 1
                    idx += step
                else:
                    break
            return cut

        l_cut = scan_strip(True, True)
        r_cut = scan_strip(True, False)
        t_cut = scan_strip(False, True)
        b_cut = scan_strip(False, False)
        if l_cut + r_cut < int(w * 0.06):
            l_cut = r_cut = 0
        if t_cut + b_cut < int(h * 0.06):
            t_cut = b_cut = 0
        nw, nh = w - l_cut - r_cut, h - t_cut - b_cut
        if (l_cut or r_cut or t_cut or b_cut) and nw >= int(w * 0.36) and nh >= int(h * 0.36) and nw >= 96 and nh >= 96:
            return qi.copy(l_cut, t_cut, nw, nh)
    except Exception:
        pass
    return qi


def trim_cover_bars(pm: QPixmap) -> QPixmap:
    """Strip solid-color YouTube pillarbox/letterbox padding around square album covers."""
    if pm is None or pm.isNull() or pm.width() < 120 or pm.height() < 120:
        return pm
    trimmed = _trim_qimage_bars(pm.toImage())
    if trimmed is not None and not trimmed.isNull() and (trimmed.width() != pm.width() or trimmed.height() != pm.height()):
        return QPixmap.fromImage(trimmed)
    return pm


def rounded_pixmap(pm, size: int, radius: float, circle: bool = False) -> QPixmap:
    out = QPixmap(size, size)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    path = QPainterPath()
    if circle:
        path.addEllipse(QRectF(0, 0, size, size))
    else:
        path.addRoundedRect(QRectF(0, 0, size, size), radius, radius)
    p.setClipPath(path)
    if pm is not None and not pm.isNull():
        scaled = pm.scaled(size, size, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
        sx = max(0, (scaled.width() - size) // 2)
        sy = max(0, (scaled.height() - size) // 2)
        p.drawPixmap(QRect(0, 0, size, size), scaled, QRect(sx, sy, size, size))
    else:
        paint_cover_placeholder(p, QRectF(0, 0, size, size))
    p.end()
    return out


def rounded_pixmap_fit(pm, max_w: int, max_h: int, radius: float = 28.0) -> QPixmap:
    """Render artwork at its natural aspect ratio with soft ambient shadow & thick Liquid Glass bevel rim."""
    max_w = max(80, int(max_w))
    max_h = max(80, int(max_h))
    if pm is None or pm.isNull():
        side = min(max_w, max_h)
        return rounded_pixmap(None, side, radius)
    pad_x, pad_top, pad_bot = 10, 4, 14
    scaled = pm.scaled(
        max(60, max_w - pad_x * 2),
        max(60, max_h - pad_top - pad_bot),
        Qt.AspectRatioMode.KeepAspectRatio,
        Qt.TransformationMode.SmoothTransformation,
    )
    w, h = max(1, scaled.width()), max(1, scaled.height())
    out = QPixmap(w + pad_x * 2, h + pad_top + pad_bot)
    out.fill(Qt.GlobalColor.transparent)
    p = QPainter(out)
    p.setRenderHint(QPainter.RenderHint.Antialiasing)
    p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    r = QRectF(pad_x, pad_top, w, h)
    # Feathered ambient drop shadow directly beneath the cover
    p.setPen(Qt.PenStyle.NoPen)
    for dy, spread, alpha in ((10.0, 5.0, 26), (6.0, 2.5, 42), (3.0, 0.8, 54)):
        p.setBrush(QColor(0, 0, 0, alpha))
        p.drawRoundedRect(r.adjusted(-spread, dy - spread * 0.4, spread, dy + spread), radius + spread * 0.6, radius + spread * 0.6)
    path = QPainterPath()
    path.addRoundedRect(r, radius, radius)
    p.setClipPath(path)
    p.drawPixmap(r.toRect(), scaled)
    p.setClipping(False)
    # Delicate optical Liquid Glass rim around cover artwork
    draw_glass_bevel_rim(p, r, radius, is_dark=True, width=1.25, alpha_mul=0.72, chromatic=0.65)
    p.end()
    return out

def card_cover_rect(r: QRectF) -> QRectF:
    inner = r.adjusted(8, 8, -8, -8)
    return QRectF(inner.left(), inner.top(), inner.width(), inner.width())

def play_circle_rect(cover: QRectF) -> QRectF:
    return QRectF(cover.right() - 54, cover.bottom() - 54, 44, 44)

def card_subtitle(entry: dict, kind: str) -> str:
    if kind == "album":
        bits = [entry.get("artist") or ""]
        if entry.get("year"):
            bits.append(str(entry["year"]))
        return "  •  ".join(b for b in bits if b)
    if kind == "artist":
        n = entry.get("albums") or 0
        return f"{n} album{'s' if n != 1 else ''}" if n else "Artist"
    if kind == "playlist":
        n = entry.get("songs") or 0
        return f"{n} song{'s' if n != 1 else ''}" if n else "Playlist"
    if kind == "liked":
        return "Your favourite songs"
    return ""

def fmt_duration(sec: int) -> str:
    sec = int(sec or 0)
    return f"{sec // 60}:{sec % 60:02d}"

class SmoothWheelMixin:
    """Mouse-wheel scrolling that glides (eased) instead of jumping a notch at a time, with containment."""
    _contain_scroll = False

    def wheelEvent(self, event):
        bar = self.verticalScrollBar()
        horiz = False
        if (bar is None or bar.maximum() <= 0) and hasattr(self, "horizontalScrollBar"):
            hbar = self.horizontalScrollBar()
            if hbar is not None and hbar.maximum() > 0:
                bar = hbar
                horiz = True
        if SETTINGS.get("glass_fx", "full") == "off" or bar is None or bar.maximum() <= 0:
            super().wheelEvent(event)
            return
        if not event.pixelDelta().isNull():
            super().wheelEvent(event)
            if self._contain_scroll:
                event.accept()
            return
        step = (event.angleDelta().x() or event.angleDelta().y()) if horiz else event.angleDelta().y()
        if step == 0:
            super().wheelEvent(event)
            return
        anim = getattr(self, "_sw_anim", None)
        if anim is None or anim.targetObject() is not bar:
            anim = QPropertyAnimation(bar, b"value", self)
            anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            anim.setDuration(230)
            self._sw_anim = anim
        running = anim.state() == QPropertyAnimation.State.Running
        base = anim.endValue() if running else bar.value()
        target = int(max(bar.minimum(), min(bar.maximum(), base - step * 1.05)))
        if target == bar.value() and not running:
            if self._contain_scroll:
                event.accept()
            else:
                super().wheelEvent(event)
            return
        anim.stop()
        anim.setStartValue(bar.value())
        anim.setEndValue(target)
        anim.start()
        event.accept()


class SmoothScrollArea(SmoothWheelMixin, QScrollArea):
    pass


class _CarouselNavPill(QAbstractButton):
    """Material 3 Expressive floating circular ‹ / › button for horizontal carousels."""
    def __init__(self, direction: int, parent=None):
        super().__init__(parent)
        self._dir = -1 if direction < 0 else 1
        self._alpha = 0.0
        self.setFixedSize(34, 34)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def set_fade(self, a: float):
        a = max(0.0, min(1.0, float(a)))
        if abs(a - self._alpha) > 0.008:
            self._alpha = a
            self.setVisible(self._alpha > 0.02)
            self.update()

    def paintEvent(self, event):
        if self._alpha <= 0.02:
            return
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        hov = self.underMouse()
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setOpacity(self._alpha)
        r = QRectF(1.0, 1.0, float(self.width()) - 2.0, float(self.height()) - 2.0)
        bg = tok["primary"] if hov else tok["surface_container_high"]
        fg = tok["on_primary"] if hov else tok["on_surface"]
        p.setBrush(bg)
        p.setPen(Qt.PenStyle.NoPen if hov else QPen(tok["outline_variant"], 1.1))
        p.drawEllipse(r)
        cx, cy = r.center().x(), r.center().y()
        d = self._dir
        chev = QPainterPath()
        chev.moveTo(cx - 2.4 * d, cy - 5.2)
        chev.lineTo(cx + 3.0 * d, cy)
        chev.lineTo(cx - 2.4 * d, cy + 5.2)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(fg, 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawPath(chev)


class HorizontalCarousel(QWidget):
    """Wraps a horizontal QAbstractScrollArea with mouse-wheel-to-horizontal easing, drag-to-scroll & M3 ‹ › hover pills."""
    def __init__(self, scroll_widget: QAbstractScrollArea, parent=None):
        super().__init__(parent)
        self.scroll = scroll_widget
        self._dragging = False
        self._drag_origin = QPointF()
        self._drag_start_val = 0
        self._drag_last_x = 0.0
        self._drag_vx = 0.0
        self._drag_last_ts = 0.0
        self._drag_src_btn = None
        self._hov = False
        self._fade_t = 0.0
        self._fade_goal = 0.0

        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(0)
        lay.addWidget(scroll_widget)

        self._btn_l = _CarouselNavPill(-1, self)
        self._btn_r = _CarouselNavPill(1, self)
        self._btn_l.clicked.connect(lambda: self._nudge(-1))
        self._btn_r.clicked.connect(lambda: self._nudge(1))
        self._btn_l.hide()
        self._btn_r.hide()

        self._h_anim = QPropertyAnimation(self.scroll.horizontalScrollBar(), b"value", self)
        self._h_anim.setEasingCurve(QEasingCurve.Type.OutQuart)
        self._h_anim.setDuration(320)

        self._fade_timer = QTimer(self)
        self._fade_timer.setInterval(16)
        self._fade_timer.timeout.connect(self._tick_fade)

        hbar = self.scroll.horizontalScrollBar()
        hbar.valueChanged.connect(lambda _v: self._sync_arrows())
        hbar.rangeChanged.connect(lambda _a, _b: self._sync_arrows())

        self.setMouseTracking(True)
        self._install_filters()

    def _install_filters(self):
        self.installEventFilter(self)
        self.scroll.installEventFilter(self)
        vp = self.scroll.viewport()
        if vp is not None:
            vp.installEventFilter(self)
            vp.setMouseTracking(True)
        inner = self.scroll.widget() if isinstance(self.scroll, QScrollArea) else None
        if inner is not None:
            inner.installEventFilter(self)
            for ch in inner.findChildren(QWidget):
                ch.installEventFilter(self)

    def restyle(self):
        self._btn_l.update()
        self._btn_r.update()

    def _tick_fade(self):
        diff = self._fade_goal - self._fade_t
        self._fade_t += diff * 0.25
        if abs(diff) < 0.02:
            self._fade_t = self._fade_goal
            self._fade_timer.stop()
        self._sync_arrows()

    def _sync_arrows(self):
        hbar = self.scroll.horizontalScrollBar()
        val, mx = hbar.value(), hbar.maximum()
        a = self._fade_t
        self._btn_l.set_fade(a if (mx > 4 and val > 2) else 0.0)
        self._btn_r.set_fade(a if (mx > 4 and val < mx - 2) else 0.0)
        self._btn_l.raise_()
        self._btn_r.raise_()

    def _nudge(self, direction: int):
        hbar = self.scroll.horizontalScrollBar()
        if hbar.maximum() <= 0:
            return
        step = max(220, int(self.width() * 0.72))
        running = self._h_anim.state() == QPropertyAnimation.State.Running
        base = self._h_anim.endValue() if running else hbar.value()
        tgt = int(max(hbar.minimum(), min(hbar.maximum(), base + direction * step)))
        self._h_anim.stop()
        self._h_anim.setStartValue(hbar.value())
        self._h_anim.setEndValue(tgt)
        self._h_anim.start()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        w, h = self.width(), self.height()
        cy = max(6, (h - 40) // 2 - 17)
        self._btn_l.move(6, cy)
        self._btn_r.move(max(8, w - 40), cy)
        self._sync_arrows()

    def eventFilter(self, obj, event):
        et = event.type()
        if et not in (QEvent.Type.ChildAdded, QEvent.Type.Enter, QEvent.Type.Leave,
                      QEvent.Type.Wheel, QEvent.Type.MouseButtonPress,
                      QEvent.Type.MouseMove, QEvent.Type.MouseButtonRelease):
            return False
        if et == QEvent.Type.ChildAdded and isinstance(event.child(), QWidget):
            event.child().installEventFilter(self)
        elif et == QEvent.Type.Enter:
            if not self._hov:
                self._hov = True
                self._fade_goal = 1.0
                self._fade_timer.start()
        elif et == QEvent.Type.Leave:
            if not self.rect().contains(self.mapFromGlobal(QCursor.pos())):
                self._hov = False
                self._fade_goal = 0.0
                self._fade_timer.start()
        elif et == QEvent.Type.Wheel:
            # Never hijack plain vertical mouse wheel scrolling — let Home feed scroll smoothly up/down!
            # Scroll horizontally only on horizontal wheel/trackpad swipe OR Shift + vertical wheel.
            hbar = self.scroll.horizontalScrollBar()
            if hbar.maximum() > 0:
                shift_held = bool(event.modifiers() & Qt.KeyboardModifier.ShiftModifier)
                if not event.pixelDelta().isNull():
                    px = event.pixelDelta().x()
                    py = event.pixelDelta().y()
                    pd = px if (abs(px) > abs(py) and px != 0) else (py if shift_held else 0)
                    if pd != 0:
                        hbar.setValue(int(max(0, min(hbar.maximum(), hbar.value() - pd))))
                        event.accept()
                        return True
                else:
                    ax = event.angleDelta().x()
                    ay = event.angleDelta().y()
                    delta = ax if ax != 0 else (ay if shift_held else 0)
                    if delta != 0:
                        running = self._h_anim.state() == QPropertyAnimation.State.Running
                        base = self._h_anim.endValue() if running else hbar.value()
                        tgt = int(max(0, min(hbar.maximum(), base - delta * 1.1)))
                        if tgt != hbar.value() or running:
                            self._h_anim.stop()
                            self._h_anim.setStartValue(hbar.value())
                            self._h_anim.setEndValue(tgt)
                            self._h_anim.start()
                        event.accept()
                        return True
        elif et == QEvent.Type.MouseButtonPress and event.button() == Qt.MouseButton.LeftButton:
            if obj not in (self._btn_l, self._btn_r):
                hbar = self.scroll.horizontalScrollBar()
                if hbar.maximum() > 0:
                    self._dragging = False
                    self._drag_origin = event.globalPosition()
                    self._drag_last_x = self._drag_origin.x()
                    self._drag_last_ts = time.monotonic()
                    self._drag_vx = 0.0
                    self._drag_start_val = hbar.value()
                    self._drag_src_btn = obj if isinstance(obj, QAbstractButton) else None
        elif et == QEvent.Type.MouseMove and (event.buttons() & Qt.MouseButton.LeftButton):
            hbar = self.scroll.horizontalScrollBar()
            if hbar.maximum() > 0 and self._drag_origin != QPointF():
                gx = event.globalPosition().x()
                dx = gx - self._drag_origin.x()
                dy = event.globalPosition().y() - self._drag_origin.y()
                if not self._dragging and abs(dx) >= 7.0 and abs(dx) >= abs(dy) * 0.9:
                    self._dragging = True
                    self._h_anim.stop()
                    if self._drag_src_btn is not None:
                        self._drag_src_btn.setDown(False)
                if self._dragging:
                    now = time.monotonic()
                    dt = max(0.004, now - self._drag_last_ts)
                    self._drag_vx = (gx - self._drag_last_x) / dt
                    self._drag_last_x = gx
                    self._drag_last_ts = now
                    hbar.setValue(int(max(0, min(hbar.maximum(), self._drag_start_val - dx))))
                    return True
        elif et == QEvent.Type.MouseButtonRelease and event.button() == Qt.MouseButton.LeftButton:
            was_drag = self._dragging
            self._dragging = False
            self._drag_origin = QPointF()
            src_btn = self._drag_src_btn
            self._drag_src_btn = None
            if was_drag:
                if src_btn is not None:
                    src_btn.setDown(False)
                hbar = self.scroll.horizontalScrollBar()
                if abs(self._drag_vx) > 90.0 and hbar.maximum() > 0:
                    glide = max(-420.0, min(420.0, -self._drag_vx * 0.22))
                    tgt = int(max(0, min(hbar.maximum(), hbar.value() + glide)))
                    self._h_anim.stop()
                    self._h_anim.setStartValue(hbar.value())
                    self._h_anim.setEndValue(tgt)
                    self._h_anim.start()
                return True
        return super().eventFilter(obj, event)

class HoverFadeMixin:
    """Tracks which row the mouse is over and eases a 0..1 'hover amount' per row, so highlights and play
    buttons fade / grow in and out instead of snapping."""
    def _hf_init(self):
        self._hf = {}
        self._hf_target = -1
        self._hf_timer = QTimer(self)
        self._hf_timer.timeout.connect(self._hf_step)

    def hover_amount(self, row: int) -> float:
        return self._hf.get(row, 0.0)

    def set_hover_row(self, row: int):
        if row == self._hf_target:
            return
        self._hf_target = row
        if not self._hf_timer.isActive():
            self._hf_timer.start(16)

    def _hf_step(self):
        changed = False
        for r in set(self._hf) | ({self._hf_target} if self._hf_target >= 0 else set()):
            cur = self._hf.get(r, 0.0)
            goal = 1.0 if r == self._hf_target else 0.0
            nxt = cur + (goal - cur) * 0.17
            if abs(goal - nxt) < 0.015:
                nxt = goal
            changed = changed or nxt != cur
            if nxt <= 0.0:
                self._hf.pop(r, None)
            else:
                self._hf[r] = nxt
        self.viewport().update()
        if not changed:
            self._hf_timer.stop()

    def clear(self):
        self._hf.clear()
        self._hf_target = -1
        super().clear()

    def mouseMoveEvent(self, event):
        item = self.itemAt(event.position().toPoint())
        self.set_hover_row(self.row(item) if item is not None else -1)
        super().mouseMoveEvent(event)

    def leaveEvent(self, event):
        self.set_hover_row(-1)
        super().leaveEvent(event)

def delegate_hover(delegate, option, index) -> float:
    """0..1 hover amount for a row (falls back to the plain hover state)."""
    fn = getattr(delegate.parent(), "hover_amount", None)
    if callable(fn):
        return float(fn(index.row()))
    return 1.0 if (option.state & QStyle.StateFlag.State_MouseOver) else 0.0

class SmoothList(SmoothWheelMixin, QListWidget):
    _contain_scroll = True


class QueueDelegate(QStyledItemDelegate):
    """Pixel Material 3 Expressive Play Queue card rows with rounded album thumbnails, tonal active pill & eq bars."""
    def paint(self, painter, option, index):
        e = index.data(Qt.ItemDataRole.UserRole) or {}
        if not e:
            return
        lst = self.parent()
        dark = bool(SETTINGS.get("dark", True))
        t = m3_tokens(dark)
        hv = delegate_hover(self, option, index)
        playing = (e.get("qid") is not None and e.get("qid") == getattr(lst, "playing_qid", None))

        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        r = QRectF(option.rect).adjusted(2.0, 2.5, -2.0, -2.5)
        rad = 18.0

        card_p = QPainterPath()
        card_p.addRoundedRect(r, rad, rad)
        if playing:
            painter.setBrush(t["primary"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawPath(card_p)
        elif hv > 0.01:
            sc = t["surface_container_highest"]
            sc_h = t["surface_container_high"]
            c_mix = QColor(
                int(t["surface_container"].red() + (sc.red() - t["surface_container"].red()) * hv),
                int(t["surface_container"].green() + (sc.green() - t["surface_container"].green()) * hv),
                int(t["surface_container"].blue() + (sc.blue() - t["surface_container"].blue()) * hv),
            )
            painter.setBrush(c_mix)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawPath(card_p)
        else:
            painter.setBrush(t["surface_container"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawPath(card_p)

        art_sz = 40.0
        art_r = QRectF(r.left() + 8.0, r.center().y() - art_sz * 0.5, art_sz, art_sz)
        cov_key = e.get("local_cover") or e.get("cover") or e.get("thumb") or ""
        pm = lst.cover_pixmap(cov_key) if hasattr(lst, "cover_pixmap") else None

        clip = QPainterPath()
        clip.addRoundedRect(art_r, 11.0, 11.0)
        painter.save()
        painter.setClipPath(clip)
        if isinstance(pm, QPixmap) and not pm.isNull():
            painter.drawPixmap(art_r.toRect(), pm)
        else:
            paint_cover_placeholder(painter, art_r)

        if playing:
            painter.fillRect(art_r, _with_alpha(t["on_primary"], 165))
            bc = t["primary"]
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(bc)
            bx0 = art_r.center().x() - 6.0
            by_bot = art_r.center().y() + 6.0
            for bi, bh in enumerate((8.5, 13.0, 10.0)):
                painter.drawRoundedRect(QRectF(bx0 + bi * 4.5, by_bot - bh, 2.8, bh), 1.4, 1.4)
        elif hv > 0.05:
            painter.fillRect(art_r, QColor(8, 10, 16, int(118 * hv)))
            draw_sf_icon(painter, "play", art_r.center(), 14.5, QColor(255, 255, 255, int(245 * hv)))
        painter.restore()
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.setPen(Qt.PenStyle.NoPen)

        dur_s = int(e.get("duration") or 0)
        dur_txt = fmt_duration(dur_s) if dur_s > 0 else ""
        dur_w = 0.0
        if dur_txt:
            df = QFont(FONT_FAMILY)
            df.setPointSizeF(7.8)
            df.setWeight(QFont.Weight.Bold)
            painter.setFont(df)
            tw_d = QFontMetrics(df).horizontalAdvance(dur_txt)
            dur_w = tw_d + 8.0
            dr = QRectF(r.right() - dur_w - 8.0, r.center().y() - 10.0, dur_w, 20.0)
            painter.setPen(t["on_primary"] if playing else t["on_surface_variant"])
            painter.drawText(dr, Qt.AlignmentFlag.AlignCenter, dur_txt)

        tx = art_r.right() + 10.0
        tw = max(40.0, r.right() - (dur_w + 14.0 if dur_txt else 10.0) - tx)

        title_col = t["on_primary"] if playing else t["on_surface"]
        sub_col = _with_alpha(t["on_primary"], 212) if playing else t["on_surface_variant"]

        tf = QFont(FONT_FAMILY)
        tf.setPointSizeF(9.7)
        tf.setWeight(QFont.Weight.Black if playing else QFont.Weight.ExtraBold)
        painter.setFont(tf)
        painter.setPen(title_col)
        t_el = QFontMetrics(tf).elidedText(str(e.get("title") or "Track"), Qt.TextElideMode.ElideRight, int(tw))
        painter.drawText(QRectF(tx, r.center().y() - 19.0, tw, 19.0),
                         Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, t_el)

        sf = QFont(FONT_FAMILY)
        sf.setPointSizeF(8.2)
        sf.setWeight(QFont.Weight.DemiBold)
        painter.setFont(sf)
        painter.setPen(sub_col)
        art_str = str(e.get("artist") or "Artist")
        s_el = QFontMetrics(sf).elidedText(art_str, Qt.TextElideMode.ElideRight, int(tw))
        painter.drawText(QRectF(tx, r.center().y() + 1.0, tw, 17.0),
                         Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, s_el)

        painter.restore()

    def sizeHint(self, option, index):
        return QSize(max(180, option.rect.width()), 58)


class QueueList(HoverFadeMixin, SmoothList):
    """Material 3 Play Queue list with rounded thumbnails, hover card lift, and single-click artwork play."""
    play_index_requested = pyqtSignal(int)

    def __init__(self, request_cover=None, parent=None):
        super().__init__(parent)
        self.request_cover = request_cover
        self._hf_init()
        self.playing_qid = None
        self._pm_cache: dict[str, QPixmap] = {}
        self._pending_cov: set[str] = set()
        self.setItemDelegate(QueueDelegate(self))
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.ArrowCursor)
        self.setDragDropMode(QAbstractItemView.DragDropMode.InternalMove)
        self.setDefaultDropAction(Qt.DropAction.MoveAction)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setStyleSheet("QListWidget { background: transparent; border: none; outline: none; }"
                           "QListWidget::item { background: transparent; border: none; }")

    def cover_pixmap(self, cov_key: str) -> QPixmap | None:
        if not cov_key:
            return None
        if cov_key in self._pm_cache:
            return self._pm_cache[cov_key]
        if not cov_key.startswith(("http://", "https://", "local://")) and os.path.exists(cov_key):
            raw = QPixmap(cov_key)
            if not raw.isNull():
                pm = rounded_pixmap(raw, 88, 22.0)
                self._pm_cache[cov_key] = pm
                return pm
        return None

    def _on_cov_loaded(self, cov_key: str, pm):
        self._pending_cov.discard(cov_key)
        if pm is not None and not pm.isNull():
            self._pm_cache[cov_key] = rounded_pixmap(trim_cover_bars(pm), 88, 22.0)
            while len(self._pm_cache) > 220:
                self._pm_cache.pop(next(iter(self._pm_cache)))
            self.viewport().update()

    def set_queue_items(self, queue: list[dict], playing_qid=None):
        self.playing_qid = playing_qid
        self.blockSignals(True)
        self.clear()
        for e in (queue or []):
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, e)
            it.setSizeHint(QSize(0, 58))
            self.addItem(it)
            cov = str(e.get("local_cover") or e.get("cover") or e.get("thumb") or "").strip()
            is_local_img = bool(cov) and not cov.startswith(("http://", "https://", "local://")) and os.path.exists(cov)
            if (cov and not is_local_img
                    and cov not in self._pm_cache and cov not in self._pending_cov
                    and callable(self.request_cover)):
                self._pending_cov.add(cov)
                self.request_cover(cov, 120, lambda pm, k=cov: self._on_cov_loaded(k, pm))
        self.blockSignals(False)
        self.viewport().update()

    def mouseMoveEvent(self, event):
        pos = event.position().toPoint()
        item = self.itemAt(pos)
        row = self.row(item) if item is not None else -1
        self.set_hover_row(row)
        if item is not None:
            vr = QRectF(self.visualItemRect(item)).adjusted(2.0, 2.5, -2.0, -2.5)
            art_r = QRectF(vr.left() + 8.0, vr.center().y() - 20.0, 40.0, 40.0)
            self.setCursor(Qt.CursorShape.PointingHandCursor if art_r.contains(event.position()) else Qt.CursorShape.ArrowCursor)
        else:
            self.setCursor(Qt.CursorShape.ArrowCursor)
        super().mouseMoveEvent(event)

    def leaveEvent(self, event):
        self.setCursor(Qt.CursorShape.ArrowCursor)
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            it = self.itemAt(event.position().toPoint())
            if it is not None:
                vr = QRectF(self.visualItemRect(it)).adjusted(2.0, 2.5, -2.0, -2.5)
                art_r = QRectF(vr.left() + 8.0, vr.center().y() - 20.0, 40.0, 40.0)
                if art_r.contains(event.position()):
                    self.play_index_requested.emit(self.row(it))
                    event.accept()
                    return
        super().mousePressEvent(event)

class CardDelegate(QStyledItemDelegate):
    def paint(self, painter, option, index):
        entry = index.data(Qt.ItemDataRole.UserRole) or {}
        kind = index.data(Qt.ItemDataRole.UserRole + 1) or "album"
        pm = index.data(Qt.ItemDataRole.UserRole + 2)
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        card_r = QRectF(option.rect).adjusted(2.0, 2.0, -2.0, -2.0)
        t = delegate_hover(self, option, index)

        # 100% Opaque Pixel Material 3 tonal surface container card (#2B2520 -> #362E28 on hover, zero glass/borders)
        card_path = QPainterPath()
        card_path.addRoundedRect(card_r, 20.0, 20.0)
        painter.setPen(Qt.PenStyle.NoPen)
        base_sc = tok["surface_container_high"]
        hov_sc = tok["surface_container_highest"]
        c_mix = QColor(
            int(base_sc.red() + (hov_sc.red() - base_sc.red()) * t),
            int(base_sc.green() + (hov_sc.green() - base_sc.green()) * t),
            int(base_sc.blue() + (hov_sc.blue() - base_sc.blue()) * t),
        )
        painter.setBrush(c_mix)
        painter.drawPath(card_path)

        cover = card_cover_rect(QRectF(option.rect))
        clip = QPainterPath()
        if kind == "artist":
            clip.addEllipse(cover)
        else:
            clip.addRoundedRect(cover, 18.0, 18.0)
        painter.setClipPath(clip)
        if isinstance(pm, QPixmap) and not pm.isNull():
            painter.drawPixmap(cover.toRect(), pm)
        elif entry.get("kind") == "liked" or entry.get("id") == "liked":
            lg = QLinearGradient(cover.topLeft(), cover.bottomRight())
            lg.setColorAt(0.0, QColor("#4518dc"))
            lg.setColorAt(0.55, QColor("#7b5cff"))
            lg.setColorAt(1.0, QColor("#9ed8ff"))
            painter.fillRect(cover, QBrush(lg))
            cx, cy = cover.center().x(), cover.center().y() + 2.0
            s = max(0.85, cover.width() / 68.0)
            hp = QPainterPath()
            hp.moveTo(cx, cy + 7.5 * s)
            hp.cubicTo(cx - 12.0 * s, cy - 0.5 * s, cx - 10.5 * s, cy - 10.5 * s, cx - 3.8 * s, cy - 10.5 * s)
            hp.cubicTo(cx - 1.2 * s, cy - 10.5 * s, cx, cy - 8.2 * s, cx, cy - 6.6 * s)
            hp.cubicTo(cx, cy - 8.2 * s, cx + 1.2 * s, cy - 10.5 * s, cx + 3.8 * s, cy - 10.5 * s)
            hp.cubicTo(cx + 10.5 * s, cy - 10.5 * s, cx + 12.0 * s, cy - 0.5 * s, cx, cy + 7.5 * s)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(255, 255, 255, 245))
            painter.drawPath(hp)
        else:
            if kind == "artist":
                nm = str(entry.get("name") or "?").strip()
                ini = "".join(w[0].upper() for w in nm.split()[:2] if w)[:2] or "♪"
                mg = QLinearGradient(cover.topLeft(), cover.bottomRight())
                mg.setColorAt(0.0, accent(185))
                mg.setColorAt(1.0, QColor(24, 28, 42, 235) if dark else QColor(145, 162, 198, 220))
                painter.fillRect(cover, QBrush(mg))
                mf = QFont(FONT_FAMILY)
                mf.setPointSizeF(max(18.0, cover.width() * 0.24))
                mf.setWeight(QFont.Weight.Black)
                painter.setFont(mf)
                painter.setPen(QColor(255, 255, 255, 238))
                painter.drawText(cover, Qt.AlignmentFlag.AlignCenter, ini)
            else:
                paint_cover_placeholder(painter, cover)
        if t > 0.01:
            painter.fillRect(cover, QColor(0, 0, 0, int(95 * t)))
        painter.setClipping(False)

        if t > 0.01:                                   # Expressive Pixel Material 3 Squircle Play FAB rises smoothly
            circle = play_circle_rect(cover)
            k = 0.64 + 0.36 * t
            cx, cy = circle.center().x(), circle.center().y() + (1.0 - t) * 8.0
            fab_s = 40.0 * k
            fab_r = QRectF(cx - fab_s * 0.5, cy - fab_s * 0.5, fab_s, fab_s)
            fab_rad = 14.0 * k
            painter.setOpacity(min(1.0, t * 1.2))
            painter.setPen(QPen(_with_alpha(tok["primary_container"], 180), 1.0))
            painter.setBrush(tok["primary"])
            painter.drawRoundedRect(fab_r, fab_rad, fab_rad)
            tri = QPainterPath()
            tri.moveTo(cx - 4.6 * k, cy - 7.4 * k)
            tri.lineTo(cx + 8.2 * k, cy)
            tri.lineTo(cx - 4.6 * k, cy + 7.4 * k)
            tri.closeSubpath()
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["on_primary"])
            painter.drawPath(tri)
            painter.setOpacity(1.0)

        if kind == "artist":
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.setPen(Qt.PenStyle.NoPen)

        fg = tok["on_surface"]
        sub = tok["on_surface_variant"]
        f1 = QFont(FONT_FAMILY)
        f1.setPointSizeF(10.0)
        f1.setWeight(QFont.Weight.ExtraBold)
        f2 = QFont(FONT_FAMILY)
        f2.setPointSizeF(8.5)
        f2.setWeight(QFont.Weight.Bold)
        left = Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value
        title = entry.get("name") or entry.get("title") or ""
        painter.setFont(f1)
        painter.setPen(fg)
        painter.drawText(QRectF(cover.left(), cover.bottom() + 8, cover.width(), 20), left,
                         QFontMetrics(f1).elidedText(title, Qt.TextElideMode.ElideRight, int(cover.width())))
        painter.setFont(f2)
        painter.setPen(sub)
        painter.drawText(QRectF(cover.left(), cover.bottom() + 28, cover.width(), 16), left,
                         QFontMetrics(f2).elidedText(card_subtitle(entry, kind), Qt.TextElideMode.ElideRight, int(cover.width())))
        painter.restore()

class MediaGrid(SmoothWheelMixin, HoverFadeMixin, QListWidget):
    """Cover cards (albums / artists / playlists). Grid, or a single scrolling strip for the Home rows."""
    open_requested = pyqtSignal(dict, str)
    play_requested = pyqtSignal(dict, str)
    context_requested = pyqtSignal(dict, str, object)
    near_end = pyqtSignal()

    def __init__(self, request_cover, strip=False, card=172, parent=None):
        super().__init__(parent)
        self.request_cover = request_cover
        self._hf_init()
        self.strip = strip
        self.cell = QSize(card + 16, card + 16 + 46)
        self.setViewMode(QListView.ViewMode.IconMode)
        self.setResizeMode(QListView.ResizeMode.Adjust)
        self.setMovement(QListView.Movement.Static)
        self.setUniformItemSizes(True)
        self.setSpacing(0)
        self.setGridSize(self.cell)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setMouseTracking(True)
        self.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setHorizontalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setItemDelegate(CardDelegate(self))
        self.setStyleSheet("QListWidget { background: transparent; border: none; outline: none; }"
                           "QListWidget::item { background: transparent; }")
        if strip:
            self.setWrapping(False)
            self.setFlow(QListView.Flow.LeftToRight)
            self.setFixedHeight(self.cell.height() + 6)
            self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
            self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        else:
            self.verticalScrollBar().valueChanged.connect(self._maybe_end)

    def _maybe_end(self, _=None):
        sb = self.verticalScrollBar()
        if sb.maximum() > 0 and sb.value() >= sb.maximum() - 320:
            self.near_end.emit()

    def fills_viewport(self) -> bool:
        return self.verticalScrollBar().maximum() > 0

    def add_entries(self, entries, kind):
        for e in entries:
            item = QListWidgetItem()
            item.setSizeHint(self.cell)
            item.setData(Qt.ItemDataRole.UserRole, e)
            item.setData(Qt.ItemDataRole.UserRole + 1, e.get("kind") or kind)
            self.addItem(item)
            cov = e.get("cover") or e.get("local_cover")
            if cov:
                if isinstance(cov, str) and os.path.exists(cov):
                    pm = QPixmap(cov)
                    if not pm.isNull():
                        self._set_pm(item, pm)
                        continue
                self.request_cover(cov, 300, lambda pm, it=item: self._set_pm(it, pm))

    def set_entries(self, entries, kind="album"):
        self.clear()
        self.add_entries(entries or [], kind)
        self.setVisible(bool(entries))

    def sync_grid_height(self, min_h: int = 230):
        if self.strip:
            return
        cnt = self.count()
        if cnt <= 0:
            self.setFixedHeight(min_h)
            return
        w = max(220, self.viewport().width() or self.width() or 700)
        cols = max(1, w // max(1, self.cell.width()))
        rows = (cnt + cols - 1) // cols
        self.setFixedHeight(max(min_h, rows * self.cell.height() + 18))

    def _set_pm(self, item, pm):
        if pm is None:
            return
        try:
            item.setData(Qt.ItemDataRole.UserRole + 2, pm)
            self.viewport().update()
        except RuntimeError:
            pass

    def _hit(self, pos):
        item = self.itemAt(pos)
        if not item:
            return None, None, False
        entry = item.data(Qt.ItemDataRole.UserRole) or {}
        kind = item.data(Qt.ItemDataRole.UserRole + 1) or "album"
        cover = card_cover_rect(QRectF(self.visualItemRect(item)))
        return entry, kind, play_circle_rect(cover).contains(QPointF(pos))

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            entry, kind, on_play = self._hit(event.position().toPoint())
            if entry:
                (self.play_requested if on_play else self.open_requested).emit(entry, kind)
        event.accept()

    def contextMenuEvent(self, event):
        entry, kind, _ = self._hit(event.pos())
        if entry:
            self.context_requested.emit(entry, kind, event.globalPos())

class TrackTable(SmoothWheelMixin, QTableWidget):
    play_row = pyqtSignal(int)
    context_requested = pyqtSignal(list, object)

    def __init__(self, parent=None, autosize=False):
        super().__init__(0, 5, parent)
        self.autosize = autosize
        self.songs = []
        self.playing_id = None
        self.setHorizontalHeaderLabels(["#", "Title", "Artist", "Album", "Time"])
        self.verticalHeader().setVisible(False)
        self.verticalHeader().setDefaultSectionSize(46)
        self.setShowGrid(False)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        hh = self.horizontalHeader()
        hh.setHighlightSections(False)
        hh.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
        for c in (1, 2, 3):
            hh.setSectionResizeMode(c, QHeaderView.ResizeMode.Stretch)
        hh.setSectionResizeMode(4, QHeaderView.ResizeMode.Fixed)
        self.setColumnWidth(0, 48)
        self.setColumnWidth(4, 72)
        if autosize:
            self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.cellDoubleClicked.connect(lambda r, c: self.play_row.emit(r))
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.customContextMenuRequested.connect(self._ctx)
        self.restyle()

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        ov = tok["outline_variant"]
        line = f"rgba({ov.red()}, {ov.green()}, {ov.blue()}, 96)"
        sc_h = tok["surface_container_high"]
        hover = f"rgba({sc_h.red()}, {sc_h.green()}, {sc_h.blue()}, {155 if dark else 190})"
        pc = tok["primary_container"]
        sel_bg = f"rgba({pc.red()}, {pc.green()}, {pc.blue()}, {pc.alpha()})"
        hdr_c = tok["on_surface_variant"].name()
        self.setStyleSheet(f"""
            QTableWidget {{ background: transparent; border: none; outline: none; }}
            QTableWidget::item {{ padding: 4px 10px; border: none; border-radius: 14px; }}
            QTableWidget::item:hover {{ background: {hover}; }}
            QTableWidget::item:selected {{ background: {sel_bg}; color: {tok['on_primary_container'].name()}; }}
            QHeaderView {{ background: transparent; border: none; }}
            QHeaderView::section {{ background: transparent; border: none; border-bottom: 1.5px solid {line};
                                    padding: 8px 10px; color: {hdr_c}; font-size: 8.5pt; font-weight: 800; text-align: left; }}
            QTableCornerButton::section {{ background: transparent; border: none; }}
        """)

    def set_songs(self, songs):
        self.songs = list(songs)
        self.setRowCount(len(self.songs))
        for r, s in enumerate(self.songs):
            vals = [str(s.get("track") or r + 1), s["title"], s.get("artist", ""), s.get("album", ""), fmt_duration(s.get("duration"))]
            for c, v in enumerate(vals):
                it = QTableWidgetItem(v)
                if c in (0, 4):
                    it.setTextAlignment(Qt.AlignmentFlag.AlignRight.value | Qt.AlignmentFlag.AlignVCenter.value)
                self.setItem(r, c, it)
        if self.autosize:
            self.setFixedHeight(max(36, self.horizontalHeader().height()) + 46 * len(self.songs) + 8)
        self.mark_playing(self.playing_id)

    def selected_songs(self):
        rows = sorted({i.row() for i in self.selectedIndexes()})
        return [self.songs[r] for r in rows if r < len(self.songs)]

    def mark_playing(self, song_id):
        self.playing_id = song_id
        for r, s in enumerate(self.songs):
            it = self.item(r, 1)
            if it is None:
                continue
            on = song_id is not None and s["id"] == song_id
            f = it.font()
            f.setBold(on)
            it.setFont(f)
            it.setForeground(accent_light()) if on else it.setData(Qt.ItemDataRole.ForegroundRole, None)

    def _ctx(self, pos):
        row = self.rowAt(pos.y())
        if row < 0:
            return
        if not self.item(row, 0).isSelected():
            self.clearSelection()
            self.selectRow(row)
        self.context_requested.emit(self.selected_songs(), self.viewport().mapToGlobal(pos))

class ClickableLabel(QLabel):
    clicked = pyqtSignal()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.clicked.emit()

class QueueButton(QAbstractButton):
    """List-with-play icon; lit while the queue drawer is open."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(30, 30)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("Play queue  (Ctrl+J)")
        self.lit = False

    def set_lit(self, lit: bool):
        self.lit = lit
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        dark = bool(SETTINGS.get("dark", True))
        hov = self.underMouse()
        if self.lit or hov:
            tok = m3_tokens(dark)
            orb = QRectF(1.0, 1.0, float(self.width()) - 2.0, float(self.height()) - 2.0)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
            painter.drawEllipse(orb)
        tok = m3_tokens(dark)
        idle = tok["on_surface_variant"]
        col = tok["primary"] if (self.lit or hov) else idle
        painter.setPen(QPen(col, 1.8, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        for k, y in enumerate((9.5, 15.0, 20.5)):
            painter.drawLine(QPointF(7.0, y), QPointF(17.0 if k < 2 else 13.0, y))
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(col)
        tri = QPainterPath()
        tri.moveTo(18.5, 17.0)
        tri.lineTo(24.0, 20.5)
        tri.lineTo(18.5, 24.0)
        tri.closeSubpath()
        painter.drawPath(tri)

class FadeStack(QStackedWidget):
    """Page stack with silky iOS-style slide + fade glass transitions."""
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self._anim_grp = None
        self._anim_w = None

    def _finish_anim(self):
        if self._anim_w is not None:
            try:
                self._anim_w.setGraphicsEffect(None)
                self._anim_w.move(0, 0)
            except RuntimeError:
                pass
            self._anim_w = None
        if self._anim_grp is not None:
            try:
                self._anim_grp.stop()
            except Exception:
                pass
            self._anim_grp = None

    def _slide_fade_in(self, direction: int = 1):
        self._finish_anim()
        w = self.currentWidget()
        if w is None or SETTINGS.get("glass_fx", "full") == "off":
            return
        eff = QGraphicsOpacityEffect(w)
        eff.setOpacity(0.0)
        w.setGraphicsEffect(eff)

        from PyQt6.QtCore import QParallelAnimationGroup
        grp = QParallelAnimationGroup(self)
        fade = QPropertyAnimation(eff, b"opacity", grp)
        fade.setDuration(300)
        fade.setStartValue(0.0)
        fade.setEndValue(1.0)
        fade.setEasingCurve(QEasingCurve.Type.OutQuart)
        grp.addAnimation(fade)

        slide = QPropertyAnimation(w, b"pos", grp)
        slide.setDuration(320)
        dx = 26 * (1 if direction >= 0 else -1)
        slide.setStartValue(QPoint(dx, 0))
        slide.setEndValue(QPoint(0, 0))
        slide.setEasingCurve(QEasingCurve.Type.OutQuart)
        grp.addAnimation(slide)

        def done(w=w):
            try:
                w.setGraphicsEffect(None)
                w.move(0, 0)
            except RuntimeError:
                pass
            if self._anim_w is w:
                self._anim_w = None
                self._anim_grp = None

        grp.finished.connect(done)
        self._anim_grp, self._anim_w = grp, w
        grp.start()

    def setCurrentIndex(self, i):
        old_i = self.currentIndex()
        changed = i != old_i
        super().setCurrentIndex(i)
        if changed:
            self._slide_fade_in(1 if i > old_i else -1)

    def setCurrentWidget(self, w):
        old_i = self.currentIndex()
        changed = w is not self.currentWidget()
        super().setCurrentWidget(w)
        if changed:
            self._slide_fade_in(1 if self.currentIndex() > old_i else -1)

def page_title_label(text: str) -> QLabel:
    lbl = QLabel(text)
    lbl.setStyleSheet("font-size: 23pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;")
    return lbl

def section_label(text: str) -> QLabel:
    lbl = QLabel(text)
    lbl.setStyleSheet("font-size: 13.5pt; font-weight: 900; letter-spacing: -0.3px; margin-top: 10px; background: transparent;")
    return lbl

SCROLL_QSS = (
    "QScrollArea { background: transparent; border: none; }"
    "QScrollArea > QWidget > QWidget { background: transparent; }"
    "QScrollBar:vertical { background: transparent; width: 5px; margin: 12px 2px 12px 0; }"
    "QScrollBar::handle:vertical { background: rgba(242, 184, 114, 0.35); border-radius: 2px; min-height: 28px; }"
    "QScrollBar::handle:vertical:hover { background: rgba(242, 184, 114, 0.75); }"
    "QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical, QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical { height: 0; background: none; border: none; }"
    "QScrollBar:horizontal { background: transparent; height: 5px; margin: 0 12px 2px 12px; }"
    "QScrollBar::handle:horizontal { background: rgba(242, 184, 114, 0.35); border-radius: 2px; min-width: 28px; }"
    "QScrollBar::handle:horizontal:hover { background: rgba(242, 184, 114, 0.75); }"
    "QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal, QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal { width: 0; background: none; border: none; }"
)

class BrowsePage(QWidget):
    """Title row (+ optional sort / filter) and a card grid."""
    def __init__(self, win, title, sort_options=None, filterable=False):
        super().__init__()
        v = QVBoxLayout(self)
        v.setContentsMargins(28, 6, 28, 0)
        v.setSpacing(8)
        row = QHBoxLayout()
        row.addWidget(page_title_label(title))
        row.addStretch(1)
        self.sort_combo = None
        self.filter_edit = None
        if sort_options:
            self.sort_combo = GlassComboBox()
            for label, key in sort_options:
                self.sort_combo.addItem(label, key)
            row.addWidget(self.sort_combo)
        if filterable:
            self.filter_edit = QLineEdit()
            self.filter_edit.setPlaceholderText("Filter…")
            self.filter_edit.setFixedWidth(220)
            row.addWidget(self.filter_edit)
        v.addLayout(row)
        self.status = QLabel("")
        self.status.setStyleSheet(f"color: {m3_tokens(bool(SETTINGS.get('dark', True)))['on_surface_variant'].name()}; font-weight: 800; background: transparent;")
        v.addWidget(self.status)
        self.grid = MediaGrid(win.request_cover)
        v.addWidget(self.grid, 1)

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        if self.sort_combo is not None and hasattr(self.sort_combo, "restyle"):
            self.sort_combo.restyle()
        self.status.setStyleSheet(
            f"color: {tok['on_surface_variant'].name()}; font-weight: 800; background: transparent;"
        )
        self.grid.setStyleSheet("QListWidget { background: transparent; border: none; outline: none; }"
                                "QListWidget::item { background: transparent; }" + m3_scrollbar_qss(dark))

class HomeHeroCard(QFrame):
    """Spatial welcome banner for Home with dynamic accent bloom and thick Liquid Glass bevel."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.radius = 28.0
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        outer = QRectF(self.rect())
        r = outer.adjusted(1.0, 1.0, -1.0, -1.0)
        path = QPainterPath()
        path.addRoundedRect(r, self.radius, self.radius)
        dark = bool(SETTINGS.get("dark", True))
        painter.save()
        painter.setClipPath(path)
        g = QLinearGradient(r.topLeft(), r.bottomRight())
        if dark:
            g.setColorAt(0.0, accent(112))
            g.setColorAt(0.55, QColor(36, 26, 44, 132))
            g.setColorAt(1.0, QColor(18, 22, 34, 152))
        else:
            g.setColorAt(0.0, accent_light(80))
            g.setColorAt(0.6, QColor(255, 255, 255, 208))
            g.setColorAt(1.0, QColor(236, 242, 254, 198))
        painter.fillRect(r, QBrush(g))
        rg = QRadialGradient(QPointF(r.left() + r.width() * 0.18, r.top() + r.height() * 0.25), r.width() * 0.55)
        rg.setColorAt(0.0, accent_light(74 if dark else 48))
        rg.setColorAt(1.0, accent(0))
        painter.fillRect(r, QBrush(rg))
        painter.restore()
        draw_liquid_glass_lens_fx(painter, outer, self.radius, is_dark=dark, fx=glass_fx_for(self), hover=1.0 if self.underMouse() else 0.0)
        draw_glass_bevel_rim(painter, outer, self.radius, is_dark=dark, width=2.2, fx=glass_fx_for(self), chromatic=1.15)


def _backdrop_refraction_uv(widget: QWidget, bd) -> tuple | None:
    """Compute widget's normalized UV rect inside a sibling AmbientBackdrop without Qt hierarchy warnings."""
    win = widget.window() if hasattr(widget, "window") else None
    if win is None or bd is None or bd.window() is not win:
        return None
    pt = (widget.mapTo(win, QPoint(0, 0)) - bd.mapTo(win, QPoint(0, 0))) if win.isAncestorOf(widget) else QPoint(0, 0)
    bw, bh = float(bd.width()), float(bd.height())
    u0 = max(0.0, min(0.98, pt.x() / bw))
    v0 = max(0.0, min(0.98, pt.y() / bh))
    uw = max(0.02, min(1.0 - u0, float(widget.width()) / bw))
    vh = max(0.02, min(1.0 - v0, float(widget.height()) / bh))
    return pt, (u0, v0, uw, vh)


class LiquidGlassToolbar(QFrame):
    """Curved refracted Liquid Glass search & control capsule bar."""
    def __init__(self, radius: float = 29.0, parent=None):
        super().__init__(parent)
        self.radius = float(radius)
        self._glass_cache = None
        self._glass_key = None
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def restyle(self):
        self._glass_key = None
        self.update()

    def paintEvent(self, event):
        w, h = self.width(), self.height()
        if w <= 2 or h <= 2:
            return
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        rad = min(self.radius, (min(float(w), float(h)) - 2.0) * 0.49)
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = QRectF(1.0, 1.0, float(w) - 2.0, float(h) - 2.0)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_high"])
        p.drawRoundedRect(r, rad, rad)


def _paint_glass_combo(combo: QComboBox, p: QPainter, hv: float):
    w, h = float(combo.width()), float(combo.height())
    r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
    rad = r.height() * 0.5
    dark = bool(SETTINGS.get("dark", True))

    bg = QLinearGradient(r.topLeft(), r.bottomLeft())
    if dark:
        bg.setColorAt(0.0, QColor(255, 255, 255, int(28 + 24 * hv)))
        bg.setColorAt(1.0, QColor(255, 255, 255, int(14 + 18 * hv)))
    else:
        bg.setColorAt(0.0, QColor(255, 255, 255, int(195 + 45 * hv)))
        bg.setColorAt(1.0, QColor(232, 239, 252, int(170 + 40 * hv)))
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(bg)
    p.drawRoundedRect(r, rad, rad)

    fx = glass_fx_for(combo)
    draw_liquid_glass_lens_fx(p, r, rad, is_dark=dark, fx=fx, hover=hv)
    draw_glass_bevel_rim(p, r, rad, is_dark=dark, width=1.45, alpha_mul=0.70 + 0.30 * hv, fx=fx, chromatic=1.0)

    fg = QColor(246, 250, 255, 245) if dark else QColor(17, 22, 34, 242)
    f = QFont(FONT_FAMILY, 9, QFont.Weight.Black)
    p.setFont(f)
    p.setPen(fg)
    txt = QFontMetrics(f).elidedText(combo.currentText(), Qt.TextElideMode.ElideRight, max(12, int(w - 42)))
    p.drawText(QRectF(15.0, 0.0, max(10.0, w - 42.0), h), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, txt)

    cx, cy = w - 18.0, h * 0.5
    p.setPen(QPen(fg, 2.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
    p.drawLine(QPointF(cx - 4.2, cy - 2.0), QPointF(cx, cy + 2.4))
    p.drawLine(QPointF(cx, cy + 2.4), QPointF(cx + 4.2, cy - 2.0))


def _style_glass_combo_popup(combo: QComboBox):
    dark = bool(SETTINGS.get("dark", True))
    tok = m3_tokens(dark)
    popup_bg = tok["surface_container_high"].name()
    popup_fg = tok["on_surface"].name()
    sel_bg = tok["primary"].name()
    sel_fg = tok["on_primary"].name()
    bd = tok["outline_variant"].name()
    combo.setStyleSheet(
        f"QComboBox, QFontComboBox {{ background: transparent; border: none; }} "
        f"QComboBox QAbstractItemView, QFontComboBox QAbstractItemView {{ background: {popup_bg}; color: {popup_fg}; "
        f"selection-background-color: {sel_bg}; selection-color: {sel_fg}; "
        f"border: 1.2px solid {bd}; border-radius: 16px; padding: 6px; font-weight: 800; outline: none; }}"
    )
    combo.update()


class GlassComboBox(QComboBox):
    """Curved iOS 27 Liquid Glass dropdown capsule with vector chevron (no clipped native arrow)."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setEditable(False)
        self._hv = 0.0
        self._goal = 0.0
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.25
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def restyle(self):
        _style_glass_combo_popup(self)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        _paint_glass_combo(self, p, self._hv)


class GlassFontComboBox(QFontComboBox):
    """Curved iOS 27 Liquid Glass font dropdown matching GlassComboBox optics."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setEditable(False)
        self._hv = 0.0
        self._goal = 0.0
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.25
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def restyle(self):
        _style_glass_combo_popup(self)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        _paint_glass_combo(self, p, self._hv)


class GlassCapsuleButton(QAbstractButton):
    """True QPainter-curved iOS 27 Liquid Glass pill button (no muddy QSS corner clamping or fade)."""
    def __init__(self, text: str = "", variant: str = "accent", height: int = 38, parent=None):
        super().__init__(parent)
        self._label = text
        self.variant = variant
        self._h = int(height)
        self._hv = 0.0
        self._goal = 0.0
        self.setFixedHeight(self._h)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.25
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def setText(self, text: str):
        self._label = text
        self.updateGeometry()
        self.update()

    def text(self) -> str:
        return self._label

    def set_variant(self, variant: str):
        self.variant = variant
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def sizeHint(self) -> QSize:
        f = QFont(FONT_FAMILY, 9, QFont.Weight.Black)
        tw = QFontMetrics(f).horizontalAdvance(self._label)
        return QSize(max(82, tw + 34), self._h)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = r.height() * 0.5
        dark = bool(SETTINGS.get("dark", True))
        hv = self._hv

        bg = QLinearGradient(r.topLeft(), r.bottomRight())
        tok = m3_tokens(dark)
        pen_u = Qt.PenStyle.NoPen
        if self.variant == "accent":
            pcol = tok["primary"]
            c0 = pcol.lighter(106) if hv > 0.05 else pcol
            bg.setColorAt(0.0, c0)
            bg.setColorAt(1.0, c0)
            fg = tok["on_primary"]
        elif self.variant == "pearl":
            c_p = tok["on_surface"]
            bg.setColorAt(0.0, c_p)
            bg.setColorAt(1.0, c_p)
            fg = tok["surface"]
        elif self.variant == "emerald":
            rc = tok["ready_bg"]
            bg.setColorAt(0.0, rc.lighter(108) if hv > 0.05 else rc)
            bg.setColorAt(1.0, rc)
            fg = tok["ready_fg"]
        else:
            sc_use = QColor(
                int(tok["surface_container_high"].red() + (tok["surface_container_highest"].red() - tok["surface_container_high"].red()) * hv),
                int(tok["surface_container_high"].green() + (tok["surface_container_highest"].green() - tok["surface_container_high"].green()) * hv),
                int(tok["surface_container_high"].blue() + (tok["surface_container_highest"].blue() - tok["surface_container_high"].blue()) * hv),
            )
            bg.setColorAt(0.0, sc_use)
            bg.setColorAt(1.0, sc_use)
            fg = tok["on_surface"]

        p.setPen(pen_u)
        p.setBrush(bg)
        p.drawRoundedRect(r, rad, rad)

        p.setFont(QFont(FONT_FAMILY, 9, QFont.Weight.Black))
        p.setPen(fg)
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, self._label)


class MixCard(QAbstractButton):
    """ColorOS 17 Frosted Liquid Glass Mix / Playlist card with live cached album artwork."""
    triggered = pyqtSignal(str, str, str, bool)  # query, source, label, auto_play

    def __init__(self, title: str, subtitle: str, query: str, badge: str, c1: str, c2: str,
                 accent_badge: str = "#38bdf8", source: str = "official", tag: str = "",
                 request_cover=None, art_url: str = ""):
        super().__init__()
        self.title = title
        self.subtitle = subtitle
        self.query = query
        self.badge = badge
        self.tag = tag or (badge[-2:].strip() if badge else "♪")
        self.source = source
        self.accent_badge = QColor(accent_badge)
        self.pm = None
        self._art_cache = None
        self._art_cache_key = None
        self._hv = 0.0
        self._hv_goal = 0.0
        self._pr = 0.0
        self._pr_goal = 0.0
        self._hv_timer = QTimer(self)
        self._hv_timer.timeout.connect(self._hv_step)
        self.setFixedSize(156, 202)
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        if request_cover and art_url:
            request_cover(art_url, 320, self._got)

    def _got(self, pm):
        if pm is None or pm.isNull():
            return
        try:
            self.pm = pm
            self.update()
        except RuntimeError:
            pass

    def _hv_step(self):
        nxt = self._hv + (self._hv_goal - self._hv) * 0.16
        self._hv = self._hv_goal if abs(self._hv_goal - nxt) < 0.015 else nxt
        pnxt = self._pr + (self._pr_goal - self._pr) * 0.22
        self._pr = self._pr_goal if abs(self._pr_goal - pnxt) < 0.015 else pnxt
        self.update()
        if self._hv == self._hv_goal and self._pr == self._pr_goal:
            self._hv_timer.stop()

    def enterEvent(self, event):
        self._hv_goal = 1.0
        self._hv_timer.start(16)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hv_goal = 0.0
        self._pr_goal = 0.0
        self._hv_timer.start(16)
        super().leaveEvent(event)

    def _play_rect(self) -> QRectF:
        return QRectF(self.width() - 56, 98, 40, 40)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._pr_goal = 1.0
            self._hv_timer.start(16)
            on_play = self._play_rect().contains(event.position())
            self.triggered.emit(self.query, self.source, self.title, bool(on_play))

    def mouseReleaseEvent(self, event):
        self._pr_goal = 0.0
        self._hv_timer.start(16)
        super().mouseReleaseEvent(event)

    def paintEvent(self, event):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        hv = self._hv
        pr = self._pr
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)

        p.save()
        lift_y = -3.0 * hv + 1.5 * pr
        p.translate(0.0, lift_y)

        card_r = QRectF(1.0, 4.0, self.width() - 2.0, self.height() - 6.0)
        card_path = QPainterPath()
        card_path.addRoundedRect(card_r, 20.0, 20.0)
        base_sc = tok["surface_container_high"]
        hov_sc = tok["surface_container_highest"]
        card_bg = QColor(
            int(base_sc.red() + (hov_sc.red() - base_sc.red()) * hv),
            int(base_sc.green() + (hov_sc.green() - base_sc.green()) * hv),
            int(base_sc.blue() + (hov_sc.blue() - base_sc.blue()) * hv),
        )
        p.setBrush(card_bg)
        p.setPen(Qt.PenStyle.NoPen)
        p.drawPath(card_path)

        art_r = QRectF(10, 13, self.width() - 20, self.width() - 20)
        art_path = QPainterPath()
        art_path.addRoundedRect(art_r, 18.0, 18.0)
        p.save()
        p.setClipPath(art_path)

        if self.pm is not None and not self.pm.isNull():
            aw, ah = int(art_r.width()), int(art_r.height())
            ck = (self.pm.cacheKey(), aw, ah)
            if self._art_cache_key != ck or self._art_cache is None:
                scaled = self.pm.scaled(aw, ah, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                sx = max(0, (scaled.width() - aw) // 2)
                sy = max(0, (scaled.height() - ah) // 2)
                self._art_cache = scaled.copy(sx, sy, aw, ah)
                self._art_cache_key = ck
            p.drawPixmap(art_r.toRect(), self._art_cache)
        else:
            paint_cover_placeholder(p, art_r)

        # Bottom glass scrim for crisp badge legibility over album photography
        bar_r = QRectF(art_r.left(), art_r.bottom() - 36, art_r.width(), 36)
        fade = QLinearGradient(bar_r.topLeft(), bar_r.bottomLeft())
        fade.setColorAt(0.0, QColor(8, 10, 16, 0))
        fade.setColorAt(1.0, QColor(8, 10, 16, 215))
        p.fillRect(bar_r, QBrush(fade))

        bf = QFont(FONT_FAMILY)
        bf.setPointSizeF(9.2)
        bf.setWeight(QFont.Weight.Bold)
        p.setFont(bf)
        p.setPen(QColor(255, 255, 255, 245))
        p.drawText(QRectF(art_r.left() + 9, art_r.bottom() - 27, art_r.width() - 44, 20),
                   Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.badge or self.title)
        if self.tag:
            nf = QFont(FONT_FAMILY)
            nf.setPointSizeF(8.3)
            nf.setWeight(QFont.Weight.Black)
            p.setFont(nf)
            tag_r = QRectF(art_r.right() - 31, art_r.bottom() - 26, 24, 18)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(tok["surface_container_high"])
            p.drawRoundedRect(tag_r, 8.0, 8.0)
            p.setPen(tok["on_surface"])
            p.drawText(tag_r, Qt.AlignmentFlag.AlignCenter, self.tag)
        p.restore()

        if hv > 0.01:
            pr = self._play_rect()
            k = 0.68 + 0.32 * hv
            c = QPointF(pr.center().x(), pr.center().y() + (1.0 - hv) * 7.0)
            fab_s = 38.0 * k
            fab_r = QRectF(c.x() - fab_s * 0.5, c.y() - fab_s * 0.5, fab_s, fab_s)
            p.setOpacity(min(1.0, hv * 1.15))
            p.setPen(QPen(_with_alpha(tok["primary_container"], 175), 1.0))
            p.setBrush(tok["primary"])
            p.drawRoundedRect(fab_r, 13.0 * k, 13.0 * k)
            tri = QPainterPath()
            tri.moveTo(c.x() - 4.2 * k, c.y() - 6.8 * k)
            tri.lineTo(c.x() + 7.8 * k, c.y())
            tri.lineTo(c.x() - 4.2 * k, c.y() + 6.8 * k)
            tri.closeSubpath()
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(tok["on_primary"])
            p.drawPath(tri)
            p.setOpacity(1.0)

        tf = QFont(FONT_FAMILY)
        tf.setPointSizeF(9.8)
        tf.setWeight(QFont.Weight.ExtraBold)
        p.setFont(tf)
        p.setPen(tok["on_surface"])
        p.drawText(QRectF(12, self.width() - 3, self.width() - 24, 20),
                   Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                   QFontMetrics(tf).elidedText(self.title, Qt.TextElideMode.ElideRight, self.width() - 24))

        sf = QFont(FONT_FAMILY)
        sf.setPointSizeF(8.3)
        sf.setWeight(QFont.Weight.Bold)
        p.setFont(sf)
        p.setPen(tok["on_surface_variant"])
        p.drawText(QRectF(12, self.width() + 17, self.width() - 24, 18),
                   Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter,
                   QFontMetrics(sf).elidedText(self.subtitle, Qt.TextElideMode.ElideRight, self.width() - 24))
        p.restore()


class ArtistSpotCard(QAbstractButton):
    """Circular ColorOS 17 Liquid Glass artist/singer portrait card on Home."""
    triggered = pyqtSignal(str, str, bool)  # artist_name, source, auto_play

    def __init__(self, name: str, c1: str, c2: str, source: str = "official", role: str = "Artist",
                 request_cover=None, art_url: str = ""):
        super().__init__()
        self.name = name
        self.role = role
        self.source = source
        self.pm = None
        self._art_cache = None
        self._art_cache_key = None
        self._hv = 0.0
        self._hv_goal = 0.0
        self._pr = 0.0
        self._pr_goal = 0.0
        self._hv_timer = QTimer(self)
        self._hv_timer.timeout.connect(self._hv_step)
        self.setFixedSize(148, 186)
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        if request_cover and art_url:
            request_cover(art_url, 240, self._got)

    def _got(self, pm):
        if pm is None or pm.isNull():
            return
        try:
            self.pm = pm
            self.update()
        except RuntimeError:
            pass

    def _hv_step(self):
        nxt = self._hv + (self._hv_goal - self._hv) * 0.16
        self._hv = self._hv_goal if abs(self._hv_goal - nxt) < 0.015 else nxt
        pnxt = self._pr + (self._pr_goal - self._pr) * 0.22
        self._pr = self._pr_goal if abs(self._pr_goal - pnxt) < 0.015 else pnxt
        self.update()
        if self._hv == self._hv_goal and self._pr == self._pr_goal:
            self._hv_timer.stop()

    def enterEvent(self, event):
        self._hv_goal = 1.0
        self._hv_timer.start(16)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hv_goal = 0.0
        self._pr_goal = 0.0
        self._hv_timer.start(16)
        super().leaveEvent(event)

    def _play_rect(self) -> QRectF:
        return QRectF(self.width() - 50, 92, 36, 36)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._pr_goal = 1.0
            self._hv_timer.start(16)
            on_play = self._play_rect().contains(event.position())
            self.triggered.emit(self.name, self.source, bool(on_play))

    def mouseReleaseEvent(self, event):
        self._pr_goal = 0.0
        self._hv_timer.start(16)
        super().mouseReleaseEvent(event)

    def paintEvent(self, event):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        hv = self._hv
        pr = self._pr
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)

        p.save()
        p.translate(0.0, -3.0 * hv + 1.5 * pr)

        card_r = QRectF(1.0, 4.0, self.width() - 2.0, self.height() - 6.0)
        card_path = QPainterPath()
        card_path.addRoundedRect(card_r, 20.0, 20.0)
        base_sc = tok["surface_container_high"]
        hov_sc = tok["surface_container_highest"]
        c_mix = QColor(
            int(base_sc.red() + (hov_sc.red() - base_sc.red()) * hv),
            int(base_sc.green() + (hov_sc.green() - base_sc.green()) * hv),
            int(base_sc.blue() + (hov_sc.blue() - base_sc.blue()) * hv),
        )
        p.setBrush(c_mix)
        p.setPen(Qt.PenStyle.NoPen)
        p.drawPath(card_path)

        av_r = QRectF((self.width() - 108) / 2.0, 14.0, 108.0, 108.0)
        av_path = QPainterPath()
        av_path.addEllipse(av_r)
        p.save()
        p.setClipPath(av_path)
        if self.pm is not None and not self.pm.isNull():
            sz = int(av_r.width())
            ck = (self.pm.cacheKey(), sz)
            if self._art_cache_key != ck or self._art_cache is None:
                scaled = self.pm.scaled(sz, sz, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                sx = max(0, (scaled.width() - sz) // 2)
                sy = max(0, (scaled.height() - sz) // 2)
                self._art_cache = scaled.copy(sx, sy, sz, sz)
                self._art_cache_key = ck
            p.drawPixmap(av_r.toRect(), self._art_cache)
        else:
            # Neutral smoked Liquid Glass circular silhouette while portrait loads
            g = QLinearGradient(av_r.topLeft(), av_r.bottomRight())
            if dark:
                g.setColorAt(0.0, QColor(44, 48, 60, 230))
                g.setColorAt(1.0, QColor(20, 22, 30, 240))
            else:
                g.setColorAt(0.0, QColor(232, 236, 245))
                g.setColorAt(1.0, QColor(210, 216, 230))
            p.fillRect(av_r, QBrush(g))
            p.drawTiledPixmap(av_r, _glass_noise_pixmap())
            draw_sf_icon(p, "artists", av_r.center(), 30.0, QColor(255, 255, 255, 95) if dark else QColor(45, 50, 62, 105))
        p.restore()

        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(QColor(255, 255, 255, int(68 + 65 * hv)), 1.3))
        p.drawEllipse(av_r)

        if hv > 0.01:
            pr = self._play_rect()
            k = 0.68 + 0.32 * hv
            c = QPointF(pr.center().x(), pr.center().y() + (1.0 - hv) * 6.0)
            fab_s = 36.0 * k
            fab_r = QRectF(c.x() - fab_s * 0.5, c.y() - fab_s * 0.5, fab_s, fab_s)
            p.setOpacity(min(1.0, hv * 1.15))
            p.setPen(QPen(_with_alpha(tok["primary_container"], 175), 1.0))
            p.setBrush(tok["primary"])
            p.drawRoundedRect(fab_r, 12.5 * k, 12.5 * k)
            tri = QPainterPath()
            tri.moveTo(c.x() - 3.8 * k, c.y() - 6.2 * k)
            tri.lineTo(c.x() + 7.2 * k, c.y())
            tri.lineTo(c.x() - 3.8 * k, c.y() + 6.2 * k)
            tri.closeSubpath()
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(tok["on_primary"])
            p.drawPath(tri)
            p.setOpacity(1.0)

        tf = QFont(FONT_FAMILY)
        tf.setPointSizeF(9.8)
        tf.setWeight(QFont.Weight.ExtraBold)
        p.setFont(tf)
        p.setPen(tok["on_surface"])
        p.drawText(QRectF(10, 128, self.width() - 20, 20), Qt.AlignmentFlag.AlignCenter,
                   QFontMetrics(tf).elidedText(self.name, Qt.TextElideMode.ElideRight, self.width() - 20))

        sf = QFont(FONT_FAMILY)
        sf.setPointSizeF(8.3)
        sf.setWeight(QFont.Weight.Bold)
        p.setFont(sf)
        p.setPen(tok["on_surface_variant"])
        p.drawText(QRectF(10, 148, self.width() - 20, 18), Qt.AlignmentFlag.AlignCenter, self.role)
        p.restore()


class DreamResumeBanner(QFrame):
    """Pixel Material 3 Expressive Hero Resume / Now Playing banner with seamless right-bleed album art fade."""
    resume_clicked = pyqtSignal(dict)
    open_clicked = pyqtSignal()

    def __init__(self, win, parent=None):
        super().__init__(parent)
        self.win = win
        self.entry = {}
        self.pm = None
        self.tint = None
        self._req_token = 0
        self.setFixedHeight(172)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

        lay = QHBoxLayout(self)
        lay.setContentsMargins(26, 16, 26, 16)
        lay.setSpacing(16)

        self.art_box = QLabel()
        self.art_box.setFixedSize(108, 108)
        self.art_box.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.art_box.hide()

        left = QVBoxLayout()
        left.setSpacing(3)
        tag_row = QHBoxLayout()
        tag_row.setContentsMargins(0, 0, 0, 1)
        tag_row.setSpacing(8)
        self.tag_lbl = QLabel("CONTINUE LISTENING")
        self.badge_lbl = QLabel("")
        self.badge_lbl.hide()
        tag_row.addWidget(self.tag_lbl)
        tag_row.addWidget(self.badge_lbl)
        tag_row.addStretch(1)

        self.title_lbl = QLabel("Midnight Mirage")
        self.title_lbl.setWordWrap(False)
        self.sub_lbl = QLabel("Ready to play · Spatial Master")
        self.btn_resume = GlassCapsuleButton("▶  Resume", variant="accent", height=36)
        self.btn_resume.clicked.connect(lambda: self.resume_clicked.emit(dict(self.entry)))
        btn_row = QHBoxLayout()
        btn_row.setContentsMargins(0, 8, 0, 0)
        btn_row.setSpacing(10)
        btn_row.addWidget(self.btn_resume)
        btn_row.addStretch(1)

        left.addStretch(1)
        left.addLayout(tag_row)
        left.addWidget(self.title_lbl)
        left.addWidget(self.sub_lbl)
        left.addLayout(btn_row)
        left.addStretch(1)
        lay.addLayout(left, 3)
        lay.addStretch(2)
        self.restyle()

    def set_track(self, entry: dict | None, is_playing: bool = False, tag: str = ""):
        self.entry = dict(entry or {})
        name = self.entry.get("title") or self.entry.get("name") or "OxygenMusic Mix"
        artist = self.entry.get("artist") or "Tap Resume to start listening"
        src = str(self.entry.get("official_badge") or self.entry.get("source") or "").strip()
        self.tag_lbl.setText(tag or ("NOW PLAYING" if is_playing else ("CONTINUE LISTENING" if self.entry else "FEATURED MIX")))
        self.title_lbl.setText(name)
        sub_txt = f"{artist} · {src.upper()}" if (src and src.lower() not in artist.lower()) else artist
        self.sub_lbl.setText(sub_txt)
        self.badge_lbl.hide()
        self.btn_resume.setText("Open Player" if is_playing else ("▶  Resume" if self.entry else "▶  Play Mix"))

        self._req_token += 1
        tok = self._req_token
        cov = self.entry.get("local_cover") or self.entry.get("cover") or self.entry.get("thumb") or ""
        cur_t = getattr(self.win, "current_title", "No track loaded")
        pm_now = getattr(self.win, "now_cover_pm", None) if (cur_t and cur_t != "No track loaded" and (self.entry.get("title") or self.entry.get("name")) == cur_t) else None
        if pm_now is not None and not pm_now.isNull():
            self._on_pm(tok, pm_now)
        elif cov and isinstance(cov, str) and os.path.exists(cov):
            pm = QPixmap(cov)
            if not pm.isNull():
                self._on_pm(tok, pm)
        elif cov and hasattr(self.win, "request_cover"):
            self.win.request_cover(cov, 480, lambda p, t=tok: self._on_pm(t, p))
        else:
            self.pm = None
            self.tint = None
            self._refresh_art_box()
            self.update()

    def _refresh_art_box(self):
        if hasattr(self, "art_box") and self.art_box.isVisible():
            self.art_box.setPixmap(rounded_pixmap(self.pm, 108, 20.0))

    def _on_pm(self, tok: int, pm):
        if tok != self._req_token or pm is None or pm.isNull():
            return
        self.pm = trim_cover_bars(pm)
        try:
            self.tint = dominant_color(self.pm)
        except Exception:
            self.tint = None
        self._refresh_art_box()
        self.update()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.open_clicked.emit()
        super().mousePressEvent(event)

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        self.tag_lbl.setStyleSheet(
            f"color: {tok['primary_ink'].name()}; background: transparent; "
            f"padding: 0px; font-size: 7.8pt; font-weight: 900; letter-spacing: 1.0px;"
        )
        tc = tok["primary_container"]
        self.badge_lbl.setStyleSheet(
            f"color: {tok['on_primary_container'].name()}; "
            f"background: rgba({tc.red()}, {tc.green()}, {tc.blue()}, {tc.alpha()}); "
            f"border-radius: 10px; padding: 3px 9px; "
            f"font-size: 7.3pt; font-weight: 900; letter-spacing: 0.6px;"
        )
        self.title_lbl.setStyleSheet(
            f"color: {tok['on_surface'].name()}; font-size: 21.5pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;"
        )
        sv = tok["on_surface_variant"]
        self.sub_lbl.setStyleSheet(
            f"color: rgba({sv.red()}, {sv.green()}, {sv.blue()}, {sv.alpha()}); font-size: 9.8pt; font-weight: 800; background: transparent;"
        )
        self._refresh_art_box()
        self.btn_resume.update()
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        r = QRectF(1.0, 1.0, max(40.0, float(self.width()) - 2.0), max(40.0, float(self.height()) - 2.0))
        rad = 28.0
        path = QPainterPath()
        path.addRoundedRect(r, rad, rad)
        p.save()
        p.setClipPath(path)

        p.fillRect(r, tok["surface_container_high"])

        if self.pm is not None and not self.pm.isNull():
            art_w = max(160, int(r.width() * 0.50))
            art_h = max(40, int(r.height()))
            scaled = self.pm.scaled(art_w, art_h, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            sx = max(0, (scaled.width() - art_w) // 2)
            sy = max(0, (scaled.height() - art_h) // 2)
            art_layer = QPixmap(art_w, art_h)
            art_layer.fill(Qt.GlobalColor.transparent)
            ap = QPainter(art_layer)
            ap.setRenderHint(QPainter.RenderHint.Antialiasing)
            ap.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
            ap.drawPixmap(QRect(0, 0, art_w, art_h), scaled, QRect(sx, sy, art_w, art_h))
            ap.setCompositionMode(QPainter.CompositionMode.CompositionMode_DestinationIn)
            alpha_g = QLinearGradient(QPointF(0.0, 0.0), QPointF(float(art_w), 0.0))
            alpha_g.setColorAt(0.0, QColor(0, 0, 0, 0))
            alpha_g.setColorAt(0.28, QColor(0, 0, 0, 95))
            alpha_g.setColorAt(0.62, QColor(0, 0, 0, 232))
            alpha_g.setColorAt(1.0, QColor(0, 0, 0, 255))
            ap.fillRect(QRectF(0.0, 0.0, float(art_w), float(art_h)), QBrush(alpha_g))
            ap.end()
            p.drawPixmap(QPoint(int(r.right()) - art_w, int(r.top())), art_layer)

        p.restore()


class HomePage(SmoothWheelMixin, QScrollArea):
    SECTIONS = []
    MIXES = [
        ("Hot Hits Tamil", "Anirudh Ravichander, Sai Abhyankkar, G.V. Prakash", "Hot Hits Tamil", "Hot Hits", "#0e7490", "#1e1b4b", "#22d3ee", "official", "01"),
        ("Anirudh Banger Mix", "Vikram, Jailer, Leo, Coolie & Vidaamuyarchi", "Anirudh Ravichander Tamil", "Daily Mix", "#4f46e5", "#1e1b4b", "#818cf8", "official", "02"),
        ("Yuvan Drugs Mix", "Yuvan Shankar Raja - Mankatha, 7G, Paiyaa", "Yuvan Shankar Raja Tamil", "Daily Mix", "#9333ea", "#311042", "#facc15", "official", "03"),
        ("A.R. Rahman Classics", "Roja, Alaipayuthey, Vinnaithaandi Varuvaayaa", "A R Rahman Tamil", "Classics", "#047857", "#0f172a", "#34d399", "official", "04"),
        ("Tamil Kuthu & Mass", "Dhanush, HipHop Tamizha, Santhosh Narayanan", "Rowdy Baby Dhanush Yuvan", "Kuthu", "#c2410c", "#1e1b4b", "#fb923c", "official", "05"),
        ("Tamil Melody & Lofi", "Sid Sriram, Pradeep Kumar, Harris Jayaraj", "Sid Sriram Pradeep Kumar Tamil", "Melody", "#0284c7", "#0f172a", "#38bdf8", "official", "06"),
        ("Ilaiyaraaja Gold", "90s & 80s Evergreen Tamil Classics", "Ilaiyaraaja Tamil", "Retro", "#b45309", "#1c1917", "#fcd34d", "official", "90"),
        ("Phonk & Night Drive", "Instrumental Drift Phonk & Bass Boost", "Phonk Drift Night", "Phonk", "#be123c", "#18181b", "#fb7185", "official", "PX"),
    ]
    GENRE_MIXES = [
        ("Phonk & Drift", "Aggressive Brazilian Phonk, Drift & Bass", "Phonk Drift Night Drive", "Phonk", "#be123c", "#18181b", "#fb7185", "official", "PH"),
        ("Pop & Synthwave", "Chart-Topping Pop Anthems & Neon Synths", "The Weeknd Dua Lipa Pop", "Pop", "#2563eb", "#1e1b4b", "#60a5fa", "official", "PP"),
        ("Hip-Hop & Rap", "Hard-Hitting Rap, Trap & Urban Flow", "Kendrick Lamar Travis Scott", "Hip-Hop", "#d97706", "#1c1917", "#fbbf24", "official", "HH"),
        ("Lo-Fi & Chill Beats", "Warm Tape Study Beats & Late Night Vibes", "Lofi Chill Study Beats", "Lo-Fi", "#0d9488", "#0f172a", "#5eead4", "official", "LF"),
        ("EDM & House", "Festival Drops, Progressive & Future Bass", "Calvin Harris Alan Walker", "EDM", "#7c3aed", "#1e1b4b", "#c4b5fd", "official", "ED"),
        ("Rock & Indie", "Electric Guitars, Alt-Rock & Stadium Anthems", "Queen Imagine Dragons Rock", "Rock", "#dc2626", "#18181b", "#f87171", "official", "RK"),
        ("R&B & Soul", "Velvet Vocals, Smooth Grooves & Neo-Soul", "SZA Khalid Smooth R&B", "R&B", "#9333ea", "#311042", "#e879f9", "official", "RB"),
        ("Acoustic Unplugged", "Stripped-Back Guitars & Intimate Live Sets", "Ed Sheeran John Mayer Acoustic", "Acoustic", "#059669", "#064e3b", "#6ee7b7", "official", "AC"),
        ("Classical & Piano", "Orchestral Scores & Expressive Piano Solos", "Ludovico Einaudi Chopin Piano", "Classic", "#b45309", "#292524", "#fcd34d", "official", "CL"),
        ("Jazz & Lounge", "Late Night Saxophone, Brass & Cafe Jazz", "Miles Davis Smooth Jazz", "Jazz", "#0284c7", "#0f172a", "#38bdf8", "official", "JZ"),
    ]
    LANGUAGE_MIXES = [
        ("English Global Hits", "Billboard Pop, Electronic & Global Anthems", "Global English Pop Hits", "English", "#0284c7", "#0f172a", "#38bdf8", "official", "EN"),
        ("Tamil Chartbusters", "Trending Kollywood Hits, Melody & Kuthu", "Latest Tamil Hits", "Tamil", "#e11d48", "#3b0764", "#fb7185", "official", "TA"),
        ("Hindi Bollywood", "Arijit Singh, Pritam & Trending Romantic Hits", "Arijit Singh Pritam Hindi", "Hindi", "#ea580c", "#1e1b4b", "#fb923c", "official", "HI"),
        ("Malayalam Melodies", "Sushin Shyam, Hesham Abdul Wahab & Classics", "Sushin Shyam Malayalam", "Malayalam", "#059669", "#064e3b", "#34d399", "official", "ML"),
        ("Telugu Mass & Beats", "Devi Sri Prasad, Thaman & Tollywood Bangers", "Anirudh Thaman Telugu", "Telugu", "#d97706", "#451a03", "#fbbf24", "official", "TE"),
        ("Punjabi Bangers", "AP Dhillon, Diljit Dosanjh & High Bass Hits", "Diljit Dosanjh AP Dhillon", "Punjabi", "#7c3aed", "#1e1b4b", "#a78bfa", "official", "PA"),
        ("Korean K-Pop", "High-Energy K-Pop Choreo & Viral Hits", "BTS BLACKPINK NewJeans", "Korean", "#db2777", "#3b0764", "#f472b6", "official", "KO"),
        ("Japanese Anime & J-Pop", "YOASOBI, Ado, LiSA & Iconic Anime Openings", "YOASOBI Ado LiSA", "Japanese", "#4f46e5", "#1e1b4b", "#818cf8", "official", "JP"),
        ("Spanish & Latin Pop", "Reggaeton, Latin Rhythms & Global Dance", "Bad Bunny Shakira Latin", "Spanish", "#c2410c", "#1c1917", "#fdba74", "official", "ES"),
        ("Kannada Hits", "Sandalwood Chartbusters & Fresh Melodies", "Latest Kannada Hits", "Kannada", "#0d9488", "#0f172a", "#2dd4bf", "official", "KN"),
    ]
    FEATURED_ARTISTS = [
        ("Anirudh Ravichander", "#4f46e5", "#0f172a"),
        ("A.R. Rahman", "#059669", "#064e3b"),
        ("Yuvan Shankar Raja", "#9333ea", "#1e1b4b"),
        ("Sai Abhyankkar", "#0284c7", "#1e1b4b"),
        ("Santhosh Narayanan", "#d97706", "#451a03"),
        ("G.V. Prakash Kumar", "#0d9488", "#0f172a"),
        ("Harris Jayaraj", "#6366f1", "#1e1b4b"),
        ("Ilaiyaraaja", "#b45309", "#292524"),
        ("HipHop Tamizha", "#e11d48", "#3b0764"),
        ("Sushin Shyam", "#10b981", "#064e3b"),
    ]
    FEATURED_SINGERS = [
        ("Sid Sriram", "#6366f1", "#1e1b4b"),
        ("Pradeep Kumar", "#0f766e", "#111827"),
        ("Shreya Ghoshal", "#db2777", "#3b0764"),
        ("Dhee", "#ea580c", "#1e1b4b"),
        ("Karthik", "#0284c7", "#0f172a"),
        ("Chinmayi Sripada", "#9333ea", "#172554"),
        ("S.P. Balasubrahmanyam", "#b45309", "#1c1917"),
        ("Vijay Yesudas", "#059669", "#0f172a"),
        ("Dhanush", "#e11d48", "#18181b"),
        ("Jonita Gandhi", "#ec4899", "#311042"),
    ]

    def __init__(self, win):
        super().__init__()
        self.win = win
        self._token = 0
        self._pending_autoplay = False
        self.songs = []
        self._active_src = "all"
        self._dl_fmt = SETTINGS.get("dl_format", "mp3_320")
        self._all_online = []
        self._all_offline = []
        self._artists_list = []
        self._albums_list = []
        self._search_mode = False
        self.setWidgetResizable(True)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setStyleSheet(SCROLL_QSS)
        inner = QWidget()
        v = QVBoxLayout(inner)
        v.setContentsMargins(24, 14, 24, 26)
        v.setSpacing(14)

        # ---- Clean Dream UI Header: Greeting + Compact Status Pill (plus Update pill if available) ----
        top_row = QHBoxLayout()
        top_row.setSpacing(10)
        self.greeting = page_title_label("Good evening")
        self.greeting.setStyleSheet("font-size: 22pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;")
        top_row.addWidget(self.greeting)
        top_row.addStretch(1)
        self.btn_hero_update = GlassCapsuleButton("Update Available", variant="accent", height=34)
        self.btn_hero_update.clicked.connect(lambda: win.open_update_dialog())
        self.btn_hero_update.hide()
        self.btn_hero_status = GlassCapsuleButton("• Spatial Library · Ready", variant="glass", height=34)
        self.btn_hero_status.setToolTip("Quick actions, OxygenCloud Server, AI Assistant, Account & Settings")
        self.btn_hero_status.clicked.connect(self._open_status_menu)
        top_row.addWidget(self.btn_hero_update)
        top_row.addWidget(self.btn_hero_status)
        v.addLayout(top_row)

        # ---- Single Clean Pixel Material 3 Search Bar (all source/format options tucked neatly inside) ----
        self.toolbar_card = LiquidGlassCapsuleFrame(radius=25.0, veil=0.52)
        self.toolbar_card.setObjectName("discoverToolbar")
        self.toolbar_card.setFixedHeight(50)
        tb = QHBoxLayout(self.toolbar_card)
        tb.setContentsMargins(16, 4, 8, 4)
        tb.setSpacing(8)
        self.search_icon = SearchGlassIcon(16)
        self.search_icon.is_dark = bool(SETTINGS.get("dark", True))
        self.search_edit = QLineEdit()
        self.search_edit.setFixedHeight(36)
        self.search_edit.setPlaceholderText("Search songs, artists, albums, or offline library...")
        self.search_edit.returnPressed.connect(self.run_search)
        self.search_edit.textChanged.connect(self._on_search_text_changed)
        self.btn_search_clear = LiquidGlassButton("✕", variant="pill", compact=True, subtle=True, parent=self.toolbar_card)
        self.btn_search_clear.setFixedSize(28, 28)
        self.btn_search_clear.setToolTip("Clear search & return to Home")
        self.btn_search_clear.clicked.connect(self.exit_search_mode)
        self.btn_search_clear.hide()
        self.btn_search_opts = LiquidGlassButton("", variant="pill", compact=True, subtle=True, parent=self.toolbar_card)
        self.btn_search_opts.setFixedHeight(32)
        self.btn_search_opts.setToolTip("Search source filter & download format options")
        self.btn_search_opts.clicked.connect(self._open_search_options_menu)
        tb.addWidget(self.search_icon, 0, Qt.AlignmentFlag.AlignVCenter)
        tb.addWidget(self.search_edit, 1)
        tb.addWidget(self.btn_search_clear, 0, Qt.AlignmentFlag.AlignVCenter)
        tb.addWidget(self.btn_search_opts, 0, Qt.AlignmentFlag.AlignVCenter)
        v.addWidget(self.toolbar_card)
        self._refresh_search_opts_label()

        # ---- Home Browse Container (Clean Dream App Overview) ----
        self.browse_wrap = QWidget()
        bw = QVBoxLayout(self.browse_wrap)
        bw.setContentsMargins(0, 0, 0, 0)
        bw.setSpacing(14)

        self.hero_banner = DreamResumeBanner(win)
        self.hero_banner.resume_clicked.connect(self._resume_hero)
        self.hero_banner.open_clicked.connect(self._open_hero)
        bw.addWidget(self.hero_banner)

        # Recently Played Square Cards Row (matches Dream App Home)
        self._carousels = []
        self.quick_wrap = QWidget()
        qw = QVBoxLayout(self.quick_wrap)
        qw.setContentsMargins(0, 0, 0, 0)
        qw.setSpacing(6)
        self.lbl_quick = section_label("Recently Played")
        qw.addWidget(self.lbl_quick)
        self.tiles = MediaGrid(win.request_cover, strip=True, card=138)
        tiles_car = HorizontalCarousel(self.tiles)
        self._carousels.append(tiles_car)
        qw.addWidget(tiles_car)
        bw.addWidget(self.quick_wrap)

        # Clean Catalog Filter Strip right above Curated Mixes
        filter_row = QHBoxLayout()
        filter_row.setSpacing(10)
        self.filter_chips = ChipBar([
            ("All", "all"),
            ("Playlists", "playlists"),
            ("Genres", "genres"),
            ("Languages", "languages"),
            ("Artists", "artists"),
            ("Singers", "singers"),
            ("Offline", "songs"),
        ], height=32)
        self.filter_chips.setFixedWidth(548)
        self.filter_chips.changed.connect(self._apply_filter)
        filter_row.addWidget(self.filter_chips)
        filter_row.addStretch(1)
        bw.addLayout(filter_row)

        # ---- Curated Mixes, Artists & Singers, Genres, Languages ----
        self.mix_wrap, self.lbl_mixes = self._build_mix_row("Curated Mixes", self.MIXES)
        bw.addWidget(self.mix_wrap)

        # ---- Tamil Artists & Music Directors Row ----
        self.artist_wrap = QWidget()
        aw = QVBoxLayout(self.artist_wrap)
        aw.setContentsMargins(0, 2, 0, 4)
        aw.setSpacing(6)
        self.lbl_artists = section_label("Artists & Composers")
        aw.addWidget(self.lbl_artists)
        art_scroll = QScrollArea()
        art_scroll.setWidgetResizable(True)
        art_scroll.setFrameShape(QFrame.Shape.NoFrame)
        art_scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        art_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        art_scroll.setFixedHeight(192)
        art_scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        art_inner = QWidget()
        art_inner.setStyleSheet("background: transparent;")
        self.artist_row = QHBoxLayout(art_inner)
        self.artist_row.setContentsMargins(0, 2, 0, 4)
        self.artist_row.setSpacing(10)
        self._populate_artists([])
        art_scroll.setWidget(art_inner)
        art_car = HorizontalCarousel(art_scroll)
        self._art_carousel = art_car
        self._carousels.append(art_car)
        aw.addWidget(art_car)
        bw.addWidget(self.artist_wrap)

        # ---- Tamil Playback Singers Row ----
        self.singer_wrap = QWidget()
        sgw = QVBoxLayout(self.singer_wrap)
        sgw.setContentsMargins(0, 2, 0, 4)
        sgw.setSpacing(6)
        self.lbl_singers = section_label("Playback Singers")
        sgw.addWidget(self.lbl_singers)
        sng_scroll = QScrollArea()
        sng_scroll.setWidgetResizable(True)
        sng_scroll.setFrameShape(QFrame.Shape.NoFrame)
        sng_scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        sng_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        sng_scroll.setFixedHeight(192)
        sng_scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        sng_inner = QWidget()
        sng_inner.setStyleSheet("background: transparent;")
        sng_row = QHBoxLayout(sng_inner)
        sng_row.setContentsMargins(0, 2, 0, 4)
        sng_row.setSpacing(12)
        cloud_base = win.cloud_base_url() if hasattr(win, "cloud_base_url") else ""
        for nm, c1, c2 in self.FEATURED_SINGERS:
            art_u = f"{cloud_base}/api/art?kind=singer&name={quote(nm)}" if cloud_base else ""
            sc = ArtistSpotCard(nm, c1, c2, role="Singer", request_cover=win.request_cover, art_url=art_u)
            sc.triggered.connect(lambda n, s, ap: self._open_artist(n, s, ap))
            sng_row.addWidget(sc)
        sng_row.addStretch(1)
        sng_scroll.setWidget(sng_inner)
        sng_car = HorizontalCarousel(sng_scroll)
        self._carousels.append(sng_car)
        sgw.addWidget(sng_car)
        bw.addWidget(self.singer_wrap)

        self.genre_wrap, self.lbl_genres = self._build_mix_row("Explore Genres", self.GENRE_MIXES)
        bw.addWidget(self.genre_wrap)

        self.lang_wrap, self.lbl_languages = self._build_mix_row("Songs by Language", self.LANGUAGE_MIXES)
        bw.addWidget(self.lang_wrap)

        self.sections = {}

        # ---- Offline Songs Table Section (when Offline chip selected) ----
        self.songs_wrap = QWidget()
        sw = QVBoxLayout(self.songs_wrap)
        sw.setContentsMargins(0, 4, 0, 0)
        sw.setSpacing(8)
        sh = QHBoxLayout()
        sh.setSpacing(10)
        self.lbl_songs = section_label("Offline Songs")
        sh.addWidget(self.lbl_songs)
        sh.addStretch(1)
        self.btn_play_sel = GlassCapsuleButton("Play", variant="pearl", height=34)
        self.btn_play_sel.clicked.connect(self.play_selected)
        self.btn_dl_sel = GlassCapsuleButton("Download", variant="glass", height=34)
        self.btn_dl_sel.clicked.connect(self.download_selected)
        sh.addWidget(self.btn_play_sel)
        sh.addWidget(self.btn_dl_sel)
        sw.addLayout(sh)

        self.status = QLabel("")
        self.status.setStyleSheet(f"color: {m3_tokens(bool(SETTINGS.get('dark', True)))['on_surface_variant'].name()}; font-size: 8.8pt; background: transparent;")
        sw.addWidget(self.status)

        self.home_table = TrackTable()
        self.home_table.setMinimumHeight(320)
        self.home_table.play_row.connect(self.play_row)
        self.home_table.context_requested.connect(self.on_song_menu)
        sw.addWidget(self.home_table, 1)
        bw.addWidget(self.songs_wrap)
        self.songs_wrap.hide()
        v.addWidget(self.browse_wrap)

        # ---- Unified Inline Search Results Container (Top Result, Artists, Albums, Songs, Offline) ----
        self.search_results_wrap = QWidget()
        srw = QVBoxLayout(self.search_results_wrap)
        srw.setContentsMargins(0, 2, 0, 0)
        srw.setSpacing(12)

        sr_hdr = QHBoxLayout()
        sr_hdr.setSpacing(10)
        self.btn_search_back = LiquidGlassButton("← Back", variant="pill", compact=True, subtle=True)
        self.btn_search_back.clicked.connect(self.exit_search_mode)
        self.search_title = section_label("Search Results")
        self.count_pill = QLabel("")
        self.count_pill.hide()
        sr_hdr.addWidget(self.btn_search_back)
        sr_hdr.addWidget(self.search_title)
        sr_hdr.addWidget(self.count_pill)
        sr_hdr.addStretch(1)
        srw.addLayout(sr_hdr)

        self.search_filter_chips = ChipBar([
            ("All", "all"),
            ("Official Only", "official"),
            ("Songs", "songs"),
            ("Artists", "artists"),
            ("Albums", "albums"),
            ("Offline", "offline"),
        ], height=34)
        self.search_filter_chips.setFixedWidth(560)
        self.search_filter_chips.changed.connect(lambda _k: self.refresh_organized_view())
        srw.addWidget(self.search_filter_chips)

        self.search_status = QLabel("")
        self.search_status.setStyleSheet("color: rgba(185, 194, 210, 0.96); font-size: 9.5pt; font-weight: 800;")
        srw.addWidget(self.search_status)

        self.lbl_top = section_label("Top Result")
        self.top_card = TopResultCard(win)
        self.lbl_search_artists = section_label("Artists")
        self.grid_artists = MediaGrid(win.request_cover, strip=True, card=146)
        self.lbl_search_albums = section_label("Albums")
        self.grid_albums = MediaGrid(win.request_cover, strip=True, card=152)
        self.lbl_search_songs = section_label("Songs — Official & Streaming")
        self.table = SearchSongList(autosize=True)
        self.lbl_offline = section_label("Offline Library")
        self.offline_table = SearchSongList(autosize=True)

        for w_res in (
            self.lbl_top, self.top_card,
            self.lbl_search_artists, self.grid_artists,
            self.lbl_search_albums, self.grid_albums,
            self.lbl_search_songs, self.table,
            self.lbl_offline, self.offline_table,
        ):
            srw.addWidget(w_res)
        self.search_results_wrap.hide()
        v.addWidget(self.search_results_wrap)

        v.addStretch(1)
        self.setWidget(inner)
        self.restyle()

    def _build_mix_row(self, heading: str, entries: list):
        """Build a shared horizontal Liquid Glass MixCard strip section."""
        wrap = QWidget()
        wl = QVBoxLayout(wrap)
        wl.setContentsMargins(0, 2, 0, 4)
        wl.setSpacing(8)
        lbl = section_label(heading)
        wl.addWidget(lbl)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        scroll.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        scroll.setFixedHeight(208)
        scroll.setStyleSheet("QScrollArea { background: transparent; border: none; }")
        inner = QWidget()
        inner.setStyleSheet("background: transparent;")
        row = QHBoxLayout(inner)
        row.setContentsMargins(0, 2, 0, 4)
        row.setSpacing(12)
        cloud_base = self.win.cloud_base_url() if hasattr(self.win, "cloud_base_url") else ""
        for t, sub, q, badge, c1, c2, acc, src, tag in entries:
            art_u = f"{cloud_base}/api/art?kind=playlist&name={quote(t)}&q={quote(q)}" if cloud_base else ""
            mc = MixCard(t, sub, q, badge, c1, c2, acc, source=src, tag=tag, request_cover=self.win.request_cover, art_url=art_u)
            mc.triggered.connect(lambda qq, ss, lbl_t, ap: self._open_mix(qq, ss, lbl_t, ap))
            row.addWidget(mc)
        row.addStretch(1)
        scroll.setWidget(inner)
        mix_car = HorizontalCarousel(scroll)
        self._carousels.append(mix_car)
        wl.addWidget(mix_car)
        return wrap, lbl

    def _populate_artists(self, library_artists: list):
        while self.artist_row.count():
            it = self.artist_row.takeAt(0)
            wdg = it.widget() if it is not None else None
            if wdg is not None:
                wdg.hide()
                wdg.setParent(None)
                wdg.deleteLater()
        pal = [
            ("#4f46e5", "#0f172a"), ("#059669", "#064e3b"), ("#9333ea", "#1e1b4b"),
            ("#0284c7", "#1e1b4b"), ("#d97706", "#451a03"), ("#0d9488", "#0f172a"),
        ]
        seen = set()
        items = []
        cloud_base = self.win.cloud_base_url() if hasattr(self.win, "cloud_base_url") else ""
        for nm in library_artists:
            low = nm.lower().strip()
            if low and low not in seen and low not in ("offline", "oxygenmusic", "unknown artist", "o.m", "om", "ost"):
                seen.add(low)
                c1, c2 = pal[len(items) % len(pal)]
                items.append((nm, c1, c2))
        for nm, c1, c2 in self.FEATURED_ARTISTS:
            if nm.lower() not in seen:
                seen.add(nm.lower())
                items.append((nm, c1, c2))
        for nm, c1, c2 in items[:12]:
            art_u = f"{cloud_base}/api/art?kind=artist&name={quote(nm)}" if cloud_base else ""
            ac = ArtistSpotCard(nm, c1, c2, request_cover=self.win.request_cover, art_url=art_u)
            ac.triggered.connect(lambda n, s, ap: self._open_artist(n, s, ap))
            self.artist_row.addWidget(ac)
        self.artist_row.addStretch(1)
        if hasattr(self, "_art_carousel"):
            self._art_carousel._install_filters()
            self._art_carousel._sync_arrows()

    @property
    def search_input(self):
        return self.search_edit

    def _apply_filter(self, key: str):
        show_all = (key == "all")
        self.hero_banner.setVisible(show_all)
        self.quick_wrap.setVisible(show_all or key == "playlists")
        self.mix_wrap.setVisible(show_all or key == "playlists")
        self.genre_wrap.setVisible(show_all or key == "genres")
        self.lang_wrap.setVisible(show_all or key == "languages")
        self.artist_wrap.setVisible(show_all or key == "artists")
        self.singer_wrap.setVisible(show_all or key == "singers")
        if key == "songs" and not self.songs and hasattr(self.win, "_offline_home_entries"):
            _picks, off_songs, _arts = self.win._offline_home_entries(200)
            if off_songs:
                self.songs = off_songs
                self.lbl_songs.setText(f"Offline & Saved Songs ({len(off_songs)} Tracks)")
                self.home_table.set_songs(self.songs)
                self.status.setText("Click any track to play, or search above for online tracks.")
        self.songs_wrap.setVisible(key == "songs")

    def _open_mix(self, query: str, source: str, label: str, auto_play: bool):
        cb = self.win.cloud_base_url() if hasattr(self.win, "cloud_base_url") else ""
        cov = f"{cb}/api/art?kind=playlist&name={quote(label)}&q={quote(query)}" if cb else ""
        self.win.navigate("collection", {
            "kind": "playlist",
            "name": label,
            "subtitle": "Curated Mix | Official Studio & Lossless",
            "query": query,
            "source": source or "official",
            "cover": cov,
            "auto_play": bool(auto_play),
        })

    def _open_artist(self, name: str, source: str, auto_play: bool):
        clean_lbl = name.replace(" Tamil songs", "")
        is_singer = any(s_nm.lower() == clean_lbl.lower() for s_nm, _, _ in self.FEATURED_SINGERS)
        cb = self.win.cloud_base_url() if hasattr(self.win, "cloud_base_url") else ""
        cov = f"{cb}/api/art?kind={'singer' if is_singer else 'artist'}&name={quote(clean_lbl)}" if cb else ""
        entry = {
            "id": f"home_artist:{clean_lbl}",
            "kind": "artist",
            "name": clean_lbl,
            "subtitle": "Playback Singer" if is_singer else "Music Director & Artist",
            "source": "ytmusic",
            "cover": cov,
        }
        if auto_play:
            self.win.on_card_play(entry, "artist")
        else:
            self.win.open_online_artist(entry)

    def _resume_hero(self, entry: dict):
        is_playing = (
            hasattr(self.win, "player")
            and self.win.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        )
        if is_playing:
            self.win.navigate("now")
            return
        if entry:
            if entry.get("track_data"):
                self.win.play_songs([dict(entry["track_data"])], 0)
                return
            if entry.get("local_path"):
                sd = self.win._local_song_dict(entry["local_path"], raw_title=entry.get("local_title") or entry.get("name") or "")
                self.win.play_songs([sd], 0)
                return
            if entry.get("url") or entry.get("direct_url"):
                self.win.play_songs([dict(entry)], 0)
                return
        self.win.play_offline_mix()

    def _open_hero(self):
        if getattr(self.win, "current_title", "No track loaded") not in ("", "No track loaded"):
            self.win.navigate("now")
        else:
            self._resume_hero(self.hero_banner.entry)

    def refresh_hero(self):
        cur_t = getattr(self.win, "current_title", "No track loaded")
        playing = (
            hasattr(self.win, "player")
            and self.win.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
        )
        if cur_t and cur_t != "No track loaded":
            cur_idx = self.win.queue_index() if hasattr(self.win, "queue_index") else -1
            q_entry = dict(self.win.queue[cur_idx]) if (0 <= cur_idx < len(getattr(self.win, "queue", []))) else {}
            if not q_entry:
                q_entry = {
                    "title": cur_t,
                    "artist": getattr(self.win, "current_sub", "") or "OxygenMusic",
                    "local_path": getattr(self.win, "current_filepath", ""),
                }
            tag = "NOW PLAYING" if playing else "PAUSED · TAP TO RESUME"
            self.hero_banner.set_track(q_entry, is_playing=playing, tag=tag)
            return
        rp = [x for x in (SETTINGS.get("recent_picks") or []) if isinstance(x, dict)]
        if rp:
            self.hero_banner.set_track(rp[0], is_playing=False, tag="CONTINUE LISTENING")
        else:
            picks, _songs, _arts = self.win._offline_home_entries(1) if hasattr(self.win, "_offline_home_entries") else ([], [], [])
            if picks:
                self.hero_banner.set_track(picks[0], is_playing=False, tag="FEATURED FROM LIBRARY")
            else:
                self.hero_banner.set_track(None, is_playing=False, tag="FEATURED MIX")

    def _open_status_menu(self):
        menu = LiquidGlassMenu(self)
        menu.addAction("▶  Play Offline / Discovery Mix", self.win.play_offline_mix)
        menu.addSeparator()
        srv_lbl = "OxygenCloud / Media Server (Connected)" if self.win.client else "Connect OxygenCloud / Media Server…"
        menu.addAction(srv_lbl, self.win.open_server_dialog)
        user = getattr(self.win, "auth_user", None)
        acc_lbl = f"Account: @{(user or {}).get('username')}" if (user and user.get("username")) else "Sign In / OxygenCloud Account…"
        menu.addAction(acc_lbl, self.win.open_account_or_settings)
        menu.addSeparator()
        menu.addAction("🎙  Audio AI Assistant…", self.win.open_assistant_dialog)
        menu.addAction("🔊  Alexa Smart Speaker…", self.win.open_alexa_dialog)
        menu.addAction("⚙  Customize & Appearance…", lambda: self.win.open_customize())
        menu.exec(self.btn_hero_status.mapToGlobal(QPoint(0, self.btn_hero_status.height() + 6)))

    def _refresh_search_opts_label(self):
        src_map = {"all": "All", "official": "Official", "soundcloud": "SoundCloud", "archive": "FLAC"}
        fmt_short = "MP3"
        for lbl, key, _ext, _q in DL_FORMATS:
            if key == self._dl_fmt:
                fmt_short = "FLAC" if "FLAC" in lbl else ("M4A" if "M4A" in lbl else lbl.replace(" kbps", "k"))
                break
        txt = f"{src_map.get(self._active_src, 'All')} · {fmt_short} ▾"
        self.btn_search_opts.setText(txt)
        self.btn_search_opts.updateGeometry()

    def _open_search_options_menu(self):
        menu = LiquidGlassMenu(self)
        src_sub = menu.addMenu("Search Catalog Source")
        for lbl, key in (
            ("All Sources (Offline + Cloud + Online)", "all"),
            ("Official Studio (320k + YTMusic)", "official"),
            ("SoundCloud", "soundcloud"),
            ("Internet Archive (FLAC / Lossless)", "archive"),
        ):
            act = src_sub.addAction(lbl)
            act.setCheckable(True)
            act.setChecked(self._active_src == key)
            act.triggered.connect(lambda _=False, k=key: self._set_search_source(k))

        fmt_sub = menu.addMenu("Download Quality Format")
        for lbl, key, _ext, _q in DL_FORMATS:
            act = fmt_sub.addAction(lbl)
            act.setCheckable(True)
            act.setChecked(self._dl_fmt == key)
            act.triggered.connect(lambda _=False, k=key: self._set_dl_format(k))

        menu.addSeparator()
        for lbl, key in (
            ("View: All Results", "all"),
            ("View: Songs Only", "songs"),
            ("View: Artists Only", "artists"),
            ("View: Albums Only", "albums"),
            ("View: Offline Library", "offline"),
        ):
            act = menu.addAction(lbl)
            act.setCheckable(True)
            act.setChecked((self.search_filter_chips.current or "all") == key)
            act.triggered.connect(lambda _=False, k=key: self._jump_search_filter(k))
        menu.exec(self.btn_search_opts.mapToGlobal(QPoint(max(0, self.btn_search_opts.width() - 180), self.btn_search_opts.height() + 6)))

    def _set_search_source(self, src: str):
        self._active_src = src or "all"
        self._refresh_search_opts_label()
        if self.search_edit.text().strip():
            self.run_search()

    def _set_dl_format(self, fmt: str):
        self.sync_dl_format(fmt)
        SETTINGS["dl_format"] = self._dl_fmt
        save_settings()

    def _jump_search_filter(self, key: str):
        self.search_filter_chips.select(key, emit=False)
        if not self._search_mode and self.search_edit.text().strip():
            self.run_search()
        else:
            self.refresh_organized_view()

    def sync_dl_format(self, fmt: str):
        self._dl_fmt = fmt or SETTINGS.get("dl_format", "mp3_320")
        self._refresh_search_opts_label()

    def current_format(self) -> str:
        return self._dl_fmt or SETTINGS.get("dl_format", "mp3_320")

    def current_format_label(self) -> str:
        cur = self.current_format()
        for lbl, key, _ext, _q in DL_FORMATS:
            if key == cur:
                return lbl
        return "MP3 320 kbps"

    def _on_search_text_changed(self, text: str):
        has_txt = bool((text or "").strip())
        self.btn_search_clear.setVisible(has_txt or self._search_mode)
        if not has_txt and self._search_mode:
            self.exit_search_mode()

    def enter_search_mode(self):
        self._search_mode = True
        self.browse_wrap.hide()
        self.search_results_wrap.show()
        self.btn_search_clear.show()

    def exit_search_mode(self):
        self._search_mode = False
        self.search_edit.blockSignals(True)
        self.search_edit.clear()
        self.search_edit.blockSignals(False)
        self.btn_search_clear.hide()
        self.search_results_wrap.hide()
        self.browse_wrap.show()
        self.verticalScrollBar().setValue(0)

    def quick_search(self, topic: str):
        self.search_edit.setText(topic)
        self.run_search()

    def run_search(self):
        q = self.search_edit.text().strip()
        if not q:
            self.exit_search_mode()
            return
        self.win.open_search({"q": q, "source": self._active_src})

    def reset(self, q: str):
        q = (q or "").strip()
        self.search_title.setText(f"Results for “{q}”" if q else "Search")
        if q and self.search_edit.text() != q:
            self.search_edit.blockSignals(True)
            self.search_edit.setText(q)
            self.search_edit.blockSignals(False)
        self._all_online = []
        self._all_offline = []
        self._artists_list = []
        self._albums_list = []
        self.grid_artists.clear()
        self.grid_albums.clear()
        self.top_card.set_song(None)
        self.offline_table.set_songs([])
        self.table.set_songs([])
        self.count_pill.hide()
        for w in (
            self.lbl_top, self.top_card,
            self.lbl_search_artists, self.grid_artists,
            self.lbl_search_albums, self.grid_albums,
            self.lbl_search_songs, self.table,
            self.lbl_offline, self.offline_table,
        ):
            w.hide()

    def set_offline_songs(self, songs):
        self._all_offline = list(songs or [])
        self.refresh_organized_view()

    def set_online_songs(self, songs, label: str = "Songs — Official & Streaming"):
        self._all_online = list(songs or [])
        self.lbl_search_songs.setText(label)
        self.refresh_organized_view()

    def set_collections(self, artists: list = None, albums: list = None):
        if artists is not None:
            merged_art = list(artists)
            seen = {re.sub(r"[^a-z0-9]+", "", (a.get("name") or "").lower()) for a in merged_art}
            for old in self._artists_list:
                nk = re.sub(r"[^a-z0-9]+", "", (old.get("name") or "").lower())
                if nk and nk not in seen:
                    seen.add(nk)
                    merged_art.append(old)
            self._artists_list = merged_art
            self.grid_artists.set_entries(self._artists_list, "artist")
        if albums is not None:
            merged_alb = list(albums)
            seen_a = {re.sub(r"[^a-z0-9]+", "", (a.get("name") or "").lower()) for a in merged_alb}
            for old in self._albums_list:
                nk = re.sub(r"[^a-z0-9]+", "", (old.get("name") or "").lower())
                if nk and nk not in seen_a:
                    seen_a.add(nk)
                    merged_alb.append(old)
            self._albums_list = merged_alb
            self.grid_albums.set_entries(self._albums_list, "album")
        self.refresh_organized_view()

    def refresh_organized_view(self):
        f = self.search_filter_chips.current or "all"
        onl = list(self._all_online)
        off = list(self._all_offline)

        show_artists = False
        show_albums = False
        if f == "official":
            show_onl = [s for s in onl if s.get("is_official")]
            show_off = []
        elif f == "songs":
            show_onl = onl
            show_off = []
        elif f == "artists":
            show_onl = []
            show_off = []
            show_artists = True
        elif f == "albums":
            show_onl = []
            show_off = []
            show_albums = True
        elif f == "collections":
            show_onl = []
            show_off = []
            show_artists = True
            show_albums = True
        elif f == "offline":
            show_onl = []
            show_off = off
        else:
            show_onl = onl
            show_off = off
            show_artists = True
            show_albums = True

        top_song = None
        if f in ("all", "official", "songs"):
            if show_onl:
                top_song = show_onl[0]
            elif show_off:
                top_song = show_off[0]
        elif f == "offline" and show_off:
            top_song = show_off[0]

        if top_song is not None:
            self.top_card.set_song(top_song)
            self.lbl_top.show()
            self.top_card.show()
        else:
            self.top_card.set_song(None)
            self.lbl_top.hide()
            self.top_card.hide()

        self.table.set_songs(show_onl, self.win.request_cover)
        self.lbl_search_songs.setVisible(bool(show_onl))
        self.table.setVisible(bool(show_onl))

        self.offline_table.set_songs(show_off, self.win.request_cover)
        self.lbl_offline.setVisible(bool(show_off))
        self.offline_table.setVisible(bool(show_off))

        has_art = show_artists and self.grid_artists.count() > 0
        has_alb = show_albums and self.grid_albums.count() > 0
        self.lbl_search_artists.setVisible(has_art)
        self.grid_artists.setVisible(has_art)
        self.lbl_search_albums.setVisible(has_alb)
        self.grid_albums.setVisible(has_alb)

        tot = len(onl) + len(off)
        col_cnt = self.grid_artists.count() + self.grid_albums.count()
        if tot > 0 or col_cnt > 0:
            parts = []
            if tot > 0:
                parts.append(f"{tot} track{'s' if tot != 1 else ''}")
            if self.grid_artists.count() > 0:
                parts.append(f"{self.grid_artists.count()} artist{'s' if self.grid_artists.count() != 1 else ''}")
            if self.grid_albums.count() > 0:
                parts.append(f"{self.grid_albums.count()} album{'s' if self.grid_albums.count() != 1 else ''}")
            self.count_pill.setText(" · ".join(parts))
            self.count_pill.show()
        else:
            self.count_pill.hide()

    def _on_results(self, tok: int, ok: bool, res: list, err: str):
        if tok != self._token:
            return
        autoplay = self._pending_autoplay
        self._pending_autoplay = False
        if not ok:
            self.songs = []
            self.home_table.set_songs([])
            self.status.setText(err or "Search failed.")
            return
        self.songs = list(res or [])
        self.home_table.set_songs(self.songs)
        self.home_table.setMinimumHeight(max(320, min(560, len(self.songs) * 50 + 44)))
        self.status.setText(f"{len(self.songs)} tracks ready | Double-click to play or right-click to download." if self.songs else "No tracks found.")
        if autoplay and self.songs:
            self.play_row(0)

    def _selected_row(self) -> int:
        rows = sorted({i.row() for i in self.home_table.selectedIndexes()})
        if rows:
            return rows[0]
        return 0 if self.songs else -1

    def play_selected(self):
        r = self._selected_row()
        if r >= 0:
            self.play_row(r)

    def download_selected(self):
        r = self._selected_row()
        if 0 <= r < len(self.songs):
            self.download_track(self.songs[r])

    def play_row(self, row: int):
        if not (0 <= row < len(self.songs)):
            return
        tr = self.songs[row]
        self.win.play_songs(self.songs, row)
        self.home_table.mark_playing(tr.get("id"))

    def download_track(self, tr: dict):
        if not tr or not (tr.get("url") or tr.get("direct_url")):
            return
        self.win.download_track_from_url(
            tr.get("url") or tr.get("direct_url"),
            dl_format=self.current_format(),
            custom_title=f"{tr.get('artist', '')} - {tr.get('title', 'Track')}".strip(" -"),
            cover_url=tr.get("cover", ""),
            direct_url=tr.get("direct_url", ""),
        )

    def on_song_menu(self, songs, global_pos):
        if not songs:
            return
        s = songs[0]
        row = next((i for i, x in enumerate(self.songs) if x.get("id") == s.get("id")), -1)
        menu = LiquidGlassMenu(self)
        if row >= 0:
            menu.addAction("▶  Play Now", lambda: self.play_row(row))
        else:
            menu.addAction("▶  Play Now", lambda: self.win.play_songs(list(songs), 0))
        menu.addAction("⏭  Play next", lambda: self.win.add_to_queue(list(songs), next_up=True))
        menu.addAction("＋  Add to queue", lambda: self.win.add_to_queue(list(songs)))
        if s.get("url") or s.get("direct_url"):
            menu.addSeparator()
            menu.addAction(f"⬇  Download ({self.current_format_label()})", lambda: self.download_track(s))
        menu.exec(global_pos)

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        self.setStyleSheet(scroll_area_qss(dark))
        for car in getattr(self, "_carousels", ()):
            car.restyle()
        self.filter_chips.restyle()
        self.search_filter_chips.restyle()
        self.home_table.restyle()
        self.table.restyle()
        self.offline_table.restyle()
        self.top_card.update()
        self.hero_banner.restyle()
        tok = m3_tokens(dark)
        on_surf = tok["on_surface"].name()
        if hasattr(self, "greeting"):
            self.greeting.setStyleSheet(
                f"color: {on_surf}; font-size: 22pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;"
            )
        for lbl_attr in ("lbl_quick", "lbl_mixes", "lbl_artists", "lbl_singers", "lbl_genres", "lbl_languages", "lbl_songs"):
            lbl_w = getattr(self, lbl_attr, None)
            if lbl_w is not None:
                lbl_w.setStyleSheet(
                    f"color: {on_surf}; font-size: 13.5pt; font-weight: 900; letter-spacing: -0.3px; margin-top: 10px; background: transparent;"
                )
        if hasattr(self, "search_icon"):
            self.search_icon.is_dark = dark
            self.search_icon.update()
        if hasattr(self.toolbar_card, "update"):
            self.toolbar_card.update()
        sb_fg = on_surf
        self.search_edit.setStyleSheet(
            f"QLineEdit {{ background: transparent; border: none; border-radius: 0px; "
            f"padding: 4px 4px; color: {sb_fg}; font-size: 10pt; font-weight: 800; }} "
            f"QLineEdit:focus {{ background: transparent; border: none; }}"
        )
        sc_hi = tok["surface_container_high"]
        bd_col = tok["outline_variant"]
        self.count_pill.setStyleSheet(
            f"font-size: 8.5pt; font-weight: 800; color: {on_surf}; "
            f"background: {sc_hi.name()}; "
            f"border: 1.0px solid {bd_col.name()}; "
            f"border-radius: 14px; padding: 4px 13px;"
        )
        if hasattr(self, "status"):
            self.status.setStyleSheet(
                f"color: {tok['on_surface_variant'].name()}; font-size: 8.8pt; background: transparent;"
            )
        for btn in (self.btn_hero_status, getattr(self, "btn_hero_update", None),
                    self.btn_search_clear, self.btn_search_opts, self.btn_search_back,
                    self.btn_play_sel, self.btn_dl_sel):
            if btn is not None:
                btn.update()
        self.update_account_pill(getattr(self.win, "auth_user", None))

    def update_account_pill(self, user: dict | None):
        has_srv = bool(getattr(self.win, "client", None))
        if user and user.get("username"):
            name = (user.get("display_name") or user["username"]).strip()
            short = (name[:14] + "…") if len(name) > 15 else name
            self.btn_hero_status.setText(f"• {short} · Ready")
            self.btn_hero_status.set_variant("emerald")
        elif has_srv:
            self.btn_hero_status.setText("• Cloud Server · Connected")
            self.btn_hero_status.set_variant("emerald")
        else:
            self.btn_hero_status.setText("• Spatial Library · Ready")
            self.btn_hero_status.set_variant("glass")



class TopResultCard(QFrame):
    """Echo Music-style featured Top Result card with square art, Official badge, thick type & 120Hz spring hover."""
    play_requested = pyqtSignal(dict)
    download_requested = pyqtSignal(dict)
    menu_requested = pyqtSignal(dict, object)

    def __init__(self, win, parent=None):
        super().__init__(parent)
        self.win = win
        self.song = None
        self.pm = None
        self.tint = None
        self._req_token = 0
        self._hv = 0.0
        self._hv_goal = 0.0
        self._pr = 0.0
        self._pr_goal = 0.0
        self._btn_hover = ""
        self._last_tick = time.monotonic()
        self.setFixedHeight(144)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._timer = QTimer(self)
        self._timer.timeout.connect(self._tick)

    def _wake(self):
        self._last_tick = time.monotonic()
        if not self._timer.isActive():
            self._timer.start(16)

    def set_song(self, song: dict | None):
        self.song = dict(song) if song else None
        self.pm = None
        self.tint = None
        self._req_token += 1
        tok = self._req_token
        if self.song and hasattr(self.win, "request_cover"):
            cov = self.song.get("cover") or self.song.get("thumb") or ""
            if cov:
                self.win.request_cover(cov, 200, lambda pm, t=tok: self._on_cover(t, pm))
        self.update()

    def _on_cover(self, token: int, pm):
        if token != self._req_token or pm is None or pm.isNull():
            return
        self.pm = rounded_pixmap(trim_cover_bars(pm), 104, 22.0)
        try:
            self.tint = dominant_color(pm)
        except Exception:
            self.tint = None
        self.update()

    def _play_rect(self) -> QRectF:
        return QRectF(max(240.0, self.width() - (174.0 if (self.song and self.song.get("url")) else 126.0)),
                      self.height() * 0.5 - 21.0, 108.0, 42.0)

    def _dl_rect(self) -> QRectF:
        return QRectF(max(360.0, self.width() - 58.0), self.height() * 0.5 - 21.0, 42.0, 42.0)

    def enterEvent(self, event):
        self._hv_goal = 1.0
        self._wake()
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hv_goal = 0.0
        self._pr_goal = 0.0
        self._btn_hover = ""
        self._wake()
        super().leaveEvent(event)

    def mouseMoveEvent(self, event):
        pt = event.position()
        nxt = ""
        if self.song:
            if self._play_rect().contains(pt):
                nxt = "play"
            elif self.song.get("url") and self._dl_rect().contains(pt):
                nxt = "dl"
        if nxt != self._btn_hover:
            self._btn_hover = nxt
            self.update()
        super().mouseMoveEvent(event)

    def mousePressEvent(self, event):
        if not self.song:
            return
        if event.button() == Qt.MouseButton.RightButton:
            self.menu_requested.emit(self.song, event.globalPosition().toPoint())
            event.accept()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self._pr_goal = 1.0
            self._wake()
            event.accept()
            return
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._pr_goal = 0.0
            self._wake()
            if self.song and self.rect().contains(event.position().toPoint()):
                pt = event.position()
                if self.song.get("url") and self._dl_rect().contains(pt):
                    self.download_requested.emit(self.song)
                else:
                    self.play_requested.emit(self.song)
            event.accept()
            return
        super().mouseReleaseEvent(event)

    def _tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        kh = 1.0 - math.exp(-dt * 18.0)
        kp = 1.0 - math.exp(-dt * 28.0)
        dirty = False
        for attr, goal, k in (("_hv", self._hv_goal, kh), ("_pr", self._pr_goal, kp)):
            cur = getattr(self, attr)
            d = goal - cur
            if abs(d) > 0.004:
                setattr(self, attr, cur + d * k)
                dirty = True
            elif cur != goal:
                setattr(self, attr, goal)
                dirty = True
        if dirty:
            self.update()
        else:
            self._timer.stop()

    def paintEvent(self, event):
        if not self.song:
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        dark = bool(SETTINGS.get("dark", True))
        hv, pr = self._hv, self._pr
        w, h = float(self.width()), float(self.height())

        p.save()
        p.translate(0.0, -3.0 * hv + 2.2 * pr)

        r = QRectF(1.0, 4.0, w - 2.0, h - 8.0)
        path = QPainterPath()
        path.addRoundedRect(r, 30.0, 30.0)

        tok = m3_tokens(dark)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_highest"] if hv > 0.25 else tok["surface_container_high"])
        p.drawPath(path)

        # 104x104 Song Artwork with hover Play scrim
        art_r = QRectF(r.left() + 18.0, r.center().y() - 52.0, 104.0, 104.0)
        if self.pm is not None and not self.pm.isNull():
            p.drawPixmap(art_r.toRect(), self.pm)
        else:
            ap = QPainterPath(); ap.addRoundedRect(art_r, 20.0, 20.0)
            p.save(); p.setClipPath(ap); paint_cover_placeholder(p, art_r); p.restore()

        if hv > 0.08:
            ap = QPainterPath(); ap.addRoundedRect(art_r, 22.0, 22.0)
            p.save(); p.setClipPath(ap)
            p.fillRect(art_r, QColor(0, 0, 0, int(92 * hv)))
            draw_sf_icon(p, "play", art_r.center(), 24.0, QColor(255, 255, 255, int(235 * hv)))
            p.restore()

        # Metadata column
        has_dl = bool(self.song.get("url"))
        actions_w = 186.0 if has_dl else 136.0
        tx = art_r.right() + 20.0
        tw = max(120.0, r.right() - actions_w - tx)

        # Badges row: TOP RESULT + OFFICIAL / OFFLINE + Duration
        bx = tx
        by = art_r.top() + 4.0
        bf = QFont(FONT_FAMILY); bf.setPointSizeF(7.6); bf.setWeight(QFont.Weight.Black); bf.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, 0.5)
        p.setFont(bf)
        fm_b = QFontMetrics(bf)

        def draw_pill(label_txt: str, bg: QColor, fg: QColor, bd: QColor):
            nonlocal bx
            pw = fm_b.horizontalAdvance(label_txt) + 18.0
            if bx + pw > tx + tw:
                return
            pr_r = QRectF(bx, by, pw, 22.0)
            p.setBrush(bg)
            p.setPen(QPen(bd, 1.0))
            p.drawRoundedRect(pr_r, 11.0, 11.0)
            p.setPen(fg)
            p.drawText(pr_r, Qt.AlignmentFlag.AlignCenter, label_txt)
            bx += pw + 7.0

        top_bg = QColor(255, 255, 255, 28) if dark else QColor(0, 0, 0, 16)
        top_fg = QColor(245, 248, 255, 235) if dark else QColor(25, 28, 38, 230)
        draw_pill("TOP RESULT", top_bg, top_fg, QColor(255, 255, 255, 42) if dark else QColor(0, 0, 0, 22))

        raw_badge = str(self.song.get("official_badge") or "").strip()
        if self.song.get("is_official"):
            lbl = raw_badge if raw_badge.startswith("✓") else (f"✓  {raw_badge}" if raw_badge else "✓  OFFICIAL")
            draw_pill(lbl, QColor(16, 185, 129, 44), QColor(110, 247, 192) if dark else QColor(6, 120, 82), QColor(52, 211, 153, 130))
        elif raw_badge:
            draw_pill(raw_badge, QColor(accent_light().red(), accent_light().green(), accent_light().blue(), 42),
                      QColor(255, 255, 255, 235) if dark else accent(), accent_light(100))

        dur_s = int(self.song.get("duration") or 0)
        if dur_s > 0:
            draw_pill(fmt_duration(dur_s), QColor(255, 255, 255, 16) if dark else QColor(0, 0, 0, 10),
                      QColor(215, 222, 236, 210) if dark else QColor(70, 76, 90, 215),
                      QColor(255, 255, 255, 26) if dark else QColor(0, 0, 0, 16))

        # Thick Heavy Title
        tf = QFont(FONT_FAMILY); tf.setPointSizeF(17.5); tf.setWeight(QFont.Weight.Black); tf.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.45)
        p.setFont(tf)
        p.setPen(QColor(255, 255, 255) if dark else QColor(18, 20, 26))
        title_txt = QFontMetrics(tf).elidedText(self.song.get("title") or "", Qt.TextElideMode.ElideRight, int(tw))
        p.drawText(QRectF(tx, art_r.top() + 31.0, tw, 36.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, title_txt)

        # Bold Subtitle (Artist | Album / Source)
        sf = QFont(FONT_FAMILY); sf.setPointSizeF(10.8); sf.setWeight(QFont.Weight.Bold)
        p.setFont(sf)
        sub_txt = self.song.get("artist") or ""
        alb_txt = self.song.get("album") or ""
        if alb_txt and alb_txt.lower() not in sub_txt.lower():
            sub_txt = f"{sub_txt}  |  {alb_txt}" if sub_txt else alb_txt
        p.setPen(QColor(220, 226, 240, 208) if dark else QColor(65, 70, 84, 215))
        sub_el = QFontMetrics(sf).elidedText(sub_txt, Qt.TextElideMode.ElideRight, int(tw))
        p.drawText(QRectF(tx, art_r.top() + 69.0, tw, 26.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, sub_el)

        # Play CTA Capsule + optional Download Pill
        play_r = self._play_rect()
        play_hov = (self._btn_hover == "play")
        pg = QLinearGradient(play_r.topLeft(), play_r.bottomRight())
        pg.setColorAt(0.0, accent_light() if play_hov else accent())
        pg.setColorAt(1.0, accent() if play_hov else accent_dark())
        p.setBrush(QBrush(pg))
        p.setPen(Qt.PenStyle.NoPen)
        p.drawRoundedRect(play_r, 21.0, 21.0)
        draw_glass_bevel_rim(p, play_r, 21.0, is_dark=True, width=1.9)
        pf = QFont(FONT_FAMILY); pf.setPointSizeF(10.2); pf.setWeight(QFont.Weight.Black)
        p.setFont(pf)
        p.setPen(QColor(255, 255, 255))
        p.drawText(play_r, Qt.AlignmentFlag.AlignCenter, "▶   Play")

        if has_dl:
            dl_r = self._dl_rect()
            dl_hov = (self._btn_hover == "dl")
            p.setBrush(QColor(255, 255, 255, 44 if dl_hov else 26) if dark else QColor(255, 255, 255, 215 if dl_hov else 175))
            p.setPen(Qt.PenStyle.NoPen)
            p.drawRoundedRect(dl_r, 21.0, 21.0)
            draw_glass_bevel_rim(p, dl_r, 21.0, is_dark=dark, width=1.9)
            p.setPen(QColor(255, 255, 255, 240) if dark else QColor(24, 26, 34, 235))
            df = QFont(FONT_FAMILY); df.setPointSizeF(12.5); df.setWeight(QFont.Weight.Black)
            p.setFont(df)
            p.drawText(dl_r, Qt.AlignmentFlag.AlignCenter, "⬇")

        p.restore()


class SearchSongDelegate(QStyledItemDelegate):
    """Echo-style 74px Search song rows with square artwork, Official badge & thick bold typography."""
    def paint(self, painter, option, index):
        tr = index.data(Qt.ItemDataRole.UserRole) or {}
        pm = index.data(Qt.ItemDataRole.UserRole + 1)
        lst = self.parent()
        dark = bool(SETTINGS.get("dark", True))
        row = index.row()
        playing = (lst.playing_id is not None and tr.get("id") == lst.playing_id)
        is_sel = bool(option.state & QStyle.StateFlag.State_Selected)
        hov = (getattr(lst, "_hover_row", -1) == row)
        sub_hov = getattr(lst, "_sub_btn_hover", "") if hov else ""
        press_t = getattr(lst, "_press_t", 0.0) if getattr(lst, "_press_row", -1) == row else 0.0
        rev_raw = float(getattr(lst, "_reveal_t", 1.0))
        stagger = max(0.0, min(1.0, rev_raw * 1.45 - min(row, 10) * 0.045))
        e_rev = 1.0 - (1.0 - stagger) ** 3

        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        if e_rev < 0.999:
            painter.setOpacity(e_rev)
            painter.translate(0.0, (1.0 - e_rev) * 14.0)

        r = QRectF(option.rect).adjusted(4.0, 3.0, -4.0, -3.0)
        if press_t > 0.01:
            r = r.adjusted(2.5 * press_t, 1.5 * press_t, -2.5 * press_t, -1.5 * press_t)

        tok = m3_tokens(dark)
        if is_sel or playing:
            painter.setBrush(tok["primary"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(r, 20.0, 20.0)
        else:
            painter.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(r, 20.0, 20.0)

        # 54x54 Song Artwork Thumbnail
        art_r = QRectF(r.left() + 10.0, r.center().y() - 27.0, 54.0, 54.0)
        clip = QPainterPath()
        clip.addRoundedRect(art_r, 16.0, 16.0)
        painter.save()
        painter.setClipPath(clip)
        if isinstance(pm, QPixmap) and not pm.isNull():
            painter.drawPixmap(art_r.toRect(), pm)
        else:
            paint_cover_placeholder(painter, art_r)
        if hov or playing:
            painter.fillRect(art_r, QColor(0, 0, 0, 118 if hov else 92))
            draw_sf_icon(painter, "play" if hov else "note", art_r.center(), 18.0,
                         tok["primary"] if (playing and not hov) else QColor(255, 255, 255))
        painter.restore()

        # Right Zone: Action Capsules + Duration
        has_dl = bool(tr.get("url"))
        dur_txt = fmt_duration(tr.get("duration") or 0)
        btn_space = (82.0 if has_dl else 42.0) if (hov or is_sel) else 10.0
        dur_w = 54.0 if dur_txt else 0.0
        right_edge = r.right() - 12.0

        if hov or is_sel:
            more_r = QRectF(right_edge - 32.0, r.center().y() - 16.0, 32.0, 32.0)
            m_bg = tok["on_primary"] if (is_sel or playing) else (tok["surface_container_highest"] if sub_hov == "more" else tok["surface_container"])
            painter.setBrush(m_bg)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(more_r, 16.0, 16.0)
            bar_col = tok["primary"] if (is_sel or playing) else tok["on_surface"]
            painter.setBrush(bar_col)
            mx, my = more_r.center().x(), more_r.center().y()
            for dy in (-4.0, 0.0, 4.0):
                painter.drawRoundedRect(QRectF(mx - 6.0, my + dy - 1.0, 12.0, 2.0), 1.0, 1.0)

            if has_dl:
                dl_r = QRectF(more_r.left() - 38.0, r.center().y() - 16.0, 32.0, 32.0)
                d_bg = tok["primary"] if sub_hov == "dl" else tok["surface_container_highest"]
                if is_sel or playing:
                    d_bg = tok["on_primary"]
                painter.setBrush(d_bg)
                painter.setPen(Qt.PenStyle.NoPen)
                painter.drawRoundedRect(dl_r, 16.0, 16.0)
                painter.setPen(tok["primary"] if (is_sel or playing) else (tok["on_primary"] if sub_hov == "dl" else tok["on_surface"]))
                df = QFont(FONT_FAMILY); df.setPointSizeF(10.5); df.setWeight(QFont.Weight.Black)
                painter.setFont(df)
                painter.drawText(dl_r, Qt.AlignmentFlag.AlignCenter, "⬇")

        if dur_txt:
            dur_r = QRectF(right_edge - btn_space - dur_w, r.center().y() - 12.0, dur_w, 24.0)
            duf = QFont(FONT_FAMILY); duf.setPointSizeF(9.4); duf.setWeight(QFont.Weight.Bold)
            painter.setFont(duf)
            painter.setPen(_with_alpha(tok["on_primary"], 210) if (is_sel or playing) else tok["on_surface_variant"])
            painter.drawText(dur_r, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter, dur_txt)

        # Text Column: Thick Heavy Title + Official Pill + Artist/Album
        tx = art_r.right() + 14.0
        tw = max(80.0, right_edge - btn_space - dur_w - 14.0 - tx)

        tf = QFont(FONT_FAMILY)
        tf.setPointSizeF(11.4)
        tf.setWeight(QFont.Weight.Black if playing else QFont.Weight.ExtraBold)
        tf.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.25)
        painter.setFont(tf)
        painter.setPen((accent_light() if dark else accent()) if playing else (QColor(255, 255, 255) if dark else QColor(20, 22, 28)))
        t_el = QFontMetrics(tf).elidedText(str(tr.get("title") or "Track"), Qt.TextElideMode.ElideRight, int(tw))
        painter.drawText(QRectF(tx, r.center().y() - 22.0, tw, 24.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, t_el)

        # Line 2: Official Pill / Source Tag + Bold Artist
        sub_x = tx
        sub_y = r.center().y() + 5.0
        badge = ""
        is_off = bool(tr.get("is_official"))
        raw_b = str(tr.get("official_badge") or "").strip()
        if is_off and raw_b:
            badge = raw_b if raw_b.startswith("✓") else f"✓ {raw_b}"
        elif is_off:
            badge = "✓ OFFICIAL"
        elif raw_b:
            badge = raw_b
        elif tr.get("local_path"):
            badge = "OFFLINE"

        if badge:
            bf = QFont(FONT_FAMILY); bf.setPointSizeF(7.1); bf.setWeight(QFont.Weight.Black)
            painter.setFont(bf)
            bw = QFontMetrics(bf).horizontalAdvance(badge) + 12.0
            if sub_x + bw + 30.0 < tx + tw:
                br = QRectF(sub_x, sub_y + 1.5, bw, 17.0)
                if is_off:
                    painter.setBrush(QColor(16, 185, 129, 44))
                    painter.setPen(QPen(QColor(52, 211, 153, 165), 1.5))
                    painter.drawRoundedRect(br, 8.5, 8.5)
                    painter.setPen(QColor(110, 247, 192) if dark else QColor(6, 120, 82))
                else:
                    painter.setBrush(QColor(255, 255, 255, 24) if dark else QColor(0, 0, 0, 12))
                    painter.setPen(QPen(QColor(255, 255, 255, 58) if dark else QColor(0, 0, 0, 32), 1.3))
                    painter.drawRoundedRect(br, 8.5, 8.5)
                    painter.setPen(QColor(225, 232, 244, 210) if dark else QColor(55, 62, 76, 215))
                painter.drawText(br, Qt.AlignmentFlag.AlignCenter, badge)
                sub_x += bw + 8.0

        sf = QFont(FONT_FAMILY); sf.setPointSizeF(9.5); sf.setWeight(QFont.Weight.Bold)
        painter.setFont(sf)
        art_txt = str(tr.get("artist") or "")
        alb_txt = str(tr.get("album") or "")
        sub_txt = f"{art_txt}  |  {alb_txt}" if (art_txt and alb_txt and alb_txt.lower() not in art_txt.lower()) else (art_txt or alb_txt)
        painter.setPen(QColor(196, 204, 220, 210) if dark else QColor(88, 94, 108, 220))
        s_el = QFontMetrics(sf).elidedText(sub_txt, Qt.TextElideMode.ElideRight, int(max(30.0, tx + tw - sub_x)))
        painter.drawText(QRectF(sub_x, sub_y, max(30.0, tx + tw - sub_x), 20.0), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, s_el)

        painter.restore()

    def sizeHint(self, option, index):
        return QSize(max(240, option.rect.width()), 74)


class SearchSongList(SmoothWheelMixin, QListWidget):
    """Smooth 120Hz gliding search song cards list (Echo Music style) with single-click play & action pills."""
    play_row = pyqtSignal(int)
    download_row = pyqtSignal(int)
    context_requested = pyqtSignal(list, object)

    def __init__(self, parent=None, autosize: bool = True):
        super().__init__(parent)
        self.autosize = autosize
        self.songs = []
        self.playing_id = None
        self._load_token = 0
        self._hover_row = -1
        self._hover_y = -1.0
        self._hover_a = 0.0
        self._press_row = -1
        self._press_t = 0.0
        self._press_goal = 0.0
        self._reveal_t = 1.0
        self._sub_btn_hover = ""
        self._last_tick = time.monotonic()

        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setMouseTracking(True)
        self.setUniformItemSizes(True)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        if autosize:
            self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setItemDelegate(SearchSongDelegate(self))
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.customContextMenuRequested.connect(self._ctx)
        self._anim = QTimer(self)
        self._anim.timeout.connect(self._tick)
        self.restyle()

    def _wake(self):
        self._last_tick = time.monotonic()
        if not self._anim.isActive():
            self._anim.start(16)

    def restyle(self):
        self.setStyleSheet(
            "QListWidget { background: transparent; border: none; outline: none; }"
            "QListWidget::item { background: transparent; border: none; }"
        )
        self.viewport().update()

    def set_songs(self, songs, request_cover=None):
        self.songs = list(songs or [])
        self._load_token += 1
        tok = self._load_token
        self.clear()
        self._hover_row = -1
        self._press_row = -1
        self._sub_btn_hover = ""
        self._reveal_t = 0.0 if (self.songs and SETTINGS.get("glass_fx", "full") != "off") else 1.0
        for idx, s in enumerate(self.songs):
            it = QListWidgetItem()
            it.setData(Qt.ItemDataRole.UserRole, s)
            it.setSizeHint(QSize(0, 74))
            self.addItem(it)
            cov = s.get("cover") or s.get("thumb") or ""
            if cov and request_cover is not None:
                request_cover(cov, 128, lambda pm, i=idx, t=tok: self._on_item_cover(t, i, pm))
        if self.autosize:
            self.setFixedHeight(74 * len(self.songs) + 6)
        self.mark_playing(self.playing_id)
        if self._reveal_t < 1.0:
            self._wake()

    def _on_item_cover(self, token: int, idx: int, pm):
        if token != self._load_token or pm is None or pm.isNull() or not (0 <= idx < self.count()):
            return
        it = self.item(idx)
        if it is not None:
            it.setData(Qt.ItemDataRole.UserRole + 1, rounded_pixmap(trim_cover_bars(pm), 54, 18.0))
            self.viewport().update(self.visualItemRect(it))

    def mark_playing(self, song_id):
        self.playing_id = song_id
        self.viewport().update()

    def _row_sub_hit(self, row: int, pt: QPointF) -> str:
        if row < 0 or row >= len(self.songs):
            return ""
        rr = QRectF(self.visualItemRect(self.item(row))).adjusted(4.0, 3.0, -4.0, -3.0)
        right_edge = rr.right() - 12.0
        more_r = QRectF(right_edge - 34.0, rr.center().y() - 18.0, 36.0, 36.0)
        if more_r.contains(pt):
            return "more"
        if self.songs[row].get("url"):
            dl_r = QRectF(more_r.left() - 38.0, rr.center().y() - 18.0, 36.0, 36.0)
            if dl_r.contains(pt):
                return "dl"
        return ""

    def mouseMoveEvent(self, event):
        pt = event.position()
        idx = self.indexAt(pt.toPoint())
        row = idx.row() if idx.isValid() else -1
        if row != self._hover_row:
            self._hover_row = row
            if row >= 0 and self._hover_y < 0:
                self._hover_y = float(self.visualItemRect(self.item(row)).y())
            self._wake()
        sub = self._row_sub_hit(row, pt) if row >= 0 else ""
        if sub != self._sub_btn_hover:
            self._sub_btn_hover = sub
            self.viewport().update()
        super().mouseMoveEvent(event)

    def leaveEvent(self, event):
        self._hover_row = -1
        self._sub_btn_hover = ""
        self._wake()
        super().leaveEvent(event)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            idx = self.indexAt(event.position().toPoint())
            if idx.isValid():
                self._press_row = idx.row()
                self._press_goal = 1.0
                self._wake()
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self._press_goal = 0.0
            self._wake()
            idx = self.indexAt(event.position().toPoint())
            if idx.isValid():
                r = idx.row()
                sub = self._row_sub_hit(r, event.position())
                if sub == "dl":
                    self.download_row.emit(r)
                    event.accept()
                    return
                if sub == "more":
                    self.context_requested.emit([self.songs[r]], event.globalPosition().toPoint())
                    event.accept()
                    return
                self.play_row.emit(r)
                event.accept()
                return
        super().mouseReleaseEvent(event)

    def _ctx(self, pos):
        it = self.itemAt(pos)
        if it is None:
            return
        r = self.row(it)
        if 0 <= r < len(self.songs):
            self.setCurrentRow(r)
            self.context_requested.emit([self.songs[r]], self.viewport().mapToGlobal(pos))

    def _tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        dirty = False

        if self._hover_row >= 0 and self._hover_row < self.count():
            gy = float(self.visualItemRect(self.item(self._hover_row)).y())
            if self._hover_y < 0:
                self._hover_y = gy
            if abs(gy - self._hover_y) > 0.25:
                self._hover_y += (gy - self._hover_y) * (1.0 - math.exp(-dt * 24.0))
                dirty = True
            elif self._hover_y != gy:
                self._hover_y = gy
                dirty = True
        goal_ha = 1.0 if self._hover_row >= 0 else 0.0
        if abs(goal_ha - self._hover_a) > 0.01:
            self._hover_a += (goal_ha - self._hover_a) * (1.0 - math.exp(-dt * 20.0))
            dirty = True
        elif self._hover_a != goal_ha:
            self._hover_a = goal_ha
            dirty = True

        if abs(self._press_goal - self._press_t) > 0.01:
            self._press_t += (self._press_goal - self._press_t) * (1.0 - math.exp(-dt * 26.0))
            dirty = True
        elif self._press_t != self._press_goal:
            self._press_t = self._press_goal
            dirty = True

        if self._reveal_t < 1.0:
            self._reveal_t = min(1.0, self._reveal_t + dt * 3.1)
            dirty = True

        if dirty:
            self.viewport().update()
        else:
            self._anim.stop()

    def paintEvent(self, event):
        if self._hover_a > 0.01 and self._hover_y >= 0.0:
            dark = bool(SETTINGS.get("dark", True))
            p = QPainter(self.viewport())
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            hr = QRectF(4.0, self._hover_y + 3.0, max(40.0, self.viewport().width() - 8.0), 68.0)
            p.setBrush(QColor(255, 255, 255, int(24 * self._hover_a)) if dark else QColor(255, 255, 255, int(175 * self._hover_a)))
            p.setPen(Qt.PenStyle.NoPen)
            p.drawRoundedRect(hr, 22.0, 22.0)
            draw_glass_bevel_rim(p, hr, 22.0, is_dark=dark, width=1.8, alpha_mul=self._hover_a)
            p.end()
        super().paintEvent(event)


class SearchPage(SmoothWheelMixin, QScrollArea):
    def __init__(self, win):
        super().__init__()
        self.win = win
        self._swipe_x = 0.0
        self._swipe_ts = 0.0
        self._all_online = []
        self._all_offline = []
        self._artists_list = []
        self._albums_list = []
        self.setWidgetResizable(True)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setStyleSheet(SCROLL_QSS)
        inner = QWidget()
        v = QVBoxLayout(inner)
        v.setContentsMargins(26, 14, 26, 26)
        v.setSpacing(12)

        head = QHBoxLayout()
        head.setSpacing(12)
        self.title = page_title_label("Search")
        self.title.setStyleSheet("font-size: 24pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;")
        self.count_pill = QLabel("")
        self.count_pill.hide()
        head.addWidget(self.title)
        head.addWidget(self.count_pill)
        head.addStretch(1)
        v.addLayout(head)

        sbar = QHBoxLayout()
        sbar.setSpacing(10)
        self.search_input = QLineEdit()
        self.search_input.setPlaceholderText("Search official songs, artists, albums, or offline library…")
        self.search_input.setFixedHeight(42)
        self.search_input.returnPressed.connect(lambda: win.open_search({"q": self.search_input.text().strip(), "source": getattr(self, "_active_src", "all")}))
        self.btn_search = LiquidGlassButton("Search", variant="accent")
        self.btn_search.setFixedHeight(42)
        self.btn_search.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_search.clicked.connect(lambda: win.open_search({"q": self.search_input.text().strip(), "source": getattr(self, "_active_src", "all")}))
        sbar.addWidget(self.search_input, 1)
        sbar.addWidget(self.btn_search)
        v.addLayout(sbar)

        self.filter_chips = ChipBar([
            ("All", "all"),
            ("Official Only", "official"),
            ("Songs", "songs"),
            ("Artists & Albums", "collections"),
            ("Offline", "offline"),
        ])
        self.filter_chips.setFixedWidth(520)
        self.filter_chips.changed.connect(lambda _k: self.refresh_organized_view())
        v.addWidget(self.filter_chips)

        self.status = QLabel("")
        self.status.setStyleSheet(f"color: {m3_tokens(bool(SETTINGS.get('dark', True)))['on_surface_variant'].name()}; font-size: 9.5pt; font-weight: 800;")
        v.addWidget(self.status)

        self.lbl_top = section_label("Top Result")
        self.lbl_top.setStyleSheet("font-size: 13pt; font-weight: 900; letter-spacing: -0.3px;")
        self.top_card = TopResultCard(win)
        self.lbl_offline = section_label("Offline Library")
        self.lbl_offline.setStyleSheet("font-size: 13pt; font-weight: 900; letter-spacing: -0.3px;")
        self.offline_table = SearchSongList(autosize=True)
        self.lbl_artists = section_label("Artists")
        self.lbl_artists.setStyleSheet("font-size: 13pt; font-weight: 900; letter-spacing: -0.3px;")
        self.grid_artists = MediaGrid(win.request_cover, strip=True)
        self.lbl_albums = section_label("Albums")
        self.lbl_albums.setStyleSheet("font-size: 13pt; font-weight: 900; letter-spacing: -0.3px;")
        self.grid_albums = MediaGrid(win.request_cover, strip=True)
        self.lbl_songs = section_label("Songs — Official & Streaming")
        self.lbl_songs.setStyleSheet("font-size: 13pt; font-weight: 900; letter-spacing: -0.3px;")
        self.table = SearchSongList(autosize=True)
        for w in (self.lbl_top, self.top_card, self.lbl_songs, self.table,
                  self.lbl_offline, self.offline_table,
                  self.lbl_artists, self.grid_artists, self.lbl_albums, self.grid_albums):
            v.addWidget(w)
        v.addStretch(1)
        self.setWidget(inner)
        self.restyle()
        self.reset("")

    def wheelEvent(self, event):
        # Smooth horizontal trackpad swipe right returns cleanly to Home
        dx = event.angleDelta().x()
        dy = event.angleDelta().y()
        now = time.monotonic()
        if abs(dx) > abs(dy) * 1.6 and dx > 0:
            if (now - self._swipe_ts) > 0.6:
                self._swipe_x = 0.0
            self._swipe_x += dx
            if self._swipe_x >= 180.0 and (now - self._swipe_ts) > 0.65:
                self._swipe_x = 0.0
                self._swipe_ts = now
                self.win.go_back()
                event.accept()
                return
        else:
            self._swipe_x = 0.0
        super().wheelEvent(event)

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        self.setStyleSheet(scroll_area_qss(dark))
        self.filter_chips.restyle()
        self.offline_table.restyle()
        self.table.restyle()
        self.top_card.update()
        tok = m3_tokens(dark)
        self.btn_search.update()
        bg = tok["surface_container_high"].name()
        bd = tok["outline_variant"].name()
        fg = tok["on_surface"].name()
        self.count_pill.setStyleSheet(
            f"font-size: 8.5pt; font-weight: 800; color: {fg}; background: {bg}; border: 1.0px solid {bd}; border-radius: 14px; padding: 4px 13px;"
        )
        self.setStyleSheet(scroll_area_qss(dark))
        self.status.setStyleSheet(f"color: {tok['on_surface_variant'].name()}; font-size: 9.5pt; font-weight: 800;")

    def set_offline_songs(self, songs):
        self._all_offline = list(songs or [])
        self.refresh_organized_view()

    def set_online_songs(self, songs, label: str = "Songs — Official & Streaming"):
        self._all_online = list(songs or [])
        self.lbl_songs.setText(label)
        self.refresh_organized_view()

    def refresh_organized_view(self):
        f = self.filter_chips.current or "all"
        onl = list(self._all_online)
        off = list(self._all_offline)

        if f == "official":
            show_onl = [s for s in onl if s.get("is_official")]
            show_off = []
            show_cols = False
        elif f == "songs":
            show_onl = onl
            show_off = []
            show_cols = False
        elif f == "collections":
            show_onl = []
            show_off = []
            show_cols = True
        elif f == "offline":
            show_onl = []
            show_off = off
            show_cols = False
        else:
            show_onl = onl
            show_off = off
            show_cols = True

        # Pick highest-ranked song as Top Result
        top_song = None
        if f in ("all", "official", "songs"):
            if show_onl:
                top_song = show_onl[0]
            elif show_off:
                top_song = show_off[0]
        elif f == "offline" and show_off:
            top_song = show_off[0]

        if top_song is not None:
            self.top_card.set_song(top_song)
            self.lbl_top.show()
            self.top_card.show()
        else:
            self.top_card.set_song(None)
            self.lbl_top.hide()
            self.top_card.hide()

        self.table.set_songs(show_onl, self.win.request_cover)
        self.lbl_songs.setVisible(bool(show_onl))
        self.table.setVisible(bool(show_onl))

        self.offline_table.set_songs(show_off, self.win.request_cover)
        self.lbl_offline.setVisible(bool(show_off))
        self.offline_table.setVisible(bool(show_off))

        has_art = show_cols and self.grid_artists.count() > 0
        has_alb = show_cols and self.grid_albums.count() > 0
        self.lbl_artists.setVisible(has_art)
        self.grid_artists.setVisible(has_art)
        self.lbl_albums.setVisible(has_alb)
        self.grid_albums.setVisible(has_alb)

        tot = len(onl) + len(off)
        off_cnt = sum(1 for s in onl if s.get("is_official"))
        if tot > 0:
            txt = f"{tot} track{'s' if tot != 1 else ''}"
            if off_cnt > 0:
                txt += f" · {off_cnt} official"
            self.count_pill.setText(txt)
            self.count_pill.show()
        else:
            self.count_pill.hide()

    def reset(self, q):
        self.title.setText(f"Results for “{q}”" if q else "Search")
        if q and self.search_input.text() != q:
            self.search_input.setText(q)
        self._all_online = []
        self._all_offline = []
        self.grid_artists.clear()
        self.grid_albums.clear()
        self.top_card.set_song(None)
        self.offline_table.set_songs([])
        self.table.set_songs([])
        self.count_pill.hide()
        for w in (self.lbl_top, self.top_card, self.lbl_offline, self.offline_table,
                  self.lbl_artists, self.grid_artists, self.lbl_albums, self.grid_albums, self.lbl_songs, self.table):
            w.hide()

class GlassBackButton(QAbstractButton):
    """Curved iOS 27 Liquid Glass capsule Back button with bold chevron and hover glow."""
    def __init__(self, text: str = "Back", parent=None):
        super().__init__(parent)
        self.label_text = text
        self.setFixedSize(92, 34)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("Go Back")
        self._hv = 0.0
        self._goal = 0.0
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.25
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = (h - 2.0) * 0.5
        dark = bool(SETTINGS.get("dark", True))
        enabled = self.isEnabled()
        hv = self._hv if enabled else 0.0

        tok = m3_tokens(dark)
        sc = tok["surface_container_highest"] if hv > 0.25 else tok["surface_container_high"]
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(sc)
        p.drawRoundedRect(r, rad, rad)
        fg = tok["on_surface"] if enabled else _with_alpha(tok["on_surface_variant"], 100)
        # Thick rounded vector chevron arrow
        cx, cy = 22.0, h * 0.5
        p.setPen(QPen(fg, 2.35, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        p.drawLine(QPointF(cx + 3.2, cy - 5.2), QPointF(cx - 2.6, cy))
        p.drawLine(QPointF(cx - 2.6, cy), QPointF(cx + 3.2, cy + 5.2))
        p.setFont(QFont(FONT_FAMILY, 9, QFont.Weight.Black))
        p.drawText(QRectF(33.0, 0.0, w - 42.0, h), Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, self.label_text)


class DolbyAtmosPillButton(QAbstractButton):
    """True QPainter-curved iOS 27 Liquid Glass capsule badge for Dolby Atmos Spatial Audio."""
    def __init__(self, text: str = "Dolby Atmos", parent=None):
        super().__init__(parent)
        self._label = text
        self._active = False
        self._hv = 0.0
        self._goal = 0.0
        self.setFixedHeight(24)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip("Dolby Atmos Spatial Audio — click for spatial controls")
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.25
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def set_atmos_state(self, active: bool, label: str):
        self._active = bool(active)
        if self._label != label:
            self._label = label
            self.updateGeometry()
        self.update()

    def sizeHint(self) -> QSize:
        f = QFont(FONT_FAMILY)
        f.setPointSizeF(7.2)
        f.setWeight(QFont.Weight.Black)
        f.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, 0.25)
        fm = QFontMetrics(f)
        tw = fm.horizontalAdvance(self._label)
        return QSize(max(108, tw + 32), 24)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        r = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        rad = r.height() * 0.5
        dark = bool(SETTINGS.get("dark", True))
        hv = self._hv

        bg = QLinearGradient(r.topLeft(), r.bottomRight())
        tok = m3_tokens(dark)
        prim = tok["primary"]
        if self._active:
            pcol = prim.lighter(105) if hv > 0.05 else prim
            bg.setColorAt(0.0, _with_alpha(pcol, 246))
            bg.setColorAt(1.0, _with_alpha(prim.darker(106), 240))
        else:
            pc = tok["primary_container"]
            bg.setColorAt(0.0, _with_alpha(pc, int((150 if dark else 195) + 45 * hv)))
            bg.setColorAt(1.0, _with_alpha(tok["surface_container_high"], int((160 if dark else 205) + 35 * hv)))

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(bg)
        p.drawRoundedRect(r, rad, rad)

        if self._active:
            p.setPen(QPen(_with_alpha(prim, 220), 1.25))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(r, rad, rad)
            fg = tok["on_primary"]
        else:
            p.setPen(QPen(_with_alpha(prim, int(135 + 65 * hv)), 1.25))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(r, rad, rad)
            fg = prim if dark else tok["on_primary_container"]

        # Twin spatial sound arcs icon on left (no dot symbols)
        icx, icy = 13.5, h * 0.5
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(fg, 1.55, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawArc(QRectF(icx - 3.1, icy - 3.1, 6.2, 6.2), -55 * 16, 110 * 16)
        p.drawArc(QRectF(icx - 3.1, icy - 3.1, 6.2, 6.2), 125 * 16, 110 * 16)
        p.drawArc(QRectF(icx - 5.4, icy - 5.4, 10.8, 10.8), -48 * 16, 96 * 16)
        p.drawArc(QRectF(icx - 5.4, icy - 5.4, 10.8, 10.8), 132 * 16, 96 * 16)

        f = QFont(FONT_FAMILY)
        f.setPointSizeF(7.2)
        f.setWeight(QFont.Weight.Black)
        f.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, 0.25)
        p.setFont(f)
        p.setPen(fg)
        txt_r = QRectF(23.0, 0.0, max(10.0, w - 30.0), h)
        el = QFontMetrics(f).elidedText(self._label, Qt.TextElideMode.ElideRight, max(8, int(txt_r.width())))
        p.drawText(txt_r, Qt.AlignmentFlag.AlignCenter, el)


class DetailOrbButton(QAbstractButton):
    """Mathematically circular Liquid Glass orb action button (Play / Shuffle / Queue) — never clamps square."""
    def __init__(self, kind: str = "play", size: int = 44, tooltip: str = "", parent=None):
        super().__init__(parent)
        self.kind = kind
        self.setFixedSize(int(size), int(size))
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        if tooltip:
            self.setToolTip(tooltip)
        self._hv = 0.0
        self._goal = 0.0
        self._tmr = QTimer(self)
        self._tmr.timeout.connect(self._tick)

    def _tick(self):
        self._hv += (self._goal - self._hv) * 0.26
        if abs(self._goal - self._hv) < 0.015:
            self._hv = self._goal
            self._tmr.stop()
        self.update()

    def enterEvent(self, event):
        self._goal = 1.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._goal = 0.0
        if not self._tmr.isActive():
            self._tmr.start(10)
        super().leaveEvent(event)

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        s = float(min(self.width(), self.height()))
        hv = self._hv
        pad = 2.5 - 1.2 * hv
        r = QRectF(pad, pad, s - 2.0 * pad, s - 2.0 * pad)
        dark = bool(SETTINGS.get("dark", True))

        tok = m3_tokens(dark)
        if self.kind == "play":
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(tok["primary"])
            p.drawEllipse(r)
            p.setBrush(tok["on_primary"])
            cx, cy = r.center().x(), r.center().y()
            d = s * 0.19
            tri = QPainterPath()
            tri.moveTo(cx - d * 0.65, cy - d)
            tri.lineTo(cx + d * 1.15, cy)
            tri.lineTo(cx - d * 0.65, cy + d)
            tri.closeSubpath()
            p.drawPath(tri)
            return

        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_highest"] if hv > 0.25 else tok["surface_container_high"])
        p.drawEllipse(r)
        fg = tok["primary"] if hv > 0.35 else tok["on_surface"]

        cx, cy = r.center().x(), r.center().y()
        p.setPen(QPen(fg, 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        if self.kind == "plus":
            p.drawLine(QPointF(cx - 6.0, cy), QPointF(cx + 6.0, cy))
            p.drawLine(QPointF(cx, cy - 6.0), QPointF(cx, cy + 6.0))
        else:  # shuffle
            p.drawLine(QPointF(cx - 6.5, cy - 4.0), QPointF(cx + 6.5, cy + 4.0))
            p.drawLine(QPointF(cx - 6.5, cy + 4.0), QPointF(cx + 6.5, cy - 4.0))
            p.drawLine(QPointF(cx + 3.2, cy - 4.4), QPointF(cx + 6.5, cy - 4.0))
            p.drawLine(QPointF(cx + 5.8, cy - 0.8), QPointF(cx + 6.5, cy - 4.0))
            p.drawLine(QPointF(cx + 3.2, cy + 4.4), QPointF(cx + 6.5, cy + 4.0))
            p.drawLine(QPointF(cx + 5.8, cy + 0.8), QPointF(cx + 6.5, cy + 4.0))


class DetailBannerHost(QWidget):
    """Paints curved Liquid Glass tinted hero banner behind DetailPage header."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.tint = None

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        dark = bool(SETTINGS.get("dark", True))
        banner = QRectF(2.0, 2.0, max(60.0, float(self.width()) - 4.0), max(160.0, float(self.height()) - 4.0))
        rad = 26.0
        path = QPainterPath()
        path.addRoundedRect(banner, rad, rad)
        tok = m3_tokens(dark)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_high"])
        p.drawPath(path)


class DetailPage(SmoothWheelMixin, QScrollArea):
    """Album / playlist (track table) or artist (top songs + album grid) with curved Liquid Glass hero header."""
    play_clicked = pyqtSignal()
    shuffle_clicked = pyqtSignal()
    queue_clicked = pyqtSignal()

    def __init__(self, win):
        super().__init__()
        self.win = win
        self.songs = []
        self.circle = False
        self.tint = None
        self.entry = {}
        self.kind = "album"
        self.setWidgetResizable(True)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setStyleSheet(SCROLL_QSS)

        inner = QWidget()
        v = QVBoxLayout(inner)
        v.setContentsMargins(24, 10, 24, 24)
        v.setSpacing(14)

        self.banner_host = DetailBannerHost()
        self.banner_host.setMinimumHeight(204)
        self.banner_host.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Minimum)
        head = QHBoxLayout(self.banner_host)
        head.setContentsMargins(18, 16, 18, 16)
        head.setSpacing(22)
        self.cover = QLabel()
        self.cover.setFixedSize(168, 168)
        head.addWidget(self.cover, 0, Qt.AlignmentFlag.AlignVCenter)
        info = QVBoxLayout()
        info.setSpacing(4)
        self.kind_lbl = QLabel("")
        self.title_lbl = QLabel("")
        self.title_lbl.setWordWrap(True)
        self.title_lbl.setStyleSheet("font-size: 26pt; font-weight: 900; letter-spacing: -0.6px; background: transparent;")
        self.sub_lbl = QLabel("")
        self.sub_lbl.setStyleSheet("font-size: 10pt; font-weight: 800; background: transparent;")
        btns = QHBoxLayout()
        btns.setSpacing(10)
        self.btn_play = DetailOrbButton("play", 52, "Play")
        self.btn_shuffle = DetailOrbButton("shuffle", 42, "Shuffle play")
        self.btn_queue = DetailOrbButton("plus", 42, "Add to queue")
        for b in (self.btn_play, self.btn_shuffle, self.btn_queue):
            btns.addWidget(b, 0, Qt.AlignmentFlag.AlignVCenter)
        btns.addStretch(1)
        self.btn_play.clicked.connect(self.play_clicked.emit)
        self.btn_shuffle.clicked.connect(self.shuffle_clicked.emit)
        self.btn_queue.clicked.connect(self.queue_clicked.emit)
        info.addStretch(1)
        info.addWidget(self.kind_lbl)
        info.addWidget(self.title_lbl)
        info.addWidget(self.sub_lbl)
        info.addSpacing(8)
        info.addLayout(btns)
        info.addStretch(1)
        head.addLayout(info, 1)
        v.addWidget(self.banner_host)

        self.status = QLabel("")
        v.addWidget(self.status)

        self.lbl_songs = section_label("Top Songs")
        self.lbl_songs.hide()
        v.addWidget(self.lbl_songs)
        self.table = TrackTable(autosize=True)
        v.addWidget(self.table)

        self.lbl_albums = section_label("Albums & Singles")
        self.lbl_albums.hide()
        v.addWidget(self.lbl_albums)
        self.grid = MediaGrid(win.request_cover, strip=True, card=162)
        v.addWidget(self.grid)

        v.addStretch(1)
        self.setWidget(inner)
        self.restyle()

    def restyle(self):
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        self.setStyleSheet(scroll_area_qss(dark))
        self.kind_lbl.setStyleSheet(
            f"color: {tok['primary_ink'].name()}; font-size: 8.6pt; font-weight: 900; letter-spacing: 1.2px; background: transparent;"
        )
        sub_c = tok["on_surface_variant"].name()
        self.sub_lbl.setStyleSheet(f"color: {sub_c}; font-size: 10pt; font-weight: 800; background: transparent;")
        self.status.setStyleSheet(f"color: {sub_c}; font-size: 9.5pt; font-weight: 800; background: transparent;")
        self.table.restyle()
        for b in (self.btn_play, self.btn_shuffle, self.btn_queue):
            b.update()
        self.banner_host.update()
        self.update()

    def set_tint(self, color):
        self.tint = color
        self.banner_host.tint = color
        self.banner_host.update()

    def set_cover(self, pm):
        self.cover.setPixmap(rounded_pixmap(pm, 168, 22.0, circle=self.circle))

    def begin(self, kind: str, entry: dict):
        """Show the header from what we already know while the tracks/albums load."""
        self.songs = []
        is_artist = (kind == "artist")
        self.circle = kind in ("artist", "artist_songs", "singer")
        self.tint = None
        self.banner_host.tint = None
        self.banner_host.update()
        kind_lbl_map = {"liked": "PLAYLIST", "artist_songs": "ARTIST", "singer": "SINGER", "search": "SEARCH", "songs": "LIBRARY"}
        self.kind_lbl.setText(kind_lbl_map.get(kind, kind.upper()))
        self.title_lbl.setText(entry.get("name") or "")
        self.sub_lbl.setText(entry.get("subtitle") or card_subtitle(entry, kind))
        self.set_cover(None)
        self.table.set_songs([])
        self.grid.clear()
        self.lbl_songs.hide()
        self.lbl_albums.hide()
        self.table.setVisible(not is_artist)
        self.grid.setVisible(is_artist)
        self.btn_queue.setVisible(True)
        self.status.setText("Loading…")
        self.verticalScrollBar().setValue(0)

    def _set_detail_title(self, text: str):
        t = str(text or "")
        pt = 20.0 if len(t) > 34 else (23.0 if len(t) > 22 else 26.0)
        self.title_lbl.setStyleSheet(f"font-size: {pt}pt; font-weight: 900; letter-spacing: -0.5px; background: transparent;")
        self.title_lbl.setText(t)

    def show_songs(self, kind: str, entry: dict, songs):
        self.songs = list(songs)
        mins = sum(s.get("duration", 0) for s in self.songs) // 60
        bits = [entry.get("artist") or "", str(entry["year"]) if entry.get("year") else "",
                f"{len(self.songs)} songs", f"{mins} min" if mins else ""]
        self._set_detail_title(entry.get("name") or self.title_lbl.text())
        self.sub_lbl.setText("  •  ".join(b for b in bits if b))
        self.lbl_songs.hide()
        self.lbl_albums.hide()
        self.grid.hide()
        self.table.set_songs(self.songs)
        self.table.show()
        self.status.setText("" if self.songs else "This list is empty.")

    def show_artist(self, entry: dict, albums, songs: list = None):
        self._set_detail_title(entry.get("name") or self.title_lbl.text())
        albs = list(albums or [])
        sngs = list(songs or [])
        self.songs = sngs
        bits = []
        if sngs:
            bits.append(f"{len(sngs)} top song{'s' if len(sngs) != 1 else ''}")
        if albs:
            bits.append(f"{len(albs)} album{'s' if len(albs) != 1 else ''}")
        self.sub_lbl.setText("  •  ".join(bits) if bits else "Artist")
        self.table.set_songs(sngs)
        self.lbl_songs.setVisible(bool(sngs))
        self.table.setVisible(bool(sngs))
        self.grid.clear()
        self.grid.add_entries(albs, "album")
        self.lbl_albums.setVisible(bool(albs))
        self.grid.setVisible(bool(albs))
        self.status.setText("" if (albs or sngs) else "No albums or songs found for this artist.")


class ConnectPrompt(QWidget):
    def __init__(self, win):
        super().__init__()
        v = QVBoxLayout(self)
        v.setAlignment(Qt.AlignmentFlag.AlignCenter)
        v.setSpacing(12)
        title = QLabel("Connect your music server")
        title.setAlignment(Qt.AlignmentFlag.AlignCenter)
        title.setStyleSheet("font-size: 20pt; font-weight: 700;")
        text = QLabel("Browse your albums, artists and playlists from Navidrome, Jellyfin\nor any OpenSubsonic server, and play them here.")
        text.setAlignment(Qt.AlignmentFlag.AlignCenter)
        text.setStyleSheet("color: rgba(150, 156, 168, 0.98); font-size: 10.5pt;")
        self.button = LiquidGlassButton("Connect to a server…", variant="primary")
        self.button.setFixedHeight(42)
        self.button.setCursor(Qt.CursorShape.PointingHandCursor)
        self.button.clicked.connect(win.open_server_dialog)
        v.addStretch(1)
        v.addWidget(title)
        v.addWidget(text)
        v.addSpacing(6)
        v.addWidget(self.button, 0, Qt.AlignmentFlag.AlignCenter)
        v.addStretch(2)

    def restyle(self):
        self.button.update()

class ServerDialog(LiquidGlassDialog):
    def __init__(self, win):
        super().__init__(win, "OxygenCloud & Media Servers", 560, 590)
        self.setMinimumSize(490, 520)
        self.setStyleSheet(self._dialog_qss())
        cfg = SETTINGS.get("server") or {}
        root = QVBoxLayout(self)
        root.setContentsMargins(16, 16, 16, 16)
        panel = FrostedGlassFrame(radius=28.0, is_dark=bool(SETTINGS.get("dark", True)))
        lay = QVBoxLayout(panel)
        lay.setContentsMargins(22, 20, 22, 18)
        lay.setSpacing(12)

        # ---- Built-in Personal OxygenCloud Server Card ----
        cloud_card = SettingsGlassCard("OXYGENCLOUD PERSONAL SERVER")
        cb = cloud_card.body_layout()
        srv = getattr(win, "cloud_server", None)
        urls = srv.urls() if srv else ([win.cloud_base_url()] if win.cloud_base_url() else [])
        lan_txt = "  ·  ".join(urls) if urls else "Not running"
        self.cloud_info = QLabel(f"Online  ·  {lan_txt}" if srv else "Cloud server inactive")
        self.cloud_info.setObjectName("sgRowSub")
        self.cloud_info.setWordWrap(True)
        cb.addWidget(self.cloud_info)

        cbtns = QHBoxLayout()
        cbtns.setSpacing(8)
        btn_cloud_use = LiquidGlassButton("Connect to Cloud", variant="primary")
        btn_cloud_use.setObjectName("primaryGlassBtn")
        btn_cloud_use.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_cloud_use.clicked.connect(self.connect_local_cloud)
        btn_cloud_up = LiquidGlassButton("Upload Song")
        btn_cloud_up.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_cloud_up.clicked.connect(self.upload_to_cloud)
        btn_cloud_web = LiquidGlassButton("Open Web Player")
        btn_cloud_web.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_cloud_web.clicked.connect(self.open_cloud_web)
        cbtns.addWidget(btn_cloud_use)
        cbtns.addWidget(btn_cloud_up)
        cbtns.addWidget(btn_cloud_web)
        cb.addLayout(cbtns)
        lay.addWidget(cloud_card)

        ext_card = SettingsGlassCard("EXTERNAL SERVER (NAVIDROME · SUBSONIC · JELLYFIN)")
        ev = ext_card.body_layout()
        ev.setSpacing(7)
        ev.addWidget(QLabel("Server type"))
        self.combo_type = GlassComboBox()
        self.combo_type.addItem("Navidrome / Subsonic / OpenSubsonic", "subsonic")
        self.combo_type.addItem("Jellyfin", "jellyfin")
        self.combo_type.setCurrentIndex(max(0, self.combo_type.findData(cfg.get("type", "subsonic"))))
        ev.addWidget(self.combo_type)

        ev.addWidget(QLabel("Server address"))
        self.edit_url = QLineEdit(cfg.get("url", ""))
        self.edit_url.setPlaceholderText("https://music.example.com   or   192.168.1.20:4533")
        ev.addWidget(self.edit_url)
        ev.addWidget(QLabel("Username"))
        self.edit_user = QLineEdit(cfg.get("user", ""))
        ev.addWidget(self.edit_user)
        ev.addWidget(QLabel("Password"))
        self.edit_pass = QLineEdit()
        self.edit_pass.setEchoMode(QLineEdit.EchoMode.Password)
        self.edit_pass.setPlaceholderText("Only used to sign in — never stored")
        self.edit_pass.returnPressed.connect(self.connect_clicked)
        ev.addWidget(self.edit_pass)
        lay.addWidget(ext_card)

        self.status = QLabel("")
        self.status.setWordWrap(True)
        self.status.setObjectName("sgRowSub")
        lay.addWidget(self.status)
        lay.addStretch(1)

        row = QHBoxLayout()
        row.setSpacing(8)
        self.btn_disconnect = LiquidGlassButton("Disconnect", variant="danger")
        self.btn_disconnect.setObjectName("dangerGlassBtn")
        self.btn_disconnect.setVisible(bool(cfg.get("url")))
        btn_cancel = LiquidGlassButton("Cancel")
        self.btn_connect = LiquidGlassButton("Connect", variant="primary")
        self.btn_connect.setObjectName("primaryGlassBtn")
        self.btn_connect.setDefault(True)
        self.btn_disconnect.clicked.connect(self.disconnect_clicked)
        btn_cancel.clicked.connect(self.reject)
        self.btn_connect.clicked.connect(self.connect_clicked)
        row.addWidget(self.btn_disconnect)
        row.addStretch(1)
        row.addWidget(btn_cancel)
        row.addWidget(self.btn_connect)
        lay.addLayout(row)
        root.addWidget(panel)

    def connect_local_cloud(self):
        base = self.win.cloud_base_url()
        if not base:
            self.status.setText("OxygenCloud server is unavailable.")
            return
        self.status.setText("Connecting to OxygenCloud…")
        self.win.run_api(lambda: SubsonicClient.login(base, "oxygen", "cloud"), self._ok, self._err)

    def upload_to_cloud(self):
        if not HAS_CLOUD or oxygencloud_server is None:
            return
        files, _ = QFileDialog.getOpenFileNames(
            self, "Upload Audio to OxygenCloud", str(Path.home()),
            "Audio Files (*.mp3 *.flac *.m4a *.wav *.ogg *.opus);;All Files (*)",
        )
        if not files:
            return
        added = 0
        for fp in files:
            try:
                oxygencloud_server.upload_local_file_to_cloud(fp)
                added += 1
            except Exception:
                pass
        self.win.load_library_from_db()
        self.status.setText(f"Uploaded {added} track(s) to OxygenCloud.")
        self.win.toast(f"Uploaded {added} track(s) to OxygenCloud", 2400)

    def open_cloud_web(self):
        base = self.win.cloud_base_url()
        if base:
            from PyQt6.QtGui import QDesktopServices
            QDesktopServices.openUrl(QUrl(base))

    def connect_clicked(self):
        url, user, pw = self.edit_url.text().strip(), self.edit_user.text().strip(), self.edit_pass.text()
        if not url or not user or not pw:
            self.status.setText("Enter the server address, username and password.")
            return
        cls = SubsonicClient if self.combo_type.currentData() == "subsonic" else JellyfinClient
        self.btn_connect.setEnabled(False)
        self.status.setText("Connecting…")
        self.win.run_api(lambda: cls.login(url, user, pw), self._ok, self._err)

    def _ok(self, client):
        if not self.isVisible():
            return
        self.win.set_server(client)
        self.accept()

    def _err(self, msg):
        self.status.setText(msg)
        self.btn_connect.setEnabled(True)

    def disconnect_clicked(self):
        self.win.set_server(None)
        self.accept()

def dominant_color_from_image(img):
    """Chromatic 12-bin cluster dominant colour of a QImage (prevents opposing hues cancelling into mud)."""
    if img is None or img.isNull():
        return None
    if img.width() > 96 or img.height() > 96:
        img = img.scaled(64, 36, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.FastTransformation)
    small = img.scaled(20, 20, Qt.AspectRatioMode.IgnoreAspectRatio,
                       Qt.TransformationMode.SmoothTransformation).convertToFormat(QImage.Format.Format_RGB32)
    samples = []
    bins = [0.0] * 12
    total_w = 0.0
    chrom_w = 0.0
    for y in range(20):
        for x in range(20):
            c = QColor(small.pixel(x, y))
            h, s, v, _ = c.getHsvF()
            if v < 0.08 or (v > 0.98 and s < 0.10):
                continue
            wgt = (0.14 + (s * 1.86)) * (v ** 0.92)
            total_w += wgt
            if h >= 0.0 and s >= 0.16:
                b = int((h % 1.0) * 12.0) % 12
                bins[b] += wgt
                chrom_w += wgt
            samples.append((h, s, v, c.red(), c.green(), c.blue(), wgt))
    if total_w <= 0.0:
        return QColor("#b8c0cc")
    if chrom_w < total_w * 0.07:
        return QColor("#b8c0cc")
    # Pick dominant 3-bin hue neighborhood so vibrant artwork regions never cancel each other out
    best_b = max(range(12), key=lambda b: bins[b] + 0.55 * bins[(b - 1) % 12] + 0.55 * bins[(b + 1) % 12])
    win_h = (best_b + 0.5) / 12.0
    tr = tg = tb = cw = 0.0
    for h, s, v, rr, gg, bb, wgt in samples:
        if h < 0.0 or s < 0.14:
            continue
        dh = abs(((h - win_h + 0.5) % 1.0) - 0.5)
        if dh <= 0.14:
            tr += rr * wgt
            tg += gg * wgt
            tb += bb * wgt
            cw += wgt
    if cw <= 0.0:
        return QColor("#b8c0cc")
    col = QColor(int(tr / cw), int(tg / cw), int(tb / cw))
    h, s, v, _ = col.getHsvF()
    return QColor.fromHsvF(max(0.0, h), max(0.32, min(0.94, s * 1.05)), min(max(v, 0.54), 0.94))


def tone_color_from_features(bass: float, mid: float, high: float, centroid: float, energy: float = 0.5) -> QColor:
    """Derive a vivid Material You tone colour from song spectral energy (warm bass, vocal mid, bright treble)."""
    tot = max(1e-4, float(bass) + float(mid) + float(high))
    nb, nm, nh = float(bass) / tot, float(mid) / tot, float(high) / tot
    cen = max(0.0, min(1.0, float(centroid)))
    if cen < 0.34 or nb >= 0.44:
        # Deep Warm Bass / Sub Punch -> Warm Coral / Terracotta Amber
        hue = 0.03 + 0.05 * max(0.0, min(1.0, (0.48 - nb) * 2.5 + cen * 0.4))
    elif cen >= 0.54 or nh >= 0.36:
        # Crisp Bright Treble / High-Energy Pop & Synth -> Sapphire Blue to Electric Violet
        hue = 0.57 + 0.16 * max(0.0, min(1.0, (cen - 0.50) * 2.2))
    elif nm >= nb:
        # Lush Vocal / Acoustic Midrange -> Rose Magenta if warmer or Ocean Teal if crisp
        hue = 0.93 if nb > nh * 1.15 else 0.47
    else:
        hue = 0.50
    sat = min(0.84, max(0.58, 0.62 + 0.22 * min(1.0, float(energy))))
    val = 0.92
    return QColor.fromHsvF(hue % 1.0, sat, val)


def tone_color_from_spectrum(spec) -> QColor | None:
    """Compute a song's musical audio tone accent from an (N, 48) FFT spectrogram array."""
    try:
        arr = np.asarray(spec, dtype=np.float32)
        if arr.ndim != 2 or arr.shape[0] < 1 or arr.shape[1] < 8:
            return None
        mean_bins = np.mean(arr, axis=0)
        n = len(mean_bins)
        b_end = max(1, n // 4)
        m_end = max(b_end + 1, (n * 5) // 8)
        bass = float(np.mean(mean_bins[:b_end]))
        mid = float(np.mean(mean_bins[b_end:m_end]))
        high = float(np.mean(mean_bins[m_end:]))
        wsum = float(np.sum(mean_bins))
        if wsum <= 1e-5:
            return None
        cen = float(np.sum(np.arange(n, dtype=np.float32) * mean_bins) / (wsum * max(1, n - 1)))
        energy = float(np.percentile(arr, 85))
        return tone_color_from_features(bass, mid, high, cen, energy)
    except Exception:
        return None


_COVER_DOMINANT_CACHE: dict[int, QColor] = {}
_TRACK_PALETTE_CACHE: dict[str, QColor] = {}


def dominant_color(pm):
    """Extract and cache the single dominant colour of a QPixmap once per cover."""
    if pm is None or pm.isNull():
        return None
    ckey = int(pm.cacheKey())
    if ckey and ckey in _COVER_DOMINANT_CACHE:
        return QColor(_COVER_DOMINANT_CACHE[ckey])
    col = dominant_color_from_image(pm.toImage())
    if col is not None and ckey:
        if len(_COVER_DOMINANT_CACHE) >= 256:
            _COVER_DOMINANT_CACHE.clear()
        _COVER_DOMINANT_CACHE[ckey] = QColor(col)
    return col

def _boost_vivid_color(c: QColor, min_sat: float = 0.56, min_val: float = 0.52, max_val: float = 0.94) -> QColor:
    """Lift muted/dark sampled pixels into jewel-toned luminous aurora colors (preserving monochrome covers cleanly)."""
    h, s, v, _ = c.getHsvF()
    if h < 0.0 or s < 0.14:
        return QColor.fromHsvF(0.60, min(0.08, max(0.0, s * 0.50)), min(max_val, max(v, min_val)))
    s = min(1.0, max(s * 1.18, min_sat))
    v = min(max_val, max(v, min_val))
    return QColor.fromHsvF(h, s, v)

def _atmosphere_highlight(c: QColor, dark: bool = True) -> QColor:
    """Material-You tonal highlight adapted naturally to the cover's warm/cool/monochrome atmosphere."""
    if c is None or not c.isValid():
        return QColor(224, 218, 212) if dark else accent()
    h, s, v, _ = c.getHsvF()
    if h < 0.0 or s < 0.14:
        return QColor(224, 226, 234) if dark else QColor(68, 74, 88)
    sat = min(0.72, max(s * 0.82, 0.14))
    val = min(0.92, max(0.76, v * 1.16)) if dark else min(0.68, max(0.38, v * 0.85))
    return QColor.fromHsvF(h, sat, val)

def _atmosphere_surface(c: QColor, dark: bool = True) -> QColor:
    """Muted frosted tonal surface matching the active cover art atmosphere."""
    if c is None or not c.isValid():
        return QColor(28, 28, 34) if dark else QColor(246, 248, 252)
    h, s, _v, _ = c.getHsvF()
    if h < 0.0:
        return QColor(28, 28, 34) if dark else QColor(246, 248, 252)
    return QColor.fromHsvF(h, min(0.36, s * 0.72), 0.24 if dark else 0.94)

def extract_cover_palette(pm) -> list:
    """Sample 4 distinct spatial regions of cover art into a rich luminous aurora palette."""
    if pm is None or pm.isNull():
        return [
            QColor("#3b82f6"),
            QColor("#8b5cf6"),
            QColor("#06b6d4"),
            QColor("#e11d48"),
        ]
    small = pm.toImage().scaled(24, 24, Qt.AspectRatioMode.IgnoreAspectRatio,
                                Qt.TransformationMode.SmoothTransformation).convertToFormat(QImage.Format.Format_RGB32)
    regions = ((0, 12, 0, 12), (12, 24, 0, 12), (0, 12, 12, 24), (12, 24, 12, 24))
    out = []
    for x0, x1, y0, y1 in regions:
        tr = tg = tb = tw = 0.0
        for y in range(y0, y1):
            for x in range(x0, x1):
                c = QColor(small.pixel(x, y))
                s, v = c.hsvSaturationF(), c.valueF()
                if v < 0.06:
                    continue
                wgt = 0.08 + (s * 1.65) * (v ** 1.15)
                tr += c.red() * wgt
                tg += c.green() * wgt
                tb += c.blue() * wgt
                tw += wgt
        if tw > 0.0:
            out.append(_boost_vivid_color(QColor(int(tr / tw), int(tg / tw), int(tb / tw))))
        else:
            out.append(accent())
    return out

class ToggleIconButton(QAbstractButton):
    """Shuffle / repeat / search / tools icon with active accent highlight."""
    def __init__(self, kind: str, parent=None):
        super().__init__(parent)
        self.kind = kind
        self.mode = "off"                   # shuffle/more: off/on   repeat: off/all/one
        self.setFixedSize(32, 32)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setToolTip(self._tip_for(self.mode))

    def _tip_for(self, mode: str) -> str:
        if self.kind == "shuffle":
            return "Shuffle"
        if self.kind == "search":
            return "Quick online search  (Ctrl+K)"
        if self.kind == "more":
            return "Audio effects, Vibe, AI & Lyrics tools"
        return "Repeat"

    def set_mode(self, mode: str):
        self.mode = mode
        self.setToolTip(self._tip_for(mode))
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        on = self.mode != "off"
        dark = bool(SETTINGS.get("dark", True))
        hov = self.underMouse()
        if on or hov:
            tok = m3_tokens(dark)
            orb = QRectF(1.0, 1.0, float(self.width()) - 2.0, float(self.height()) - 2.0)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
            painter.drawEllipse(orb)
        tok = m3_tokens(dark)
        col = tok["primary"] if on else (tok["on_surface"] if hov else tok["on_surface_variant"])
        pen = QPen(col, 1.8, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin)
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)

        def arrow(x, y, right=True):
            d = 3.2 if right else -3.2
            tri = QPainterPath()
            tri.moveTo(x - d, y - 3.2)
            tri.lineTo(x + d, y)
            tri.lineTo(x - d, y + 3.2)
            tri.closeSubpath()
            painter.save()
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(col)
            painter.drawPath(tri)
            painter.restore()

        if self.kind == "shuffle":
            a = QPainterPath()
            a.moveTo(7, 11); a.lineTo(11, 11); a.cubicTo(15, 11, 15, 21, 19, 21); a.lineTo(22, 21)
            b = QPainterPath()
            b.moveTo(7, 21); b.lineTo(11, 21); b.cubicTo(15, 21, 15, 11, 19, 11); b.lineTo(22, 11)
            painter.drawPath(a)
            painter.drawPath(b)
            arrow(24.5, 11)
            arrow(24.5, 21)
        elif self.kind == "search":
            draw_sf_icon(painter, "search", QPointF(16.0, 16.0), 14.5, col)
        elif self.kind == "more":
            # Crisp 3-row curved equalizer/tune bars (zero dots)
            painter.setPen(QPen(col, 1.85, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            for row_y, knob_x in ((10.5, 19.5), (16.0, 12.5), (21.5, 18.0)):
                painter.drawLine(QPointF(8.5, row_y), QPointF(23.5, row_y))
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(col)
                painter.drawRoundedRect(QRectF(knob_x - 2.3, row_y - 1.8, 4.6, 3.6), 1.8, 1.8)
                painter.setPen(QPen(col, 1.85, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                painter.setBrush(Qt.BrushStyle.NoBrush)
        else:
            top = QPainterPath()
            top.moveTo(8, 17); top.lineTo(8, 14); top.quadTo(8, 11, 11, 11); top.lineTo(21, 11)
            bot = QPainterPath()
            bot.moveTo(24, 15); bot.lineTo(24, 18); bot.quadTo(24, 21, 21, 21); bot.lineTo(11, 21)
            painter.drawPath(top)
            painter.drawPath(bot)
            arrow(24, 11)
            arrow(8, 21, right=False)
            if self.mode == "one":
                f = QFont(FONT_FAMILY)
                f.setPointSizeF(6.5)
                f.setBold(True)
                painter.setFont(f)
                painter.setPen(col)
                painter.drawText(QRectF(11, 12.5, 10, 8), Qt.AlignmentFlag.AlignCenter.value, "1")
        if on:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(col)
            painter.drawRoundedRect(QRectF(11.0, 27.0, 10.0, 2.2), 1.1, 1.1)

class HeartButton(QAbstractButton):
    """Like button (works for local library tracks, online streams, and server songs). Pops when toggled."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedSize(30, 30)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.liked = False
        self._t = 1.0
        self.setEnabled(True)
        self.setToolTip("Save to Liked Songs")
        self.anim = QVariantAnimation(self)
        self.anim.setDuration(320)
        self.anim.setStartValue(0.0)
        self.anim.setEndValue(1.0)
        self.anim.valueChanged.connect(self._tick)

    def _tick(self, v):
        self._t = float(v)
        self.update()

    def set_liked(self, liked: bool, animate: bool = False):
        self.liked = bool(liked)
        self.setToolTip("Remove from Liked Songs" if self.liked else "Save to Liked Songs")
        if animate:
            self.anim.stop()
            self.anim.setEasingCurve(QEasingCurve.Type.OutBack)
            self.anim.start()
        else:
            self._t = 1.0
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        dark = bool(SETTINGS.get("dark", True))
        hov = self.underMouse()
        if hov or (self.liked and self.isEnabled()):
            tok = m3_tokens(dark)
            orb = QRectF(1.0, 1.0, float(self.width()) - 2.0, float(self.height()) - 2.0)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
            painter.drawEllipse(orb)
        cx, cy = self.width() / 2.0, self.height() / 2.0 + 1.0
        scale = 1.0 + 0.3 * math.sin(math.pi * self._t)
        painter.translate(cx, cy)
        painter.scale(scale, scale)
        heart = QPainterPath()
        heart.moveTo(0, 7.5)
        heart.cubicTo(-14, -2, -6.5, -11, 0, -4)
        heart.cubicTo(6.5, -11, 14, -2, 0, 7.5)
        if not self.isEnabled():
            painter.setPen(QPen(QColor(150, 156, 168, 90), 1.6))
            painter.setBrush(Qt.BrushStyle.NoBrush)
        elif self.liked:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(accent_light())
        else:
            dark = bool(SETTINGS.get("dark", True))
            idle = QColor(170, 176, 190) if dark else QColor(88, 94, 108)
            hover = QColor(255, 255, 255, 240) if dark else QColor(20, 22, 28)
            painter.setPen(QPen(hover if self.underMouse() else idle, 1.7))
            painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawPath(heart)

class ChipBar(QWidget):
    """iOS 27 segmented capsule bar with luminous frosted Liquid Glass selection pill."""
    changed = pyqtSignal(str)

    def __init__(self, items, height: int = 34, parent=None):
        super().__init__(parent)
        self.items = list(items)
        self._h = int(height)
        self.current = self.items[0][1]
        self._hover_idx = -1
        self._pill_pos = 0.0
        self.setFixedHeight(self._h)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self._anim = QVariantAnimation(self)
        self._anim.setDuration(280)
        self._anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self._anim.valueChanged.connect(self._on_anim)

    def _on_anim(self, v):
        self._pill_pos = float(v)
        self.update()

    def _index_of(self, key) -> int:
        return next((i for i, (_, k) in enumerate(self.items) if k == key), 0)

    def select(self, key, emit=True):
        if key not in [k for _, k in self.items]:
            return
        changed = (key != self.current)
        self.current = key
        target = float(self._index_of(key))
        if self.isVisible() and abs(target - self._pill_pos) > 0.01:
            self._anim.stop()
            self._anim.setStartValue(self._pill_pos)
            self._anim.setEndValue(target)
            self._anim.start()
        else:
            self._pill_pos = target
            self.update()
        if emit and changed:
            self.changed.emit(key)

    def _idx_at(self, x: float) -> int:
        n = max(1, len(self.items))
        pad = 3.0
        seg_w = max(1.0, (self.width() - 2.0 * pad) / n)
        return max(0, min(n - 1, int((x - pad) / seg_w)))

    def mouseMoveEvent(self, event):
        idx = self._idx_at(event.position().x())
        if idx != self._hover_idx:
            self._hover_idx = idx
            self.setToolTip(self.items[idx][0])
            self.update()

    def leaveEvent(self, event):
        if self._hover_idx != -1:
            self._hover_idx = -1
            self.setToolTip("")
            self.update()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            idx = self._idx_at(event.position().x())
            self.select(self.items[idx][1], emit=True)

    def sizeHint(self):
        f = QFont(FONT_FAMILY)
        f.setWeight(QFont.Weight.DemiBold)
        f.setPointSizeF(8.5)
        max_lbl = max((QFontMetrics(f).horizontalAdvance(lbl) for lbl, _ in self.items), default=48)
        return QSize(max(160, len(self.items) * (max_lbl + 18) + 8), self._h)

    def minimumSizeHint(self):
        return QSize(max(96, len(self.items) * 32), self._h)

    def restyle(self):
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        w, h = float(self.width()), float(self.height())
        n = max(1, len(self.items))
        dark = bool(SETTINGS.get("dark", True))

        # Outer 100% Opaque Pixel Material 3 tonal segmented bar track
        tok = m3_tokens(dark)
        outer = QRectF(1.0, 1.0, w - 2.0, h - 2.0)
        orad = outer.height() * 0.5
        painter.setPen(QPen(tok["outline_variant"], 1.0))
        painter.setBrush(tok["surface_container_high"])
        painter.drawRoundedRect(outer, orad, orad)

        pad = 3.0
        seg_w = (w - 2.0 * pad) / n
        pill_h = h - 2.0 * pad
        prad = pill_h * 0.5

        if 0 <= self._hover_idx < n and self._hover_idx != self._index_of(self.current):
            hr = QRectF(pad + self._hover_idx * seg_w, pad, seg_w, pill_h)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"])
            painter.drawRoundedRect(hr, prad, prad)

        # Expressive Material 3 solid primary active selection pill
        px = pad + self._pill_pos * seg_w
        pr = QRectF(px, pad, seg_w, pill_h)
        painter.setBrush(tok["primary"])
        painter.setPen(Qt.PenStyle.NoPen)
        painter.drawRoundedRect(pr, prad, prad)

        # Segment labels (smoothly switch to crisp icons below 42px per pill so nothing overlaps or truncates awkwardly)
        if seg_w < 42.0:
            for i, (_label, key) in enumerate(self.items):
                active = (key == self.current)
                col = tok["on_primary"] if active else tok["on_surface_variant"]
                sr = QRectF(pad + i * seg_w, pad, seg_w, pill_h)
                draw_sf_icon(painter, key, sr.center(), min(14.5, seg_w * 0.52), col)
        else:
            base_pt = 8.4
            f = QFont(FONT_FAMILY)
            f.setWeight(QFont.Weight.ExtraBold)
            f.setPointSizeF(base_pt)
            max_lbl = max((QFontMetrics(f).horizontalAdvance(lbl) for lbl, _ in self.items), default=40)
            avail = max(12.0, seg_w - 8.0)
            if max_lbl > avail and avail > 12.0:
                pt = max(7.0, base_pt * (avail / max_lbl))
                f.setPointSizeF(pt)
            for i, (label, key) in enumerate(self.items):
                active = (key == self.current)
                f.setWeight(QFont.Weight.Black if active else QFont.Weight.Bold)
                painter.setFont(f)
                painter.setPen(tok["on_primary"] if active else tok["on_surface_variant"])
                sr = QRectF(pad + i * seg_w, pad, seg_w, pill_h)
                text_r = sr.adjusted(4.0, 0.0, -4.0, 0.0)
                elided = QFontMetrics(f).elidedText(label, Qt.TextElideMode.ElideRight, max(4, int(text_r.width())))
                painter.save()
                painter.setClipRect(sr)
                painter.drawText(text_r, Qt.AlignmentFlag.AlignCenter.value, elided)
                painter.restore()


class BrandLogoLabel(QWidget):
    """Google Pixel style circular adaptive emblem + Google Sans wordmark."""
    def __init__(self, text="OxygenMusic", parent=None):
        super().__init__(parent)
        self._text = text
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.setFixedHeight(36)

    def minimumSizeHint(self):
        return QSize(28, 36)

    def _logo_fonts(self, pt: float):
        f_bold = QFont()
        f_bold.setFamilies(["Google Sans Flex", "Google Sans", "Product Sans", FONT_FAMILY])
        f_bold.setPointSizeF(pt)
        f_bold.setWeight(QFont.Weight.Bold)
        f_bold.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.35)
        f_light = QFont()
        f_light.setFamilies(["Google Sans Flex", "Google Sans", "Product Sans", FONT_FAMILY])
        f_light.setPointSizeF(pt)
        f_light.setWeight(QFont.Weight.DemiBold)
        f_light.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.25)
        return f_bold, f_light

    def sizeHint(self):
        f_bold, _ = self._logo_fonts(15.5)
        return QSize(QFontMetrics(f_bold).horizontalAdvance(self._text) + 42, 36)

    def paintEvent(self, event):
        w, h = self.width(), self.height()
        if w <= 16:
            return
        dark = bool(SETTINGS.get("dark", True))
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)

        tok = m3_tokens(dark)
        # Crisp Google Pixel Material You circular emblem medallion
        bsz = 28.0
        badge = QRectF(1.0, (h - bsz) * 0.5, bsz, bsz)
        p.setBrush(QColor("#F7EFE6") if dark else QColor("#FFFFFF"))
        rim_col = tok["primary"] if _SONG_SYNC_ACCENT is not None else tok["outline_variant"]
        p.setPen(QPen(rim_col, 1.3))
        p.drawEllipse(badge)
        draw_oxygen_emblem(p, badge.adjusted(2.2, 2.2, -2.2, -2.2), on_light=True, sync_col=_SONG_SYNC_ACCENT)

        tx = bsz + 8.0
        avail = max(10.0, w - tx - 2.0)
        pt = 15.2
        f_bold, f_light = self._logo_fonts(pt)

        p1, p2 = "Oxygen", "Music"
        need = QFontMetrics(f_bold).horizontalAdvance(p1) + QFontMetrics(f_light).horizontalAdvance(p2)
        if need > avail:
            pt = max(8.8, pt * (avail / float(max(1, need))) * 0.96)
            f_bold, f_light = self._logo_fonts(pt)

        w1 = QFontMetrics(f_bold).horizontalAdvance(p1)
        p.setFont(f_bold)
        p.setPen(tok["on_surface"])
        p.drawText(QRectF(tx, 0, w1 + 4, h), Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, p1)

        rem_w = max(0.0, avail - w1)
        if rem_w > 6:
            p.setFont(f_light)
            p.setPen(tok["primary_ink"])
            txt2 = QFontMetrics(f_light).elidedText(p2, Qt.TextElideMode.ElideRight, int(rem_w))
            p.drawText(QRectF(tx + w1, 0, rem_w, h), Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, txt2)


class ServerStatusPill(QAbstractButton):
    """Material 3 Expressive capsule pill for bottom-sidebar server endpoint with live 6px green indicator."""
    def __init__(self, text="Connect to a server…", parent=None):
        super().__init__(parent)
        self._text = text
        self._connected = False
        self._compact = False
        self.setFixedHeight(36)
        self.setMinimumWidth(36)
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

    def set_status(self, connected: bool, text: str, compact: bool = False):
        self._connected = bool(connected)
        self._text = str(text or "")
        self._compact = bool(compact)
        self.setText(self._text)
        self.update()

    def paintEvent(self, event):
        w, h = float(self.width()), float(self.height())
        if w < 12 or h < 12:
            return
        dark = bool(SETTINGS.get("dark", True))
        tok = m3_tokens(dark)
        hov = self.underMouse()
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        p.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        rad = h * 0.5
        rect = QRectF(0.0, 0.0, w, h)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok["surface_container_highest"] if hov else tok["surface_container_high"])
        p.drawRoundedRect(rect, rad, rad)

        dot_col = QColor("#8ED8A4" if dark else "#1E8E3E") if self._connected else tok["on_surface_variant"]
        fg = tok["on_surface"] if self._connected else tok["on_surface_variant"]
        f = QFont(FONT_FAMILY, 9, QFont.Weight.Bold)
        f.setStyleHint(QFont.StyleHint.SansSerif)
        p.setFont(f)
        fm = QFontMetrics(f)

        if self._compact or w < 64:
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(dot_col)
            p.drawEllipse(QPointF(w * 0.5, h * 0.5), 3.2, 3.2)
            return

        txt = fm.elidedText(self._text, Qt.TextElideMode.ElideRight, max(12, int(w - 34)))
        txt_w = fm.horizontalAdvance(txt)
        dot_d = 6.0
        gap = 8.0
        total_w = dot_d + gap + txt_w
        x0 = max(12.0, (w - total_w) * 0.5)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(dot_col)
        p.drawEllipse(QRectF(x0, (h - dot_d) * 0.5, dot_d, dot_d))
        p.setPen(fg)
        p.drawText(QRectF(x0 + dot_d + gap, 0.0, txt_w + 4.0, h),
                   Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, txt)


class ElidedPushButton(QPushButton):
    """PushButton that elides overflow gracefully on the right rather than cropping both sides."""
    def minimumSizeHint(self):
        s = super().minimumSizeHint()
        return QSize(32, s.height())

    def paintEvent(self, event):
        opt = QStyleOptionButton()
        self.initStyleOption(opt)
        cr = self.style().subElementRect(QStyle.SubElement.SE_PushButtonContents, opt, self)
        avail = cr.width() - 6 if cr.width() > 16 else max(8, self.width() - 24)
        opt.text = QFontMetrics(self.font()).elidedText(opt.text, Qt.TextElideMode.ElideRight, max(8, avail))
        painter = QStylePainter(self)
        painter.drawControl(QStyle.ControlElement.CE_PushButton, opt)


class NavDelegate(QStyledItemDelegate):
    """Paints crisp SF-Symbol-style vector icons and text; selection pill is painted smoothly by NavList."""
    def paint(self, painter, option, index):
        key = index.data(Qt.ItemDataRole.UserRole) or "home"
        label = index.data(Qt.ItemDataRole.UserRole + 1) or ""
        dark = bool(SETTINGS.get("dark", True))
        selected = bool(option.state & QStyle.StateFlag.State_Selected)
        t = delegate_hover(self, option, index)

        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = QRectF(option.rect).adjusted(2, 2, -2, -2)

        tok = m3_tokens(dark)
        if t > 0.01 and not selected:
            sc_a = tok["surface_container"]
            sc_b = tok["surface_container_highest"]
            hov_col = QColor(
                int(sc_a.red() + (sc_b.red() - sc_a.red()) * t),
                int(sc_a.green() + (sc_b.green() - sc_a.green()) * t),
                int(sc_a.blue() + (sc_b.blue() - sc_a.blue()) * t),
            )
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(hov_col)
            painter.drawRoundedRect(r, 20.0, 20.0)

        compact = getattr(self.parent(), "compact", False)
        if selected:
            fg = tok["on_primary"]
            icon_c = tok["on_primary"]
        else:
            fg = tok["on_surface"] if t > 0.2 else _with_alpha(tok["on_surface"], 220)
            icon_c = tok["on_surface"] if t > 0.2 else tok["on_surface_variant"]

        if compact:
            draw_sf_icon(painter, key, r.center(), 18.0, icon_c, filled=(selected and key == "home"))
        else:
            icon_c_pt = QPointF(r.left() + 20.0, r.center().y())
            draw_sf_icon(painter, key, icon_c_pt, 16.5, icon_c, filled=(selected and key == "home"))
            f = QFont(FONT_FAMILY)
            f.setPointSizeF(10.3)
            f.setWeight(QFont.Weight.Black if selected else QFont.Weight.Bold)
            painter.setFont(f)
            painter.setPen(fg)
            tr = QRectF(r.left() + 40.0, r.top(), max(10.0, r.width() - 46.0), r.height())
            elided_lbl = QFontMetrics(f).elidedText(label, Qt.TextElideMode.ElideRight, max(6, int(tr.width())))
            painter.drawText(tr, Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value, elided_lbl)
        painter.restore()


class NavList(HoverFadeMixin, QListWidget):
    """iOS 27 vertical tab list with an animated gliding frosted-glass pill."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self._hf_init()
        self.compact = False
        self._pill_y = 0.0
        self._pill_ready = False
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setMouseTracking(True)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setItemDelegate(NavDelegate(self))
        self.setStyleSheet("QListWidget { background: transparent; border: none; outline: none; }"
                           "QListWidget::item { background: transparent; }")
        self._pill_anim = QVariantAnimation(self)
        self._pill_anim.setDuration(300)
        self._pill_anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self._pill_anim.valueChanged.connect(self._on_pill_move)
        self.currentRowChanged.connect(self._animate_pill_to)

    def _on_pill_move(self, v):
        self._pill_y = float(v)
        self.viewport().update()

    def _animate_pill_to(self, row: int):
        if row < 0 or row >= self.count():
            return
        rect = self.visualItemRect(self.item(row))
        target_y = float(rect.top())
        if not self._pill_ready or not self.isVisible():
            self._pill_y = target_y
            self._pill_ready = True
            self.viewport().update()
            return
        self._pill_anim.stop()
        self._pill_anim.setStartValue(self._pill_y)
        self._pill_anim.setEndValue(target_y)
        self._pill_anim.start()

    def set_compact(self, compact: bool):
        if self.compact != compact:
            self.compact = compact
            self.viewport().update()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        row = self.currentRow()
        if row >= 0 and self._pill_anim.state() != QVariantAnimation.State.Running:
            self._pill_y = float(self.visualItemRect(self.item(row)).top())

    def paintEvent(self, event):
        row = self.currentRow()
        if 0 <= row < self.count():
            item_r = self.visualItemRect(self.item(row))
            pill = QRectF(2.0, self._pill_y + 2.0, max(10.0, self.viewport().width() - 4.0), max(10.0, item_r.height() - 4.0))
            painter = QPainter(self.viewport())
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            dark = bool(SETTINGS.get("dark", True))
            tok = m3_tokens(dark)
            rad = 20.0
            painter.setBrush(tok["primary"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(pill, rad, rad)
            painter.end()
        super().paintEvent(event)


class OfflineTrackDelegate(QStyledItemDelegate):
    """Smooth borderless offline track row with hover pill fade and vector heart/note badge."""
    def paint(self, painter, option, index):
        title = index.data(Qt.ItemDataRole.ToolTipRole) or index.data(Qt.ItemDataRole.DisplayRole) or ""
        liked = bool(index.data(Qt.ItemDataRole.UserRole + 1))
        dark = bool(SETTINGS.get("dark", True))
        selected = bool(option.state & QStyle.StateFlag.State_Selected)
        t = delegate_hover(self, option, index)

        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = QRectF(option.rect).adjusted(2, 2, -2, -2)
        rad = 14.0

        tok = m3_tokens(dark)
        if selected:
            painter.setBrush(tok["primary"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(r, rad, rad)
        elif t > 0.01:
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(tok["surface_container_highest"])
            painter.drawRoundedRect(r, rad, rad)

        icon_col = tok["on_primary"] if selected else (tok["primary"] if liked else tok["on_surface_variant"])
        compact = getattr(self.parent(), "compact", False) or (r.width() < 92)
        if compact:
            draw_sf_icon(painter, "heart" if liked else "note", r.center(), 15.5, icon_col, filled=liked)
            painter.restore()
            return
        tsz = min(34.0, r.height() - 10.0)
        tile = QRectF(r.left() + 7.0, r.center().y() - tsz * 0.5, tsz, tsz)
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(tok["on_primary"] if selected else tok["surface_container_high"])
        painter.drawRoundedRect(tile, 9.0, 9.0)
        draw_sf_icon(painter, "heart" if liked else "note", tile.center(), 14.0, tok["primary"] if (selected or liked) else tok["on_surface_variant"], filled=liked)

        artist_raw, clean_t = split_track_title(title)
        display_title = clean_t or title
        display_sub = _humanize_name(artist_raw) or "Offline Track"
        fg = tok["on_primary"] if selected else tok["on_surface"]
        sub_fg = _with_alpha(tok["on_primary"], 210) if selected else tok["on_surface_variant"]
        tx = tile.right() + 10.0
        tw = max(10.0, r.right() - tx - 8.0)

        f = QFont(FONT_FAMILY)
        f.setPointSizeF(9.5)
        f.setWeight(QFont.Weight.ExtraBold)
        painter.setFont(f)
        painter.setPen(fg)
        elided = QFontMetrics(f).elidedText(display_title, Qt.TextElideMode.ElideRight, int(tw))
        painter.drawText(QRectF(tx, r.top() + 5.0, tw, r.height() * 0.50),
                         Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignBottom.value, elided)

        f2 = QFont(FONT_FAMILY)
        f2.setPointSizeF(8.0)
        f2.setWeight(QFont.Weight.Bold)
        painter.setFont(f2)
        painter.setPen(sub_fg)
        elided2 = QFontMetrics(f2).elidedText(display_sub, Qt.TextElideMode.ElideRight, int(tw))
        painter.drawText(QRectF(tx, r.top() + r.height() * 0.52, tw, r.height() * 0.44),
                         Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignTop.value, elided2)
        painter.restore()


class OfflineTrackList(SmoothWheelMixin, HoverFadeMixin, QListWidget):
    """Borderless, transparent offline library list with smooth hover fades."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.compact = False
        self._hf_init()
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setMouseTracking(True)
        self.setUniformItemSizes(True)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setItemDelegate(OfflineTrackDelegate(self))
        self.setStyleSheet(
            "QListWidget { background: transparent; border: none; outline: none; }"
            "QListWidget::item { background: transparent; }"
        )

def library_subtitle(entry: dict, kind: str) -> str:
    if kind == "album":
        return "Album  •  " + (entry.get("artist") or "")
    if kind == "artist":
        return "Artist"
    if kind == "liked":
        return "Playlist  •  Your favourite songs"
    n = entry.get("songs") or 0
    return "Playlist" + (f"  •  {n} songs" if n else "")

def library_cover_rect(item_rect, compact=None) -> QRectF:
    r = QRectF(item_rect).adjusted(2, 2, -2, -2)
    is_compact = (r.width() < 96) if compact is None else bool(compact)
    left = r.left() + (r.width() - 48) / 2.0 if is_compact else r.left() + 6     # centred in the narrow rail
    return QRectF(left, r.top() + (r.height() - 48) / 2.0, 48, 48)

class LibraryDelegate(QStyledItemDelegate):
    def paint(self, painter, option, index):
        entry = index.data(Qt.ItemDataRole.UserRole) or {}
        kind = index.data(Qt.ItemDataRole.UserRole + 1) or "album"
        pm = index.data(Qt.ItemDataRole.UserRole + 2)
        dark = bool(SETTINGS.get("dark", True))
        compact = getattr(self.parent(), "compact", False)
        t = delegate_hover(self, option, index)
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        r = QRectF(option.rect).adjusted(2, 2, -2, -2)
        if t > 0.01:
            tok = m3_tokens(dark)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(_with_alpha(tok["surface_container_highest"], int(255 * t)))
            painter.drawRoundedRect(r, 14.0, 14.0)
        cover = library_cover_rect(option.rect, compact=compact)
        clip = QPainterPath()
        if kind == "artist":
            clip.addEllipse(cover)
        else:
            clip.addRoundedRect(cover, 16.0, 16.0)
        painter.setClipPath(clip)
        if kind == "liked":
            g = QLinearGradient(cover.topLeft(), cover.bottomRight())
            g.setColorAt(0.0, accent_dark() if _SONG_SYNC_ACCENT is not None else accent().darker(145))
            g.setColorAt(1.0, accent_light())
            painter.fillRect(cover, QBrush(g))
            heart = QPainterPath()
            cx, cy = cover.center().x(), cover.center().y() + 1.0
            heart.moveTo(cx, cy + 9)
            heart.cubicTo(cx - 17, cy - 3, cx - 8, cy - 14, cx, cy - 5)
            heart.cubicTo(cx + 8, cy - 14, cx + 17, cy - 3, cx, cy + 9)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(255, 255, 255))
            painter.drawPath(heart)
        elif isinstance(pm, QPixmap) and not pm.isNull():
            painter.drawPixmap(cover.toRect(), pm)
        else:
            if kind == "artist":
                nm = str(entry.get("name") or "?").strip()
                ini = "".join(w[0].upper() for w in nm.split()[:2] if w)[:2] or "♪"
                mg = QLinearGradient(cover.topLeft(), cover.bottomRight())
                mg.setColorAt(0.0, accent(185))
                mg.setColorAt(1.0, QColor(24, 28, 42, 235) if dark else QColor(145, 162, 198, 220))
                painter.fillRect(cover, QBrush(mg))
                mf = QFont(FONT_FAMILY)
                mf.setPointSizeF(min(15.0, max(10.0, cover.width() * 0.32)))
                mf.setWeight(QFont.Weight.Black)
                painter.setFont(mf)
                painter.setPen(QColor(255, 255, 255, 238))
                painter.drawText(cover, Qt.AlignmentFlag.AlignCenter, ini)
            else:
                paint_cover_placeholder(painter, cover)
        if t > 0.01:
            painter.fillRect(cover, QColor(0, 0, 0, int(120 * t)))
        painter.setClipping(False)
        if t > 0.01:
            k = 0.6 + 0.4 * t
            cx, cy = cover.center().x(), cover.center().y()
            tri = QPainterPath()
            tri.moveTo(cx - 6 * k, cy - 9 * k)
            tri.lineTo(cx + 10 * k, cy)
            tri.lineTo(cx - 6 * k, cy + 9 * k)
            tri.closeSubpath()
            painter.setOpacity(min(1.0, t * 1.2))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(255, 255, 255))
            painter.drawPath(tri)
            painter.setOpacity(1.0)

        if compact or r.width() < 96:            # collapsed rail: covers only
            painter.restore()
            return
        fg = QColor(248, 250, 255) if dark else QColor(15, 20, 32)
        sub = QColor(206, 214, 232, 224) if dark else QColor(54, 64, 84)
        f1, f2 = QFont(FONT_FAMILY), QFont(FONT_FAMILY)
        f1.setPointSizeF(10.0)
        f1.setWeight(QFont.Weight.ExtraBold)
        f2.setPointSizeF(8.5)
        f2.setWeight(QFont.Weight.Bold)
        tx = cover.right() + 12
        tw = max(10.0, r.right() - tx - 6)
        left = Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value
        painter.setFont(f1)
        painter.setPen(fg)
        painter.drawText(QRectF(tx, r.top() + 9, tw, 20), left,
                         QFontMetrics(f1).elidedText(entry.get("name") or "", Qt.TextElideMode.ElideRight, int(tw)))
        painter.setFont(f2)
        painter.setPen(sub)
        painter.drawText(QRectF(tx, r.top() + 30, tw, 18), left,
                         QFontMetrics(f2).elidedText(library_subtitle(entry, kind), Qt.TextElideMode.ElideRight, int(tw)))
        painter.restore()

class LibraryList(SmoothWheelMixin, HoverFadeMixin, QListWidget):
    """The 'Your Library' rows: small cover + title + subtitle (click opens, click the cover plays)."""
    open_requested = pyqtSignal(dict, str)
    play_requested = pyqtSignal(dict, str)
    context_requested = pyqtSignal(dict, str, object)

    def __init__(self, request_cover, parent=None):
        super().__init__(parent)
        self.request_cover = request_cover
        self.compact = False
        self._hf_init()
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setMouseTracking(True)
        self.setUniformItemSizes(True)
        self.setSelectionMode(QAbstractItemView.SelectionMode.NoSelection)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setItemDelegate(LibraryDelegate(self))
        self.setStyleSheet("QListWidget { background: transparent; border: none; outline: none; }"
                           "QListWidget::item { background: transparent; }")

    def add_entries(self, entries, kind):
        for e in entries:
            item = QListWidgetItem()
            item.setSizeHint(QSize(0, 62))
            item.setData(Qt.ItemDataRole.UserRole, e)
            item.setData(Qt.ItemDataRole.UserRole + 1, kind)
            self.addItem(item)
            if e.get("cover"):
                self.request_cover(e["cover"], 120, lambda pm, it=item: self._set_pm(it, pm))

    def _set_pm(self, item, pm):
        if pm is None:
            return
        try:
            item.setData(Qt.ItemDataRole.UserRole + 2, pm)
            self.viewport().update()
        except RuntimeError:
            pass

    def filter(self, text):
        t = (text or "").strip().lower()
        for i in range(self.count()):
            it = self.item(i)
            e = it.data(Qt.ItemDataRole.UserRole) or {}
            hay = f"{e.get('name', '')} {e.get('artist', '')}".lower()
            it.setHidden(bool(t) and t not in hay)

    def _hit(self, pos):
        item = self.itemAt(pos)
        if not item:
            return None, None, False
        entry = item.data(Qt.ItemDataRole.UserRole) or {}
        kind = item.data(Qt.ItemDataRole.UserRole + 1) or "album"
        return entry, kind, library_cover_rect(self.visualItemRect(item), compact=self.compact).contains(QPointF(pos))

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            entry, kind, on_cover = self._hit(event.position().toPoint())
            if entry:
                (self.play_requested if on_cover else self.open_requested).emit(entry, kind)
        event.accept()

    def contextMenuEvent(self, event):
        entry, kind, _ = self._hit(event.pos())
        if entry:
            self.context_requested.emit(entry, kind, event.globalPos())

class QuickTile(QAbstractButton):
    """Home 'quick pick' tile: square cover + title; hover shows a play button."""
    open_requested = pyqtSignal(dict, str)
    play_requested = pyqtSignal(dict, str)

    def __init__(self, entry, request_cover, parent=None):
        super().__init__(parent)
        self.entry, self.pm = entry, None
        self.setFixedHeight(60)
        self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setMouseTracking(True)
        self._hv, self._hv_goal = 0.0, 0.0
        self._hv_timer = QTimer(self)
        self._hv_timer.timeout.connect(self._hv_step)
        if entry.get("local_cover") and os.path.exists(entry["local_cover"]):
            pm = QPixmap(entry["local_cover"])
            if not pm.isNull():
                self.pm = pm
        elif entry.get("cover"):
            request_cover(entry["cover"], 160, self._got)

    def _hv_step(self):
        nxt = self._hv + (self._hv_goal - self._hv) * 0.17
        self._hv = self._hv_goal if abs(self._hv_goal - nxt) < 0.015 else nxt
        self.update()
        if self._hv == self._hv_goal:
            self._hv_timer.stop()

    def enterEvent(self, event):
        self._hv_goal = 1.0
        self._hv_timer.start(16)
        super().enterEvent(event)

    def leaveEvent(self, event):
        self._hv_goal = 0.0
        self._hv_timer.start(16)
        super().leaveEvent(event)

    def _got(self, pm):
        if pm is None:
            return
        try:
            self.pm = pm
            self.update()
        except RuntimeError:
            pass

    def _play_rect(self):
        return QRectF(self.width() - 50, (self.height() - 36) / 2.0, 36, 36)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            on_play = self._play_rect().contains(event.position())
            (self.play_requested if on_play else self.open_requested).emit(self.entry, "album")

    def paintEvent(self, event):
        dark = bool(SETTINGS.get("dark", True))
        hv = self._hv
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        painter.save()
        painter.translate(0.0, -1.6 * hv)
        rect = QRectF(1.0, 2.0, self.width() - 2.0, self.height() - 4.0)
        path = QPainterPath()
        path.addRoundedRect(rect, 20.0, 20.0)
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(QColor(255, 255, 255, int(13 + 22 * hv)) if dark else QColor(246, 249, 255, int(142 + 46 * hv)))
        painter.drawPath(path)
        fx = glass_fx_for(self)
        draw_liquid_glass_lens_fx(painter, rect, 20.0, is_dark=dark, fx=fx, hover=hv, press=1.0 if self.isDown() else 0.0, tint=accent_light() if hv > 0.2 else None)
        draw_glass_bevel_rim(
            painter, rect, 20.0, is_dark=dark, width=1.15 + 0.45 * hv,
            alpha_mul=0.38 + 0.62 * hv,
            tint=accent_light() if hv > 0.2 else (None if dark else QColor(90, 110, 148)), fx=fx,
        )
        painter.save()
        painter.setClipPath(path)
        cover = QRectF(0, 0, self.height(), self.height())
        if self.pm is not None and not self.pm.isNull():
            ch = int(cover.height())
            scaled = self.pm.scaled(ch, ch, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
            sx = max(0, (scaled.width() - ch) // 2)
            sy = max(0, (scaled.height() - ch) // 2)
            painter.drawPixmap(cover.toRect(), scaled, QRect(sx, sy, ch, ch))
        elif self.entry.get("kind") == "liked" or self.entry.get("id") == "liked":
            lg = QLinearGradient(cover.topLeft(), cover.bottomRight())
            lg.setColorAt(0.0, QColor("#4518dc"))
            lg.setColorAt(0.55, QColor("#7b5cff"))
            lg.setColorAt(1.0, QColor("#9ed8ff"))
            painter.fillRect(cover, QBrush(lg))
            cx, cy = cover.center().x(), cover.center().y() + 1.0
            hp = QPainterPath()
            hp.moveTo(cx, cy + 7.5)
            hp.cubicTo(cx - 12.0, cy - 0.5, cx - 10.5, cy - 10.5, cx - 3.8, cy - 10.5)
            hp.cubicTo(cx - 1.2, cy - 10.5, cx, cy - 8.2, cx, cy - 6.6)
            hp.cubicTo(cx, cy - 8.2, cx + 1.2, cy - 10.5, cx + 3.8, cy - 10.5)
            hp.cubicTo(cx + 10.5, cy - 10.5, cx + 12.0, cy - 0.5, cx, cy + 7.5)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(255, 255, 255, 245))
            painter.drawPath(hp)
        else:
            paint_cover_placeholder(painter, cover)
        painter.restore()
        f = QFont(FONT_FAMILY)
        f.setPointSizeF(10.2)
        f.setWeight(QFont.Weight.ExtraBold)
        painter.setFont(f)
        painter.setPen(QColor(240, 243, 248) if dark else QColor(29, 29, 31))
        tw = self.width() - self.height() - 14 - (12 + 46 * hv)
        painter.drawText(QRectF(self.height() + 14, 0, max(10, tw), self.height()),
                         Qt.AlignmentFlag.AlignLeft.value | Qt.AlignmentFlag.AlignVCenter.value,
                         QFontMetrics(f).elidedText(self.entry.get("name") or "", Qt.TextElideMode.ElideRight, int(max(10, tw))))
        if hv > 0.01:
            pr = self._play_rect()
            k = 0.55 + 0.45 * hv
            c = QPointF(pr.center().x() + (1.0 - hv) * 10.0, pr.center().y())      # slides in from the right
            painter.setOpacity(min(1.0, hv * 1.2))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(accent(245))
            painter.drawEllipse(c, 18.0 * k, 18.0 * k)
            tri = QPainterPath()
            tri.moveTo(c.x() - 4.5 * k, c.y() - 7 * k)
            tri.lineTo(c.x() + 8 * k, c.y())
            tri.lineTo(c.x() - 4.5 * k, c.y() + 7 * k)
            tri.closeSubpath()
            painter.setBrush(QColor(255, 255, 255))
            painter.drawPath(tri)
            painter.setOpacity(1.0)
        painter.restore()

class QuickTiles(QWidget):
    open_requested = pyqtSignal(dict, str)
    play_requested = pyqtSignal(dict, str)

    def __init__(self, request_cover, parent=None):
        super().__init__(parent)
        self.request_cover = request_cover
        self.grid = QGridLayout(self)
        self.grid.setContentsMargins(0, 4, 0, 8)
        self.grid.setSpacing(10)
        self.tiles, self.cols = [], 2
        self.hide()

    def set_entries(self, entries):
        for t in self.tiles:
            self.grid.removeWidget(t)
            t.hide()
            t.setParent(None)
            t.deleteLater()
        self.tiles = []
        for e in entries:
            t = QuickTile(e, self.request_cover)
            t.open_requested.connect(self.open_requested.emit)
            t.play_requested.connect(self.play_requested.emit)
            self.tiles.append(t)
        self._relayout()
        self.setVisible(bool(self.tiles))

    def _relayout(self):
        for t in self.tiles:
            self.grid.removeWidget(t)
        for i, t in enumerate(self.tiles):
            self.grid.addWidget(t, i // self.cols, i % self.cols)
        for c in range(4):
            self.grid.setColumnStretch(c, 1 if c < self.cols else 0)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        cols = 4 if self.width() >= 900 else (3 if self.width() >= 660 else 2)
        if cols != self.cols:
            self.cols = cols
            self._relayout()

class AmbientBackdrop(QWidget):
    """Spatial Aurora Mesh + soft Album-Art diffusion backdrop with zero gradient banding."""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAttribute(Qt.WidgetAttribute.WA_OpaquePaintEvent, True)
        self.is_dark = True
        self.tint_now = None
        self.cover_pm = None
        self._cover_ambient = QPixmap()
        self._palette = extract_cover_palette(None)
        self._phase = 0.0
        self._tint_from = QColor()
        self._tint_to = QColor()
        self._revert = False
        self._cache_pm = None
        self._cache_key = None
        self._tint_anim = QVariantAnimation(self)
        self._tint_anim.setDuration(400)
        self._tint_anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self._tint_anim.setStartValue(0.0)
        self._tint_anim.setEndValue(1.0)
        self._tint_anim.valueChanged.connect(self._tint_step)

    def advance_phase(self, dt: float):
        self._phase += dt * 0.42
        self.update()

    def set_cover(self, pm):
        if pm is not None and not pm.isNull():
            self.cover_pm = pm
            self._cover_ambient = QPixmap()
            self._palette = extract_cover_palette(pm)
        else:
            self.cover_pm = None
            self._cover_ambient = QPixmap()
            self._palette = extract_cover_palette(None)
        self._cache_key = None
        self.update()

    def set_tint(self, color):
        """Transition backdrop tint cleanly over 400ms only when target color changes."""
        target = accent() if color is None else QColor(color)
        rev = color is None
        if self._revert == rev and self._tint_to.isValid() and self._tint_to == target and (self.tint_now is not None or rev):
            return
        self._tint_from = QColor(self.tint_now) if self.tint_now is not None else accent()
        self._revert = rev
        self._tint_to = target
        self._tint_anim.stop()
        self._tint_anim.start()

    def _tint_step(self, t):
        t = float(t)
        a, b = self._tint_from, self._tint_to
        self.tint_now = QColor(int(a.red() + (b.red() - a.red()) * t), int(a.green() + (b.green() - a.green()) * t),
                               int(a.blue() + (b.blue() - a.blue()) * t))
        if t >= 1.0 and self._revert:
            self.tint_now = None
        self._cache_key = None
        self.update()

    def _orb_colors(self):
        if not SETTINGS.get("dynamic_color", True) or (self.cover_pm is None and self.tint_now is None):
            base = accent()
            h, s, v, _ = base.getHsvF()
            return [
                _boost_vivid_color(base, 0.65, 0.56),
                QColor.fromHsvF((max(h, 0.0) + 0.14) % 1.0, 0.72, 0.86),
                QColor.fromHsvF((max(h, 0.0) + 0.52) % 1.0, 0.68, 0.78),
                _boost_vivid_color(accent_shift(-28), 0.64, 0.62),
            ]
        if self.cover_pm is not None and not self.cover_pm.isNull():
            return list(self._palette)
        t = self.tint_now or accent()
        h, s, v, _ = t.getHsvF()
        h = max(0.0, h)
        return [
            _boost_vivid_color(t, 0.62, 0.56),
            QColor.fromHsvF((h + 0.09) % 1.0, min(1.0, s + 0.12), 0.88),
            QColor.fromHsvF((h + 0.88) % 1.0, min(1.0, s + 0.08), 0.74),
            _boost_vivid_color(t.lighter(128), 0.58, 0.64),
        ]

    def _render_aurora(self, bw: int, bh: int):
        pm = QPixmap(bw, bh)
        pm.fill(m3_tokens(self.is_dark)["surface"])
        return pm

    def paintEvent(self, event):
        w, h = self.width(), self.height()
        if w <= 0 or h <= 0:
            return
        tok = m3_tokens(self.is_dark)
        key = (self.is_dark, ACCENT.rgb())
        if self._cache_pm is None or self._cache_key != key:
            self._cache_pm = self._render_aurora(64, 40)
            self._cache_key = key
            self._cache_rgb = None
        QPainter(self).fillRect(0, 0, w, h, tok["surface"])

class FrostedGlassFrame(QFrame):
    """100% Opaque Pixel Material 3 tonal container card (#201C19/#1B1816 in dark, #F3ECE4/#FBF7F2 in light)."""
    def __init__(self, radius=24.0, is_dark=True, parent=None, surface_role="surface_container"):
        super().__init__(parent)
        self.radius = min(float(radius or 24.0), 28.0)
        self.is_dark = is_dark
        self.surface_role = surface_role
        self._glass_cache = None
        self._glass_key = None

    def paintEvent(self, event):
        w, h = self.width(), self.height()
        if w <= 0 or h <= 0:
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        r = min(28.0, self.radius if self.radius > 0.0 else 24.0)
        tok = m3_tokens(self.is_dark)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(tok.get(self.surface_role, tok["surface_container"]))
        p.drawRoundedRect(QRectF(0.0, 0.0, float(w), float(h)), r, r)

# -------------------------------------------------------------------------
# FLOATING LIQUID GLASS OVERLAY SEARCH WIDGET
# -------------------------------------------------------------------------
class SearchGlassIcon(QWidget):
    """Crisp SF-Symbol magnifying glass for search pills."""
    def __init__(self, size: int = 18, parent=None):
        super().__init__(parent)
        self.setFixedSize(size + 6, size + 6)
        self.icon_size = float(size)
        self.is_dark = True

    def paintEvent(self, event):
        painter = QPainter(self)
        col = m3_tokens(self.is_dark)["on_surface_variant"]
        draw_sf_icon(painter, "search", QPointF(self.width() / 2.0, self.height() / 2.0), self.icon_size, col)


class AttachedSearchWidget(QWidget):
    def __init__(self, is_dark=True, parent=None):
        super().__init__(parent)
        self.is_dark = is_dark
        self.setFixedWidth(560)
        
        self.outer_frame = FrostedGlassFrame(radius=28.0, is_dark=self.is_dark)
        outer_layout = QVBoxLayout(self.outer_frame)
        outer_layout.setContentsMargins(0, 0, 0, 0)
        outer_layout.setSpacing(0)

        input_row = QWidget()
        input_row.setFixedHeight(48)
        ir_layout = QHBoxLayout(input_row)
        ir_layout.setContentsMargins(18, 0, 18, 0)
        ir_layout.setSpacing(10)

        self.search_icon = SearchGlassIcon(16)
        self.search_icon.is_dark = self.is_dark
        self.search_input = QLineEdit()
        self.search_input.setPlaceholderText('Search online music...')
        self.search_input.setFixedHeight(48)
        ir_layout.addWidget(self.search_icon, 0, Qt.AlignmentFlag.AlignVCenter)
        ir_layout.addWidget(self.search_input, 1)
        
        self.results_list = SmoothList()
        self.results_list.setFixedHeight(0)
        self.results_list.hide()
        
        outer_layout.addWidget(input_row)
        outer_layout.addWidget(self.results_list)

        main_layout = QVBoxLayout(self)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.addWidget(self.outer_frame)
        self.update_style()

    def animate_dropdown(self, show: bool, target_height: int = 240):
        if hasattr(self, "anim") and self.anim is not None:
            self.anim.stop()
        if show:
            self.raise_()
            self.results_list.show()
            self.anim = QPropertyAnimation(self.results_list, b"maximumHeight", self)
            self.anim.setDuration(240)
            self.anim.setStartValue(self.results_list.height())
            self.anim.setEndValue(target_height)
            self.anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            self.anim.valueChanged.connect(lambda _v: self.adjustSize())
            self.anim.finished.connect(self.adjustSize)
            self.anim.start()
        else:
            self.anim = QPropertyAnimation(self.results_list, b"maximumHeight", self)
            self.anim.setDuration(190)
            self.anim.setStartValue(self.results_list.height())
            self.anim.setEndValue(0)
            self.anim.setEasingCurve(QEasingCurve.Type.OutCubic)
            self.anim.valueChanged.connect(lambda _v: self.adjustSize())
            self.anim.finished.connect(lambda: (self.results_list.hide(), self.adjustSize()))
            self.anim.start()

    def update_style(self):
        tok = m3_tokens(self.is_dark)
        fg = tok["on_surface"].name()
        prim = tok["primary"].name()
        on_prim = tok["on_primary"].name()
        bd = tok["outline_variant"].name()
        sb = tok["surface_container_highest"].name()
        self.search_icon.is_dark = self.is_dark
        self.search_icon.update()
        self.search_input.setStyleSheet(f"""
            QLineEdit {{
                background: transparent;
                border: none;
                padding: 0;
                color: {fg};
                font-size: 11pt;
                font-weight: 800;
                font-family: '{FONT_FAMILY}', sans-serif;
            }}
        """)
        self.results_list.setStyleSheet(f"""
            QListWidget {{
                background: transparent;
                border: none;
                border-top: 1.0px solid {bd};
                border-bottom-left-radius: 28px;
                border-bottom-right-radius: 28px;
                outline: none;
                padding: 8px 10px;
            }}
            QListWidget::item {{
                padding: 10px 14px;
                border-radius: 16px;
                color: {fg};
            }}
            QListWidget::item:selected {{
                background: {prim};
                color: {on_prim};
            }}
            {m3_scrollbar_qss(self.is_dark)}
        """)


_RAW_BLUR_CACHE = {}

def blur_pixmap(pm: QPixmap, target_w: int = 960, target_h: int = 600) -> QPixmap:
    """Fast cached aspect-fill Gaussian diffusion blur (25x faster resize/drag, zero pixelation)."""
    if pm is None or pm.isNull():
        return QPixmap()
    tw = max(64, int(target_w))
    th = max(64, int(target_h))
    ar = th / float(tw)
    ar_bucket = round(ar * 8.0)
    ck = (pm.cacheKey(), ar_bucket)
    raw_img = _RAW_BLUR_CACHE.get(ck)
    if raw_img is None:
        work_w = 192
        work_h = max(96, min(280, int(round(work_w * ar))))
        src = pm.toImage()
        scaled = src.scaled(work_w, work_h, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
        cx = max(0, (scaled.width() - work_w) // 2)
        cy = max(0, (scaled.height() - work_h) // 2)
        cropped = scaled.copy(cx, cy, work_w, work_h).convertToFormat(QImage.Format.Format_RGBA8888)

        bpl = cropped.bytesPerLine()
        ptr = cropped.bits()
        ptr.setsize(cropped.sizeInBytes())
        arr = np.frombuffer(ptr, dtype=np.uint8).reshape((work_h, bpl))[:, :work_w * 4].reshape((work_h, work_w, 4)).astype(np.float32)

        sigma = max(7.5, work_w * 0.056)
        try:
            from scipy.ndimage import gaussian_filter
            blurred_arr = gaussian_filter(arr, sigma=(sigma, sigma, 0.0), mode="nearest")
        except Exception:
            rad = max(5, int(round(sigma * 0.85)))
            k = np.ones(2 * rad + 1, dtype=np.float32) / float(2 * rad + 1)
            blurred_arr = arr.copy()
            for _ in range(3):
                for ch_i in range(3):
                    blurred_arr[:, :, ch_i] = np.apply_along_axis(
                        lambda r: np.convolve(np.pad(r, rad, mode="edge"), k, mode="valid"), 1, blurred_arr[:, :, ch_i]
                    )
                    blurred_arr[:, :, ch_i] = np.apply_along_axis(
                        lambda c: np.convolve(np.pad(c, rad, mode="edge"), k, mode="valid"), 0, blurred_arr[:, :, ch_i]
                    )

        rng = np.random.default_rng(42)
        dither = (rng.random((work_h, work_w, 3), dtype=np.float32) - rng.random((work_h, work_w, 3), dtype=np.float32)) * 1.15
        blurred_arr[:, :, :3] = np.clip(blurred_arr[:, :, :3] + dither, 0.0, 255.0)
        blurred_arr[:, :, 3] = 255.0
        out_u8 = np.ascontiguousarray(blurred_arr, dtype=np.uint8)
        raw_img = QImage(out_u8.data, work_w, work_h, work_w * 4, QImage.Format.Format_RGBA8888).copy()
        if len(_RAW_BLUR_CACHE) >= 10:
            _RAW_BLUR_CACHE.pop(next(iter(_RAW_BLUR_CACHE)))
        _RAW_BLUR_CACHE[ck] = raw_img

    final_img = raw_img.scaled(tw, th, Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
    return QPixmap.fromImage(final_img)


def parse_lrc_lyrics(text: str) -> list:
    """Parse LRC synced timestamps `[mm:ss.xx]` into sorted `[(ms, line), ...]`."""
    if not text:
        return []
    offset_ms = 0
    off_m = re.search(r'(?im)^\s*\[offset\s*:\s*([+-]?\d+)\s*\]', text)
    if off_m:
        try:
            offset_ms = int(off_m.group(1))
        except Exception:
            offset_ms = 0
    tag_re = re.compile(r'\[(\d{1,3}):(\d{2})(?:[.:](\d{1,3}))?\]')
    entries = []
    for raw_line in text.splitlines():
        tags = list(tag_re.finditer(raw_line))
        if not tags:
            continue
        lyric = tag_re.sub('', raw_line).strip()
        for m in tags:
            mins = int(m.group(1))
            secs = int(m.group(2))
            frac = m.group(3) or "0"
            if len(frac) == 1:
                ms_part = int(frac) * 100
            elif len(frac) == 2:
                ms_part = int(frac) * 10
            else:
                ms_part = int(frac[:3])
            ts = max(0, (mins * 60 + secs) * 1000 + ms_part - offset_ms)
            entries.append((ts, lyric))
    entries.sort(key=lambda x: x[0])
    # Filter empty trailing spacers while preserving real instrumental breaks gently
    return entries


def _norm_lyrics_key(s: str) -> str:
    return re.sub(r'\s+', ' ', re.sub(r'[^a-z0-9\u0080-\uffff]+', ' ', (s or '').lower())).strip()


def _parse_vtt_lyrics(vtt_text: str) -> list:
    """Convert WebVTT timed captions into synced `[(ms, line), ...]`."""
    out = []
    ts_re = re.compile(r'(?:(\d+):)?(\d{2}):(\d{2})[.,](\d{3})\s*-->')
    lines = (vtt_text or '').splitlines()
    i = 0
    while i < len(lines):
        m = ts_re.search(lines[i])
        if m:
            hrs = int(m.group(1) or 0)
            mins, secs, ms = int(m.group(2)), int(m.group(3)), int(m.group(4))
            t_ms = ((hrs * 60 + mins) * 60 + secs) * 1000 + ms
            i += 1
            buf = []
            while i < len(lines) and lines[i].strip():
                clean = re.sub(r'<[^>]+>', '', lines[i]).strip()
                if clean:
                    buf.append(clean)
                i += 1
            txt = ' '.join(buf).strip()
            if txt and (not out or out[-1][1] != txt):
                out.append((t_ms, txt))
        i += 1
    return out


class LyricsWorker(QThread):
    """Multi-provider online lyrics fetcher (LRCLIB + Lyrics.ovh + YouTube timed captions + local LRC/tags)."""
    ready = pyqtSignal(int, object, str, str, list)

    def __init__(self, title: str, artist: str = "", source_uri: str = "", duration_ms: int = 0,
                 token: int = 0, raw_title: str = "", page_url: str = "", force_online: bool = False):
        super().__init__()
        self.title = (title or "").strip()
        self.artist = (artist or "").strip()
        self.raw_title = (raw_title or title or "").strip()
        self.source_uri = source_uri or ""
        self.page_url = page_url or ""
        self.duration_s = max(0, int(round((duration_ms or 0) / 1000.0)))
        self.token = int(token)
        self.force_online = bool(force_online)

    def run(self):
        synced, plain, via, candidates = [], "", "", []
        try:
            is_local = bool(self.source_uri and not self.source_uri.startswith(("http://", "https://")) and os.path.exists(self.source_uri))

            # 1. Local sidecar .lrc & embedded tags + duration detection via ffprobe
            if is_local:
                lrc_path = os.path.splitext(self.source_uri)[0] + ".lrc"
                if not self.force_online and os.path.exists(lrc_path):
                    try:
                        raw = Path(lrc_path).read_text(encoding="utf-8", errors="ignore")
                        synced = parse_lrc_lyrics(raw)
                        if synced:
                            via = "Local LRC"
                            candidates.append({"label": f"{self.title} (Local .lrc) [Synced]", "synced": synced, "plain": "", "raw_lrc": raw, "source": "Local LRC"})
                        elif raw.strip():
                            plain, via = raw.strip(), "Local LRC"
                            candidates.append({"label": f"{self.title} (Local .lrc) [Text]", "synced": [], "plain": plain, "raw_lrc": "", "source": "Local LRC"})
                    except Exception:
                        pass

                try:
                    proc = subprocess.run(
                        ["ffprobe", "-v", "quiet", "-print_format", "json", "-show_format", self.source_uri],
                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, timeout=4,
                        **_subproc_run_kwargs()
                    )
                    if proc.returncode == 0 and proc.stdout:
                        fmt = (json.loads(proc.stdout.decode("utf-8", errors="ignore")).get("format") or {})
                        if self.duration_s <= 0 and fmt.get("duration"):
                            try:
                                self.duration_s = max(0, int(round(float(fmt["duration"]))))
                            except Exception:
                                pass
                        if not self.force_online and not synced and not plain:
                            tags = fmt.get("tags") or {}
                            for k, v in tags.items():
                                if any(tok in str(k).lower() for tok in ("lyric", "uslt", "sylt")) and str(v).strip():
                                    txt = str(v).strip()
                                    cand = parse_lrc_lyrics(txt)
                                    if cand:
                                        synced, via = cand, "Embedded"
                                        candidates.append({"label": f"{self.title} (Embedded) [Synced]", "synced": cand, "plain": "", "raw_lrc": txt, "source": "Embedded"})
                                    else:
                                        plain, via = txt, "Embedded"
                                        candidates.append({"label": f"{self.title} (Embedded) [Text]", "synced": [], "plain": plain, "raw_lrc": "", "source": "Embedded"})
                                    break
                except Exception:
                    pass

            # 2. Online free synced/plain lyrics via LRCLIB (includes funk/phonk tracks & slowed/remix variants)
            if (self.force_online or (not synced and not plain)) and self.title and self.title != "No track loaded":
                a_clean, t_clean = split_track_title(self.raw_title or self.title)
                q_artist_raw = (self.artist or a_clean or "").strip()
                q_artist = _humanize_name(q_artist_raw)
                if q_artist.lower() in ("offline", "youtube music", "soundcloud", "home", "stream", "oxygenmusic", "unknown artist", "various artists"):
                    q_artist = ""
                if self.title and self.artist and _norm_lyrics_key(t_clean) == _norm_lyrics_key(q_artist):
                    q_title = self.title.strip()
                else:
                    q_title = (self.title or t_clean).strip()
                    if not self.artist and t_clean and _norm_lyrics_key(t_clean) != _norm_lyrics_key(q_artist):
                        q_title = t_clean.strip()
                base_title = re.sub(
                    r'(?i)\b(unplugged|acoustic|ultra\s+slowed|super\s+slowed|slowed\s*\+?\s*reverb|'
                    r'slowed|reverb|bass\s+boosted|sped\s+up|lofi|lo-fi|remix|version|theme|ost|original)\b',
                    ' ', q_title,
                )
                base_title = re.sub(r'\(\s*\)|\[\s*\]', ' ', base_title)
                base_title = re.sub(r'\s+', ' ', base_title).strip(' -–—()[]') or q_title
                hints = extract_title_hints(self.raw_title)
                headers = {"User-Agent": "OxygenMusic/2.2 (https://github.com/GODDark10251/OxygenMusic)"}

                pool = {}  # key -> raw lrclib dict

                def _add_item(d: dict):
                    if not isinstance(d, dict):
                        return
                    if not (d.get("syncedLyrics") or d.get("plainLyrics")):
                        return
                    key = d.get("id") or (d.get("trackName"), d.get("artistName"), d.get("duration"))
                    if key not in pool:
                        pool[key] = d

                # Exact lookup when both clean title & artist exist
                if q_title and q_artist:
                    params = {"track_name": q_title, "artist_name": q_artist}
                    if self.duration_s > 0:
                        params["duration"] = str(self.duration_s)
                    try:
                        r = requests.get("https://lrclib.net/api/get", params=params, headers=headers, timeout=7)
                        if r.ok:
                            _add_item(r.json() or {})
                    except Exception:
                        pass

                # Build search variants (specific title+artist -> composer/film hint -> stripped base title)
                queries = []
                if q_artist:
                    queries.append(f"{q_title} {q_artist}")
                    if base_title.lower() != q_title.lower():
                        queries.append(f"{base_title} {q_artist}")
                for h in hints:
                    hn_s = _humanize_name(h)
                    if hn_s and _norm_lyrics_key(hn_s) not in _norm_lyrics_key(q_artist):
                        queries.append(f"{base_title} {hn_s}")
                        break
                if q_title:
                    queries.append(q_title)
                if base_title and base_title.lower() != q_title.lower():
                    queries.append(base_title)
                seen_q = set()
                for q in queries:
                    nq = _norm_lyrics_key(q)
                    if not nq or nq in seen_q:
                        continue
                    seen_q.add(nq)
                    try:
                        r = requests.get("https://lrclib.net/api/search", params={"q": q}, headers=headers, timeout=7)
                        if r.ok:
                            items = r.json() or []
                            if isinstance(items, list):
                                for it in items:
                                    _add_item(it)
                    except Exception:
                        pass
                    if len(pool) >= 10 and _norm_lyrics_key(q) not in (_norm_lyrics_key(q_title), _norm_lyrics_key(base_title)):
                        # Stop only if targeted query already filled a rich pool of artist-matched results
                        art_n = _norm_lyrics_key(q_artist)
                        if art_n and any(art_n in _norm_lyrics_key(x.get("artistName", "")) for x in pool.values()):
                            break

                nt = _norm_lyrics_key(base_title)
                hint_norms = [_norm_lyrics_key(_humanize_name(x)) for x in ([q_artist, q_artist_raw] + hints) if _norm_lyrics_key(x)]

                def _score_item(d: dict) -> float:
                    raw_s = str(d.get("syncedLyrics") or "").strip()
                    parsed_s = parse_lrc_lyrics(raw_s) if raw_s else []
                    has_real_sync = len({t for t, _ in parsed_s}) >= 3
                    sc = 55.0 if has_real_sync else 12.0
                    dt = _norm_lyrics_key(d.get("trackName", ""))
                    da = _norm_lyrics_key(d.get("artistName", "")) + " " + _norm_lyrics_key(d.get("albumName", ""))
                    if dt == nt:
                        sc += 48.0
                    elif nt and (nt in dt or dt in nt):
                        sc += 22.0
                    for hn in hint_norms:
                        if hn and (hn in da or any(w in da for w in hn.split() if len(w) >= 3)):
                            sc += 36.0
                            break
                    if self.duration_s > 0 and d.get("duration"):
                        try:
                            cd = float(d["duration"])
                            sd = float(self.duration_s)
                            diff = abs(cd - sd)
                            if diff <= 3.5:
                                sc += 48.0
                            elif diff <= 8.0:
                                sc += 24.0
                            else:
                                sc -= min(32.0, diff * 0.35)
                            if sd > 120.0 and cd < sd * 0.58:
                                sc -= 38.0
                        except Exception:
                            pass
                    return sc

                ranked = sorted(pool.values(), key=_score_item, reverse=True)
                for d in ranked[:12]:
                    raw_lrc = str(d.get("syncedLyrics") or "").strip()
                    s_lines = parse_lrc_lyrics(raw_lrc) if raw_lrc else []
                    if len({t for t, _ in s_lines}) < 3:
                        s_lines = []
                    p_txt = str(d.get("plainLyrics") or "").strip()
                    if not s_lines and not p_txt:
                        continue
                    tag = "Synced" if s_lines else "Text"
                    lbl = f"{d.get('trackName', q_title)} — {d.get('artistName', '')} [{tag}]".strip(" —")
                    candidates.append({
                        "label": lbl,
                        "synced": s_lines,
                        "plain": p_txt,
                        "raw_lrc": raw_lrc if s_lines else "",
                        "duration_s": int(round(float(d.get("duration") or 0))),
                        "source": "LRCLIB",
                    })
                if candidates and (self.force_online or (not synced and not plain)):
                    top = candidates[0]
                    synced, plain, via = top["synced"], top["plain"], "LRCLIB"

                # 3. Fallback: Lyrics.ovh public API (plain text lyrics)
                if not synced and not plain:
                    artist_tries = [x for x in ([q_artist] + [_humanize_name(h) for h in hints[:2]]) if x]
                    title_tries = [q_title] if base_title == q_title else [q_title, base_title]
                    for art in artist_tries[:2]:
                        for t_try in title_tries:
                            try:
                                url = f"https://api.lyrics.ovh/v1/{quote(art)}/{quote(t_try)}"
                                r = requests.get(url, headers=headers, timeout=6)
                                if r.ok:
                                    lyr = str((r.json() or {}).get("lyrics") or "").strip()
                                    if lyr:
                                        plain, via = lyr, "Lyrics.ovh"
                                        candidates.append({"label": f"{t_try} — {art} [Lyrics.ovh]", "synced": [], "plain": lyr, "raw_lrc": "", "source": "Lyrics.ovh"})
                                        break
                            except Exception:
                                pass
                        if plain:
                            break

                # 4. Fallback: YouTube timed captions (.vtt) when streaming from YouTube
                if not synced and not plain and self.page_url and ("youtube.com" in self.page_url or "youtu.be" in self.page_url):
                    try:
                        import yt_dlp
                        with yt_dlp.YoutubeDL({"quiet": True, "no_warnings": True, "skip_download": True}) as ydl:
                            info = ydl.extract_info(self.page_url, download=False) or {}
                        subs = info.get("subtitles") or info.get("automatic_captions") or {}
                        for lang in ("en", "en-US", "ta", "hi", "ml", "te", "kn", *list(subs.keys())[:4]):
                            tracks = subs.get(lang) or []
                            vtt_url = next((t.get("url") for t in tracks if t.get("ext") == "vtt" and t.get("url")), "")
                            if vtt_url:
                                r = requests.get(vtt_url, timeout=5)
                                if r.ok and r.text:
                                    s_lines = _parse_vtt_lyrics(r.text)
                                    if s_lines:
                                        synced, via = s_lines, "Captions"
                                        candidates.append({"label": f"{q_title} (Timed Captions · {lang})", "synced": s_lines, "plain": "", "raw_lrc": "", "source": "Captions"})
                                        break
                    except Exception:
                        pass
        except Exception:
            pass
        self.ready.emit(self.token, synced, plain, via, candidates)


class LyricsSearchDialog(QDialog):
    """Search online lyrics by custom title/artist or pick an alternate synced version."""
    picked = pyqtSignal(dict)

    def __init__(self, win, title: str = "", artist: str = "", candidates: list = None):
        super().__init__(win)
        self.win = win
        self.candidates = list(candidates or [])
        self._worker = None
        self._tok = 0
        self.setWindowTitle("Search Online Lyrics")
        self.resize(520, 440)
        dark = bool(SETTINGS.get("dark", True))
        self.setStyleSheet(
            f"QDialog {{ background: {'#161822' if dark else '#f4f6fa'}; border-radius: 26px; border: 2px solid {'rgba(255,255,255,0.22)' if dark else 'rgba(255,255,255,0.85)'}; }}"
        )

        v = QVBoxLayout(self)
        v.setContentsMargins(18, 16, 18, 16)
        v.setSpacing(10)

        head = QLabel("Online Lyrics Search (LRCLIB · Lyrics.ovh)")
        head.setStyleSheet("font-size: 11.5pt; font-weight: 700;")
        v.addWidget(head)

        row = QHBoxLayout()
        row.setSpacing(8)
        self.title_in = QLineEdit(title)
        self.title_in.setPlaceholderText("Song title…")
        self.artist_in = QLineEdit(artist)
        self.artist_in.setPlaceholderText("Artist (optional)…")
        self.btn_go = LiquidGlassButton("Search", variant="accent")
        self.btn_go.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_go.clicked.connect(self.run_search)
        self.title_in.returnPressed.connect(self.run_search)
        self.artist_in.returnPressed.connect(self.run_search)
        row.addWidget(self.title_in, 2)
        row.addWidget(self.artist_in, 1)
        row.addWidget(self.btn_go)
        v.addLayout(row)

        self.status = QLabel("Double-click a version below or click Use Selected.")
        self.status.setStyleSheet("color: rgba(160, 168, 182, 0.95); font-size: 8.8pt;")
        v.addWidget(self.status)

        self.list_w = QListWidget()
        self.list_w.itemDoubleClicked.connect(lambda _it: self.accept_selected())
        v.addWidget(self.list_w, 1)
        self._populate(self.candidates)

        bot = QHBoxLayout()
        bot.addStretch(1)
        cancel_b = LiquidGlassButton("Cancel")
        cancel_b.clicked.connect(self.reject)
        ok_b = LiquidGlassButton("Use Selected", variant="primary")
        ok_b.clicked.connect(self.accept_selected)
        bot.addWidget(cancel_b)
        bot.addWidget(ok_b)
        v.addLayout(bot)

    def _populate(self, cands: list):
        self.candidates = list(cands or [])
        self.list_w.clear()
        for c in self.candidates:
            it = QListWidgetItem(c.get("label", "Lyrics"))
            it.setData(Qt.ItemDataRole.UserRole, c)
            self.list_w.addItem(it)
        if self.candidates:
            self.list_w.setCurrentRow(0)

    def run_search(self):
        t = self.title_in.text().strip()
        a = self.artist_in.text().strip()
        if not t:
            return
        self._tok += 1
        tok = self._tok
        self.status.setText(f"Searching online for “{t}”…")
        self.btn_go.setEnabled(False)
        w = LyricsWorker(t, a, duration_ms=getattr(self.win, "_current_dur_ms", 0), token=tok, raw_title=t, force_online=True)
        w.ready.connect(self._on_done)
        self._worker = w
        w.start()

    def _on_done(self, tok: int, synced, plain: str, via: str, cands: list):
        if tok != self._tok:
            return
        self.btn_go.setEnabled(True)
        self._populate(cands)
        if cands:
            self.status.setText(f"Found {len(cands)} version(s).")
        else:
            self.status.setText("No lyrics found for that query. Try shortening the song name.")

    def accept_selected(self):
        it = self.list_w.currentItem()
        if it is None:
            return
        data = it.data(Qt.ItemDataRole.UserRole)
        if data:
            self.picked.emit(data)
            self.accept()


class LyricsPanel(QWidget):
    """Apple Music-style centered kinetic synchronized lyrics panel with click-to-seek & offset sync."""
    seek_requested = pyqtSignal(int)
    sync_line_requested = pyqtSignal(int)
    nudge_offset_requested = pyqtSignal(int)
    reset_offset_requested = pyqtSignal()
    search_lyrics_requested = pyqtSignal()
    copy_line_requested = pyqtSignal(str)

    def __init__(self, is_dark=True, parent=None):
        super().__init__(parent)
        self.is_dark = is_dark
        self.synced = []          # [(ms, text), ...]
        self.plain_lines = []     # [text, ...]
        self.loading = False
        self.empty_text = "Play a song to view synchronized lyrics"
        self.active_idx = -1
        self.hover_idx = -1
        self.offset_ms = 0
        self._is_playing = False
        self._last_pos_ms = 0
        self._last_sync_mono = time.monotonic()
        self.scroll_y = 0.0
        self.target_scroll_y = 0.0
        self._manual_until = 0.0
        self._block_rects = []    # [(QRectF, int_ms_or_-1, text), ...]
        self._total_h = 0.0
        self._last_w = 0
        self._queue_open = False
        self._last_scale = 1.0
        self._stage_ref = None
        self._line_focus = {}
        self._enter_t = 1.0
        self._shock_rings = []
        self._prev_orb_pulse = 0.0
        self._last_tick = time.monotonic()
        self.setMouseTracking(True)
        self.setCursor(Qt.CursorShape.ArrowCursor)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self._anim = QTimer(self)
        self._anim.timeout.connect(self._tick)

    def _wake(self):
        self._last_tick = time.monotonic()
        if not self._anim.isActive():
            self._anim.start(16)

    def set_playing(self, playing: bool):
        self._is_playing = bool(playing)
        self._last_sync_mono = time.monotonic()
        if self._is_playing and self.synced:
            self._wake()

    def set_offset(self, offset_ms: int):
        self.offset_ms = int(offset_ms)
        self._evaluate_active(self._effective_pos_ms())

    def _effective_pos_ms(self) -> int:
        pos = int(self._last_pos_ms)
        if self._is_playing:
            pos += int(min(900.0, max(0.0, (time.monotonic() - self._last_sync_mono) * 1000.0)))
        return pos - int(self.offset_ms)

    def set_loading(self, track_title: str = ""):
        self.loading = bool(track_title and track_title != "No track loaded")
        self.synced = []
        self.plain_lines = []
        self.active_idx = -1
        self.hover_idx = -1
        self.scroll_y = 0.0
        self.target_scroll_y = 0.0
        self._manual_until = 0.0
        self.empty_text = "Searching lyrics…" if self.loading else "Play a song to view synchronized lyrics"
        self.setCursor(Qt.CursorShape.ArrowCursor)
        self._relayout_blocks()
        self.update()

    def set_lyrics(self, synced: list, plain: str, empty_reason: str = ""):
        self.loading = False
        self.synced = [x for x in (synced or []) if (x[1] or "").strip()]
        self.plain_lines = [ln.strip() for ln in (plain or "").splitlines() if ln.strip()] if not self.synced else []
        self.active_idx = 0 if self.synced else -1
        self.hover_idx = -1
        self._line_focus.clear()
        self._enter_t = 0.0 if (self.synced or self.plain_lines) else 1.0
        self.scroll_y = 0.0
        self.target_scroll_y = 0.0
        self._manual_until = 0.0
        if not self.synced and not self.plain_lines:
            self.empty_text = empty_reason or "No lyrics available — Synced Visualizer Active"
        self._relayout_blocks()
        self._evaluate_active(self._effective_pos_ms(), immediate=True)
        self.update()
        if self._enter_t < 1.0 or (self._is_playing and self.synced):
            self._wake()

    def _evaluate_active(self, eff_pos_ms: int, immediate: bool = False):
        if not self.synced:
            return
        target = int(eff_pos_ms) + 120
        lo, hi = 0, len(self.synced) - 1
        idx = -1
        while lo <= hi:
            mid = (lo + hi) // 2
            if self.synced[mid][0] <= target:
                idx = mid
                lo = mid + 1
            else:
                hi = mid - 1
        if idx < 0:
            idx = 0
        if idx != self.active_idx or immediate:
            self.active_idx = idx
            if immediate or time.monotonic() >= self._manual_until:
                self._center_active(immediate=immediate)
            self.update()

    def sync_pos(self, pos_ms: int):
        self._last_pos_ms = int(pos_ms)
        self._last_sync_mono = time.monotonic()
        self._evaluate_active(self._last_pos_ms - int(self.offset_ms))

    def set_queue_open(self, opened: bool):
        self._queue_open = bool(opened)
        self._relayout_blocks()
        self._center_active(immediate=True)
        self.update()

    def _font_scale(self) -> float:
        w = max(160, self.width())
        # Scale lyrics generously larger when queue drawer is closed / spacious panel
        w_scale = 1.0 + max(0.0, min(0.36, (w - 400.0) / 560.0))
        if self._queue_open:
            w_scale = min(w_scale, 1.06)
        return max(1.0, min(1.36, w_scale))

    def _relayout_blocks(self):
        w = max(160, self.width() - 32)
        inner_w = max(120, int(w - 44))
        self._last_w = self.width()
        scale = self._font_scale()
        self._last_scale = scale
        lines = self.synced if self.synced else [(-1, t) for t in self.plain_lines]
        self._block_rects = []
        if not lines:
            self._total_h = 0.0
            return
        # Measure at maximum active font size + letter spacing so 2+ line lyrics and Indic vowel marks never clip
        f = QFont(FONT_FAMILY)
        f.setPointSizeF(19.6 * scale)
        f.setWeight(QFont.Weight.Black)
        f.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.3)
        fm = QFontMetrics(f)
        y = 0.0
        line_gap = 16.0 * (0.65 + 0.35 * scale)
        flags = Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter | Qt.TextFlag.TextWordWrap | Qt.TextFlag.TextIncludeTrailingSpaces
        for ts, txt in lines:
            br = fm.boundingRect(QRect(0, 0, inner_w, 4000), flags, txt)
            bh = max(38.0 * scale, float(br.height()) + 14.0 * scale)
            self._block_rects.append((QRectF(26.0, y, float(w) - 18.0, bh), ts, txt))
            y += bh + line_gap
        self._total_h = max(0.0, y - line_gap)

    def _center_active(self, immediate: bool = False):
        if not self._block_rects:
            return
        idx = max(0, min(len(self._block_rects) - 1, self.active_idx if self.active_idx >= 0 else 0))
        rect = self._block_rects[idx][0]
        focus_y = max(80.0, self.height() * 0.44)
        self.target_scroll_y = rect.center().y() - focus_y
        if immediate:
            self.scroll_y = self.target_scroll_y
        else:
            self._wake()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        dw = abs(self.width() - self._last_w)
        if dw >= (18 if GLASS_LOW_DETAIL[0] else 4):
            self._relayout_blocks()
        if time.monotonic() >= self._manual_until:
            self._center_active(immediate=True)

    def _tick(self):
        now = time.monotonic()
        dt = max(0.001, min(0.05, now - self._last_tick))
        self._last_tick = now
        if self._is_playing and self.synced:
            self._evaluate_active(self._effective_pos_ms())
        dirty = False
        if self._enter_t < 1.0:
            self._enter_t = min(1.0, self._enter_t + dt * 3.1)
            dirty = True
        diff = self.target_scroll_y - self.scroll_y
        k_scr = 1.0 - math.exp(-dt * 8.4)
        if abs(diff) > 0.25:
            self.scroll_y += diff * k_scr
            dirty = True
        elif self.scroll_y != self.target_scroll_y:
            self.scroll_y = self.target_scroll_y
            dirty = True

        # Smooth per-line focus transition so size & glow ease cleanly between lines
        k_foc = 1.0 - math.exp(-dt * 12.0)
        act_i = self.active_idx if self.synced else -1
        keep_keys = set()
        if act_i >= 0:
            keep_keys.add(act_i)
        for idx_k in list(self._line_focus.keys()) + ([act_i] if act_i >= 0 else []):
            if idx_k < 0:
                continue
            goal = 1.0 if idx_k == act_i else 0.0
            cur = self._line_focus.get(idx_k, 0.0)
            if abs(goal - cur) > 0.008:
                nxt = cur + (goal - cur) * k_foc
                self._line_focus[idx_k] = nxt
                dirty = True
            elif goal > 0.0:
                self._line_focus[idx_k] = 1.0
            else:
                self._line_focus.pop(idx_k, None)

        if dirty:
            self.update()
        elif not (self._is_playing and self.synced) and self._enter_t >= 1.0:
            self._anim.stop()

    def wheelEvent(self, event):
        if not self._block_rects:
            event.accept()
            return
        dy = -event.pixelDelta().y() if not event.pixelDelta().isNull() else (-event.angleDelta().y() * 0.65)
        max_sc = max(0.0, self._total_h - self.height() * 0.45)
        min_sc = -self.height() * 0.35
        self.target_scroll_y = max(min_sc, min(max_sc, self.target_scroll_y + dy))
        self._manual_until = time.monotonic() + 3.2
        self._wake()
        event.accept()

    def mouseMoveEvent(self, event):
        if not self.synced or not self._block_rects:
            return
        pt = event.position() + QPointF(0.0, self.scroll_y)
        hi = -1
        for i, (r, ts, _t) in enumerate(self._block_rects):
            if ts >= 0 and r.adjusted(0, -8, 0, 8).contains(pt):
                hi = i
                break
        if hi != self.hover_idx:
            self.hover_idx = hi
            self.setCursor(Qt.CursorShape.PointingHandCursor if hi >= 0 else Qt.CursorShape.ArrowCursor)
            self.setToolTip("Click to seek · Right-click to sync this line to now" if hi >= 0 else "")
            self.update()

    def leaveEvent(self, event):
        if self.hover_idx != -1:
            self.hover_idx = -1
            self.setCursor(Qt.CursorShape.ArrowCursor)
            self.setToolTip("")
            self.update()

    def mousePressEvent(self, event):
        if self._block_rects:
            pt = event.position() + QPointF(0.0, self.scroll_y)
            hit_ts = None
            hit_txt = ""
            for r, ts, txt in self._block_rects:
                if r.adjusted(0, -8, 0, 8).contains(pt):
                    hit_ts = ts if ts >= 0 else None
                    hit_txt = str(txt or "").strip()
                    break
            if self.synced and event.button() == Qt.MouseButton.LeftButton and hit_ts is not None:
                self._manual_until = 0.0
                self.seek_requested.emit(max(0, hit_ts + int(self.offset_ms)))
                event.accept()
                return
            if event.button() == Qt.MouseButton.RightButton:
                menu = LiquidGlassMenu(self)
                if hit_txt:
                    menu.addAction("Copy Lyric Line", lambda t=hit_txt: self.copy_line_requested.emit(t))
                if self.synced:
                    if hit_ts is not None:
                        menu.addAction("Sync this line to current time", lambda t=hit_ts: self.sync_line_requested.emit(t))
                    if hit_txt or hit_ts is not None:
                        menu.addSeparator()
                    menu.addAction("Earlier (-0.5s)", lambda: self.nudge_offset_requested.emit(-500))
                    menu.addAction("Later (+0.5s)", lambda: self.nudge_offset_requested.emit(500))
                    menu.addAction("Reset offset (0.0s)", self.reset_offset_requested.emit)
                    menu.addSeparator()
                    menu.addAction("Search Online Lyrics / Versions…", self.search_lyrics_requested.emit)
                else:
                    if hit_txt:
                        menu.addSeparator()
                    menu.addAction("Search Online Lyrics…", self.search_lyrics_requested.emit)
                menu.exec(self.mapToGlobal(event.position().toPoint()))
                event.accept()
                return
        elif event.button() == Qt.MouseButton.RightButton:
            menu = LiquidGlassMenu(self)
            menu.addAction("Search Online Lyrics…", self.search_lyrics_requested.emit)
            menu.exec(self.mapToGlobal(event.position().toPoint()))
            event.accept()
            return
        super().mousePressEvent(event)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setRenderHint(QPainter.RenderHint.TextAntialiasing)
        w, h = float(self.width()), float(self.height())
        if w <= 20 or h <= 20:
            return

        if abs(self.width() - self._last_w) > 3 and not GLASS_LOW_DETAIL[0]:
            self._relayout_blocks()
            if time.monotonic() >= self._manual_until:
                self._center_active(immediate=True)
        if not self._block_rects:
            # Viral-style Circular Spectrum-Orb Spatial Visualizer (lR4WqX2YpH8 + Liquid Glass harmony)
            st = getattr(self, "_stage_ref", None)
            cx, cy = w * 0.5, h * 0.44
            now_mono = time.monotonic()
            pulse = float(getattr(st, "_beat_pulse", 0.0)) if st is not None else 0.0
            energy = float(getattr(st, "_e_energy", 0.0)) if st is not None else 0.0
            bass = float(getattr(st, "_e_bass", 0.0)) if st is not None else 0.0
            phase = float(getattr(st, "spatial_phase", 0.0)) if st is not None else 0.0
            playing_now = bool(getattr(st, "playing", False)) if st is not None else bool(self._is_playing)
            base_col = getattr(st, "_bg_tint", None) or (st._active_tint() if st is not None and hasattr(st, "_active_tint") else accent_light())
            acc_col = _atmosphere_highlight(base_col, dark=self.is_dark)

            if playing_now and pulse > 0.28 and self._prev_orb_pulse <= 0.28:
                self._shock_rings.append(now_mono)
            self._prev_orb_pulse = pulse
            self._shock_rings = [t0 for t0 in self._shock_rings if (now_mono - t0) < 0.95][-5:]

            ring_r = max(46.0, min(w, h) * 0.175)
            # Soft ambient halo behind center orb synced to song color
            aura_r = ring_r * (2.35 + 0.42 * energy + 0.45 * pulse)
            aura = QRadialGradient(QPointF(cx, cy), aura_r)
            ac0 = QColor(acc_col); ac0.setAlpha(int((88 if self.is_dark else 58) + 65 * pulse))
            aura.setColorAt(0.0, ac0)
            aura.setColorAt(1.0, QColor(acc_col.red(), acc_col.green(), acc_col.blue(), 0))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QBrush(aura))
            painter.drawEllipse(QPointF(cx, cy), aura_r, aura_r)

            heights = getattr(st, "current_heights", None) if st is not None else None
            is_act = bool(heights is not None and len(heights) > 0 and playing_now)
            wave_col = st._sync_band_color(0.45, max(0.35, energy), 235) if (st is not None and hasattr(st, "_sync_band_color")) else (accent_light() if self.is_dark else accent())

            # Radiating bass beat shockwave rings outside the corona
            for t0 in self._shock_rings:
                age = max(0.0, min(1.0, (now_mono - t0) / 0.95))
                sr_ring = ring_r * (1.22 + 1.15 * (1.0 - (1.0 - age) ** 2))
                rc = QColor(wave_col)
                rc.setAlpha(int((145 if self.is_dark else 115) * ((1.0 - age) ** 1.6)))
                painter.setBrush(Qt.BrushStyle.NoBrush)
                painter.setPen(QPen(rc, max(1.2, 2.8 * (1.0 - age))))
                painter.drawEllipse(QPointF(cx, cy), sr_ring, sr_ring)

            # Symmetric circular Liquid Wave corona + 96 perimeter needles synced dynamically
            n_pts = 96
            vals = []
            for k in range(n_pts):
                u01 = k / float(n_pts)
                sym = 0.5 - 0.5 * math.cos(u01 * math.tau * 2.0)
                if is_act:
                    f_idx = sym * (len(heights) - 1) * 0.85
                    i0 = max(0, min(len(heights) - 1, int(f_idx)))
                    i1 = max(0, min(len(heights) - 1, i0 + 1))
                    t = f_idx - i0
                    v = float(heights[i0]) * (1.0 - t) + float(heights[i1]) * t
                    vals.append(min(0.95, max(0.06, v * 0.88 + 0.08 * pulse)))
                elif playing_now:
                    vals.append(0.18 + 0.12 * math.sin(phase * 2.2 + u01 * math.tau * 3.0))
                else:
                    vals.append(0.11 + 0.04 * math.sin(phase * 1.0 + u01 * math.tau * 3.0))

            for _ in range(3):
                vals = [
                    0.22 * vals[(k - 1) % n_pts] + 0.56 * vals[k] + 0.22 * vals[(k + 1) % n_pts]
                    for k in range(n_pts)
                ]

            rot = phase * 0.10
            pts = []
            for k in range(n_pts):
                ang = (k / float(n_pts)) * math.tau + rot
                rr = ring_r + 6.0 + vals[k] * ring_r * 0.48
                pts.append(QPointF(cx + math.cos(ang) * rr, cy + math.sin(ang) * rr))

            wpath = QPainterPath()
            start_mid = QPointF((pts[-1].x() + pts[0].x()) * 0.5, (pts[-1].y() + pts[0].y()) * 0.5)
            wpath.moveTo(start_mid)
            for k in range(n_pts):
                nxt = pts[(k + 1) % n_pts]
                mid = QPointF((pts[k].x() + nxt.x()) * 0.5, (pts[k].y() + nxt.y()) * 0.5)
                wpath.quadTo(pts[k], mid)
            wpath.closeSubpath()

            fc = QColor(wave_col); fc.setAlpha(48 if self.is_dark else 34)
            sc = QColor(wave_col.lighter(120) if self.is_dark else wave_col); sc.setAlpha(165)
            painter.setBrush(fc)
            painter.setPen(QPen(sc, 1.55))
            painter.drawPath(wpath)

            for k in range(n_pts):
                u01 = k / float(n_pts)
                ang = u01 * math.tau + rot
                amp = vals[k]
                r0 = ring_r + 3.5
                r1 = r0 + 5.0 + amp * ring_r * 0.44
                col = QColor(wave_col.lighter(115) if self.is_dark else wave_col)
                col.setAlpha(int(128 + 122 * min(1.0, amp)))
                painter.setPen(QPen(col, 1.9, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
                painter.drawLine(
                    QPointF(cx + math.cos(ang) * r0, cy + math.sin(ang) * r0),
                    QPointF(cx + math.cos(ang) * r1, cy + math.sin(ang) * r1),
                )

            # Inner Material 3 tonal spatial orb + live internal vertical equalizer columns (100% opaque, zero glass rim)
            tok_orb = m3_tokens(self.is_dark)
            disc_r = ring_r * (1.0 + 0.06 * pulse + 0.03 * bass)
            painter.setBrush(tok_orb["surface_container_high"])
            painter.setPen(QPen(tok_orb["outline_variant"], 1.8))
            painter.drawEllipse(QPointF(cx, cy), disc_r, disc_r)

            painter.save()
            orb_clip = QPainterPath()
            orb_clip.addEllipse(QPointF(cx, cy), max(8.0, disc_r - 3.5), max(8.0, disc_r - 3.5))
            painter.setClipPath(orb_clip)
            n_cols = 19
            span_orb = disc_r * 1.38
            bw_col = max(2.2, (span_orb / float(n_cols)) * 0.58)
            gap_col = (span_orb - bw_col) / float(max(1, n_cols - 1))
            painter.setPen(Qt.PenStyle.NoPen)
            for ci in range(n_cols):
                uc = (ci / float(max(1, n_cols - 1))) * 2.0 - 1.0  # -1 .. 1 symmetric around center
                sym_u = abs(uc)
                if is_act:
                    fi = sym_u * (len(heights) - 1) * 0.78
                    j0 = max(0, min(len(heights) - 1, int(fi)))
                    j1 = max(0, min(len(heights) - 1, j0 + 1))
                    f_rem = fi - j0
                    hv_bar = float(heights[j0]) * (1.0 - f_rem) + float(heights[j1]) * f_rem
                elif playing_now:
                    hv_bar = 0.24 + 0.16 * math.sin(phase * 3.1 - sym_u * 2.8)
                else:
                    hv_bar = 0.08 + 0.03 * math.cos(sym_u * 2.2)
                env_c = math.sqrt(max(0.18, 1.0 - (uc * 0.88) ** 2))
                bar_full_h = max(4.5, (disc_r * 1.28) * env_c * min(1.0, 0.16 + hv_bar * 0.92 + 0.12 * pulse))
                bx = cx + (ci - (n_cols - 1) * 0.5) * gap_col - bw_col * 0.5
                by = cy - bar_full_h * 0.5
                bc = QColor(wave_col.lighter(128) if self.is_dark else wave_col)
                bc.setAlpha(int((145 if playing_now else 72) + 105 * min(1.0, hv_bar)))
                painter.setBrush(bc)
                painter.drawRoundedRect(QRectF(bx, by, bw_col, bar_full_h), bw_col * 0.5, bw_col * 0.5)
            painter.restore()
            if not playing_now:
                draw_sf_icon(
                    painter, "note", QPointF(cx, cy), disc_r * 0.44,
                    QColor(255, 255, 255, 195) if self.is_dark else QColor(28, 32, 44, 185),
                )

            # Sleek frosted Liquid Glass caption pill neatly below orbital visualizer
            f = QFont(FONT_FAMILY)
            f.setPointSizeF(10.2)
            f.setWeight(QFont.Weight.ExtraBold)
            painter.setFont(f)
            fm = QFontMetrics(f)
            txt = fm.elidedText(self.empty_text, Qt.TextElideMode.ElideRight, int(max(120, w - 72)))
            tw = min(w - 48, fm.horizontalAdvance(txt) + 34)
            pill_r = QRectF(cx - tw * 0.5, cy + ring_r * 1.78, tw, 36.0)
            tok = m3_tokens(self.is_dark)
            painter.setBrush(tok["surface_container_high"])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.drawRoundedRect(pill_r, 18.0, 18.0)
            painter.setPen(tok["on_surface"])
            painter.drawText(pill_r, Qt.AlignmentFlag.AlignCenter, txt)
            return

        et = min(1.0, max(0.0, float(getattr(self, "_enter_t", 1.0))))
        e_ease = 1.0 - (1.0 - et) ** 3
        slide_dy = (1.0 - e_ease) * 24.0
        scale = self._font_scale()
        base_f = QFont(FONT_FAMILY)
        center_focus = h * 0.44
        for i, (rect, ts, txt) in enumerate(self._block_rects):
            sr = rect.translated(0.0, slide_dy - self.scroll_y)
            if sr.bottom() < -20.0 or sr.top() > h + 20.0:
                continue

            is_active = (self.synced and i == self.active_idx)
            is_hover = (self.synced and i == self.hover_idx)
            # Soft edge fade near top & bottom borders like Apple Music
            cy = sr.center().y()
            if cy < h * 0.18:
                edge_fade = max(0.08, cy / max(1.0, h * 0.18))
            elif cy > h * 0.80:
                edge_fade = max(0.08, (h - cy) / max(1.0, h * 0.20))
            else:
                edge_fade = 1.0

            focus_t = float(self._line_focus.get(i, 1.0 if is_active else 0.0))
            if focus_t > 0.02 or is_active:
                base_alpha = int(165 + (255 - 165) * max(focus_t, 1.0 if is_active else 0.0))
                pt_sz = (16.4 + 3.2 * max(focus_t, 0.85 if is_active else 0.0)) * scale
                wt = QFont.Weight.Black if focus_t > 0.35 or is_active else QFont.Weight.Bold
            elif not self.synced:
                dist = abs(cy - center_focus) / max(1.0, h * 0.5)
                base_alpha = int(max(125, 232 - 86 * min(1.0, dist)))
                pt_sz = 16.0 * scale
                wt = QFont.Weight.Bold
            elif is_hover:
                base_alpha = 232
                pt_sz = 16.8 * scale
                wt = QFont.Weight.Bold
            else:
                dist_idx = abs(i - self.active_idx) if self.active_idx >= 0 else 4
                base_alpha = max(72, (132 if i > self.active_idx else 108) - min(34, dist_idx * 8))
                pt_sz = 15.8 * scale
                wt = QFont.Weight.DemiBold

            tok_lyr = m3_tokens(self.is_dark)
            alpha = int(max(18, min(255, base_alpha * edge_fade * e_ease)))
            col = _with_alpha(tok_lyr["on_surface"] if (is_active or focus_t > 0.35 or is_hover) else tok_lyr["on_surface_variant"], alpha)
            base_f.setPointSizeF(pt_sz)
            base_f.setWeight(wt)
            base_f.setLetterSpacing(QFont.SpacingType.AbsoluteSpacing, -0.35 if (is_active or focus_t > 0.5) else -0.1)
            painter.setFont(base_f)
            atmo = tok_lyr["primary"]
            ga = (focus_t if self._line_focus else 1.0) * edge_fade * e_ease

            if is_hover and not (is_active or focus_t > 0.35):
                glow_r = sr.adjusted(4.0, 2.0, -4.0, -2.0)
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(tok_lyr["surface_container_high"])
                painter.drawRoundedRect(glow_r, 14.0, 14.0)

            text_r = sr.adjusted(14.0, 2.0, -14.0, -2.0)
            draw_flags = Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter | Qt.TextFlag.TextWordWrap | Qt.TextFlag.TextIncludeTrailingSpaces
            if (is_active or focus_t > 0.08) and self.is_dark:
                for off, mul_a in ((1.6, 26), (0.9, 44)):
                    glow_txt = _with_alpha(atmo, int(mul_a * ga))
                    painter.setPen(glow_txt)
                    for dx, dy in ((-off, 0.0), (off, 0.0), (0.0, -off * 0.7), (0.0, off)):
                        painter.drawText(text_r.translated(dx, dy), draw_flags, txt)
            painter.setPen(col)
            painter.drawText(text_r, draw_flags, txt)


class NowPlayingPlayBar(QFrame):
    """Transparent floating Now Playing playbar region so wave capsule & squircle breathe over stage."""
    def __init__(self, is_dark=True, parent=None):
        super().__init__(parent)
        self.is_dark = is_dark
        self.radius = 24.0
        self._stage_ref = None
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def paintEvent(self, event):
        return


class NowPlayingGlassCard(QFrame):
    """Full Apple Music / iOS 27 Now Playing frosted card (vivid artwork mesh + lyrics contrast scrim)."""
    def __init__(self, is_dark=True, parent=None):
        super().__init__(parent)
        self.is_dark = is_dark
        self.tint = None
        self.cover_blurred = QPixmap()
        self._palette = extract_cover_palette(None)
        self.radius = 30.0
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

    def set_tint(self, col):
        self.tint = QColor(col) if col is not None else None
        self.update()

    def set_cover(self, pm):
        if pm is not None and not pm.isNull():
            self._palette = extract_cover_palette(pm)
        else:
            self.cover_blurred = QPixmap()
            self._palette = extract_cover_palette(None)
        self.update()

    def paintEvent(self, event):
        # PureVisualizerStage directly underneath paints the unified blurred cover, scrim & 120Hz silk waves;
        # keeping NowPlayingGlassCard zero-overdraw avoids double-compositing across the entire stage at 120 Hz.
        return


class OxygenAssistantDialog(LiquidGlassDialog):
    """Built-in Alexa-style AI Song & Playback Assistant (voice mic, natural language NLU, quick song actions)."""
    def __init__(self, win):
        super().__init__(win, "Oxygen AI Assistant", 680, 560)
        self._mic_proc = None
        self._mic_wav = ""
        self._mic_recording = False
        self._mic_timer = QTimer(self)
        self._mic_timer.timeout.connect(self._tick_mic)
        self._mic_elapsed = 0

        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(12)

        dark = bool(SETTINGS.get("dark", True))
        self.setStyleSheet(self._dialog_qss())
        self.glass_wrap = FrostedGlassFrame(radius=28.0, is_dark=dark)
        gv = QVBoxLayout(self.glass_wrap)
        gv.setContentsMargins(18, 16, 18, 16)
        gv.setSpacing(12)

        hdr = QHBoxLayout()
        tcol = QVBoxLayout()
        tcol.setSpacing(2)
        htitle = QLabel("Oxygen AI Assistant")
        htitle.setStyleSheet("font-size: 16pt; font-weight: 900; letter-spacing: -0.4px;")
        hsub = QLabel("Play songs, build queues, control AI Mastering / Dolby Atmos, or connect Amazon Alexa")
        hsub.setObjectName("sgRowSub")
        tcol.addWidget(htitle)
        tcol.addWidget(hsub)
        hdr.addLayout(tcol, 1)

        self.btn_alexa_cfg = GlassCapsuleButton("Alexa Skill Setup", variant="glass", height=34)
        self.btn_alexa_cfg.clicked.connect(lambda: (self.accept(), win.open_alexa_dialog()))
        hdr.addWidget(self.btn_alexa_cfg)
        gv.addLayout(hdr)

        # Quick 1-tap Alexa-style song commands
        quick_row = QHBoxLayout()
        quick_row.setSpacing(6)
        for lbl, cmd in (
            ("Play Liked Songs", "play liked songs"),
            ("Play Next Mix", "play offline mix"),
            ("AI Studio Master", "turn on ai enhance studio"),
            ("Dolby Atmos", "enable dolby atmos"),
            ("What's Playing", "what song is playing"),
        ):
            b = LiquidGlassButton(lbl, variant="pill", compact=True)
            b.clicked.connect(lambda _=False, c=cmd: self._submit(c))
            quick_row.addWidget(b)
        quick_row.addStretch(1)
        gv.addLayout(quick_row)

        self.feed = QListWidget()
        self.feed.setWordWrap(True)
        self.feed.setSpacing(6)
        self.feed.setStyleSheet("QListWidget { border-radius: 20px; padding: 8px; font-size: 10pt; font-weight: 700; }")
        gv.addWidget(self.feed, 1)

        opt_row = QHBoxLayout()
        self.sw_tts = LiquidToggleSwitch(bool(SETTINGS.get("assistant_tts", False)))
        self.sw_tts.toggled.connect(self._on_tts_toggled)
        tts_lbl = QLabel("Voice Reply (espeak-ng)")
        tts_lbl.setStyleSheet("font-size: 9pt; font-weight: 800;")
        self.mic_status_lbl = QLabel("Ready — type a command or press Ctrl+Space anytime")
        self.mic_status_lbl.setObjectName("sgRowSub")
        opt_row.addWidget(self.sw_tts)
        opt_row.addWidget(tts_lbl)
        opt_row.addStretch(1)
        opt_row.addWidget(self.mic_status_lbl)
        gv.addLayout(opt_row)

        bar = QHBoxLayout()
        bar.setSpacing(8)
        self.ed_cmd = QLineEdit()
        self.ed_cmd.setFixedHeight(40)
        self.ed_cmd.setPlaceholderText("Ask anything... e.g. 'play Aasa Kooda', 'add Believer to queue', 'download in flac', 'volume 70%'")
        self.ed_cmd.returnPressed.connect(lambda: self._submit(self.ed_cmd.text()))
        self.btn_mic = GlassCapsuleButton("Mic", variant="glass", height=40)
        self.btn_mic.clicked.connect(self._toggle_mic)
        self.btn_send = GlassCapsuleButton("Send", variant="accent", height=40)
        self.btn_send.clicked.connect(lambda: self._submit(self.ed_cmd.text()))
        bar.addWidget(self.ed_cmd, 1)
        bar.addWidget(self.btn_mic)
        bar.addWidget(self.btn_send)
        gv.addLayout(bar)

        root.addWidget(self.glass_wrap, 1)
        self._append("Oxygen AI", "Ready! Try 'play Aasa Kooda', 'play next Anirudh hits', 'enable AI vocal mode', 'like this song', or 'sleep timer 20 minutes'.")
        QTimer.singleShot(20, self.ed_cmd.setFocus)

    def _on_tts_toggled(self, checked: bool):
        SETTINGS["assistant_tts"] = bool(checked)
        save_settings()

    def _append(self, speaker: str, text: str):
        it = QListWidgetItem(f"{speaker}: {text}")
        if speaker == "You":
            it.setForeground(accent_light())
        self.feed.addItem(it)
        self.feed.scrollToBottom()

    def _submit(self, raw: str):
        cmd = str(raw or "").strip()
        if not cmd:
            return
        self.ed_cmd.clear()
        self._append("You", cmd)
        reply = self.win.execute_ai_command(cmd, callback=lambda async_msg: self._append("Oxygen AI", async_msg))
        if reply:
            self._append("Oxygen AI", reply)

    def _toggle_mic(self):
        if self._mic_recording:
            self._stop_mic()
            return
        rec_bin = shutil.which("pw-record") or shutil.which("arecord")
        if not rec_bin:
            self._append("Oxygen AI", "No PipeWire/ALSA recorder (pw-record / arecord) found on this system.")
            return
        EQ_CACHE_DIR.mkdir(parents=True, exist_ok=True)
        self._mic_wav = str(EQ_CACHE_DIR / f"mic_{int(time.time())}.wav")
        cmd = [rec_bin, "--rate=16000", "--channels=1", self._mic_wav] if os.path.basename(rec_bin) == "pw-record" else [
            rec_bin, "-f", "S16_LE", "-r", "16000", "-c", "1", self._mic_wav
        ]
        try:
            self._mic_proc = subprocess.Popen(
                cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, **_subproc_popen_kwargs()
            )
            self._mic_recording = True
            self._mic_elapsed = 0
            self.btn_mic.setText("Stop Mic")
            self.mic_status_lbl.setText("Listening from microphone...")
            self._mic_timer.start(250)
        except Exception as e:
            self._append("Oxygen AI", f"Could not start mic capture: {e}")

    def _tick_mic(self):
        self._mic_elapsed += 250
        self.mic_status_lbl.setText(f"Listening... {self._mic_elapsed / 1000.0:.1f}s")
        if self._mic_elapsed >= 6000:
            self._stop_mic()

    def _stop_mic(self):
        self._mic_timer.stop()
        self._mic_recording = False
        self.btn_mic.setText("Mic")
        _kill_proc(self._mic_proc)
        self._mic_proc = None
        wav_path = self._mic_wav
        if not wav_path or not os.path.exists(wav_path):
            self.mic_status_lbl.setText("No audio recorded.")
            return
        self.mic_status_lbl.setText("Transcribing local voice audio...")

        def _transcribe():
            transcript = ""
            err_msg = ""
            # Check optional local offline whisper CLI if installed; otherwise measure captured RMS honestly
            wbin = shutil.which("whisper-cli") or shutil.which("whisper")
            if wbin:
                try:
                    res = subprocess.run(
                        [wbin, wav_path, "--output_format", "txt", "--language", "en"],
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=20, **_subproc_popen_kwargs()
                    )
                    transcript = (res.stdout or "").strip()
                except Exception as e:
                    err_msg = str(e)
            else:
                try:
                    import wave
                    with wave.open(wav_path, "rb") as wf:
                        frames = wf.readframes(wf.getnframes())
                    samples = np.frombuffer(frames, dtype=np.int16).astype(np.float32) / 32768.0
                    rms = float(np.sqrt(np.mean(samples * samples))) if len(samples) else 0.0
                    db = 20.0 * math.log10(max(1e-6, rms))
                    err_msg = f"Mic captured {len(samples) // 16000}s ({db:.1f} dBFS). Install whisper-cli / whisper for offline voice-to-text, or type commands below — and use Alexa Skill Setup for Echo voice control."
                except Exception as e:
                    err_msg = str(e)
            try:
                os.remove(wav_path)
            except Exception:
                pass
            return transcript, err_msg

        self.win.run_api(
            _transcribe,
            lambda res: self._on_mic_done(res[0], res[1]),
            lambda m: self.mic_status_lbl.setText(m),
        )

    def _on_mic_done(self, transcript: str, info_msg: str):
        if transcript:
            self.mic_status_lbl.setText("Voice recognized")
            self._submit(transcript)
        else:
            self.mic_status_lbl.setText("Mic ready")
            if info_msg:
                self._append("Oxygen AI", info_msg)

    def closeEvent(self, event):
        if self._mic_recording:
            self._stop_mic()
        super().closeEvent(event)


class AlexaSetupDialog(LiquidGlassDialog):
    """Configure official Amazon Alexa Custom Skill + AudioPlayer endpoint, export ASK package, and test Echo requests."""
    def __init__(self, win):
        super().__init__(win, "Amazon Alexa Official Support", 720, 620)
        dark = bool(SETTINGS.get("dark", True))
        root = QVBoxLayout(self)
        root.setContentsMargins(18, 16, 18, 16)
        root.setSpacing(12)

        self.setStyleSheet(self._dialog_qss())
        self.glass_wrap = FrostedGlassFrame(radius=28.0, is_dark=dark)
        gv = QVBoxLayout(self.glass_wrap)
        gv.setContentsMargins(18, 16, 18, 16)
        gv.setSpacing(12)

        hdr = QLabel("Amazon Alexa AudioPlayer Skill (Official Support)")
        hdr.setStyleSheet("font-size: 16pt; font-weight: 900; letter-spacing: -0.4px;")
        sub = QLabel("Stream your OxygenCloud library, Liked Songs & 320k studio tracks directly on Amazon Echo devices.")
        sub.setObjectName("sgRowSub")
        sub.setWordWrap(True)
        gv.addWidget(hdr)
        gv.addWidget(sub)

        cfg = oxygencloud_server.alexa_get_config() if (HAS_CLOUD and oxygencloud_server is not None) else {}
        base = win.cloud_base_url() or "http://127.0.0.1:8765"
        cf_bin = shutil.which("cloudflared")
        tunnel_hint = (
            f"Run: cloudflared tunnel --url {base}   and paste the generated https://*.trycloudflare.com URL below."
            if cf_bin else
            f"Expose {base}/api/alexa over HTTPS (e.g. Cloudflare Tunnel / Tailscale Funnel / reverse proxy) so Amazon Alexa can reach your library."
        )

        card = SettingsGlassCard("ALEXA SKILL ENDPOINT & SECURITY")
        self.sw_enabled = LiquidToggleSwitch(bool(cfg.get("enabled", True)))
        card.add_row("Enable Alexa Skill Webhook", f"Local endpoint active at {base}/api/alexa", self.sw_enabled, add_divider=False)

        self.ed_pub_url = QLineEdit(str(cfg.get("public_url") or ""))
        self.ed_pub_url.setPlaceholderText("https://music.yourdomain.com")
        card.add_row("Public HTTPS URL", tunnel_hint, self.ed_pub_url)

        self.ed_skill_id = QLineEdit(str(cfg.get("skill_id") or ""))
        self.ed_skill_id.setPlaceholderText("amzn1.ask.skill.xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx")
        card.add_row("Alexa Skill ID (Optional)", "Restrict requests strictly to your Alexa Developer Console Skill ID", self.ed_skill_id)

        self.sw_sig = LiquidToggleSwitch(bool(cfg.get("verify_signature", True)))
        card.add_row("Strict Amazon Signature Verification", "Verifies SignatureCertChainUrl + RSA + timestamp (uncheck only for localhost simulator testing)", self.sw_sig)
        gv.addWidget(card)

        btn_row = QHBoxLayout()
        btn_save = GlassCapsuleButton("Save Config", variant="glass", height=36)
        btn_save.clicked.connect(self._save_cfg)
        btn_export = GlassCapsuleButton("Export Official Skill Package", variant="accent", height=36)
        btn_export.clicked.connect(self._export_pkg)
        btn_row.addWidget(btn_save)
        btn_row.addWidget(btn_export)
        btn_row.addStretch(1)
        gv.addLayout(btn_row)

        test_card = SettingsGlassCard("LIVE ALEXA AUDIOPLAYER SIMULATOR")
        tbar = QHBoxLayout()
        self.ed_utt = QLineEdit("play Aasa Kooda")
        self.ed_utt.setPlaceholderText("e.g. play Aasa Kooda / play liked songs / next / pause")
        btn_test = GlassCapsuleButton("Simulate Alexa Request", variant="pearl", height=36)
        btn_test.clicked.connect(self._run_sim)
        tbar.addWidget(self.ed_utt, 1)
        tbar.addWidget(btn_test)
        test_card.body_layout().addLayout(tbar)
        self.out_box = QTextEdit()
        self.out_box.setReadOnly(True)
        self.out_box.setMinimumHeight(140)
        self.out_box.setStyleSheet("border-radius: 16px; font-family: monospace; font-size: 9pt; padding: 8px;")
        test_card.body_layout().addWidget(self.out_box)
        gv.addWidget(test_card, 1)
        root.addWidget(self.glass_wrap, 1)

    def _save_cfg(self):
        if not (HAS_CLOUD and oxygencloud_server is not None):
            self.out_box.setPlainText("OxygenCloud module not loaded.")
            return
        cfg = oxygencloud_server.alexa_save_config({
            "enabled": self.sw_enabled.isChecked(),
            "public_url": self.ed_pub_url.text().strip(),
            "skill_id": self.ed_skill_id.text().strip(),
            "verify_signature": self.sw_sig.isChecked(),
        })
        self.win.toast("Alexa Skill config saved", 1800)
        self.out_box.setPlainText(f"Saved Alexa Skill configuration.\nWebhook: {(cfg.get('public_url') or self.win.cloud_base_url())}/api/alexa\nSignature verification: {cfg.get('verify_signature')}")

    def _export_pkg(self):
        if not (HAS_CLOUD and oxygencloud_server is not None):
            return
        self._save_cfg()
        out_dir = oxygencloud_server.alexa_export_skill_package(public_url=self.ed_pub_url.text().strip())
        self.win.toast("Exported Alexa Skill Package!", 2200)
        self.out_box.setPlainText(
            f"Exported Official Alexa ASK Skill Package to:\n  {out_dir}\n\n"
            f"Files created:\n"
            f"  - {out_dir / 'skill.json'} (Custom + AUDIO_PLAYER interface enabled)\n"
            f"  - {out_dir / 'interactionModels' / 'custom' / 'en-US.json'} (Invocation: 'oxygen music')\n\n"
            f"Next steps for real Echo devices:\n"
            f"1. Point your HTTPS tunnel / domain to {self.win.cloud_base_url() or 'http://127.0.0.1:8765'}.\n"
            f"2. Import these two files in Alexa Developer Console (developer.amazon.com/alexa/console/ask) or run `ask deploy`."
        )

    def _run_sim(self):
        utt = self.ed_utt.text().strip().lower()
        base = self.win.cloud_base_url()
        if not base or not (HAS_CLOUD and oxygencloud_server is not None):
            self.out_box.setPlainText("Start built-in OxygenCloud server first.")
            return
        if "liked" in utt or "favorite" in utt:
            req_obj = {"type": "IntentRequest", "intent": {"name": "PlayLikedIntent", "slots": {}}}
        elif any(w in utt for w in ("pause", "stop")):
            req_obj = {"type": "IntentRequest", "intent": {"name": "AMAZON.PauseIntent", "slots": {}}}
        elif "next" in utt or "skip" in utt:
            req_obj = {"type": "IntentRequest", "intent": {"name": "AMAZON.NextIntent", "slots": {}}}
        elif "prev" in utt or "back" in utt:
            req_obj = {"type": "IntentRequest", "intent": {"name": "AMAZON.PreviousIntent", "slots": {}}}
        elif "queue " in utt or "add " in utt:
            q = re.sub(r"^(add|queue)\s+|\s+to\s+queue$", "", utt).strip()
            req_obj = {"type": "IntentRequest", "intent": {"name": "QueueSongIntent", "slots": {"query": {"name": "query", "value": q}}}}
        else:
            q = re.sub(r"^(play|stream|put on)\s+", "", utt).strip() or "Aasa Kooda"
            req_obj = {"type": "IntentRequest", "intent": {"name": "PlayMusicIntent", "slots": {"query": {"name": "query", "value": q}}}}
        payload = {"version": "1.0", "context": {"System": {"device": {"deviceId": "simulator-echo"}}}, "request": req_obj}
        try:
            resp = oxygencloud_server.handle_alexa_rpc(payload, base_url=base)
            self.out_box.setPlainText(json.dumps(resp, indent=2))
        except Exception as e:
            self.out_box.setPlainText(f"Simulation error: {e}")


NAV_ITEMS = [("Home", "home"), ("Now Playing", "now")]

# -------------------------------------------------------------------------
# OXYGENMUSIC MAIN WINDOW
# -------------------------------------------------------------------------
class OxygenMusic(QMainWindow):
    def __init__(self):
        super().__init__()
        load_settings()
        apply_global_style_settings()
        self.setWindowTitle("OxygenMusic — OxygenOS Spatial UI")
        self.resize(1240, 820)
        self.setMinimumSize(960, 640)

        self.app_icon = create_app_icon()
        self.setWindowIcon(self.app_icon)

        self.player = QMediaPlayer()
        self.audio_output = QAudioOutput()
        self.player.setAudioOutput(self.audio_output)
        self.audio_output.setVolume(0.85)
        self._live_analyzer = _LiveSpectrumAnalyzer()
        self.audio_buffer_output = None
        if HAS_AUDIO_BUFFER and QAudioBufferOutput is not None and hasattr(self.player, "setAudioBufferOutput"):
            try:
                self.audio_buffer_output = QAudioBufferOutput()
                self.player.setAudioBufferOutput(self.audio_buffer_output)
                self.audio_buffer_output.audioBufferReceived.connect(self._on_live_audio_buffer)
            except Exception:
                self.audio_buffer_output = None

        self.current_filepath = ""
        self.current_title = "No track loaded"
        self.current_sub = ""
        self.current_source_name = "OxygenMusic"
        self._current_dur_ms = 0
        self._live_sr = 0
        self._live_codec = ""
        self._current_cover_tint = None
        self._current_audio_tone = None
        self._live_tone_accum = []
        self._last_live_tone_ts = 0.0
        self._shown_bpm = 0
        self._last_audio_badge_txt = ""
        self._vibe_speed = 1.0
        self._vibe_reverb = False
        self._sleep_mode = "off"
        self._sleep_deadline = 0.0
        self._sleep_pre_vol = None
        self._sleep_timer = QTimer(self)
        self._sleep_timer.timeout.connect(self._sleep_tick)
        self._prefetch_token = 0
        self._prefetch_timer = QTimer(self)
        self._prefetch_timer.setSingleShot(True)
        self._prefetch_timer.timeout.connect(self._prefetch_upcoming)
        self._stall_timer = QTimer(self)
        self._stall_timer.setSingleShot(True)
        self._stall_timer.timeout.connect(self._recover_if_stalled)
        self._stall_attempts = 0
        self._stall_last_pos = -1
        self._play_started_monot = 0.0
        self._workers = set()
        self._stream_token = 0
        self._mpris_art_uri = ""
        self.audio_worker = None
        self.stream_worker = None
        self.cover_worker = None
        self.lyrics_worker = None
        self.lyrics_token = 0
        self._lyrics_candidates = []
        self._lyrics_active_label = ""
        self._lyrics_offset_ms = 0
        self._now_search_open = False
        self._page_search_worker = None
        self.cover_token = 0
        self._pending_stream_meta = ("", "")
        self.audio_token = 0
        self.current_spectrum = None
        self.is_dark_mode = bool(SETTINGS.get("dark", True))
        self.init_equalizer()
        self.init_server_state()
        self.init_auth_state()

        self.init_ui()
        self.refresh_account_ui()
        self.setAttribute(Qt.WidgetAttribute.WA_Hover, True)
        self.setMouseTracking(True)
        if hasattr(self, "stage") and hasattr(self, "player"):
            self.stage._live_pos_fn = self.player.position
        self.init_bg_video()
        self.init_dot_cursor()
        self.init_tray()
        self.init_mpris()
        self.connect_signals()
        self.load_library_from_db()

        self.theme_shortcut = QShortcut(QKeySequence("Ctrl+T"), self)
        self.theme_shortcut.activated.connect(self.toggle_theme)
        self.sidebar_shortcut = QShortcut(QKeySequence("Ctrl+B"), self)
        self.sidebar_shortcut.activated.connect(self.toggle_sidebar)
        self.customize_shortcut = QShortcut(QKeySequence("Ctrl+,"), self)
        self.customize_shortcut.activated.connect(self.open_customize)
        self.queue_shortcut = QShortcut(QKeySequence("Ctrl+J"), self)
        self.queue_shortcut.activated.connect(self.toggle_queue)
        self.quick_search_shortcut = QShortcut(QKeySequence("Ctrl+K"), self)
        self.quick_search_shortcut.activated.connect(self._shortcut_search)
        self.assistant_shortcut = QShortcut(QKeySequence("Ctrl+Space"), self)
        self.assistant_shortcut.activated.connect(self.open_assistant_dialog)
        self.refresh_shortcut = QShortcut(QKeySequence("F5"), self)
        self.refresh_shortcut.activated.connect(self.refresh_page)

        self._glass_last = time.monotonic()
        self._glass_mouse_down = False
        self._glass_slow = 0
        self.glass_timer = QTimer(self)
        self.glass_timer.timeout.connect(self.tick_glass)
        self.apply_visualizer_settings()
        self.apply_layout_settings()
        self.apply_backdrop_animation()
        self._sync_playbar_visibility()
        if self.client:                                   # connected -> open on Home like Spotify
            QTimer.singleShot(0, lambda: self.navigate("home", push=False))
        self._update_state = {"info": None, "artifact": None, "busy": False, "status": "", "progress": 0, "needs_restart": False}
        if SETTINGS.get("auto_update_check", True):
            QTimer.singleShot(2500, lambda: self.check_for_updates(manual=False))

    def _keep_worker(self, w):
        """Retain background QThread references until finished to avoid GC destruction crashes."""
        if w is None:
            return w
        self._workers.add(w)
        w.finished.connect(lambda w=w: self._workers.discard(w))
        return w

    def init_ui(self):
        self.update_main_stylesheet()

        central = AmbientBackdrop()
        central.setObjectName("rootCanvas")
        self.backdrop = central
        self.setCentralWidget(central)
        root_layout = QVBoxLayout(central)
        root_layout.setContentsMargins(0, 0, 0, 0)
        root_layout.setSpacing(0)

        # Main horizontal layout container extending edge-to-edge
        content_layout = QHBoxLayout()
        content_layout.setContentsMargins(0, 0, 0, 0)
        content_layout.setSpacing(0)

        # ---- Left sidebar: ONE seamless Material 3 rail (Navigation + "Your Library") ----
        self.sidebar_wrap = QWidget()
        wrap_outer = QVBoxLayout(self.sidebar_wrap)
        wrap_outer.setContentsMargins(14, 14, 0, 14)
        wrap_outer.setSpacing(0)

        self.rail_panel = FrostedGlassFrame(radius=24.0, is_dark=self.is_dark_mode)
        wrap_layout = QVBoxLayout(self.rail_panel)
        wrap_layout.setContentsMargins(0, 0, 0, 0)
        wrap_layout.setSpacing(0)
        wrap_outer.addWidget(self.rail_panel, 1)

        self.nav_panel = QFrame()
        self.nav_panel.is_dark = self.is_dark_mode
        self.nav_panel.setStyleSheet("background: transparent; border: none;")
        np_layout = QVBoxLayout(self.nav_panel)
        np_layout.setContentsMargins(14, 14, 14, 8)
        np_layout.setSpacing(8)
        self._np_layout = np_layout

        self.logo_label = BrandLogoLabel("OxygenMusic")
        header_row = QHBoxLayout()
        header_row.setContentsMargins(0, 0, 0, 0)
        header_row.setSpacing(5)
        header_row.addWidget(self.logo_label, 1)
        self._hdr_mid_sp = QSpacerItem(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
        header_row.addSpacerItem(self._hdr_mid_sp)
        self.btn_account = AccountHeaderButton()
        self.btn_account.clicked.connect(lambda _=False: self.open_account_or_settings())
        header_row.addWidget(self.btn_account)
        self.btn_gear = GearButton()
        self.btn_gear.setFixedSize(28, 28)
        self.btn_gear.clicked.connect(lambda _=False: self.open_customize())
        header_row.addWidget(self.btn_gear)
        np_layout.addLayout(header_row)

        self.nav = NavList()
        for label, key in NAV_ITEMS:
            nav_item = QListWidgetItem(label)
            nav_item.setData(Qt.ItemDataRole.UserRole, key)
            nav_item.setData(Qt.ItemDataRole.UserRole + 1, label)
            nav_item.setSizeHint(QSize(0, 38))
            self.nav.addItem(nav_item)
        self.nav.setFixedHeight(38 * len(NAV_ITEMS) + 4)
        self.nav.setCurrentRow(next((i for i, (_, k) in enumerate(NAV_ITEMS) if k == "now"), 0))  # app starts on Now Playing
        self.nav.currentItemChanged.connect(self.on_nav_changed)
        self.style_nav()
        np_layout.addWidget(self.nav)
        wrap_layout.addWidget(self.nav_panel)

        self._rail_sep = QFrame()
        self._rail_sep.setFixedHeight(1)
        self._rail_sep.setStyleSheet(f"background: {m3_tokens(self.is_dark_mode)['outline_variant'].name()}; margin: 0 14px;")
        wrap_layout.addWidget(self._rail_sep)

        self.sidebar = QFrame()     # "Your Library" seamlessly inside unified rail
        self.sidebar.is_dark = self.is_dark_mode
        self.sidebar.setStyleSheet("background: transparent; border: none;")
        sb_layout = QVBoxLayout(self.sidebar)
        sb_layout.setContentsMargins(14, 10, 14, 12)
        sb_layout.setSpacing(9)
        self._sb_layout = sb_layout

        self.lib_title_btn = QPushButton("Your Library  ›")
        self.lib_title_btn.setMinimumWidth(0)
        self.lib_title_btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.lib_title_btn.setToolTip("Open the full page")
        self.lib_title_btn.setStyleSheet("QPushButton { background: transparent; border: none; font-size: 11.2pt; font-weight: 900;"
                                         " text-align: left; padding: 0; } QPushButton:hover { background: transparent; border: none; }")
        self.lib_title_btn.clicked.connect(self.open_library_page)
        sb_layout.addWidget(self.lib_title_btn)

        self.lib_chips = ChipBar([("Playlists", "playlists"), ("Albums", "albums"), ("Artists", "artists"), ("Offline", "offline")])
        self.lib_chips.changed.connect(lambda k: self.set_library_chip(k))
        self.lib_chips.restyle()
        sb_layout.addWidget(self.lib_chips)

        self.lib_search_frame = LiquidGlassCapsuleFrame(radius=18.0)
        self.lib_search_frame.setFixedHeight(36)
        lsf_l = QHBoxLayout(self.lib_search_frame)
        lsf_l.setContentsMargins(12, 0, 10, 0)
        lsf_l.setSpacing(6)
        self._lib_search_icon = SearchGlassIcon(14)
        self._lib_search_icon.is_dark = self.is_dark_mode
        self.filter_input = QLineEdit()
        self.filter_input.setFixedHeight(34)
        self.filter_input.setMinimumWidth(0)
        self.filter_input.setPlaceholderText("Search in Your Library")
        self.filter_input.textChanged.connect(self.on_library_filter)
        lsf_l.addWidget(self._lib_search_icon, 0, Qt.AlignmentFlag.AlignVCenter)
        lsf_l.addWidget(self.filter_input, 1)
        sb_layout.addWidget(self.lib_search_frame)

        self.lib_stack = QStackedWidget()
        server_page = QWidget()
        spl = QVBoxLayout(server_page)
        spl.setContentsMargins(0, 0, 0, 0)
        spl.setSpacing(4)
        self.lib_hint = QLabel("")
        self.lib_hint.setWordWrap(True)
        self.lib_hint.setStyleSheet("color: rgba(150, 156, 168, 0.98); font-size: 9pt; padding: 4px 2px;")
        self.library_list = LibraryList(self.request_cover)
        spl.addWidget(self.lib_hint)
        spl.addWidget(self.library_list, 1)

        self.track_list = OfflineTrackList()
        self.track_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.track_list.customContextMenuRequested.connect(self.show_library_context_menu)
        self.update_library_list_style()
        self.lib_stack.addWidget(server_page)
        self.lib_stack.addWidget(self.track_list)
        sb_layout.addWidget(self.lib_stack, 1)

        self.server_btn = ServerStatusPill("Connect to a server…")
        self.server_btn.clicked.connect(self.open_server_dialog)
        sb_layout.addWidget(self.server_btn)
        wrap_layout.addWidget(self.sidebar, 1)
        self.update_server_button()
        self.set_library_chip("playlists" if self.client else "offline")

        self.sidebar_container = SlidingPanel(
            self.sidebar_wrap, 280,
            reserve=lambda: self.queue_panel.width() if hasattr(self, "queue_panel") else 0,
            min_content=72, max_cap=380, min_center=560)
        self.sidebar_container.opened_changed.connect(self.on_sidebar_opened_changed)
        self.sidebar_container.width_changed.connect(self.on_sidebar_width)
        content_layout.addWidget(self.sidebar_container)
        self.sidebar_handle = SidebarResizeHandle(self.sidebar_container)
        content_layout.addWidget(self.sidebar_handle)

        # Center Area with Visualizer Stage
        center_wrapper = QWidget()
        cw_layout = QVBoxLayout(center_wrapper)
        cw_layout.setContentsMargins(0, 14, 14, 14)
        cw_layout.setSpacing(0)
        self._cw_layout = cw_layout
        self.main_panel = FrostedGlassFrame(radius=24.0, is_dark=self.is_dark_mode, surface_role="surface_container_low")
        mp_layout = QVBoxLayout(self.main_panel)
        mp_layout.setContentsMargins(0, 6, 4, 6)
        mp_layout.setSpacing(0)

        self.center_stack = QStackedWidget(center_wrapper)
        self.stage = PureVisualizerStage(is_dark=self.is_dark_mode)
        self.stage.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.stage.customContextMenuRequested.connect(
            lambda pt: self.show_stage_menu(self.stage.mapToGlobal(pt)))
        self.center_stack.addWidget(self.stage)

        overlay_container = QWidget()
        self._overlay_container = overlay_container
        overlay_container.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)

        self.attached_search = AttachedSearchWidget(is_dark=self.is_dark_mode, parent=overlay_container)
        self.attached_search.search_input.returnPressed.connect(self.start_online_search)
        self.attached_search.results_list.itemDoubleClicked.connect(self.stream_selected_online_track)

        # Centered Now Playing frosted canvas: transparent Top-Left Utility Bar + 2-column Cover/Playbar & Large Lyrics
        self.np_card = NowPlayingGlassCard(is_dark=self.is_dark_mode, parent=overlay_container)
        npc_shell = QVBoxLayout(self.np_card)
        npc_shell.setContentsMargins(22, 16, 22, 16)
        npc_shell.setSpacing(4)

        self.np_sync_pill = LiquidGlassButton("Sync", variant="pill", compact=True, subtle=True, parent=self.np_card)
        self.np_sync_pill.clicked.connect(self.open_lyrics_sync_menu)
        self.np_source_pill = LiquidGlassButton("Official Audio", variant="pill", compact=True, subtle=True, parent=self.np_card)
        self.np_source_pill.clicked.connect(self.open_lyrics_menu)
        self.np_vibe_pill = LiquidGlassButton("✨ Vibe ▾", variant="pill", compact=True, subtle=True, parent=self.np_card)
        self.np_vibe_pill.clicked.connect(self.open_vibe_menu)
        self.np_vibe_pill.hide()
        self.np_ai_pill = LiquidGlassButton("⚡ AI Enhance ▾", variant="pill", compact=True, subtle=True, parent=self.np_card)
        self.np_ai_pill.clicked.connect(self.open_ai_enhance_menu)
        self.np_ai_pill.hide()
        self.np_assistant_pill = LiquidGlassButton("🎙 Ask AI", variant="pill", compact=True, subtle=True, parent=self.np_card)
        self.np_assistant_pill.clicked.connect(self.open_assistant_dialog)
        self.np_assistant_pill.hide()

        self.np_util_pill = LiquidGlassCapsuleFrame(radius=17.0, veil=0.20)
        self.np_util_pill.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
        np_util_row = QHBoxLayout(self.np_util_pill)
        np_util_row.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)
        np_util_row.setContentsMargins(10, 2, 10, 2)
        np_util_row.setSpacing(6)
        self.np_btn_heart = HeartButton()
        self.np_btn_heart.clicked.connect(self.toggle_like)
        self.np_vol_icon = AnimatedVolumeIcon()
        self.np_vol_slider = FluidVolumeSlider(85)
        self.np_vol_slider.setFixedSize(82, 24)
        self.np_vol_slider.valueChanged.connect(self._sync_volume_ui)
        self.np_btn_search = ToggleIconButton("search")
        self.np_btn_search.clicked.connect(self.toggle_now_search)
        np_util_row.addWidget(self.np_btn_heart)
        np_util_row.addWidget(self.np_vol_icon)
        np_util_row.addWidget(self.np_vol_slider)
        np_util_row.addSpacing(2)
        np_util_row.addWidget(self.np_btn_search)

        self.np_right_util_pill = LiquidGlassCapsuleFrame(radius=17.0, veil=0.20)
        self.np_right_util_pill.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
        np_rutil_row = QHBoxLayout(self.np_right_util_pill)
        np_rutil_row.setSizeConstraint(QLayout.SizeConstraint.SetFixedSize)
        np_rutil_row.setContentsMargins(8, 2, 8, 2)
        np_rutil_row.setSpacing(4)
        self.np_btn_queue = QueueButton()
        self.np_btn_queue.clicked.connect(self.toggle_queue)
        self.np_btn_more = ToggleIconButton("more")
        self.np_btn_more.clicked.connect(self.open_np_tools_menu)
        np_rutil_row.addWidget(self.np_btn_queue)
        np_rutil_row.addWidget(self.np_btn_more)

        # Clean Pixel Material 3 Top Utility Toolbar: Left [Heart · Vol · Search] ... Right [Sync · Official Audio · Queue · EQ]
        np_top_row = QHBoxLayout()
        np_top_row.setContentsMargins(0, 0, 0, 2)
        np_top_row.setSpacing(8)
        np_top_row.addWidget(self.np_util_pill)
        np_top_row.addStretch(1)
        np_top_row.addWidget(self.np_sync_pill)
        np_top_row.addWidget(self.np_source_pill)
        np_top_row.addWidget(self.np_vibe_pill)
        np_top_row.addWidget(self.np_ai_pill)
        np_top_row.addWidget(self.np_assistant_pill)
        np_top_row.addWidget(self.np_right_util_pill)
        npc_shell.addLayout(np_top_row)

        npc_main = QHBoxLayout()
        npc_main.setContentsMargins(4, 0, 0, 0)
        npc_main.setSpacing(22)
        npc_shell.addLayout(npc_main, 1)

        self.np_left_col = QWidget()
        self.np_left_col.setMaximumWidth(500)
        npc_l = QVBoxLayout(self.np_left_col)
        npc_l.setContentsMargins(0, 0, 0, 2)
        npc_l.setSpacing(10)
        npc_l.addStretch(1)

        self._np_cover_size = 280
        self.np_cover_label = QLabel()
        self.np_cover_label.setFixedSize(self._np_cover_size, self._np_cover_size)
        self.np_cover_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        npc_l.addWidget(self.np_cover_label, 0, Qt.AlignmentFlag.AlignHCenter)

        self.np_title_box = QWidget()
        tb_l = QVBoxLayout(self.np_title_box)
        tb_l.setContentsMargins(4, 2, 4, 2)
        tb_l.setSpacing(3)
        self.np_title_lbl = QLabel("No track loaded")
        self.np_title_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.np_title_lbl.setStyleSheet("font-size: 17pt; font-weight: 900; letter-spacing: -0.5px; color: #ffffff; background: transparent;")
        self.np_artist_lbl = QLabel("")
        self.np_artist_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.np_artist_lbl.setStyleSheet("font-size: 10.8pt; font-weight: 800; color: rgba(232, 238, 248, 0.86); background: transparent;")
        self.np_artist_lbl.hide()
        self.np_audio_badge = QLabel("")
        self.np_audio_badge.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.np_audio_badge.setFixedHeight(22)
        self.np_audio_badge.setSizePolicy(QSizePolicy.Policy.Maximum, QSizePolicy.Policy.Fixed)
        self.np_audio_badge.hide()

        self.np_atmos_btn = DolbyAtmosPillButton("Dolby Atmos")
        self.np_atmos_btn.setSizePolicy(QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Fixed)
        self.np_atmos_btn.clicked.connect(self.open_atmos_menu)

        badge_row = QHBoxLayout()
        badge_row.setContentsMargins(0, 2, 0, 0)
        badge_row.setSpacing(6)
        badge_row.addStretch(1)
        badge_row.addWidget(self.np_audio_badge)
        badge_row.addWidget(self.np_atmos_btn)
        badge_row.addStretch(1)

        tb_l.addWidget(self.np_title_lbl)
        tb_l.addWidget(self.np_artist_lbl)
        tb_l.addLayout(badge_row)
        self._style_audio_badge()
        self._style_ai_pill()
        npc_l.addWidget(self.np_title_box)

        # Floating open playbar directly beneath cover & title (sculpted wave capsule + squircle transport)
        self.np_playbar = NowPlayingPlayBar(is_dark=self.is_dark_mode)
        nppb_l = QVBoxLayout(self.np_playbar)
        nppb_l.setContentsMargins(6, 6, 6, 4)
        nppb_l.setSpacing(6)

        self.np_prog_widget = QWidget()
        npg_l = QHBoxLayout(self.np_prog_widget)
        npg_l.setContentsMargins(2, 2, 2, 2)
        npg_l.setSpacing(10)
        self.np_lbl_curr = QLabel("0:00")
        self.np_lbl_total = QLabel("0:00")
        self.np_lbl_curr.setFixedWidth(40)
        self.np_lbl_total.setFixedWidth(44)
        self.np_lbl_curr.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.np_lbl_total.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        self.np_lbl_curr.setStyleSheet("color: rgba(220, 226, 240, 0.72); font-size: 8.6pt; font-weight: 800; background: transparent;")
        self.np_lbl_total.setStyleSheet("color: rgba(220, 226, 240, 0.72); font-size: 8.6pt; font-weight: 800; background: transparent;")
        self.np_slider_progress = WavyProgressBar(capsule=True)
        npg_l.addWidget(self.np_lbl_curr)
        npg_l.addWidget(self.np_slider_progress, 1)
        npg_l.addWidget(self.np_lbl_total)
        nppb_l.addWidget(self.np_prog_widget)

        np_ctrl_row = QHBoxLayout()
        np_ctrl_row.setContentsMargins(4, 2, 4, 0)
        np_ctrl_row.setSpacing(0)
        self.np_btn_shuffle = ToggleIconButton("shuffle")
        self.np_btn_prev = SkipButton(False)
        self.np_btn_play = AnimatedPlayPauseButton(glass_pill=True)
        self.np_btn_next = SkipButton(True)
        self.np_btn_repeat = ToggleIconButton("repeat")
        self.np_btn_shuffle.set_mode("on" if SETTINGS["shuffle"] else "off")
        self.np_btn_repeat.set_mode(SETTINGS["repeat"])
        self.np_btn_shuffle.clicked.connect(self.toggle_shuffle)
        self.np_btn_prev.clicked.connect(self.play_previous)
        self.np_btn_play.clicked.connect(self.toggle_playback)
        self.np_btn_next.clicked.connect(self.play_next)
        self.np_btn_repeat.clicked.connect(self.cycle_repeat)
        np_ctrl_row.addWidget(self.np_btn_shuffle)
        np_ctrl_row.addStretch(1)
        np_ctrl_row.addWidget(self.np_btn_prev)
        np_ctrl_row.addStretch(1)
        np_ctrl_row.addWidget(self.np_btn_play)
        np_ctrl_row.addStretch(1)
        np_ctrl_row.addWidget(self.np_btn_next)
        np_ctrl_row.addStretch(1)
        np_ctrl_row.addWidget(self.np_btn_repeat)
        nppb_l.addLayout(np_ctrl_row)

        npc_l.addWidget(self.np_playbar)
        npc_l.addSpacing(28)
        npc_l.addStretch(1)
        npc_main.addWidget(self.np_left_col)

        # Right column: full-height synchronized kinetic lyrics (leaves bottom visualizer clear)
        self.np_right_col = QWidget()
        npr_l = QVBoxLayout(self.np_right_col)
        npr_l.setContentsMargins(0, 0, 0, 62)
        npr_l.setSpacing(4)

        self.np_playbar._stage_ref = self.stage
        self.np_btn_play._stage_ref = self.stage
        self.np_slider_progress._stage_ref = self.stage
        self.lyrics_panel = LyricsPanel(is_dark=self.is_dark_mode)
        self.lyrics_panel._stage_ref = self.stage
        self.stage._sync_widgets = [self.lyrics_panel]
        self.stage._theme_widgets = [self.lyrics_panel, self.np_playbar, self.np_btn_play, self.np_slider_progress]
        self.lyrics_panel.seek_requested.connect(self.seek_to)
        self.lyrics_panel.sync_line_requested.connect(self._sync_lyric_line_to_now)
        self.lyrics_panel.nudge_offset_requested.connect(self._nudge_lyrics_offset)
        self.lyrics_panel.reset_offset_requested.connect(lambda: self.set_lyrics_offset(0, persist=True))
        self.lyrics_panel.search_lyrics_requested.connect(self.open_lyrics_search_dialog)
        self.lyrics_panel.copy_line_requested.connect(self._copy_lyric_line)
        npr_l.addWidget(self.lyrics_panel, 1)

        npc_main.addWidget(self.np_right_col, 1)

        self.attached_search.raise_()

        overlay_container.setParent(self.center_stack)
        overlay_container.setGeometry(self.center_stack.rect())
        overlay_container.raise_()
        overlay_container.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        overlay_container.customContextMenuRequested.connect(
            lambda pt: self.show_stage_menu(overlay_container.mapToGlobal(pt)))

        def on_stack_resize(ev):
            overlay_container.resize(ev.size())
            overlay_container.raise_()
            self._layout_overlay()
        self.center_stack.resizeEvent = on_stack_resize

        self.pages = FadeStack()
        self.pages.addWidget(self.center_stack)                       # now playing (visualizer)
        self.page_prompt = ConnectPrompt(self)
        self.page_home = HomePage(self)
        self.page_albums = BrowsePage(self, "Albums", sort_options=[
            ("A – Z", "name"), ("Recently added", "newest"), ("Random", "random"),
            ("Most played", "frequent"), ("Recently played", "recent")])
        self.page_artists = BrowsePage(self, "Artists", filterable=True)
        self.page_playlists = BrowsePage(self, "Playlists")
        self.page_detail = DetailPage(self)
        self.page_search = self.page_home
        self.page_discover = self.page_home
        for page in (self.page_prompt, self.page_home, self.page_albums, self.page_artists,
                     self.page_playlists, self.page_detail):
            self.pages.addWidget(page)

        self.topbar = QWidget()
        tb = QHBoxLayout(self.topbar)
        tb.setContentsMargins(20, 12, 20, 4)
        self.btn_back = GlassBackButton("Back")
        self.btn_back.clicked.connect(self.go_back)
        tb.addWidget(self.btn_back)
        tb.addStretch(1)
        self.topbar.hide()
        mp_layout.addWidget(self.topbar)
        mp_layout.addWidget(self.pages, 1)
        cw_layout.addWidget(self.main_panel, 1)
        content_layout.addWidget(center_wrapper, 1)

        # right-hand play queue drawer (Pixel Material 3 Expressive surface drawer)
        self.queue_wrap = QWidget()
        qw_layout = QVBoxLayout(self.queue_wrap)
        qw_layout.setContentsMargins(0, 14, 14, 14)
        qw_layout.setSpacing(0)
        self.queue_frame = FrostedGlassFrame(radius=24.0, is_dark=self.is_dark_mode)
        qw_layout.addWidget(self.queue_frame)
        ql = QVBoxLayout(self.queue_frame)
        ql.setContentsMargins(14, 16, 10, 14)
        ql.setSpacing(10)
        qh = QHBoxLayout()
        qh.setSpacing(8)
        qtitle = QLabel("Play queue")
        qtitle.setStyleSheet("font-size: 12.2pt; font-weight: 900; letter-spacing: -0.3px; background: transparent;")
        self._queue_title_lbl = qtitle
        self.queue_count = QLabel("")
        self.queue_count.hide()
        btn_clear_queue = LiquidGlassButton("Clear", variant="pill", compact=True, subtle=True)
        btn_clear_queue.clicked.connect(self.clear_queue)
        qh.addWidget(qtitle)
        qh.addWidget(self.queue_count)
        qh.addStretch(1)
        qh.addWidget(btn_clear_queue)
        ql.addLayout(qh)
        self.queue_list = QueueList(request_cover=self.request_cover)
        self.queue_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.queue_list.customContextMenuRequested.connect(self.queue_context_menu)
        self.queue_list.itemDoubleClicked.connect(lambda it: self.play_queue_index(self.queue_list.row(it)))
        self.queue_list.play_index_requested.connect(self.play_queue_index)
        self.queue_list.model().rowsMoved.connect(lambda *a: QTimer.singleShot(0, self.sync_queue_from_view))
        ql.addWidget(self.queue_list, 1)
        self.style_nav()
        self.queue_panel = SlidingPanel(
            self.queue_wrap, 320,
            reserve=lambda: self.sidebar_container.width(),
            min_content=220, max_cap=380, min_center=560)
        self.queue_panel.opened_changed.connect(self.on_queue_opened_changed)
        self.queue_panel.set_open(False, animate=False)
        content_layout.addWidget(self.queue_panel)

        # wire the browse & inline home search views
        grids = [self.page_albums.grid, self.page_artists.grid, self.page_playlists.grid, self.page_detail.grid,
                 self.page_home.grid_artists, self.page_home.grid_albums, self.page_home.tiles] + [v[1] for v in self.page_home.sections.values()]
        for g in grids:
            g.open_requested.connect(self.on_card_open)
            g.play_requested.connect(self.on_card_play)
            g.context_requested.connect(self.on_card_context)
        self.page_albums.grid.near_end.connect(lambda: self.load_albums(False))
        self.page_albums.sort_combo.currentIndexChanged.connect(lambda _: self.client and self.load_albums(True))
        self.page_artists.filter_edit.textChanged.connect(self.filter_artists)
        self.page_detail.table.play_row.connect(self._play_detail_row)
        self.page_detail.table.context_requested.connect(self.song_menu)
        self.page_home.top_card.play_requested.connect(self._play_search_song_dict)
        self.page_home.top_card.download_requested.connect(self._download_search_song_dict)
        self.page_home.top_card.menu_requested.connect(lambda tr, pos: self._search_song_menu([tr], pos))
        self.page_home.table.play_row.connect(self._play_search_song_row)
        self.page_home.table.download_row.connect(self._download_search_song_row)
        self.page_home.table.context_requested.connect(self._search_song_menu)
        self.page_home.offline_table.play_row.connect(self._play_offline_table_row)
        self.page_home.offline_table.context_requested.connect(self._offline_table_menu)
        self.page_detail.play_clicked.connect(lambda: self.detail_play())
        self.page_detail.shuffle_clicked.connect(lambda: self.detail_play(shuffle=True))
        self.page_detail.queue_clicked.connect(lambda: self.detail_play(enqueue=True))
        self.page_prompt.restyle()
        self.library_list.open_requested.connect(self.on_card_open)
        self.library_list.play_requested.connect(self.on_card_play)
        self.library_list.context_requested.connect(self.on_card_context)
        root_layout.addLayout(content_layout, 1)

        # Bottom floating Dream App Liquid Glass Mini-Playbar dock
        pb_wrap = QWidget()
        self._pb_wrap = pb_wrap
        pb_wrap_layout = QVBoxLayout(pb_wrap)
        pb_wrap_layout.setContentsMargins(14, 0, 14, 14)
        pb_wrap_layout.setSpacing(0)

        self.playbar = FrostedGlassFrame(radius=28.0, is_dark=self.is_dark_mode)
        pb_layout = QHBoxLayout(self.playbar)
        pb_layout.setContentsMargins(16, 10, 16, 10)
        pb_layout.setSpacing(14)

        self.left_zone = QWidget()
        self.left_zone.setMinimumWidth(190)
        self.left_zone.setMaximumWidth(255)
        lz = QHBoxLayout(self.left_zone)
        lz.setContentsMargins(0, 0, 0, 0)
        lz.setSpacing(10)
        self.cover_label = ClickableLabel()
        self.cover_label.setFixedSize(46, 46)
        self.cover_label.setCursor(Qt.CursorShape.PointingHandCursor)
        self.cover_label.setToolTip("Open Now Playing")
        self.cover_label.clicked.connect(lambda: self.navigate("now"))
        self.track_info_label = QLabel("No track loaded")
        self.track_info_label.setMinimumWidth(90)
        self.btn_heart = HeartButton()
        self.btn_heart.clicked.connect(self.toggle_like)
        lz.addWidget(self.cover_label)
        lz.addWidget(self.track_info_label, 1)
        lz.addWidget(self.btn_heart)
        pb_layout.addWidget(self.left_zone, 0, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        self.set_now_cover(None)

        center_controls_widget = QWidget()
        cc_layout = QHBoxLayout(center_controls_widget)
        cc_layout.setContentsMargins(0, 0, 0, 0)
        cc_layout.setSpacing(8)
        cc_layout.setAlignment(Qt.AlignmentFlag.AlignVCenter)

        self.btn_prev = SkipButton(False)
        self.btn_play = AnimatedPlayPauseButton(glass_pill=True, mini_pill=True)
        self.btn_next = SkipButton(True)
        self.btn_shuffle = ToggleIconButton("shuffle")
        self.btn_repeat = ToggleIconButton("repeat")
        self.btn_shuffle.hide()
        self.btn_repeat.hide()
        self.btn_shuffle.set_mode("on" if SETTINGS["shuffle"] else "off")
        self.btn_repeat.set_mode(SETTINGS["repeat"])
        self.btn_shuffle.clicked.connect(self.toggle_shuffle)
        self.btn_repeat.clicked.connect(self.cycle_repeat)
        self.btn_prev.clicked.connect(self.play_previous)
        self.btn_play.clicked.connect(self.toggle_playback)
        self.btn_next.clicked.connect(self.play_next)
        cc_layout.addWidget(self.btn_prev, 0, Qt.AlignmentFlag.AlignCenter)
        cc_layout.addWidget(self.btn_play, 0, Qt.AlignmentFlag.AlignCenter)
        cc_layout.addWidget(self.btn_next, 0, Qt.AlignmentFlag.AlignCenter)
        pb_layout.addWidget(center_controls_widget, 0, Qt.AlignmentFlag.AlignCenter)

        self.prog_widget = QWidget()
        prog_layout = QHBoxLayout(self.prog_widget)
        prog_layout.setContentsMargins(4, 0, 4, 0)
        prog_layout.setSpacing(8)
        self.lbl_time_curr, self.lbl_time_total = QLabel("0:00"), QLabel("0:00")
        self.lbl_time_curr.setStyleSheet("color: rgba(185, 194, 208, 0.92); font-size: 8.3pt; font-weight: 800;")
        self.lbl_time_total.setStyleSheet("color: rgba(185, 194, 208, 0.92); font-size: 8.3pt; font-weight: 800;")
        self.slider_progress = WavyProgressBar(capsule=False, mini_wave=True)
        self.slider_progress._stage_ref = self.stage
        prog_layout.addWidget(self.lbl_time_curr)
        prog_layout.addWidget(self.slider_progress, 1)
        prog_layout.addWidget(self.lbl_time_total)
        pb_layout.addWidget(self.prog_widget, 1)

        right_zone = QWidget()
        rz_layout = QHBoxLayout(right_zone)
        rz_layout.setContentsMargins(0, 0, 0, 0)
        rz_layout.setSpacing(8)

        self.vol_widget = LiquidGlassCapsuleFrame(radius=16.0, veil=0.32)
        self.vol_widget.setFixedHeight(32)
        vw_layout = QHBoxLayout(self.vol_widget)
        vw_layout.setContentsMargins(8, 2, 10, 2)
        vw_layout.setSpacing(4)
        self.vol_icon = AnimatedVolumeIcon()
        self.vol_slider = FluidVolumeSlider(85)
        self.vol_slider.setFixedSize(78, 22)
        self.vol_slider.valueChanged.connect(self._sync_volume_ui)
        vw_layout.addWidget(self.vol_icon)
        vw_layout.addWidget(self.vol_slider)

        self.btn_queue_toggle = QueueButton()
        self.btn_queue_toggle.clicked.connect(self.toggle_queue)
        rz_layout.addWidget(self.vol_widget)
        rz_layout.addWidget(self.btn_queue_toggle)
        pb_layout.addWidget(right_zone, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)

        pb_wrap_layout.addWidget(self.playbar)
        root_layout.addWidget(pb_wrap)

    def _layout_overlay(self):
        if not hasattr(self, "_overlay_container") or not hasattr(self, "np_card"):
            return
        w = self._overlay_container.width()
        h = self._overlay_container.height()
        if w <= 20 or h <= 20:
            return
        search_vis = self.attached_search.isVisible()
        if search_vis:
            sw = max(220, min(580, w - 48))
            if self.attached_search.width() != sw:
                self.attached_search.setFixedWidth(sw)
                self.attached_search.adjustSize()
            self.attached_search.move(max(12, (w - sw) // 2), 14)

        top_y = 68 if search_vis else 0
        cw = w
        ch = max(240, h - top_y)
        self.np_card.radius = 30.0
        avail_h = max(220, ch - 20)

        wide = (w >= 600)
        if self.np_right_col.isVisible() != wide:
            self.np_right_col.setVisible(wide)
        if wide:
            left_w = max(270, min(490, int(cw * 0.43)))
            cov_max_w = max(160, left_w - 14)
            cov_max_h = max(150, min(avail_h - 268, 365))
        else:
            left_w = max(140, cw - 36)
            cov_max_w = max(110, left_w - 12)
            cov_max_h = max(115, min(avail_h - 245, 250))
        if self.np_left_col.width() != left_w:
            self.np_left_col.setFixedWidth(left_w)
            if self.np_left_col.layout():
                self.np_left_col.layout().invalidate()

        show_cov = bool(SETTINGS.get("show_center_cover", True))
        if self.np_cover_label.isVisible() != show_cov:
            self.np_cover_label.setVisible(show_cov)
        new_cov_sz = min(cov_max_w, cov_max_h)
        step_thresh = 14 if GLASS_LOW_DETAIL[0] else 2
        if show_cov and (
            abs(new_cov_sz - getattr(self, "_np_cover_size", 0)) >= step_thresh
            or abs(cov_max_w - getattr(self, "_np_cov_max_w", 0)) >= step_thresh
            or abs(cov_max_h - getattr(self, "_np_cov_max_h", 0)) >= step_thresh
        ):
            self._np_cov_max_w = cov_max_w
            self._np_cov_max_h = cov_max_h
            self._np_cover_size = new_cov_sz
            self.refresh_cover_label()

        if self.np_card.geometry() != QRect(0, top_y, cw, ch):
            self.np_card.setGeometry(0, top_y, cw, ch)
        tkey = (self.current_title, self.current_sub, left_w // (16 if GLASS_LOW_DETAIL[0] else 4), wide)
        if getattr(self, "_last_layout_tkey", None) != tkey:
            self._last_layout_tkey = tkey
            self.set_display_title(self.current_title, self.current_sub)
        if search_vis:
            self.attached_search.raise_()
        self._overlay_container.raise_()

    def _shortcut_search(self):
        cur = self.current_nav[0] if self.current_nav else "now"
        if cur == "now":
            self.toggle_now_search()
        else:
            self.navigate("home", push=False)
            QTimer.singleShot(20, self.page_home.search_edit.setFocus)

    def toggle_now_search(self):
        self._now_search_open = not bool(getattr(self, "_now_search_open", False))
        if hasattr(self, "np_btn_search"):
            self.np_btn_search.set_mode("on" if self._now_search_open else "off")
        if self._now_search_open and (self.current_nav[0] if self.current_nav else "now") != "now":
            self.navigate("now")
        self._sync_playbar_visibility()
        if self._now_search_open:
            QTimer.singleShot(20, self.attached_search.search_input.setFocus)

    def _sync_playbar_visibility(self):
        is_now = (self.current_nav[0] if self.current_nav else "now") == "now"
        if is_now:
            self._pb_wrap.hide()
            self._overlay_container.show()
            self._overlay_container.raise_()
            self.np_card.show()
            show_qs = bool(getattr(self, "_now_search_open", False))
            self.attached_search.setVisible(show_qs)
            QTimer.singleShot(0, self._layout_overlay)
        else:
            self._pb_wrap.show()
            self._overlay_container.show()
            self._overlay_container.raise_()
            self.attached_search.setVisible(False)

    def _sync_pos_ui(self, pos: int):
        if int(pos) != getattr(self, "_stall_last_pos", -1):
            self._stall_last_pos = int(pos)
            self._stall_attempts = 0
            if hasattr(self, "_stall_timer") and self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
                src_s = self.player.source().toString()
                if src_s.startswith("http") or bool(getattr(self, "eq_active_file", "")):
                    self._stall_timer.start(2400)
        txt = self.fmt(pos)
        self.lbl_time_curr.setText(txt)
        self.slider_progress.sync_hardware_pos(pos)
        if hasattr(self, "np_lbl_curr"):
            self.np_lbl_curr.setText(txt)
            self.np_slider_progress.sync_hardware_pos(pos)
            dur = getattr(self, "_current_dur_ms", 0)
            if dur > 0:
                rem = max(0, dur - int(pos))
                self.np_lbl_total.setText(f"-{self.fmt(rem)}")
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.sync_pos(pos)
        self.stage.sync_to_timestamp(pos)
        cur_bpm = int(getattr(self.stage, "live_bpm", 0) or 0)
        if cur_bpm != getattr(self, "_shown_bpm", 0):
            self._update_audio_badge()
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            self.mpris_bridge.set_position_us(int(max(0, pos)) * 1000)

    def _sync_dur_ui(self, dur: int):
        self._current_dur_ms = max(0, int(dur))
        txt = self.fmt(dur)
        self.slider_progress.set_duration(dur)
        self.lbl_time_total.setText(txt)
        if hasattr(self, "np_slider_progress"):
            self.np_slider_progress.set_duration(dur)
            pos = self.player.position() if hasattr(self, "player") else 0
            rem = max(0, self._current_dur_ms - int(pos))
            self.np_lbl_total.setText(f"-{self.fmt(rem)}" if self._current_dur_ms > 0 else "0:00")
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            self.mpris_bridge.push_state(length_us=int(self._current_dur_ms) * 1000)

    def _on_live_audio_buffer(self, buf):
        stage = getattr(self, "stage", None)
        analyzer = getattr(self, "_live_analyzer", None)
        if stage is None or analyzer is None:
            return
        pos_fallback = float(self.player.position()) if hasattr(self, "player") else 0.0
        for frame_ms, bands_48, rms in analyzer.process(buf, pos_fallback):
            stage.push_live_spectrum(frame_ms, bands_48, rms)
        sr = int(getattr(analyzer, "last_sr", 0) or 0)
        if sr > 0 and sr != getattr(self, "_live_sr", 0):
            self._live_sr = sr
            self._update_audio_badge()

    def seek_to(self, pos: int):
        if hasattr(self, "stage"):
            self.stage.clear_live_spectrum()
        if getattr(self, "_live_analyzer", None) is not None:
            self._live_analyzer.reset()
        self.player.setPosition(pos)
        self._sync_pos_ui(pos)
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            self.mpris_bridge.emit_seeked(int(max(0, pos)) * 1000)

    def _reset_track_progress(self):
        self._current_dur_ms = 0
        self._live_sr = 0
        self._live_codec = ""
        self._current_cover_tint = None
        self._current_audio_tone = None
        self._live_tone_accum = []
        self._last_live_tone_ts = 0.0
        self._shown_bpm = 0
        self.stage.clear_live_spectrum(reset_bpm=True)
        if getattr(self, "_live_analyzer", None) is not None:
            self._live_analyzer.reset()
        self._update_audio_badge()
        self.stage.set_spectrum(None)
        self.stage.sync_to_timestamp(0)
        for sl in (self.slider_progress, getattr(self, "np_slider_progress", None)):
            if sl is not None:
                sl.target_pos_ms = 0.0
                sl.render_pos_ms = 0.0
                sl.update()
        self.lbl_time_curr.setText("0:00")
        self.lbl_time_total.setText("0:00")
        if hasattr(self, "np_lbl_curr"):
            self.np_lbl_curr.setText("0:00")
            self.np_lbl_total.setText("0:00")

    def _sync_volume_ui(self, v: int):
        v = max(0, min(100, int(v)))
        self.audio_output.setVolume(v / 100.0)
        self.vol_icon.set_volume_level(v)
        if hasattr(self, "np_vol_icon"):
            self.np_vol_icon.set_volume_level(v)
        for sl in (self.vol_slider, getattr(self, "np_vol_slider", None)):
            if sl is not None and sl.value() != v:
                sl.blockSignals(True)
                sl._val = v
                sl._ensure_timer()
                sl.blockSignals(False)
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            self.mpris_bridge.push_state(volume=float(v) / 100.0)

    def _sync_heart_ui(self, liked: bool, animate: bool = False):
        self.btn_heart.set_liked(liked, animate=animate)
        if hasattr(self, "np_btn_heart"):
            self.np_btn_heart.set_liked(liked, animate=animate)

    def _sync_heart_enabled(self, enabled: bool):
        self.btn_heart.setEnabled(enabled)
        if hasattr(self, "np_btn_heart"):
            self.np_btn_heart.setEnabled(enabled)

    def fetch_song_cover(self, source: str = "", image_url: str = ""):
        self.cover_token += 1
        token = self.cover_token
        w = CoverArtWorker(source, token, image_url=image_url)
        w.ready.connect(self._on_song_cover_ready)
        self._keep_worker(w)
        self.cover_worker = w
        w.start()

    def _on_song_cover_ready(self, img, token: int):
        if token != self.cover_token or img is None:
            return
        pm = QPixmap.fromImage(img)
        if not pm.isNull():
            self.set_now_cover(pm)

    def _lyrics_track_key(self) -> str:
        if self.current_filepath:
            return self.current_filepath
        sid = self.current_song_id()
        if sid:
            return f"server:{sid}"
        return getattr(self, "_stream_page_url", "") or getattr(self, "current_source", "") or self.current_title

    def set_lyrics_offset(self, offset_ms: int, persist: bool = True):
        offset_ms = max(-180000, min(180000, int(offset_ms)))
        self._lyrics_offset_ms = offset_ms
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.set_offset(offset_ms)
        if hasattr(self, "np_sync_pill"):
            self.np_sync_pill.setText("Sync" if offset_ms == 0 else f"{offset_ms / 1000.0:+.1f}s")
        if persist:
            set_lyrics_offset(self._lyrics_track_key(), offset_ms)

    def _nudge_lyrics_offset(self, delta_ms: int):
        cur = int(getattr(self, "_lyrics_offset_ms", 0))
        self.set_lyrics_offset(cur + int(delta_ms), persist=True)

    def _sync_lyric_line_to_now(self, line_ts_ms: int):
        pos = self.player.position() if hasattr(self, "player") else 0
        self.set_lyrics_offset(int(pos) - int(line_ts_ms), persist=True)
        self.toast(f"Lyrics synced ({self._lyrics_offset_ms / 1000.0:+.1f}s)", 1600)

    def _anchor_np_menu_pos(self, btn=None):
        """Return safe screen anchor point even when Now Playing pills are near bottom edge."""
        for cand in (btn, getattr(self, "np_btn_more", None), getattr(self, "np_util_pill", None)):
            if cand is not None and cand.isVisible():
                g = cand.mapToGlobal(QPoint(0, 0))
                scr = QApplication.screenAt(g) or QApplication.primaryScreen()
                if scr is not None and g.y() > scr.availableGeometry().center().y():
                    return cand.mapToGlobal(QPoint(0, -10))
                return cand.mapToGlobal(QPoint(0, cand.height() + 6))
        return QCursor.pos()

    def _populate_lyrics_sync_actions(self, menu):
        menu.addAction("Earlier (-5.0s)", lambda: self._nudge_lyrics_offset(-5000))
        menu.addAction("Earlier (-2.0s)", lambda: self._nudge_lyrics_offset(-2000))
        menu.addAction("Earlier (-0.5s)", lambda: self._nudge_lyrics_offset(-500))
        menu.addSeparator()
        menu.addAction("Later (+0.5s)", lambda: self._nudge_lyrics_offset(500))
        menu.addAction("Later (+2.0s)", lambda: self._nudge_lyrics_offset(2000))
        menu.addAction("Later (+5.0s)", lambda: self._nudge_lyrics_offset(5000))
        menu.addSeparator()
        menu.addAction("Reset offset (0.0s)", lambda: self.set_lyrics_offset(0, persist=True))
        menu.addSeparator()
        hint = menu.addAction("Tip: Right-click any lyric line to snap it to now")
        hint.setEnabled(False)

    def _populate_lyrics_source_actions(self, menu):
        menu.addAction("Search Online Lyrics…", self.open_lyrics_search_dialog)
        if self._lyrics_candidates:
            menu.addSeparator()
            for cand in self._lyrics_candidates[:8]:
                lbl = cand.get("label", "Lyrics")
                act = menu.addAction(lbl)
                act.setCheckable(True)
                act.setChecked(lbl == self._lyrics_active_label)
                act.triggered.connect(lambda _=False, c=cand: self._apply_lyrics_candidate(c, save_sidecar=True))

    def open_np_tools_menu(self):
        menu = LiquidGlassMenu(self)
        ai_sub = menu.addMenu("⚡ AI Audio Enhancement")
        self._populate_ai_actions(ai_sub)
        atmos_sub = menu.addMenu("🔊 Dolby Atmos Spatial")
        self._populate_atmos_actions(atmos_sub)
        vibe_sub = menu.addMenu("✨ Audio Vibe && Sleep Timer")
        self._populate_vibe_actions(vibe_sub)
        vibe_sub.addSeparator()
        sleep_sub = vibe_sub.addMenu("🌙 Sleep Timer")
        self._populate_sleep_actions(sleep_sub)
        menu.addSeparator()
        sync_sub = menu.addMenu("⏱ Lyrics Timing Offset")
        self._populate_lyrics_sync_actions(sync_sub)
        src_sub = menu.addMenu("♫ Lyrics Source && Search")
        self._populate_lyrics_source_actions(src_sub)
        menu.addSeparator()
        menu.addAction("🎙 Ask AI / Alexa Assistant  (Ctrl+Space)", self.open_assistant_dialog)
        menu.exec(self._anchor_np_menu_pos(getattr(self, "np_btn_more", None)))

    def open_lyrics_sync_menu(self):
        menu = LiquidGlassMenu(self)
        self._populate_lyrics_sync_actions(menu)
        menu.exec(self._anchor_np_menu_pos(getattr(self, "np_sync_pill", None)))

    def fetch_lyrics_for_track(self, title: str, artist: str = "", source: str = "", duration_ms: int = 0,
                               source_label: str = "", raw_title: str = "", page_url: str = ""):
        if source_label:
            self.current_source_name = source_label
        self._lyrics_candidates = []
        self._lyrics_active_label = ""
        saved_off = get_lyrics_offset(self._lyrics_track_key())
        self.set_lyrics_offset(saved_off, persist=False)
        self.lyrics_token += 1
        tok = self.lyrics_token
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.set_loading(title)
        w = LyricsWorker(title, artist, source_uri=source, duration_ms=duration_ms,
                         token=tok, raw_title=raw_title or title, page_url=page_url)
        w.ready.connect(self._on_lyrics_ready)
        self._keep_worker(w)
        self.lyrics_worker = w
        w.start()

    def _on_lyrics_ready(self, token: int, synced, plain: str, _via: str, candidates: list = None):
        if token != self.lyrics_token or not hasattr(self, "lyrics_panel"):
            return
        self._lyrics_candidates = list(candidates or [])
        if self._lyrics_candidates:
            self._lyrics_active_label = self._lyrics_candidates[0].get("label", "")
        reason = "No lyrics found — Synced Visualizer Active" if _via == "__FUNK_NO_LYRICS__" else ""
        self.lyrics_panel.set_lyrics(synced, plain, empty_reason=reason)
        if hasattr(self, "player"):
            self.lyrics_panel.sync_pos(self.player.position())
        self._maybe_auto_silence_offset()

    def _maybe_auto_silence_offset(self):
        """For Lyric/Music Videos with leading silence before the audio wave, auto-align studio LRC offset."""
        if getattr(self, "_lyrics_offset_ms", 0) != 0:
            return
        if not self._lyrics_candidates or self.current_spectrum is None or not getattr(self.lyrics_panel, "synced", None):
            return
        cand_dur = int(self._lyrics_candidates[0].get("duration_s") or 0)
        file_dur_ms = int(getattr(self, "_current_dur_ms", 0) or (len(self.current_spectrum) * 40))
        if cand_dur <= 0 or file_dur_ms <= (cand_dur + 2) * 1000:
            return
        spec = self.current_spectrum
        # Find first frame (40ms step) where music energy rises clearly above intro silence
        energies = np.mean(spec, axis=1)
        onset_idx = 0
        for i, e in enumerate(energies[:750]):  # up to 30s
            if e >= 0.055:
                onset_idx = i
                break
        silence_ms = onset_idx * 40
        if silence_ms >= 1500:
            diff_ms = file_dur_ms - cand_dur * 1000
            est_ms = min(silence_ms, diff_ms) if diff_ms > 0 else silence_ms
            if est_ms >= 1500:
                self.set_lyrics_offset(int(round(est_ms / 250.0) * 250), persist=False)

    def _apply_lyrics_candidate(self, cand: dict, save_sidecar: bool = True):
        if not cand or not hasattr(self, "lyrics_panel"):
            return
        self._lyrics_active_label = cand.get("label", "")
        if cand not in self._lyrics_candidates:
            self._lyrics_candidates.insert(0, cand)
        self.lyrics_panel.set_lyrics(cand.get("synced") or [], cand.get("plain") or "")
        if hasattr(self, "player"):
            self.lyrics_panel.sync_pos(self.player.position())
        if save_sidecar and self.current_filepath and os.path.exists(self.current_filepath):
            content = (cand.get("raw_lrc") or cand.get("plain") or "").strip()
            if content:
                try:
                    lrc_path = os.path.splitext(self.current_filepath)[0] + ".lrc"
                    Path(lrc_path).write_text(content, encoding="utf-8")
                except Exception:
                    pass

    def open_lyrics_search_dialog(self):
        dlg = LyricsSearchDialog(self, title=self.current_title if self.current_title != "No track loaded" else "",
                                 artist=self.current_sub or "", candidates=self._lyrics_candidates)
        dlg.picked.connect(lambda c: self._apply_lyrics_candidate(c, save_sidecar=True))
        dlg.exec()

    def open_lyrics_menu(self):
        menu = LiquidGlassMenu(self)
        self._populate_lyrics_source_actions(menu)
        menu.exec(self._anchor_np_menu_pos(getattr(self, "np_source_pill", None)))

    def toggle_sidebar(self):
        self.sidebar_container.toggle()

    def _sync_layout_checkbox(self, key, value):
        dlg = getattr(self, "_customize", None)
        cb = getattr(dlg, "layout_checks", {}).get(key) if dlg is not None else None
        if cb is not None:
            cb.blockSignals(True)
            cb.setChecked(bool(value))
            cb.blockSignals(False)

    def on_sidebar_opened_changed(self, opened):
        SETTINGS["show_sidebar"] = bool(opened)         # dragging / animating can never leave this stale
        save_settings()
        self._sync_layout_checkbox("show_sidebar", opened)

    def on_queue_opened_changed(self, opened):
        SETTINGS["show_queue"] = bool(opened)
        save_settings()
        for btn in (getattr(self, "btn_queue_toggle", None), getattr(self, "np_btn_queue", None)):
            if btn is not None:
                btn.set_lit(bool(opened))
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.set_queue_open(bool(opened))
        self._sync_layout_checkbox("show_queue", opened)

    def tick_glass(self):
        now = time.monotonic()
        dt = max(0.01, min(0.15, now - getattr(self, "_glass_last", now)))
        self._glass_last = now
        if self.isVisible() and not self.isMinimized() and SETTINGS.get("glass_fx", "full") != "off":
            self.backdrop.advance_phase(dt)

    def update_library_list_style(self):
        if not hasattr(self, "track_list"):
            return
        self.track_list.viewport().update()
        if hasattr(self, "lib_search_frame"):
            self.lib_search_frame.update()
        if hasattr(self, "_lib_search_icon"):
            self._lib_search_icon.is_dark = self.is_dark_mode
            self._lib_search_icon.update()
        if hasattr(self, "filter_input"):
            tok = m3_tokens(self.is_dark_mode)
            fg = tok["on_surface"].name()
            self.filter_input.setStyleSheet(
                f"QLineEdit {{ background: transparent; border: none; border-radius: 0px; "
                f"padding: 2px 2px; color: {fg}; font-size: 9.2pt; font-weight: 800; }}"
                f"QLineEdit:focus {{ background: transparent; border: none; }}"
            )

    def update_main_stylesheet(self):
        fam = FONT_FAMILY
        tok = m3_tokens(self.is_dark_mode)
        surf = tok["surface"].name()
        sc = tok["surface_container"].name()
        sch = tok["surface_container_high"].name()
        schi = tok["surface_container_highest"].name()
        prim = tok["primary"].name()
        on_prim = tok["on_primary"].name()
        fg = tok["on_surface"].name()
        sub = tok["on_surface_variant"].name()
        bd = tok["outline_variant"].name()
        self.setStyleSheet(f"""
            QMainWindow {{ background-color: {surf}; }}
            QWidget#rootCanvas {{ background-color: {surf}; }}
            QWidget {{ color: {fg}; font-family: '{fam}', 'Google Sans', 'Roboto Flex', 'Plus Jakarta Sans', sans-serif; font-weight: 700; }}
            QDialog {{ background-color: {surf}; border-radius: 26px; border: 1.0px solid {bd}; }}
            QLineEdit {{ background: {sch}; border: 1.0px solid {bd}; border-radius: 16px; padding: 6px 14px; min-height: 20px; color: {fg}; font-weight: 700; }}
            QLineEdit:focus {{ border: 1.5px solid {prim}; background: {schi}; }}
            QPushButton {{ background: {sch}; border: 1.0px solid {bd}; border-radius: 16px; padding: 6px 15px; min-height: 20px; color: {fg}; font-weight: 800; }}
            QPushButton:hover {{ background: {schi}; border: 1.0px solid {prim}; }}
            QPushButton:disabled {{ color: {sub}; }}
            QMenu {{ background: {sch}; border: 1.0px solid {bd}; border-radius: 20px; padding: 8px; font-weight: 700; color: {fg}; }}
            QMenu::item {{ padding: 8px 22px; border-radius: 14px; font-weight: 700; color: {fg}; }}
            QMenu::item:selected {{ background: {prim}; color: {on_prim}; }}
            QMenu::separator {{ height: 1px; background: {bd}; margin: 5px 8px; }}
            QTabWidget::pane {{ border: 1.0px solid {bd}; border-radius: 20px; top: -1px; }}
            QTabBar::tab {{ background: {sch}; border: 1.0px solid {bd}; padding: 7px 16px; border-top-left-radius: 14px; border-top-right-radius: 14px; margin-right: 3px; font-weight: 800; color: {sub}; }}
            QTabBar::tab:selected {{ background: {prim}; color: {on_prim}; border-color: {prim}; }}
            QComboBox, QFontComboBox {{ background: {sch}; color: {fg}; border: 1.0px solid {bd}; border-radius: 15px; padding: 5px 14px; min-height: 22px; font-weight: 700; }}
            QComboBox::drop-down, QFontComboBox::drop-down {{ border: none; background: transparent; width: 22px; padding-right: 6px; }}
            QComboBox QAbstractItemView {{ background: {sch}; color: {fg}; selection-background-color: {prim}; selection-color: {on_prim}; border: 1.0px solid {bd}; border-radius: 16px; font-weight: 700; }}
            QCheckBox {{ spacing: 8px; font-weight: 700; }}
            QListWidget {{ background: {sc}; border: none; border-radius: 20px; font-weight: 700; }}
            QSlider::groove:horizontal {{ height: 6px; background: {schi}; border-radius: 3px; }}
            QSlider::sub-page:horizontal {{ background: {prim}; border-radius: 3px; }}
            QSlider::handle:horizontal {{ background: {prim}; border: none; width: 6px; height: 16px; margin: -5px 0; border-radius: 3px; }}
            QSlider::groove:vertical {{ width: 6px; background: {schi}; border-radius: 3px; }}
            QSlider::handle:vertical {{ background: {prim}; border: none; width: 16px; height: 6px; margin: 0 -5px; border-radius: 3px; }}
            {m3_scrollbar_qss(self.is_dark_mode)}
        """)

    def toggle_theme(self):
        self.set_dark_mode(not self.is_dark_mode)

    def set_dark_mode(self, dark: bool):
        self.is_dark_mode = bool(dark)
        SETTINGS["dark"] = self.is_dark_mode
        save_settings()
        cur_tint = getattr(self.stage, "tint", None) if (self.current_title and self.current_title != "No track loaded") else None
        apply_global_style_settings(cur_tint if SETTINGS.get("dynamic_color", True) else None)
        _DOT_CURSORS.clear()
        _DOT_CURSOR_PM.clear()
        self.update_dot_cursor(force=True)
        self.restyle_all()

    def restyle_all(self):
        """Re-apply theme, accent color and font everywhere."""
        self.is_dark_mode = bool(SETTINGS.get("dark", True))
        self.update_main_stylesheet()
        for frame in (self.rail_panel, self.nav_panel, self.sidebar, self.main_panel, self.playbar, self.queue_frame, self.np_card, self.np_playbar):
            frame.is_dark = self.is_dark_mode
            frame.update()
        if hasattr(self, "_rail_sep"):
            self._rail_sep.setStyleSheet(
                f"background: {m3_tokens(self.is_dark_mode)['outline_variant'].name()}; margin: 0 14px;"
            )
        self.lyrics_panel.is_dark = self.is_dark_mode
        self.lyrics_panel.update()
        self.np_sync_pill.update()
        if hasattr(self, "np_vibe_pill"):
            self.np_vibe_pill.update()
        self.np_source_pill.update()
        self.update_server_button()
        self.np_util_pill.update()
        if hasattr(self, "np_right_util_pill"):
            self.np_right_util_pill.update()
        tok_np = m3_tokens(self.is_dark_mode)
        if hasattr(self, "np_title_lbl"):
            self.np_title_lbl.setStyleSheet(
                f"font-size: 17pt; font-weight: 900; letter-spacing: -0.5px; color: {tok_np['on_surface'].name()}; background: transparent;"
            )
        if hasattr(self, "np_artist_lbl"):
            art_col = tok_np["primary_ink"].name() if _SONG_SYNC_ACCENT is not None else tok_np["on_surface_variant"].name()
            self.np_artist_lbl.setStyleSheet(
                f"font-size: 10.8pt; font-weight: 800; color: {art_col}; background: transparent;"
            )
        tm_hex = tok_np["on_surface_variant"].name()
        for _tl, _sz in ((getattr(self, "np_lbl_curr", None), 8.4),
                         (getattr(self, "np_lbl_total", None), 8.4),
                         (getattr(self, "lbl_time_curr", None), 8.6),
                         (getattr(self, "lbl_time_total", None), 8.6)):
            if _tl is not None:
                _tl.setStyleSheet(
                    f"color: {tm_hex}; font-size: {_sz}pt; font-weight: 800; background: transparent;"
                )
        self.attached_search.is_dark = self.is_dark_mode
        self.attached_search.outer_frame.is_dark = self.is_dark_mode
        self.attached_search.outer_frame.update()
        self.attached_search.update_style()
        self.stage.is_dark = self.is_dark_mode
        self.backdrop.is_dark = self.is_dark_mode
        self.update_library_list_style()
        self.style_nav()
        for w in (self.page_home, self.page_detail, self.page_prompt, self.page_albums,
                  self.page_artists, self.page_playlists, self.page_detail.table, self.page_home.hero_banner):
            if w is not None and hasattr(w, "restyle"):
                w.restyle()
        self.refresh_cover_label()
        self.lib_chips.restyle()
        self.refresh_queue_view()
        self.logo_label.update()
        if hasattr(self, "np_audio_badge"):
            self._style_audio_badge()
        self._style_ai_pill()
        for wdg in (self.btn_play, self.btn_prev, self.btn_next,
                    self.slider_progress, self.vol_icon, self.vol_slider, self.sidebar_handle, self.btn_gear,
                    getattr(self, "btn_account", None), getattr(self, "btn_back", None), self.stage, self.backdrop,
                    self.btn_shuffle, self.btn_repeat, self.btn_heart, self.btn_queue_toggle,
                    self.np_btn_play, self.np_btn_prev, self.np_btn_next, self.np_slider_progress,
                    self.np_vol_icon, self.np_vol_slider, self.np_btn_shuffle, self.np_btn_repeat,
                    self.np_btn_search, self.np_btn_heart, self.np_btn_queue, getattr(self, "np_btn_more", None),
                    getattr(self, "np_atmos_btn", None), getattr(self, "np_ai_pill", None), getattr(self, "np_assistant_pill", None),
                    self.nav.viewport(), self.library_list.viewport(), self.track_list.viewport(), self.page_home.tiles):
            if wdg is not None:
                wdg.update()
        self.set_display_title(self.current_title, self.current_sub)
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible():
            dlg.restyle()

    def sync_app_accent(self, tint_color=None):
        """Sync app-wide accent color and Liquid Glass mouse cursor to the active song tint."""
        prev_state = (ACCENT.rgb(), _SONG_SYNC_ACCENT is not None)
        apply_global_style_settings(tint_color if SETTINGS.get("dynamic_color", True) else None)
        cur_state = (ACCENT.rgb(), _SONG_SYNC_ACCENT is not None)
        if cur_state != prev_state:
            _DOT_CURSORS.clear()
            _DOT_CURSOR_PM.clear()
            self.update_dot_cursor(force=True)
            self.restyle_all()

    def apply_appearance(self):
        cur_tint = getattr(self.stage, "tint", None) if (self.current_title and self.current_title != "No track loaded") else None
        apply_global_style_settings(cur_tint if SETTINGS.get("dynamic_color", True) else None)
        _DOT_CURSORS.clear()
        _DOT_CURSOR_PM.clear()
        self.update_dot_cursor(force=True)
        self.restyle_all()
        self.apply_visualizer_settings()

    def apply_visualizer_settings(self):
        self.stage.viz_style = SETTINGS["viz_style"]
        self.stage.viz_color = SETTINGS["viz_color"]
        self.stage.viz_gain = float(SETTINGS["viz_gain"])
        self.stage.update()

    def apply_layout_settings(self):
        s = SETTINGS
        is_now = (self.current_nav[0] if getattr(self, "current_nav", None) else "now") == "now"
        self.attached_search.setVisible(bool(getattr(self, "_now_search_open", False)) and is_now)
        self.stage.has_search = self.attached_search.isVisible()
        self.stage.show_cover = bool(s["show_center_cover"])
        self.stage.show_bars = bool(s["show_visualizer"])
        self.left_zone.setVisible(bool(s["show_title"]))
        self.vol_widget.setVisible(bool(s["show_volume"]))
        self.prog_widget.setVisible(bool(s["show_progress"]))
        if hasattr(self, "np_card"):
            self.np_cover_label.setVisible(bool(s["show_center_cover"]))
            self.np_title_box.setVisible(bool(s["show_title"]))
            self.np_prog_widget.setVisible(bool(s["show_progress"]))
            self.np_vol_icon.setVisible(bool(s["show_volume"]))
            self.np_vol_slider.setVisible(bool(s["show_volume"]))
            self._layout_overlay()
        if hasattr(self, "page_home") and hasattr(self.page_home, "toolbar_card"):
            self.page_home.toolbar_card.setVisible(bool(s["show_search"]))
        animate = self.isVisible()               # at start-up the panels snap into place instead of animating
        self.queue_panel.set_open(bool(s["show_queue"]), animate)
        for btn in (self.btn_queue_toggle, getattr(self, "np_btn_queue", None)):
            if btn is not None:
                btn.set_lit(self.queue_panel.is_open())
        self.sidebar_container.set_open(bool(s["show_sidebar"]), animate)
        self.backdrop.is_dark = self.is_dark_mode
        self.backdrop.update()
        self.stage.update()

    def apply_backdrop_animation(self):
        # Strictly cached static backdrop between track changes -> zero full-window compositing lag at 120 Hz
        self.glass_timer.stop()
        self.backdrop._cache_key = None
        self.backdrop.update()

    def apply_everything(self):
        cur_tint = self._resolve_song_tint() if (self.current_title and self.current_title != "No track loaded") else None
        apply_global_style_settings(cur_tint if SETTINGS.get("dynamic_color", True) else None)
        self.is_dark_mode = bool(SETTINGS["dark"])
        self.restyle_all()
        self.apply_visualizer_settings()
        self.apply_layout_settings()
        self.apply_backdrop_animation()
        self.request_eq_apply(100)

    def open_customize(self, _checked=False, section: str = ""):
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible():
            dlg.refresh_account_panel()
            if isinstance(section, str) and section:
                dlg.select_section(section)
            dlg.raise_()
            dlg.activateWindow()
            return
        sec = section if isinstance(section, str) else ""
        self._customize = CustomizeDialog(self, section=sec)
        self._customize.show()

    def show_stage_menu(self, global_pos):
        menu = LiquidGlassMenu(self)
        menu.addAction("🎨 Customize…   Ctrl+,", self.open_customize)
        menu.addAction("⬇ Check for Updates…", self.open_update_dialog)
        sub = menu.addMenu("Visualizer style")
        for label, key in CustomizeDialog.VIZ_STYLES:
            act = sub.addAction(label)
            act.setCheckable(True)
            act.setChecked(SETTINGS["viz_style"] == key)
            act.triggered.connect(lambda _=False, k=key: self.quick_viz_style(k))
        vibe_menu = menu.addMenu("✨ Vibe & speed")
        self._populate_vibe_actions(vibe_menu)
        atmos_menu = menu.addMenu("◎ Dolby Atmos")
        self._populate_atmos_actions(atmos_menu)
        ai_menu = menu.addMenu("⚡ AI Audio Enhance")
        self._populate_ai_actions(ai_menu)
        sleep_menu = menu.addMenu("🌙 Sleep timer")
        self._populate_sleep_actions(sleep_menu)
        menu.addAction("Toggle dark / light   Ctrl+T", self.toggle_theme)
        menu.exec(global_pos)

    def _copy_lyric_line(self, line_text: str):
        line = str(line_text or "").strip()
        if not line:
            return
        title = (self.current_title or "").strip()
        sub = (self.current_sub or "").strip()
        if title and title != "No track loaded":
            attr = f"— {title}" + (f", {sub}" if sub else "")
            payload = f'"{line}"\n{attr}'
        else:
            payload = line
        QApplication.clipboard().setText(payload)
        self.toast("Copied lyric line to clipboard", 1800)

    def _update_vibe_pill(self):
        pill = getattr(self, "np_vibe_pill", None)
        if pill is None:
            return
        bits = []
        spd = float(getattr(self, "_vibe_speed", 1.0) or 1.0)
        if abs(spd - 1.0) > 0.01:
            icon = "🌙" if spd < 1.0 else "⚡"
            bits.append(f"{icon} {spd:.2f}×".rstrip("0").rstrip(".") if spd != 0.85 else "🌙 0.85×")
            if getattr(self, "_vibe_reverb", False):
                bits[-1] += " + Verb"
        elif getattr(self, "_vibe_reverb", False):
            bits.append("✨ Reverb")
        mode = getattr(self, "_sleep_mode", "off")
        if mode == "track":
            bits.append("🌙 End")
        elif mode == "minutes":
            rem_s = max(0.0, self._sleep_deadline - time.monotonic())
            rem_m = max(1, int(math.ceil(rem_s / 60.0)))
            bits.append(f"🌙 {rem_m}m")
        txt = ("  ".join(bits) + " ▾") if bits else "✨ Vibe ▾"
        if pill.text() != txt:
            pill.setText(txt)
            self.set_display_title(self.current_title, self.current_sub)

    def set_vibe_mode(self, speed: float = 1.0, reverb: bool = False, eq_preset: str = None, label: str = None):
        speed = max(0.5, min(1.5, float(speed)))
        reverb = bool(reverb)
        prev_reverb = bool(getattr(self, "_vibe_reverb", False))
        self._vibe_speed = speed
        self._vibe_reverb = reverb
        if hasattr(self, "player"):
            try:
                self.player.setPlaybackRate(speed)
            except Exception:
                pass
        if hasattr(self, "stage"):
            self.stage._onset_times.clear()
            self.stage._last_onset_ts = 0.0
        eq_changed = False
        if eq_preset and eq_preset in EQ_PRESETS:
            if eq_preset == "Flat" and not reverb:
                SETTINGS["eq_gains"] = list(EQ_PRESETS["Flat"])
                SETTINGS["eq_preset"] = "Flat"
                SETTINGS["eq_on"] = False
            else:
                SETTINGS["eq_gains"] = list(EQ_PRESETS[eq_preset])
                SETTINGS["eq_preset"] = eq_preset
                SETTINGS["eq_on"] = True
            save_settings()
            eq_changed = True
            dlg = getattr(self, "_customize", None)
            if dlg is not None:
                try:
                    dlg._sync_sliders()
                    dlg.combo_preset.blockSignals(True)
                    dlg.combo_preset.setCurrentText(SETTINGS["eq_preset"])
                    dlg.combo_preset.blockSignals(False)
                    dlg.cb_eq.setChecked(SETTINGS["eq_on"])
                except Exception:
                    pass
        self._update_vibe_pill()
        if eq_changed or reverb != prev_reverb:
            self.request_eq_apply(40)
        if label:
            self.toast(f"Vibe: {label}", 1800)

    def _populate_vibe_actions(self, menu):
        spd = float(getattr(self, "_vibe_speed", 1.0) or 1.0)
        rvb = bool(getattr(self, "_vibe_reverb", False))
        eq_on = bool(SETTINGS.get("eq_on", False))
        preset = SETTINGS.get("eq_preset", "Flat")

        presets = [
            ("Normal (1.00×)", 1.0, False, "Flat", abs(spd - 1.0) < 0.01 and not rvb and not eq_on),
            ("🌙 Slowed Mood (0.85×, Instant)", 0.85, False, None, abs(spd - 0.85) < 0.02 and not rvb),
            ("🌊 Slowed + Reverb (0.85× + Hall)", 0.85, True, "Late Night", abs(spd - 0.85) < 0.02 and rvb),
            ("⚡ Sped Up / Nightcore (1.16×, Instant)", 1.16, False, None, abs(spd - 1.16) < 0.02 and not rvb),
            ("🔥 Deep Phonk / 808 Bass", 1.0, False, "Phonk / 808", abs(spd - 1.0) < 0.01 and eq_on and preset == "Phonk / 808"),
            ("🎤 Studio Vocal Focus", 1.0, False, "Vocal", abs(spd - 1.0) < 0.01 and eq_on and preset == "Vocal"),
        ]
        for lbl, sp, rv, eqp, chk in presets:
            act = menu.addAction(lbl)
            act.setCheckable(True)
            act.setChecked(chk)
            act.triggered.connect(lambda _=False, s=sp, r=rv, e=eqp, l=lbl: self.set_vibe_mode(s, r, e, l))

    def _populate_sleep_actions(self, menu):
        mode = getattr(self, "_sleep_mode", "off")
        for mins in (15, 30, 45, 60):
            act = menu.addAction(f"{mins} minutes")
            act.triggered.connect(lambda _=False, m=mins: self.set_sleep_timer("minutes", m))
        act_tr = menu.addAction("End of current track")
        act_tr.setCheckable(True)
        act_tr.setChecked(mode == "track")
        act_tr.triggered.connect(lambda: self.set_sleep_timer("track"))
        if mode != "off":
            menu.addSeparator()
            menu.addAction("Turn off sleep timer", lambda: self.set_sleep_timer("off"))

    def open_vibe_menu(self):
        menu = LiquidGlassMenu(self)
        self._populate_vibe_actions(menu)
        menu.addSeparator()
        atmos_sub = menu.addMenu("Dolby Atmos Spatial")
        self._populate_atmos_actions(atmos_sub)
        sub = menu.addMenu("🌙 Sleep timer")
        self._populate_sleep_actions(sub)
        menu.exec(self._anchor_np_menu_pos(getattr(self, "np_vibe_pill", None)))

    # ------------------------- Adaptive AI Audio Mastering -------------------------
    def _ai_cfg(self) -> dict:
        return {
            "on": bool(SETTINGS.get("ai_enhance", False)),
            "profile": SETTINGS.get("ai_profile", "studio"),
            "strength": float(SETTINGS.get("ai_strength", 0.72)),
        }

    def _style_ai_pill(self):
        pill = getattr(self, "np_ai_pill", None)
        if pill is None:
            return
        on = bool(SETTINGS.get("ai_enhance", False))
        prof = SETTINGS.get("ai_profile", "studio")
        short = {"studio": "Studio", "vocal": "Vocal", "bass": "Bass", "hires": "Hi-Res"}.get(prof, "Studio")
        txt = f"⚡ AI: {short} ▾" if on else "⚡ AI Enhance ▾"
        pill.setText(txt)
        if hasattr(pill, "set_variant"):
            pill.set_variant("accent" if on else "pill")
        pill.update()

    def set_ai_enhance_enabled(self, enabled: bool, announce: bool = True):
        SETTINGS["ai_enhance"] = bool(enabled)
        save_settings()
        self._style_ai_pill()
        self._update_audio_badge()
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible() and hasattr(dlg, "sw_ai_enh"):
            dlg.sw_ai_enh.blockSignals(True)
            dlg.sw_ai_enh.setChecked(bool(enabled))
            dlg.sw_ai_enh.blockSignals(False)
            dlg._sync_ai_labels()
        self.request_eq_apply(80)
        if announce:
            pname = next((t for k, t, _ in AI_ENHANCE_PROFILES if k == SETTINGS.get("ai_profile", "studio")), "AI Studio Master")
            self.toast(f"{pname} active" if enabled else "AI Audio Enhancement off", 1800)

    def set_ai_enhance_profile(self, profile_key: str):
        SETTINGS["ai_profile"] = profile_key
        SETTINGS["ai_enhance"] = True
        save_settings()
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible() and hasattr(dlg, "combo_ai_profile"):
            idx = dlg.combo_ai_profile.findData(profile_key)
            if idx >= 0:
                dlg.combo_ai_profile.blockSignals(True)
                dlg.combo_ai_profile.setCurrentIndex(idx)
                dlg.combo_ai_profile.blockSignals(False)
        self.set_ai_enhance_enabled(True, announce=True)

    def _populate_ai_actions(self, menu):
        on = bool(SETTINGS.get("ai_enhance", False))
        prof = SETTINGS.get("ai_profile", "studio")
        tog = menu.addAction("Enable AI Audio Enhancement")
        tog.setCheckable(True)
        tog.setChecked(on)
        tog.triggered.connect(lambda c: self.set_ai_enhance_enabled(bool(c), announce=True))
        menu.addSeparator()
        for key, title, _desc in AI_ENHANCE_PROFILES:
            act = menu.addAction(title)
            act.setCheckable(True)
            act.setChecked(on and prof == key)
            act.triggered.connect(lambda _=False, k=key: self.set_ai_enhance_profile(k))
        menu.addSeparator()
        menu.addAction("AI Mastering Tuning…", lambda: self.open_customize(section="ai"))

    def open_ai_enhance_menu(self):
        menu = LiquidGlassMenu(self)
        self._populate_ai_actions(menu)
        menu.exec(self._anchor_np_menu_pos(getattr(self, "np_ai_pill", None)))

    # ------------------------- Dolby Atmos Spatial Audio -------------------------
    def _atmos_cfg(self) -> dict:
        return {
            "on": bool(SETTINGS.get("atmos_on", False)),
            "profile": SETTINGS.get("atmos_profile", "music"),
            "width": float(SETTINGS.get("atmos_width", 1.35)),
            "elevation": float(SETTINGS.get("atmos_elevation", 0.60)),
            "bass": bool(SETTINGS.get("atmos_bass", True)),
        }

    def _style_audio_badge(self):
        dark = bool(getattr(self, "is_dark_mode", True))
        atmos_on = bool(SETTINGS.get("atmos_on", False))
        badge = getattr(self, "np_audio_badge", None)
        if badge is not None:
            tok = m3_tokens(dark)
            badge.setStyleSheet(
                f"font-size: 6.9pt; font-weight: 800; letter-spacing: 0.15px; color: {tok['on_surface'].name()}; "
                f"background: {tok['surface_container_high'].name()}; "
                f"border: none; border-radius: 10px; padding: 2px 8px;"
            )
        abtn = getattr(self, "np_atmos_btn", None)
        if abtn is not None:
            prof = SETTINGS.get("atmos_profile", "music")
            short_map = {"music": "SPATIAL", "headphone": "BINAURAL", "cinema": "CINEMA", "live": "CONCERT"}
            lbl = f"DOLBY ATMOS  {short_map.get(prof, 'SPATIAL')}" if atmos_on else "Dolby Atmos"
            if hasattr(abtn, "set_atmos_state"):
                abtn.set_atmos_state(atmos_on, lbl)
            else:
                abtn.setText(lbl)

    def set_atmos_enabled(self, enabled: bool, announce: bool = True):
        SETTINGS["atmos_on"] = bool(enabled)
        save_settings()
        self._style_audio_badge()
        self._style_ai_pill()
        self._update_audio_badge()
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible() and hasattr(dlg, "sw_atmos"):
            dlg.sw_atmos.blockSignals(True)
            dlg.sw_atmos.setChecked(bool(enabled))
            dlg.sw_atmos.blockSignals(False)
            dlg._sync_atmos_labels()
        self.request_eq_apply(80)
        if announce:
            pname = next((t for k, t, _ in ATMOS_PROFILES if k == SETTINGS.get("atmos_profile", "music")), "Music Spatial 3D")
            self.toast(f"Dolby Atmos {pname} active" if enabled else "Dolby Atmos off", 1800)

    def set_atmos_profile(self, profile_key: str):
        SETTINGS["atmos_profile"] = profile_key
        SETTINGS["atmos_on"] = True
        save_settings()
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible() and hasattr(dlg, "combo_atmos_profile"):
            idx = dlg.combo_atmos_profile.findData(profile_key)
            if idx >= 0:
                dlg.combo_atmos_profile.blockSignals(True)
                dlg.combo_atmos_profile.setCurrentIndex(idx)
                dlg.combo_atmos_profile.blockSignals(False)
        self.set_atmos_enabled(True, announce=True)

    def _populate_atmos_actions(self, menu):
        on = bool(SETTINGS.get("atmos_on", False))
        prof = SETTINGS.get("atmos_profile", "music")
        tog = menu.addAction("Enable Dolby Atmos Spatial")
        tog.setCheckable(True)
        tog.setChecked(on)
        tog.triggered.connect(lambda c: self.set_atmos_enabled(bool(c), announce=True))
        menu.addSeparator()
        for key, title, _desc in ATMOS_PROFILES:
            act = menu.addAction(title)
            act.setCheckable(True)
            act.setChecked(on and prof == key)
            act.triggered.connect(lambda _=False, k=key: self.set_atmos_profile(k))
        menu.addSeparator()
        menu.addAction("Spatial Tuning…", lambda: self.open_customize(section="atmos"))

    def open_atmos_menu(self):
        menu = LiquidGlassMenu(self)
        self._populate_atmos_actions(menu)
        btn = getattr(self, "np_atmos_btn", None)
        if btn is not None:
            menu.exec(btn.mapToGlobal(QPoint(0, btn.height() + 4)))
        else:
            menu.exec()

    def set_sleep_timer(self, mode: str, minutes: int = 0):
        self._cancel_sleep_volume_restore()
        if mode == "off" or (mode == "minutes" and minutes <= 0):
            self._sleep_mode = "off"
            self._sleep_deadline = 0.0
            self._sleep_timer.stop()
            self._update_vibe_pill()
            self.toast("Sleep timer off", 1500)
            return
        if mode == "track":
            self._sleep_mode = "track"
            self._sleep_deadline = 0.0
            self._sleep_timer.stop()
            self._update_vibe_pill()
            self.toast("Sleep timer: pausing after current track", 2000)
            return
        self._sleep_mode = "minutes"
        self._sleep_deadline = time.monotonic() + float(minutes) * 60.0
        self._sleep_pre_vol = self.vol_slider.value() if hasattr(self, "vol_slider") else 85
        if not self._sleep_timer.isActive():
            self._sleep_timer.start(500)
        self._update_vibe_pill()
        self.toast(f"Sleep timer set for {minutes} min", 1800)

    def _cancel_sleep_volume_restore(self):
        pre = getattr(self, "_sleep_pre_vol", None)
        if pre is not None and hasattr(self, "audio_output"):
            self.audio_output.setVolume(max(0, min(100, int(pre))) / 100.0)
        self._sleep_pre_vol = None

    def _sleep_tick(self):
        if getattr(self, "_sleep_mode", "off") != "minutes":
            self._sleep_timer.stop()
            return
        rem = self._sleep_deadline - time.monotonic()
        if rem <= 0.0:
            if hasattr(self, "player"):
                self.player.pause()
            self._sleep_timer.stop()
            self._sleep_mode = "off"
            self._cancel_sleep_volume_restore()
            self._update_vibe_pill()
            self.toast("Sleep timer finished — playback paused", 2600)
            return
        if rem <= 5.0 and hasattr(self, "audio_output"):
            pre = self._sleep_pre_vol if self._sleep_pre_vol is not None else (self.vol_slider.value() if hasattr(self, "vol_slider") else 85)
            self.audio_output.setVolume((max(0, min(100, int(pre))) / 100.0) * max(0.0, rem / 5.0))
        self._update_vibe_pill()

    def quick_viz_style(self, key: str):
        SETTINGS["viz_style"] = key
        save_settings()
        self.apply_visualizer_settings()

    # ------------------------- Equalizer -------------------------
    def init_equalizer(self):
        self.current_source = ""       # the original file path / stream URL of the playing song
        self.eq_active_file = ""       # processed WAV currently loaded in the player ("" = original)
        self.eq_status = ""
        self.eq_token = 0
        self.eq_worker = None
        self._eq_workers = []
        self._eq_swap = None           # [position_ms, was_playing, target_url_str, seen_loading] while swapping source
        self._swapping_ui = False
        self.eq_timer = QTimer(self)
        self.eq_timer.setSingleShot(True)
        self.eq_timer.timeout.connect(self.apply_equalizer)
        try:                            # leftovers from a previous run
            for f in EQ_CACHE_DIR.glob("eq_*.wav"):
                f.unlink()
        except Exception:
            pass

    def set_eq_status(self, text: str):
        self.eq_status = text
        dlg = getattr(self, "_customize", None)
        if dlg is not None:
            try:
                dlg.set_eq_status(text)
            except RuntimeError:
                pass

    def request_eq_apply(self, delay_ms: int = 700):
        self.eq_timer.start(delay_ms)     # debounce slider drags

    @staticmethod
    def _detect_audio_codec(source: str) -> str:
        s = str(source or "").strip()
        if not s:
            return ""
        low = s.split("?", 1)[0].lower()
        for ext, label in (
            (".flac", "FLAC"), (".wav", "WAV"), (".alac", "ALAC"),
            (".mp4", "AAC"), (".m4a", "AAC"), (".aac", "AAC"), (".opus", "OPUS"),
            (".ogg", "OGG"), (".mp3", "MP3"), (".webm", "WEB"),
        ):
            if low.endswith(ext):
                return label
        return "STREAM" if "://" in s else "AUDIO"

    def _update_audio_badge(self):
        badge = getattr(self, "np_audio_badge", None)
        if badge is None:
            return
        if not getattr(self, "current_source", "") or self.current_title in ("", "No track loaded"):
            self._shown_bpm = 0
            if self._last_audio_badge_txt:
                self._last_audio_badge_txt = ""
                badge.clear()
                badge.hide()
            return
        parts = []
        codec = getattr(self, "_live_codec", "")
        if codec:
            parts.append(codec)
        sr = int(getattr(self, "_live_sr", 0) or 0)
        if sr > 0:
            sr_khz = sr / 1000.0
            parts.append(f"{sr_khz:.1f} kHz" if abs(sr_khz - round(sr_khz)) > 0.05 else f"{int(round(sr_khz))} kHz")
        if SETTINGS.get("ai_enhance"):
            parts.append("AI MASTER")
        bpm = int(getattr(self.stage, "live_bpm", 0) or 0)
        self._shown_bpm = bpm
        if bpm > 0:
            parts.append(f"♩ {bpm} BPM")
        txt = "  |  ".join(parts)
        if txt != self._last_audio_badge_txt:
            self._last_audio_badge_txt = txt
            if txt:
                badge.setText(txt)
                badge.show()
            else:
                badge.clear()
                badge.hide()

    def on_new_source(self, source: str):
        """A new song just started playing from `source` (original file or stream URL)."""
        self.current_source = source
        self._current_audio_tone = None
        self._last_live_tone_ts = 0.0
        if hasattr(self, "_live_tone_accum"):
            self._live_tone_accum.clear()
        self._live_codec = self._detect_audio_codec(source)
        self._update_audio_badge()
        self.eq_active_file = ""
        self._eq_swap = None
        self.eq_token += 1
        if self.eq_worker and self.eq_worker.isRunning():
            self.eq_worker.stop()
        gains = [float(g) for g in SETTINGS["eq_gains"]]
        rvb = bool(getattr(self, "_vibe_reverb", False))
        spd = float(getattr(self, "_vibe_speed", 1.0) or 1.0)
        if hasattr(self, "player"):
            try:
                self.player.setPlaybackRate(spd)
            except Exception:
                pass
        if (SETTINGS["eq_on"] and any(abs(g) > 0.05 for g in gains)) or rvb or bool(SETTINGS.get("atmos_on", False)) or bool(SETTINGS.get("ai_enhance", False)):
            self.apply_equalizer()

    def apply_equalizer(self):
        if not self.current_source:
            return
        gains = [float(g) for g in SETTINGS["eq_gains"]]
        rvb = bool(getattr(self, "_vibe_reverb", False))
        atmos_cfg = self._atmos_cfg()
        ai_cfg = self._ai_cfg()
        eq_active = SETTINGS["eq_on"] and any(abs(g) > 0.05 for g in gains)
        atmos_on = bool(atmos_cfg.get("on", False))
        ai_on = bool(ai_cfg.get("on", False))
        active = eq_active or rvb or atmos_on or ai_on
        self.eq_token += 1
        token = self.eq_token
        if self.eq_worker and self.eq_worker.isRunning():
            self.eq_worker.stop()
        if not active:
            if self.eq_active_file:
                self.swap_source(self.current_source, "")       # back to the untouched original
            self.set_eq_status("Equalizer off" if not SETTINGS["eq_on"] else "Flat - nothing to apply")
            return
        labels = []
        if ai_on:
            labels.append("AI Mastering")
        if atmos_on:
            labels.append("Dolby Atmos Spatial")
        if eq_active:
            labels.append("EQ")
        self.set_eq_status("Applying " + " + ".join(labels or ["Audio DSP"]) + "…")
        worker = EqRenderWorker(self.current_source, gains, token, reverb=rvb, atmos_cfg=atmos_cfg, ai_cfg=ai_cfg)
        worker.done.connect(self.on_eq_rendered)
        self._eq_workers = [w for w in self._eq_workers if w.isRunning()] + [worker]
        self.eq_worker = worker
        worker.start()

    def on_eq_rendered(self, path: str, token: int):
        if token != self.eq_token:          # a newer request / song replaced this one
            if path:
                try:
                    os.remove(path)
                except Exception:
                    pass
            return
        if not path:
            self.set_eq_status("Audio DSP could not be applied (is ffmpeg installed?)")
            return
        self.swap_source(path, path)
        self.start_audio_analysis(path)
        parts = []
        if SETTINGS.get("ai_enhance"):
            parts.append("AI Audio Enhance")
        if SETTINGS.get("atmos_on"):
            parts.append("Dolby Atmos Spatial")
        if SETTINGS.get("eq_on"):
            parts.append("Equalizer")
        self.set_eq_status((" + ".join(parts) + " active") if parts else "Audio active")

    def swap_source(self, target: str, processed_file: str):
        """Load `target` into the player cleanly at the same position without Qt6 FFmpeg teardown stall."""
        pos = max(0, int(self.player.position()))
        was_playing = (
            self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState
            or bool(getattr(self, "_swapping_ui", False))
        )
        url = QUrl(target) if "://" in target else QUrl.fromLocalFile(target)
        self._swapping_ui = bool(was_playing)
        self._eq_swap = [pos, was_playing, url.toString(), False]
        self.eq_active_file = processed_file
        if hasattr(self, "stage"):
            self.stage.clear_live_spectrum()
        if getattr(self, "_live_analyzer", None) is not None:
            self._live_analyzer.reset()
        # Stopping first clears previous source teardown cleanly so LoadedMedia never fires prematurely
        self.player.stop()
        self.player.setSource(url)

    def cleanup_eq_cache(self):
        try:
            for f in EQ_CACHE_DIR.glob("eq_*.wav"):
                if str(f) != self.eq_active_file:
                    f.unlink()
        except Exception:
            pass

    # ===================== server browsing & built-in OxygenCloud =====================
    def init_server_state(self):
        self.cloud_server = None
        self._cloud_port = 0
        if HAS_CLOUD and oxygencloud_server is not None:
            try:
                self.cloud_server = oxygencloud_server.OxygenCloudServer("0.0.0.0", 8765)
                self._cloud_port = self.cloud_server.start()
            except Exception:
                self.cloud_server = None
                self._cloud_port = 0
        self.client = make_client(SETTINGS.get("server") or {})
        self.covers = CoverLoader()
        self._api_workers = []
        self.history = []
        self.current_nav = ("now", None)
        self._loaded = set()
        self._home_token = 0
        self._detail_token = 0
        self._search_token = 0
        self._albums_state = {"offset": 0, "done": False, "loading": False, "token": 0}
        self.queue = []
        self.queue_qid = 0
        self.queue_current = None
        self.playback_mode = "library"
        self.now_cover_pm = None
        self._lib_cache = {}
        self._lib_token = 0
        self._sb_compact = False
        self._stream_page_url = ""
        self._discover_list = []
        self._discover_row = -1

    def cloud_base_url(self) -> str:
        if getattr(self, "_cloud_port", 0):
            return f"http://127.0.0.1:{int(self._cloud_port)}"
        return ""

    # ---- real OxygenCloud account authentication & cloud sync ----
    def init_auth_state(self):
        self.auth_user = None
        self.auth_token = ""
        self.auth_stats = {}
        self.auth_avatar_pm = None
        self._auth_avatar_token = 0
        saved = SETTINGS.get("auth") or {}
        tok = saved.get("token") or ""
        if tok:
            self.auth_token = tok
            self.auth_user = saved.get("user") or None
            client = self.make_auth_client(url=saved.get("url") or "", token=tok)
            self.run_api(client.me, lambda res: self._on_startup_auth_ok(client, res), self._on_startup_auth_err)

    def default_auth_url(self) -> str:
        return self.cloud_base_url() or "local"

    def make_auth_client(self, url: str = "", token: str = "") -> AuthClient:
        saved = SETTINGS.get("auth") or {}
        u = url or saved.get("url") or self.default_auth_url()
        t = token or self.auth_token or saved.get("token") or ""
        return AuthClient(u, token=t, user=self.auth_user)

    def _on_startup_auth_ok(self, client: AuthClient, res: dict):
        if res.get("user"):
            self.set_auth_session(
                res["user"],
                token=self.auth_token,
                url=client.url,
                stats=res.get("stats"),
                announce="",
            )

    def _on_startup_auth_err(self, _msg: str):
        # Token expired or revoked server-side -> clean sign-out state without crash
        self.auth_user = None
        self.auth_token = ""
        self.auth_stats = {}
        self.auth_avatar_pm = None
        SETTINGS["auth"] = {}
        save_settings()
        self.refresh_account_ui()

    def set_auth_session(self, user: dict | None, token: str = "", url: str = "",
                         synced_settings: dict = None, stats: dict = None, announce: str = ""):
        self.auth_user = dict(user) if isinstance(user, dict) and user.get("username") else None
        self.auth_token = token if self.auth_user else ""
        if stats is not None:
            self.auth_stats = dict(stats)
        if self.auth_user and self.auth_token:
            SETTINGS["auth"] = {
                "url": url or self.default_auth_url(),
                "token": self.auth_token,
                "user": self.auth_user,
            }
        else:
            SETTINGS["auth"] = {}
            self.auth_avatar_pm = None
        save_settings()
        if self.auth_user and self.auth_user.get("has_avatar"):
            self._fetch_user_avatar(self.auth_user.get("id", ""), url or self.default_auth_url())
        else:
            self.auth_avatar_pm = None
        if isinstance(synced_settings, dict) and synced_settings:
            self._apply_cloud_synced_settings(synced_settings)
        self.refresh_account_ui()
        if announce:
            self.toast(announce)

    def _apply_cloud_synced_settings(self, synced: dict):
        changed = False
        for k in ("dark", "accent", "font", "glass_fx", "viz_style", "viz_color", "viz_gain",
                  "eq_on", "eq_preset", "eq_gains", "atmos_on", "atmos_profile", "atmos_width",
                  "atmos_elevation", "atmos_bass", "dynamic_color", "play_white", "dot_cursor", "dl_format"):
            if k in synced and k in DEFAULT_SETTINGS and type(synced[k]) == type(DEFAULT_SETTINGS[k]):
                if SETTINGS.get(k) != synced[k]:
                    SETTINGS[k] = synced[k]
                    changed = True
        if changed:
            save_settings()
            self.apply_everything()

    def _fetch_user_avatar(self, user_id: str, url: str = ""):
        self._auth_avatar_token += 1
        tok = self._auth_avatar_token
        client = self.make_auth_client(url=url)
        self.run_api(
            lambda: client.fetch_avatar_bytes(user_id),
            lambda data, t=tok: self._on_avatar_loaded(data, t),
            lambda _e: None,
        )

    def _on_avatar_loaded(self, data: bytes | None, tok: int):
        if tok != self._auth_avatar_token:
            return
        if data:
            pm = QPixmap()
            if pm.loadFromData(data):
                self.auth_avatar_pm = pm
                self.refresh_account_ui()

    def personalized_greeting(self) -> str:
        hour = time.localtime().tm_hour
        base = "Good morning" if hour < 12 else "Good afternoon" if hour < 18 else "Good evening"
        u = getattr(self, "auth_user", None)
        if u and u.get("username"):
            who = (u.get("display_name") or u["username"]).strip()
            if who:
                return f"{base}, {who.split()[0]}"
        return base

    def refresh_account_ui(self):
        u = getattr(self, "auth_user", None)
        pm = getattr(self, "auth_avatar_pm", None)
        if hasattr(self, "btn_account"):
            self.btn_account.set_user(u, pm)
        if hasattr(self, "page_home"):
            self.page_home.update_account_pill(u)
            self.page_home.greeting.setText(self.personalized_greeting())
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible():
            dlg.refresh_account_panel()

    def open_auth_dialog(self, mode: str = "login"):
        AuthDialog(self, mode=mode).exec()

    def open_account_or_settings(self):
        if self.auth_user and self.auth_token:
            self.open_customize(section="account")
        else:
            self.open_auth_dialog("login")

    def logout_account(self):
        tok = self.auth_token
        url = (SETTINGS.get("auth") or {}).get("url") or self.default_auth_url()
        self.set_auth_session(None, announce="Signed out of OxygenCloud")
        if tok:
            client = AuthClient(url, token=tok)
            self.run_api(client.logout, lambda _r: None, lambda _e: None)

    def sync_settings_to_cloud(self, silent: bool = False):
        if not (self.auth_user and self.auth_token):
            self.open_auth_dialog("login")
            return
        client = self.make_auth_client()
        snap = {k: v for k, v in SETTINGS.items() if k not in ("auth", "server", "bg_video_file")}
        self.run_api(
            lambda: client.update_profile(settings=snap),
            lambda _r: (None if silent else self.toast("Settings backed up to OxygenCloud")),
        )

    def restore_settings_from_cloud(self):
        if not (self.auth_user and self.auth_token):
            self.open_auth_dialog("login")
            return
        client = self.make_auth_client()
        self.run_api(
            client.me,
            lambda res: (
                self.set_auth_session(
                    res.get("user") or self.auth_user,
                    self.auth_token,
                    client.url,
                    synced_settings=(res.get("synced_settings") or {}),
                    stats=res.get("stats"),
                    announce="Settings restored from OxygenCloud" if res.get("synced_settings") else "No saved cloud backup yet",
                )
            ),
        )

    def play_discover_row(self, songs, row: int):
        """Play online/offline song slice through the unified queue so Next/Prev & Queue Drawer stay in sync."""
        self.play_songs(songs, row)

    def run_api(self, fn, on_ok, on_err=None):
        """Run a blocking server call in a worker thread; callbacks arrive on the UI thread."""
        w = ApiWorker(fn)
        w.ok.connect(on_ok)
        w.failed.connect(on_err or self.show_server_error)
        self._api_workers.append(w)
        w.finished.connect(lambda w=w: self._api_workers.remove(w) if w in self._api_workers else None)
        w.start()

    def show_server_error(self, msg):
        self.toast(msg or "Server error")

    def toast(self, text, ms=2600):
        if not hasattr(self, "_toast"):
            self._toast = QLabel(self.backdrop)
            self._toast.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self._toast.setWordWrap(True)
            self._toast_fx = QGraphicsOpacityEffect(self._toast)
            self._toast.setGraphicsEffect(self._toast_fx)
            self._toast_fade = QPropertyAnimation(self._toast_fx, b"opacity", self)
            self._toast_fade.finished.connect(self._toast_faded)
            self._toast_move = QPropertyAnimation(self._toast, b"pos", self)
            self._toast_hiding = False
            self._toast_timer = QTimer(self)
            self._toast_timer.setSingleShot(True)
            self._toast_timer.timeout.connect(self._toast_out)
        dark = self.is_dark_mode
        tok = m3_tokens(dark)
        self._toast.setStyleSheet(
            f"background: {tok['surface_container_highest'].name()};"
            f" color: {tok['on_surface'].name()};"
            f" border: 1.0px solid {tok['outline_variant'].name()};"
            f" border-radius: 20px; padding: 9px 20px; font-size: 9.8pt; font-weight: 800;")
        w, h = self.backdrop.width(), self.backdrop.height()
        self._toast.setMaximumWidth(max(200, w - 60))
        self._toast.setText(text)
        self._toast.adjustSize()
        x = max(8, (w - self._toast.width()) // 2)
        pb_h = self.playbar.height() if (hasattr(self, "_pb_wrap") and self._pb_wrap.isVisible()) else 10
        y = h - pb_h - self._toast.height() - 18
        self._toast_fade.stop()
        self._toast_move.stop()
        self._toast_hiding = False
        self._toast.show()
        self._toast.raise_()
        if SETTINGS.get("glass_fx", "full") == "off":
            self._toast_fx.setOpacity(1.0)
            self._toast.move(x, y)
        else:                                    # fade in while floating up into place
            self._toast_fade.setDuration(200)
            self._toast_fade.setStartValue(0.0)
            self._toast_fade.setEndValue(1.0)
            self._toast_fade.setEasingCurve(QEasingCurve.Type.OutCubic)
            self._toast_move.setDuration(300)
            self._toast_move.setStartValue(QPoint(x, y + 14))
            self._toast_move.setEndValue(QPoint(x, y))
            self._toast_move.setEasingCurve(QEasingCurve.Type.OutCubic)
            self._toast.move(x, y + 14)
            self._toast_fade.start()
            self._toast_move.start()
        self._toast_timer.start(ms)

    def _toast_out(self):
        if SETTINGS.get("glass_fx", "full") == "off":
            self._toast.hide()
            return
        self._toast_hiding = True
        self._toast_fade.stop()
        self._toast_fade.setDuration(260)
        self._toast_fade.setStartValue(1.0)
        self._toast_fade.setEndValue(0.0)
        self._toast_fade.setEasingCurve(QEasingCurve.Type.InCubic)
        self._toast_fade.start()

    def _toast_faded(self):
        if self._toast_hiding:
            self._toast.hide()
            self._toast_hiding = False

    def request_cover(self, cover_id, size, callback):
        if not cover_id:
            return
        if isinstance(cover_id, str) and (cover_id.startswith(("http://", "https://", "local://"))):
            self.covers.request(f"url|{cover_id}|{size}", cover_id, size, callback)
            return
        c = self.client
        if not c:
            return
        self.covers.request(f"{c.url}|{cover_id}|{size}", c.cover_url(cover_id, size), size, callback)

    # ---- server connection ----
    def open_server_dialog(self):
        ServerDialog(self).exec()

    def set_server(self, client):
        SETTINGS["server"] = client.export() if client else {}
        save_settings()
        self.client = client
        self._loaded.clear()
        self._lib_cache.clear()
        self.history.clear()
        for g in (self.page_albums.grid, self.page_artists.grid, self.page_playlists.grid, self.page_detail.grid,
                  self.page_search.grid_artists, self.page_search.grid_albums):
            g.clear()
        for _, g in self.page_home.sections.values():
            g.clear()
        self._albums_state = {"offset": 0, "done": False, "loading": False, "token": self._albums_state["token"] + 1}
        self.update_server_button()
        if client:
            self.toast("Connected to " + re.sub(r"^https?://", "", client.url))
        else:
            # Keep local offline and online tracks in the unified queue when disconnecting a Subsonic server
            keep = [e for e in self.queue if e.get("local_path") or e.get("url") or e.get("direct_url")]
            if not keep:
                if self.playback_mode == "queue":
                    self.player.stop()
                self.clear_queue()
            elif len(keep) != len(self.queue):
                self.queue = keep
                self.refresh_queue_view()
        self.set_library_chip("playlists" if client else "offline")
        self.navigate("home", push=False)

    def _apply_sidebar_margins(self, w: int):
        m = 6 if self._sb_compact else int(min(14, max(8, 8 + (max(122, w) - 122) * 0.06)))
        if getattr(self, "_last_sb_margin", None) == m:
            return
        self._last_sb_margin = m
        self._np_layout.setContentsMargins(m, 12, m, 10)
        self._sb_layout.setContentsMargins(m, 14, m, 12)

    def _adapt_sidebar_text(self, w: int):
        if self._sb_compact:
            key = ("compact", bool(self.client))
            if getattr(self, "_last_sb_text_key", None) == key:
                return
            self._last_sb_text_key = key
            self.update_server_button()
            return
        is_offline = (self.lib_chips.current == "offline")
        key = (w >= 180, w < 210, w >= 200, w >= 215, is_offline, bool(self.client))
        if getattr(self, "_last_sb_text_key", None) == key:
            return
        self._last_sb_text_key = key
        self.lib_title_btn.setText("Your Library  ›" if w >= 180 else "Library  ›")
        if w < 210:
            self.filter_input.setPlaceholderText("Search…")
        else:
            self.filter_input.setPlaceholderText("Search offline tracks" if is_offline else "Search in Your Library")
        self.update_server_button(w)

    def on_sidebar_width(self, w):
        if not hasattr(self, "lib_chips") or self.sidebar_container.sliding:     # no popping during the glide
            return
        if w > 0:
            if not self._sb_compact and w < 112:
                self.set_sidebar_compact(True)
            elif self._sb_compact and w >= 122:
                self.set_sidebar_compact(False)
        self._apply_sidebar_margins(w)
        self._adapt_sidebar_text(w)

    def set_sidebar_compact(self, compact):
        """Narrow sidebar -> tidy icon rail (Spotify's collapsed library) without any sudden width jump."""
        if compact == self._sb_compact:
            return
        self._sb_compact = compact
        for wdg in (self.lib_chips, self.lib_search_frame, self.lib_title_btn, self.logo_label, getattr(self, "btn_account", None)):
            if wdg is not None:
                wdg.setVisible(not compact)
        self.btn_gear.setVisible(True)
        header_lay = self._np_layout.itemAt(0).layout() if self._np_layout.count() > 0 else None
        if header_lay is not None:
            if not hasattr(self, "_hdr_pad_l"):
                self._hdr_pad_l = QSpacerItem(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
                self._hdr_pad_r = QSpacerItem(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
                header_lay.insertSpacerItem(0, self._hdr_pad_l)
                header_lay.addSpacerItem(self._hdr_pad_r)
            mid_sp = getattr(self, "_hdr_mid_sp", None)
            if compact:
                self._hdr_pad_l.changeSize(0, 0, QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Minimum)
                self._hdr_pad_r.changeSize(0, 0, QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Minimum)
                if mid_sp:
                    mid_sp.changeSize(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
            else:
                self._hdr_pad_l.changeSize(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
                self._hdr_pad_r.changeSize(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
                if mid_sp:
                    mid_sp.changeSize(0, 0, QSizePolicy.Policy.Fixed, QSizePolicy.Policy.Minimum)
            header_lay.invalidate()
        w_cur = self.sidebar_container.width() if hasattr(self, "sidebar_container") else 280
        self._apply_sidebar_margins(w_cur)
        self.nav.set_compact(compact)
        self.track_list.compact = compact
        self.library_list.compact = compact
        self._adapt_sidebar_text(w_cur)
        self.track_list.viewport().update()
        self.library_list.viewport().update()

    def update_server_button(self, w: int = None):
        if w is None:
            w = self.sidebar_container.width() if hasattr(self, "sidebar_container") else 280
        if self._sb_compact:
            lbl = "Cloud" if self.client else "＋"
            self.server_btn.setToolTip("Connected to " + self.client.url if self.client else "Connect to a server")
        elif self.client:
            host = re.sub(r"^https?://", "", self.client.url)
            lbl = host if w >= 190 else "Server"
            self.server_btn.setToolTip("Connected - click to change or disconnect")
        else:
            lbl = "Connect to a server…" if w >= 210 else "Connect…"
            self.server_btn.setToolTip("Browse Navidrome / Jellyfin from here")
        self.server_btn.set_status(bool(self.client), lbl, compact=bool(self._sb_compact))

    # ---- "Your Library" panel (Spotify style) ----
    def set_library_chip(self, key, initial=False):
        self.lib_chips.select(key, emit=False)
        self.filter_input.blockSignals(True)
        self.filter_input.clear()
        self.filter_input.blockSignals(False)
        if key == "offline":
            self.lib_stack.setCurrentIndex(1)
            self.filter_library("")
        else:
            self.lib_stack.setCurrentIndex(0)
            self.load_library(key)
        w_cur = self.sidebar_container.width() if hasattr(self, "sidebar_container") else 280
        self._adapt_sidebar_text(w_cur)

    def load_library(self, key):
        self._lib_token += 1
        token, client = self._lib_token, self.client
        self.library_list.clear()
        if not client:
            self.lib_hint.setText("Connect a server to see your playlists, albums and artists here.")
            self.lib_hint.show()
            return
        if key in self._lib_cache:
            self._fill_library(key, self._lib_cache[key])
            return
        self.lib_hint.setText("Loading…")
        self.lib_hint.show()
        self._lib_loading = True
        fns = {"playlists": lambda: client.playlists(), "albums": lambda: client.albums("name", 0, 300),
               "artists": lambda: client.artists()}
        self.run_api(fns[key], lambda items: self._library_loaded(token, key, items),
                     lambda msg: self._library_failed(token, msg))

    def _library_loaded(self, token, key, items):
        if token != self._lib_token:
            return
        self._lib_loading = False
        self._lib_cache[key] = items
        self._fill_library(key, items)

    def _library_failed(self, token, msg):
        if token == self._lib_token:
            self._lib_loading = False
            self.lib_hint.setText(msg)
            self.lib_hint.show()

    def _fill_library(self, key, items):
        ll = self.library_list
        ll.clear()
        if key == "playlists":
            ll.add_entries([{"id": "liked", "name": "Liked Songs", "cover": None}], "liked")
        ll.add_entries(items, {"playlists": "playlist", "albums": "album", "artists": "artist"}[key])
        self.lib_hint.setText("Nothing here yet.")
        self.lib_hint.setVisible(not items and key != "playlists")
        ll.filter(self.filter_input.text())

    def on_library_filter(self, text):
        if self.lib_chips.current == "offline":
            self.filter_library(text)
        else:
            self.library_list.filter(text)

    def open_library_page(self):
        key = self.lib_chips.current
        if key in ("playlists", "albums", "artists"):
            self.navigate(key)

    # ---- transport: shuffle / repeat / like ----
    def toggle_shuffle(self):
        SETTINGS["shuffle"] = not SETTINGS["shuffle"]
        save_settings()
        mode = "on" if SETTINGS["shuffle"] else "off"
        self.btn_shuffle.set_mode(mode)
        if hasattr(self, "np_btn_shuffle"):
            self.np_btn_shuffle.set_mode(mode)
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            self.mpris_bridge.push_state(shuffle=bool(SETTINGS["shuffle"]))
        self.toast("Shuffle on" if SETTINGS["shuffle"] else "Shuffle off", 1400)

    def cycle_repeat(self):
        SETTINGS["repeat"] = {"off": "all", "all": "one", "one": "off"}[SETTINGS["repeat"]]
        save_settings()
        self.btn_repeat.set_mode(SETTINGS["repeat"])
        if hasattr(self, "np_btn_repeat"):
            self.np_btn_repeat.set_mode(SETTINGS["repeat"])
        if hasattr(self, "mpris_bridge") and self.mpris_bridge is not None:
            r = SETTINGS["repeat"]
            self.mpris_bridge.push_state(loop="Track" if r == "one" else ("Playlist" if r == "all" else "None"))
        self.toast({"off": "Repeat off", "all": "Repeat all", "one": "Repeat one"}[SETTINGS["repeat"]], 1400)

    def _update_track_list_like_icon(self, filepath: str, liked: bool):
        for i in range(self.track_list.count()):
            it = self.track_list.item(i)
            if it.data(Qt.ItemDataRole.UserRole) == filepath:
                it.setData(Qt.ItemDataRole.UserRole + 1, bool(liked))
                self.track_list.viewport().update()
                break

    def toggle_like(self):
        if self.playback_mode == "queue":
            i = self.queue_index()
            if i < 0:
                self.toast("Play a song first to like it")
                return
            entry = self.queue[i]
            if entry.get("local_path"):
                fp = entry["local_path"]
                new = not is_local_track_liked(fp)
                set_local_track_liked(fp, new)
                entry["starred"] = new
                self._sync_heart_ui(new, animate=True)
                self._update_track_list_like_icon(fp, new)
                self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600)
                return
            if entry.get("url") or entry.get("direct_url"):
                key = entry.get("url") or entry.get("direct_url") or self.current_source
                new = not is_stream_liked(key)
                set_stream_liked(key, entry.get("title") or self.current_title, new, meta=entry)
                entry["starred"] = new
                self._sync_heart_ui(new, animate=True)
                self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600)
                return
            if not self.client:
                self.toast("Play a song first to like it")
                return
            client = self.client
            new = not entry.get("starred")
            entry["starred"] = new
            self._sync_heart_ui(new, animate=True)

            def revert(msg, e=entry):
                e["starred"] = not new
                if self.queue_current == e["qid"]:
                    self._sync_heart_ui(not new)
                self.toast(msg)

            self.run_api(lambda: client.set_favorite(entry["id"], new),
                         lambda _r: self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600), revert)
            self._lib_cache.pop("playlists", None)
        elif self.playback_mode == "library" and self.current_filepath:
            new = not is_local_track_liked(self.current_filepath)
            set_local_track_liked(self.current_filepath, new)
            self._sync_heart_ui(new, animate=True)
            self._update_track_list_like_icon(self.current_filepath, new)
            self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600)
        elif self.playback_mode in ("stream", "discover") and self.current_source:
            key = self._stream_page_url or self.current_source
            new = not is_stream_liked(key)
            set_stream_liked(key, self.current_title, new, meta={"title": self.current_title, "artist": self.current_sub, "url": key})
            self._sync_heart_ui(new, animate=True)
            self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600)
        else:
            self.toast("Play a song first to like it")

    def toggle_song_favorite(self, song):
        if not self.client:
            return
        new = not song.get("starred")
        song["starred"] = new
        if self.current_song_id() == song["id"]:
            self._sync_heart_ui(new, animate=True)

        def revert(msg):
            song["starred"] = not new
            if self.current_song_id() == song["id"]:
                self._sync_heart_ui(not new)
            self.toast(msg)

        self.run_api(lambda: self.client.set_favorite(song["id"], new),
                     lambda _r: self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600), revert)
        self._lib_cache.pop("playlists", None)

    def on_track_finished(self):
        """The song ended: honour sleep timer / repeat / shuffle, otherwise advance."""
        if getattr(self, "_sleep_mode", "off") == "track":
            if hasattr(self, "player"):
                self.player.pause()
            self._sleep_mode = "off"
            self._sleep_deadline = 0.0
            self._update_vibe_pill()
            self.toast("Sleep timer: paused after track", 2400)
            return
        if self.playback_mode == "queue" and self.queue:
            j = next_queue_position(self.queue_index(), len(self.queue), SETTINGS["shuffle"], SETTINGS["repeat"])
            if j is not None:
                self.play_queue_index(j)
            return
        n = self.track_list.count()
        if self.playback_mode == "library" and n > 0:
            row = self.track_list.currentRow()
            if SETTINGS["repeat"] == "one" and row >= 0:
                self.play_track_at_row(row)
                return
            if SETTINGS["shuffle"] and n > 1:
                j = random.randrange(n - 1)
                self.play_track_at_row(j + 1 if j >= row else j)
                return
        self.play_next()

    # ---- navigation ----
    def style_nav(self):
        if hasattr(self, "nav"):
            self.nav.viewport().update()
        if hasattr(self, "queue_list"):
            dark = self.is_dark_mode
            tok = m3_tokens(dark)
            if hasattr(self, "_queue_title_lbl"):
                self._queue_title_lbl.setStyleSheet(
                    f"font-size: 12.2pt; font-weight: 900; letter-spacing: -0.3px; color: {tok['on_surface'].name()}; background: transparent;"
                )
            if hasattr(self, "queue_count"):
                sv = tok["on_surface_variant"]
                self.queue_count.setStyleSheet(
                    f"font-size: 8.6pt; font-weight: 800; color: rgba({sv.red()}, {sv.green()}, {sv.blue()}, {sv.alpha()}); background: transparent;"
                )
            self.queue_list.viewport().update()

    def select_nav_row(self, key):
        self.nav.blockSignals(True)
        nav_key = "now" if key == "now" else "home"
        row = next((i for i in range(self.nav.count()) if self.nav.item(i).data(Qt.ItemDataRole.UserRole) == nav_key), -1)
        self.nav.setCurrentRow(row)
        self.nav.blockSignals(False)
        self.nav._animate_pill_to(row)

    def on_nav_changed(self, current, previous):
        if current is not None:
            self.navigate(current.data(Qt.ItemDataRole.UserRole))

    def navigate(self, key, payload=None, push=True):
        if key == "discover":
            key = "home"
        if key == "search" and payload is None and getattr(self, "_last_search_q", ""):
            payload = {"q": self._last_search_q, "source": getattr(self.page_home, "_active_src", "all")}
        if push and self.current_nav and self.current_nav != (key, payload):
            self.history.append(self.current_nav)
            self.history = self.history[-40:]
        self.current_nav = (key, payload)
        self.select_nav_row(key)
        self.btn_back.setEnabled(bool(self.history))
        if key == "now":
            self.pages.setCurrentIndex(0)
            self.topbar.hide()
            self._sync_playbar_visibility()
            if hasattr(self, "stage"):
                self.stage._wake_anim()
            if hasattr(self, "np_card") and self.np_card.graphicsEffect() is not None:
                self.np_card.setGraphicsEffect(None)
            return
        if hasattr(self, "stage") and hasattr(self.stage, "anim_timer"):
            self.stage.anim_timer.stop()
        if key == "home":
            self.topbar.hide()
            self._sync_playbar_visibility()
            if getattr(self.page_home, "_search_mode", False) and not payload:
                self.page_home.exit_search_mode()
            self.pages.setCurrentWidget(self.page_home)
            self.ensure_loaded("home", self.load_home)
            self.page_home.refresh_hero()
            return
        if key == "search":
            self.topbar.hide()
            self._sync_playbar_visibility()
            pg = self.page_home
            req_q = (payload or {}).get("q", "").strip()
            req_src = (payload or {}).get("source", "all") or "all"
            has_cached = bool(pg.table.count() or pg.offline_table.count() or pg.grid_albums.count() or pg.grid_artists.count())
            if has_cached and req_q and req_q == getattr(self, "_last_search_q", "") and req_src == getattr(pg, "_active_src", "all"):
                pg.enter_search_mode()
                self.pages.setCurrentWidget(pg)
                return
            self.open_search(payload)
            return
        if key == "collection":
            self.topbar.show()
            self._sync_playbar_visibility()
            self.open_collection(payload or {})
            return
        if key == "album" and payload and self._is_online_or_local_entry(payload):
            self.topbar.show()
            self._sync_playbar_visibility()
            self.open_online_album(payload)
            return
        if key == "artist" and payload and self._is_online_or_local_entry(payload):
            self.topbar.show()
            self._sync_playbar_visibility()
            self.open_online_artist(payload)
            return
        self.topbar.show()
        self._sync_playbar_visibility()
        if not self.client:
            self.pages.setCurrentWidget(self.page_prompt)
            return
        if key == "albums":
            self.pages.setCurrentWidget(self.page_albums)
            self.ensure_loaded("albums", lambda: self.load_albums(True))
        elif key == "artists":
            self.pages.setCurrentWidget(self.page_artists)
            self.ensure_loaded("artists", self.load_artists)
        elif key == "playlists":
            self.pages.setCurrentWidget(self.page_playlists)
            self.ensure_loaded("playlists", self.load_playlists)
        elif key in ("album", "artist", "playlist", "liked"):
            self.open_detail(key, payload)

    def play_offline_mix(self):
        if hasattr(self, "track_list") and self.track_list.count() > 0:
            row = random.randrange(self.track_list.count())
            self.play_track_at_row(row)
            self.navigate("now")
        else:
            self.open_discover_topic("Hot Hits Tamil", "official", auto_play=True)

    def open_discover_topic(self, query: str, source: str = "official", auto_play: bool = False,
                            name: str = "", cover: str = ""):
        cb = self.cloud_base_url() if hasattr(self, "cloud_base_url") else ""
        label = name or query
        cov = cover or (f"{cb}/api/art?kind=playlist&name={quote(label)}&q={quote(query)}" if cb else "")
        self.navigate("collection", {
            "kind": "playlist",
            "name": label,
            "subtitle": "Studio Mix | Official Audio & MP3 / FLAC",
            "query": query,
            "source": source or "official",
            "cover": cov,
            "auto_play": bool(auto_play),
        })

    def go_back(self):
        if self.pages.currentWidget() is self.page_home and getattr(self.page_home, "_search_mode", False):
            self.page_home.exit_search_mode()
            self.current_nav = ("home", None)
            return
        if self.history:
            key, payload = self.history.pop()
            self.navigate(key, payload, push=False)

    def ensure_loaded(self, key, fn):
        if key not in self._loaded:
            self._loaded.add(key)
            fn()

    def refresh_page(self):
        key, payload = self.current_nav
        if key != "now" and self.client:
            self._loaded.discard(key)
            self.navigate(key, payload, push=False)

    # ---- home / albums / artists / playlists ----
    def record_recent_pick(self, entry: dict):
        """Prepend a recently played or recently added item so Quick Picks & Library stays fresh."""
        if not isinstance(entry, dict):
            return
        nm = (entry.get("name") or entry.get("title") or "").strip()
        if not nm:
            return
        clean = {
            "id": str(entry.get("id") or nm),
            "name": nm,
            "artist": (entry.get("artist") or "").strip(),
            "cover": entry.get("cover") or "",
            "local_path": entry.get("local_path") or "",
            "local_title": entry.get("local_title") or "",
            "local_cover": entry.get("local_cover") or "",
            "query": entry.get("query") or "",
            "source": entry.get("source") or "",
        }
        if entry.get("track_data"):
            clean["track_data"] = dict(entry["track_data"])
        if not clean["cover"] and not clean["local_cover"]:
            cb = self.cloud_base_url() if hasattr(self, "cloud_base_url") else ""
            if cb:
                q_str = f"{clean['artist']} {nm}".strip()
                clean["cover"] = f"{cb}/api/art?kind=song&name={quote(nm)}&q={quote(q_str)}"
        key = (clean["id"].lower(), nm.lower())
        existing = [
            x for x in (SETTINGS.get("recent_picks") or [])
            if isinstance(x, dict) and (str(x.get("id") or "").lower(), (x.get("name") or "").strip().lower()) != key
            and (x.get("name") or "").strip().lower() != nm.lower()
        ]
        SETTINGS["recent_picks"] = ([clean] + existing)[:10]
        save_settings()
        if hasattr(self, "page_home") and hasattr(self.page_home, "tiles"):
            # Update Recently Played row & Hero Resume Banner live without rebuilding whole page
            picks = self._compose_quick_picks(getattr(self, "_cached_server_albums", []))
            self.page_home.tiles.set_entries(picks)
            self.page_home.refresh_hero()

    def _offline_home_entries(self, limit: int = 8) -> tuple:
        entries, songs, artists = [], [], []
        cb = self.cloud_base_url() if hasattr(self, "cloud_base_url") else ""
        try:
            conn = sqlite3.connect(DB_PATH, timeout=5)
            rows = conn.cursor().execute(
                "SELECT title, filepath, COALESCE(liked, 0) FROM songs ORDER BY id DESC LIMIT 300"
            ).fetchall()
            conn.close()
            for idx, (raw_t, fp, liked) in enumerate(rows):
                if not fp or not os.path.exists(fp):
                    continue
                art, clean_t = split_track_title(raw_t or "")
                human_art = _humanize_name(art)
                if human_art.lower() in ("o.m", "om", "ost"):
                    human_art = "Sai Abhyankkar" if "fa fa" in (clean_t or raw_t).lower() else ""
                if human_art:
                    artists.append(human_art)
                base = os.path.splitext(fp)[0]
                cov = ""
                for ext in (".jpg", ".jpeg", ".png", ".webp"):
                    if os.path.exists(base + ext):
                        cov = base + ext
                        break
                art_url = ""
                if not cov and cb:
                    q_s = f"{human_art} {clean_t or raw_t}".strip()
                    art_url = f"{cb}/api/art?kind=song&name={quote(clean_t or raw_t)}&q={quote(q_s)}"
                songs.append({
                    "id": f"local:{fp}",
                    "title": clean_t or raw_t,
                    "artist": human_art or "Offline Library",
                    "album": "Liked Songs" if liked else "Offline Library",
                    "duration": 0,
                    "local_path": fp,
                    "raw_title": raw_t,
                    "cover": cov or art_url or f"local://{fp}",
                    "local_cover": cov,
                    "starred": bool(liked),
                    "source": "offline",
                    "track": idx + 1,
                })
                if len(entries) < limit:
                    entries.append({
                        "id": f"local:{fp}",
                        "name": clean_t or raw_t,
                        "artist": human_art or "Offline",
                        "local_path": fp,
                        "local_title": raw_t,
                        "local_cover": cov,
                        "cover": art_url,
                    })
        except Exception:
            pass
        return entries, songs, artists

    def _compose_quick_picks(self, server_albums: list = None, offline_picks: list = None) -> list:
        """Assemble deduplicated Quick Picks & Library: Liked Songs + Recent Plays + Recently Added + Library."""
        quick = [{"id": "liked", "kind": "liked", "name": "Liked Songs"}]
        seen_names = {"liked songs"}
        seen_ids = {"liked"}

        def _add_unique(item: dict):
            if len(quick) >= 8 or not isinstance(item, dict):
                return
            iid = str(item.get("id") or "").strip().lower()
            nm = (item.get("name") or item.get("title") or "").strip()
            nml = nm.lower()
            if not nm or nml in seen_names or (iid and iid in seen_ids):
                return
            seen_names.add(nml)
            if iid:
                seen_ids.add(iid)
            quick.append(item)

        # 1. Recently played & recently downloaded songs first
        for rp in (SETTINGS.get("recent_picks") or []):
            _add_unique(rp)

        # 2. Recently added offline library songs
        if offline_picks is None:
            offline_picks, _, _ = self._offline_home_entries(8)
        for op in (offline_picks or []):
            _add_unique(op)

        # 3. Unique server albums (shown once here, never repeated in multiple rows below)
        for al in (server_albums or []):
            _add_unique(al)

        # 4. Fill remaining slots up to 8 with diverse curated mixes
        cb = self.cloud_base_url() if hasattr(self, "cloud_base_url") else ""
        fill = [
            {"id": "mix:hothits", "name": "Hot Hits Tamil", "query": "Hot Hits Tamil", "source": "official"},
            {"id": "mix:english", "name": "English Global Hits", "query": "Global English Pop Hits", "source": "official"},
            {"id": "mix:phonk", "name": "Phonk & Drift", "query": "Phonk Drift Night Drive", "source": "official"},
            {"id": "mix:hindi", "name": "Hindi Bollywood", "query": "Arijit Singh Pritam Hindi", "source": "official"},
            {"id": "mix:lofi", "name": "Lo-Fi & Chill Beats", "query": "Lofi Chill Study Beats", "source": "official"},
            {"id": "mix:kpop", "name": "Korean K-Pop", "query": "BTS BLACKPINK NewJeans", "source": "official"},
            {"id": "mix:anirudh", "name": "Anirudh Banger Mix", "query": "Anirudh Ravichander Tamil", "source": "official"},
        ]
        for c in fill:
            if len(quick) >= 8:
                break
            item = dict(c)
            if cb:
                item["cover"] = f"{cb}/api/art?kind=playlist&name={quote(c['name'])}&q={quote(c['query'])}"
            _add_unique(item)
        return quick[:8]

    def load_home(self):
        page, client = self.page_home, self.client
        self._home_token += 1
        token = self._home_token
        page.greeting.setText(self.personalized_greeting())
        page.update_account_pill(getattr(self, "auth_user", None))
        offline_picks, offline_songs, offline_artists = self._offline_home_entries(8)
        page._populate_artists(offline_artists)
        if not page.songs:
            page.songs = offline_songs
            page.home_table.set_songs(offline_songs)
            if offline_songs:
                page.lbl_songs.setText("Offline Songs")
                page.status.setText(f"{len(offline_songs)} offline songs ready - tap any song to play.")
        self._cached_server_albums = []
        quick = self._compose_quick_picks([], offline_picks)
        page.tiles.set_entries(quick)
        page.lbl_quick.setVisible(bool(quick))
        page.refresh_hero()
        if not client:
            return
        state = {"left": 2, "albums": []}
        for key in ("recent", "newest"):
            self.run_api(
                lambda k=key: client.albums(k, 0, 12),
                lambda albums, k=key: self._home_picks_ready(token, albums, state),
                lambda msg: self._home_picks_ready(token, [], state),
            )

    def _home_picks_ready(self, token, albums, state):
        if token != self._home_token:
            return
        if albums:
            state["albums"].extend(albums)
        state["left"] -= 1
        if state["left"] <= 0:
            self._cached_server_albums = list(state["albums"])
            quick = self._compose_quick_picks(state["albums"])
            self.page_home.tiles.set_entries(quick)
            self.page_home.lbl_quick.setVisible(bool(quick))
            self.page_home.refresh_hero()

    def _home_failed(self, token, msg):
        if token == self._home_token:
            self.page_home.status.setText(msg)
            self._loaded.discard("home")

    def load_albums(self, reset=True):
        if not self.client:
            return
        pg, st = self.page_albums, self._albums_state
        if reset:
            st.update({"offset": 0, "done": False, "loading": False, "token": st["token"] + 1})
            pg.grid.clear()
        if st["loading"] or st["done"]:
            return
        st["loading"] = True
        token, kind, offset, client = st["token"], pg.sort_combo.currentData(), st["offset"], self.client
        pg.status.setText("Loading…" if offset == 0 else "")
        self.run_api(lambda: client.albums(kind, offset, 60),
                     lambda albums: self._albums_loaded(token, kind, albums),
                     lambda msg: self._albums_failed(token, msg))

    def _albums_loaded(self, token, kind, albums):
        st, pg = self._albums_state, self.page_albums
        if token != st["token"]:
            return
        st["loading"] = False
        st["offset"] += len(albums)
        if len(albums) < 60 or kind == "random":
            st["done"] = True
        pg.grid.add_entries(albums, "album")
        pg.status.setText("" if pg.grid.count() else "No albums found.")
        QTimer.singleShot(150, self._albums_fill_check)

    def _albums_fill_check(self):
        if self.current_nav[0] == "albums" and not self._albums_state["done"] and not self.page_albums.grid.fills_viewport():
            self.load_albums(False)

    def _albums_failed(self, token, msg):
        if token == self._albums_state["token"]:
            self._albums_state["loading"] = False
            self.page_albums.status.setText(msg)
            self._loaded.discard("albums")

    def load_artists(self):
        pg, client = self.page_artists, self.client
        pg.grid.clear()
        pg.status.setText("Loading…")
        self.run_api(lambda: client.artists(), self._artists_loaded,
                     lambda msg: (pg.status.setText(msg), self._loaded.discard("artists")))

    def _artists_loaded(self, artists):
        pg = self.page_artists
        pg.grid.clear()
        pg.grid.add_entries(artists, "artist")
        pg.status.setText("" if artists else "No artists found.")
        self.filter_artists(pg.filter_edit.text())

    def filter_artists(self, text):
        t = (text or "").strip().lower()
        g = self.page_artists.grid
        for i in range(g.count()):
            it = g.item(i)
            it.setHidden(bool(t) and t not in ((it.data(Qt.ItemDataRole.UserRole) or {}).get("name", "")).lower())

    def load_playlists(self):
        pg, client = self.page_playlists, self.client
        pg.grid.clear()
        pg.status.setText("Loading…")
        self.run_api(lambda: client.playlists(), self._playlists_loaded,
                     lambda msg: (pg.status.setText(msg), self._loaded.discard("playlists")))

    def _playlists_loaded(self, playlists):
        pg = self.page_playlists
        pg.grid.clear()
        pg.grid.add_entries(playlists, "playlist")
        pg.status.setText("" if playlists else "No playlists on this server yet.")

    # ---- detail pages ----
    def open_collection(self, payload: dict):
        payload = dict(payload or {})
        kind = payload.get("kind") or "playlist"
        name = payload.get("name") or payload.get("title") or payload.get("query") or "Playlist"
        subtitle = payload.get("subtitle") or ""
        query = payload.get("query") or ""
        source = payload.get("source") or "official"
        cover = payload.get("cover") or payload.get("thumb") or ""
        local_songs = payload.get("songs")
        auto_play = bool(payload.get("auto_play", False))

        entry = {
            "id": payload.get("id") or f"col:{kind}:{name}",
            "name": name,
            "artist": subtitle,
            "cover": cover,
            "query": query,
            "source": source,
            "kind": kind,
        }
        pg = self.page_detail
        self.pages.setCurrentWidget(pg)
        self._detail_token += 1
        token = self._detail_token
        pg.entry, pg.kind = dict(entry), kind
        pg.begin(kind, entry)

        if cover:
            if isinstance(cover, str) and cover.startswith(("http://", "https://")):
                self.request_cover(cover, 400, lambda pm, t=token: self._detail_cover(t, pm))
            elif isinstance(cover, str) and os.path.exists(cover):
                pm = QPixmap(cover)
                if not pm.isNull():
                    self._detail_cover(token, pm)

        if local_songs is not None:
            songs = list(local_songs)
            pg.show_songs(kind, entry, songs)
            pg.table.mark_playing(self.current_song_id())
            if not cover and songs:
                first_cov = songs[0].get("cover") or songs[0].get("thumb") or ""
                if isinstance(first_cov, str) and first_cov.startswith(("http://", "https://")):
                    self.request_cover(first_cov, 400, lambda pm, t=token: self._detail_cover(t, pm))
                elif songs[0].get("local_path"):
                    base = os.path.splitext(songs[0]["local_path"])[0]
                    for ext in (".jpg", ".jpeg", ".png", ".webp"):
                        if os.path.exists(base + ext):
                            pm = QPixmap(base + ext)
                            if not pm.isNull():
                                self._detail_cover(token, pm)
                            break
            if auto_play and songs:
                self._play_detail_row(0)
            return

        if query:
            pg.status.setText(f"Loading tracks for “{name}” ({source})…")
            w = DiscoverSearchWorker(query, source=source, limit=35)
            w.results_signal.connect(
                lambda ok, res, err, t=token, k=kind, info=dict(entry), ap=auto_play:
                self._collection_loaded(t, k, info, ok, res, err, ap)
            )
            self._keep_worker(w)
            w.start()
            return

        if kind == "liked":
            liked_songs = self.collect_all_liked_songs()
            pg.show_songs(kind, entry, liked_songs)
            pg.table.mark_playing(self.current_song_id())
            if not liked_songs:
                pg.status.setText("No liked songs yet — tap the ♥ button on any song to save it here.")
            elif auto_play:
                self._play_detail_row(0)
            return

        _picks, off_songs, _arts = self._offline_home_entries(200)
        pg.show_songs(kind, entry, off_songs)
        pg.table.mark_playing(self.current_song_id())
        if not off_songs:
            pg.status.setText("No tracks found.")
        elif auto_play:
            self._play_detail_row(0)

    def _collection_loaded(self, token, kind, info, ok, res, err, auto_play=False):
        if token != self._detail_token:
            return
        pg = self.page_detail
        if not ok or not res:
            pg.show_songs(kind, info, [])
            pg.status.setText(err or "No playable tracks found")
            return
        tracks = []
        for idx, it in enumerate(res):
            cov = it.get("cover") or it.get("thumb") or ""
            tracks.append({
                "id": it.get("id") or it.get("url") or it.get("direct_url") or f"disc:{idx}",
                "title": it.get("title") or "Track",
                "raw_title": it.get("raw_title") or it.get("title") or "",
                "artist": it.get("artist") or info.get("name") or "Artist",
                "album": info.get("name") or it.get("album") or ("Archive FLAC" if it.get("source") == "archive" else "Online Stream"),
                "duration": int(it.get("duration") or 0),
                "track": idx + 1,
                "url": it.get("url") or "",
                "direct_url": it.get("direct_url") or "",
                "thumb": cov,
                "cover": cov or info.get("cover") or "",
                "source": it.get("source") or info.get("source") or "official",
            })
        tracks = dedupe_tracks(tracks)[0]
        for idx, tr in enumerate(tracks, 1):
            tr["track"] = idx
        merged = dict(info)
        if not merged.get("cover") and tracks and tracks[0].get("thumb"):
            merged["cover"] = tracks[0]["thumb"]
            self.request_cover(merged["cover"], 400, lambda pm, t=token: self._detail_cover(t, pm))
        pg.entry = merged
        pg.show_songs(kind, merged, tracks)
        pg.table.mark_playing(self.current_song_id())
        if auto_play and tracks:
            self._play_detail_row(0)

    def _play_detail_row(self, row: int):
        pg = self.page_detail
        songs = pg.songs or []
        if not songs or not (0 <= row < len(songs)):
            return
        self.play_songs(songs, row)

    def open_detail(self, kind, entry):
        pg, client = self.page_detail, self.client
        self.pages.setCurrentWidget(pg)
        self._detail_token += 1
        token = self._detail_token
        pg.entry, pg.kind = dict(entry), kind
        pg.begin(kind, entry)
        self.request_cover(entry.get("cover"), 400, lambda pm, t=token: self._detail_cover(t, pm))
        fn = {"artist": client.artist, "album": client.album, "playlist": client.playlist,
              "liked": lambda _id: ({"id": "liked", "name": "Liked Songs"}, client.favorites())}[kind]
        self.run_api(lambda: fn(entry["id"]),
                     lambda res: self._detail_loaded(token, kind, entry, res),
                     lambda msg: self._detail_failed(token, msg))

    def _detail_cover(self, token, pm):
        if token == self._detail_token and pm is not None:
            self.page_detail.set_cover(pm)
            self.page_detail.set_tint(dominant_color(pm))

    def collect_all_liked_songs(self, server_songs: list = None) -> list[dict]:
        """Unified Liked Songs list combining Offline library likes, Online stream likes & Server favorites."""
        out = []
        seen_fp = set()
        seen_url = set()
        seen_name = set()

        def _add(item: dict):
            if not isinstance(item, dict):
                return
            fp = str(item.get("local_path") or "").strip()
            u = str(item.get("url") or item.get("direct_url") or "").strip()
            nm_k = (str(item.get("title") or "").strip().lower(), str(item.get("artist") or "").strip().lower()[:18])
            if fp and fp in seen_fp:
                return
            if u and u in seen_url:
                return
            if nm_k[0] and nm_k in seen_name:
                return
            if fp:
                seen_fp.add(fp)
            if u:
                seen_url.add(u)
            if nm_k[0]:
                seen_name.add(nm_k)
            cp = dict(item)
            cp["starred"] = True
            cp["track"] = len(out) + 1
            out.append(cp)

        for it in list_liked_local_songs():
            _add(it)
        for it in list_liked_streams():
            _add(it)
        for it in (server_songs or []):
            _add(it)
        return out

    def _detail_loaded(self, token, kind, entry, res):
        if token != self._detail_token:
            return
        info, items = res
        merged = dict(entry)
        merged.update({k: v for k, v in info.items() if v})
        pg = self.page_detail
        pg.entry = merged
        if merged.get("cover") and merged.get("cover") != entry.get("cover"):
            self.request_cover(merged["cover"], 400, lambda pm, t=token: self._detail_cover(t, pm))
        if kind == "artist":
            pg.show_artist(merged, items)
        elif kind == "liked" or "liked" in (merged.get("name") or "").lower():
            all_liked = self.collect_all_liked_songs(items)
            pg.show_songs(kind, merged, all_liked)
            if not all_liked:
                pg.status.setText("No liked songs yet — tap the ♥ button on any song to add it here.")
            pg.table.mark_playing(self.current_song_id())
        else:
            pg.show_songs(kind, merged, items)
            pg.table.mark_playing(self.current_song_id())

    def _detail_failed(self, token, msg):
        if token != self._detail_token:
            return
        pg = self.page_detail
        if pg.kind == "liked" or "liked" in (pg.entry.get("name") or "").lower():
            all_liked = self.collect_all_liked_songs()
            pg.show_songs(pg.kind, pg.entry, all_liked)
            pg.status.setText("" if all_liked else "No liked songs yet — tap the ♥ button on any song to add it here.")
            return
        pg.status.setText(msg)

    def detail_play(self, shuffle=False, enqueue=False):
        pg = self.page_detail

        def act(songs):
            songs = list(songs)
            if not songs:
                return
            if shuffle:
                random.shuffle(songs)
            self.add_to_queue(songs) if enqueue else self.play_songs(songs, 0)

        if pg.songs:
            act(pg.songs)
        elif pg.entry.get("query") and pg.kind in ("playlist", "collection", "singer"):
            if enqueue:
                self.toast("Still loading tracks…", 1600)
            else:
                self.open_collection({**pg.entry, "auto_play": True})
        else:
            self.fetch_songs_for(pg.entry, pg.kind, act)

    # ---- search ----
    def on_server_search(self):
        srch = getattr(self, "server_search", None)
        q = srch.text().strip() if srch is not None else self.page_home.search_edit.text().strip()
        if q:
            self.navigate("search", {"q": q})

    def open_search(self, payload):
        q = (payload or {}).get("q", "").strip()
        src = (payload or {}).get("source", "all") or "all"
        pg, client = self.page_home, self.client
        self.pages.setCurrentWidget(pg)
        self.topbar.hide()
        self._sync_playbar_visibility()
        if not q:
            pg.exit_search_mode()
            pg.search_edit.setFocus()
            return
        pg.enter_search_mode()
        self._search_token += 1
        token = self._search_token
        self._last_search_q = q
        pg._active_src = src
        pg._refresh_search_opts_label()
        self._search_srv_songs = []
        pg.reset(q)
        pg.search_filter_chips.select("all", emit=False)
        pg.search_status.setText("Searching songs, artists, albums & offline library…")

        # 1. Search local offline library immediately (songs + matching offline artists)
        off_rows = []
        off_artist_map = {}
        if src == "all":
            try:
                conn = sqlite3.connect(DB_PATH, timeout=5)
                rows = conn.cursor().execute("SELECT title, filepath FROM songs ORDER BY id DESC").fetchall()
                conn.close()
                ql = q.lower()
                for _r_i, (raw_t, fp) in enumerate(rows):
                    if not (fp and os.path.exists(fp)):
                        continue
                    art, ct = split_track_title(raw_t or "")
                    hum_art = _humanize_name(art) or "Offline"
                    if ql in (raw_t or "").lower() or ql in hum_art.lower() or ql in (ct or "").lower():
                        sd = self._local_song_dict(fp, raw_title=raw_t or "")
                        sd["official_badge"] = "OFFLINE"
                        sd["is_official"] = False
                        off_rows.append(sd)
                    if hum_art and hum_art != "Offline" and ql in hum_art.lower():
                        ak = hum_art.lower()
                        if ak not in off_artist_map:
                            off_artist_map[ak] = {
                                "id": f"local_artist:{hum_art}",
                                "name": hum_art,
                                "artist": "Offline Artist",
                                "kind": "artist",
                                "source": "offline",
                                "cover": sd.get("local_cover") or "",
                                "songs": [],
                            }
                        off_artist_map[ak]["songs"].append(sd)
            except Exception:
                pass
        pg.set_offline_songs(off_rows)
        if off_artist_map:
            pg.set_collections(artists=list(off_artist_map.values()), albums=None)

        # 2. Search Navidrome/OxygenCloud server when connected (source == "all")
        if client and src == "all":
            self.run_api(lambda: client.search(q), lambda res: self._search_loaded(token, res),
                         lambda msg: None)

        # 3. Search Official Online Songs + Artists + Albums concurrently
        online_src = "official" if src == "all" else src
        self._search_busy = True
        w = DiscoverSearchWorker(q, source=online_src, limit=35, include_collections=True)
        w.results_signal.connect(lambda ok, res, err, t=token, s_lbl=online_src: self._search_online_done(t, ok, res, err, s_lbl))
        w.collections_signal.connect(lambda arts, albs, t=token: self._search_online_collections_done(t, arts, albs))
        self._keep_worker(w)
        self._page_search_worker = w
        w.start()

    def _merge_search_online(self, online_src: str, extra_tracks: list):
        pg = self.page_home
        raw_srv = list(getattr(self, "_search_srv_songs", []) or [])
        merged = dedupe_tracks(raw_srv + list(extra_tracks or []))[0]
        lbl = {
            "official": "Songs | Official Studio & Art Tracks",
            "youtube": "Songs | Official Studio & Art Tracks",
            "soundcloud": "Songs | SoundCloud",
            "archive": "Songs | Internet Archive FLAC / Lossless",
        }.get(online_src, "Songs | Official Audio")
        pg.set_online_songs(merged, label=lbl)

    def _search_online_collections_done(self, token: int, artists: list, albums: list):
        if token != self._search_token:
            return
        pg = self.page_home
        pg.set_collections(artists=artists or [], albums=albums or [])
        has_any = bool(pg._all_offline or pg._all_online or pg.grid_artists.count() or pg.grid_albums.count())
        if has_any:
            pg.search_status.setText("")

    def _search_online_done(self, token: int, ok: bool, res: list, err: str, online_src: str = "official"):
        if token != self._search_token:
            return
        self._search_busy = False
        pg = self.page_home
        if ok and res:
            self._merge_search_online(online_src, res)
            pg.search_status.setText("")
        else:
            has_any = bool(pg._all_offline or getattr(self, "_search_srv_songs", []) or pg.grid_artists.count() or pg.grid_albums.count())
            pg.search_status.setText("" if has_any else (err or "No matching tracks, artists, or albums found."))

    def _play_offline_table_row(self, row: int):
        songs = self.page_home.offline_table.songs
        if not (0 <= row < len(songs)):
            return
        self.play_songs(songs, row)

    def _offline_table_menu(self, songs, pos):
        if not songs:
            return
        menu = LiquidGlassMenu(self)
        menu.addAction("▶  Play Now", lambda: self._play_offline_table_row(
            next((i for i, s in enumerate(self.page_home.offline_table.songs) if s is songs[0]), 0)))
        menu.addAction("⏭  Play next", lambda: self.add_to_queue(songs, next_up=True))
        menu.addAction("＋  Add to queue", lambda: self.add_to_queue(songs))
        menu.exec(pos)

    def _play_search_song_dict(self, tr: dict):
        if not tr:
            return
        if tr.get("local_path"):
            off = self.page_home.offline_table.songs
            idx = next((i for i, x in enumerate(off) if x.get("local_path") == tr.get("local_path")), -1)
            if idx >= 0:
                self.play_songs(off, idx)
            else:
                self.play_songs([tr], 0)
            self.navigate("now")
            return
        onl = self.page_home.table.songs
        for idx, x in enumerate(onl):
            if x is tr or x.get("id") == tr.get("id"):
                self._play_search_song_row(idx)
                return
        queue_list = [tr] + [x for x in onl if x is not tr][:19]
        self.play_songs(queue_list, 0)

    def _download_search_song_dict(self, tr: dict):
        if not tr or not (tr.get("url") or tr.get("direct_url")):
            return
        self.download_track_from_url(
            tr.get("url") or tr.get("direct_url"),
            dl_format=self.page_home.current_format(),
            custom_title=f"{tr.get('artist', '')} - {tr.get('title', 'Track')}".strip(" -"),
            cover_url=tr.get("cover") or tr.get("thumb") or "",
            direct_url=tr.get("direct_url") or "",
        )

    def _download_search_song_row(self, row: int):
        songs = self.page_home.table.songs
        if 0 <= row < len(songs):
            self._download_search_song_dict(songs[row])

    def _play_search_song_row(self, row: int):
        songs = self.page_home.table.songs
        if not (0 <= row < len(songs)):
            return
        self.play_songs(songs, row)

    def _search_song_menu(self, songs, pos):
        if not songs:
            return
        tr = songs[0]
        if tr.get("local_path") and not tr.get("url") and not tr.get("source"):
            self._offline_table_menu(songs, pos)
            return
        if tr.get("source") or tr.get("url") or tr.get("direct_url"):
            menu = LiquidGlassMenu(self)
            menu.addAction("▶  Play Now", lambda: self._play_search_song_dict(tr))
            menu.addAction("⏭  Play next", lambda: self.add_to_queue(songs, next_up=True))
            menu.addAction("＋  Add to queue", lambda: self.add_to_queue(songs))
            if tr.get("url") or tr.get("direct_url"):
                menu.addSeparator()
                fmt_lbl = self.page_home.current_format_label()
                menu.addAction(f"⬇  Download ({fmt_lbl})", lambda: self._download_search_song_dict(tr))
            menu.exec(pos)
        else:
            self.song_menu(songs, pos)

    def _search_loaded(self, token, res):
        if token != self._search_token:
            return
        pg = self.page_home
        pg.set_collections(artists=res.get("artists") or [], albums=res.get("albums") or [])
        srv_songs = []
        for s in (res.get("songs") or []):
            sd = dict(s)
            if not sd.get("official_badge"):
                sd["official_badge"] = "CLOUD"
                sd["is_official"] = True
            srv_songs.append(sd)
        self._search_srv_songs = srv_songs
        if srv_songs or res.get("artists") or res.get("albums"):
            existing = [s for s in pg._all_online if s.get("source")]
            self._merge_search_online("official", existing)
            pg.search_status.setText("")
        elif pg._all_offline or pg._all_online:
            pg.refresh_organized_view()

    # ---- online / offline Artist & Album detail + card handlers ----
    @staticmethod
    def _is_online_or_local_entry(entry: dict) -> bool:
        if not isinstance(entry, dict):
            return False
        eid = str(entry.get("id") or "")
        src = str(entry.get("source") or "")
        return bool(
            entry.get("browse_id")
            or entry.get("saavn_id")
            or entry.get("saavn_token")
            or entry.get("songs")
            or entry.get("track_data")
            or entry.get("local_path")
            or src in ("ytmusic", "saavn", "offline", "official")
            or eid.startswith(("ytm_", "saavn_", "home_artist:", "local_artist:", "local:"))
        )

    def open_online_album(self, entry: dict, auto_play: bool = False):
        pg = self.page_detail
        self.pages.setCurrentWidget(pg)
        self.topbar.show()
        self._sync_playbar_visibility()
        self._detail_token += 1
        token = self._detail_token
        pg.entry, pg.kind = dict(entry), "album"
        pg.begin("album", entry)
        pg.status.setText(f"Loading album tracks for “{entry.get('name') or 'Album'}”…")
        cov = entry.get("cover") or ""
        if cov:
            self.request_cover(cov, 400, lambda pm, t=token: self._detail_cover(t, pm))
        self.run_api(
            lambda e=dict(entry): _fetch_online_album_tracks(e),
            lambda res, t=token, e=dict(entry), ap=auto_play: self._online_album_loaded(t, e, res, ap),
            lambda msg, t=token: (t == self._detail_token) and pg.status.setText(msg or "Could not load album tracks."),
        )

    def _online_album_loaded(self, token: int, entry: dict, res, auto_play: bool = False):
        if token != self._detail_token:
            return
        info, tracks = res
        merged = dict(entry)
        merged.update({k: v for k, v in (info or {}).items() if v})
        pg = self.page_detail
        pg.entry = merged
        if merged.get("cover") and merged.get("cover") != entry.get("cover"):
            self.request_cover(merged["cover"], 400, lambda pm, t=token: self._detail_cover(t, pm))
        elif not merged.get("cover") and tracks and tracks[0].get("cover"):
            self.request_cover(tracks[0]["cover"], 400, lambda pm, t=token: self._detail_cover(t, pm))
        pg.show_songs("album", merged, tracks)
        pg.table.mark_playing(self.current_song_id())
        if auto_play and tracks:
            self._play_detail_row(0)

    def open_online_artist(self, entry: dict, auto_play: bool = False):
        pg = self.page_detail
        self.pages.setCurrentWidget(pg)
        self.topbar.show()
        self._sync_playbar_visibility()
        self._detail_token += 1
        token = self._detail_token
        pg.entry, pg.kind = dict(entry), "artist"
        pg.begin("artist", entry)
        pg.status.setText(f"Loading artist discography & top songs for “{entry.get('name') or 'Artist'}”…")
        cov = entry.get("cover") or ""
        if cov:
            if isinstance(cov, str) and os.path.exists(cov):
                pm = QPixmap(cov)
                if not pm.isNull():
                    self._detail_cover(token, pm)
            else:
                self.request_cover(cov, 400, lambda pm, t=token: self._detail_cover(t, pm))
        self.run_api(
            lambda e=dict(entry): _fetch_online_artist_detail(e),
            lambda res, t=token, e=dict(entry), ap=auto_play: self._online_artist_loaded(t, e, res, ap),
            lambda msg, t=token: (t == self._detail_token) and pg.status.setText(msg or "Could not load artist details."),
        )

    def _online_artist_loaded(self, token: int, entry: dict, res, auto_play: bool = False):
        if token != self._detail_token:
            return
        info, albums, songs = res
        local_songs = [dict(s) for s in (entry.get("songs") or [])]
        if local_songs:
            seen = {str(s.get("id") or s.get("title") or "").lower() for s in local_songs}
            songs = local_songs + [s for s in (songs or []) if str(s.get("id") or s.get("title") or "").lower() not in seen]
        merged = dict(entry)
        merged.update({k: v for k, v in (info or {}).items() if v})
        pg = self.page_detail
        pg.entry = merged
        if merged.get("cover") and merged.get("cover") != entry.get("cover"):
            self.request_cover(merged["cover"], 400, lambda pm, t=token: self._detail_cover(t, pm))
        pg.show_artist(merged, albums, songs=songs)
        pg.table.mark_playing(self.current_song_id())
        if auto_play and songs:
            self._play_detail_row(0)

    def on_card_open(self, entry, kind):
        ek = entry.get("kind") or kind
        if ek == "liked" or entry.get("id") == "liked":
            if self.client:
                self.navigate("liked", entry)
            else:
                songs = self.collect_all_liked_songs()
                if not songs:
                    self.toast("No liked songs yet — tap ♥ on any song!", 1800)
                self.navigate("collection", {
                    "kind": "liked",
                    "name": "Liked Songs",
                    "subtitle": f"{len(songs)} Liked Tracks",
                    "songs": songs,
                    "cover": entry.get("cover", ""),
                })
            return
        if entry.get("track_data"):
            self.play_songs([dict(entry["track_data"])], 0)
            self.navigate("now")
            return
        if entry.get("local_path") and not ek == "artist":
            sd = self._local_song_dict(entry["local_path"], raw_title=entry.get("local_title") or entry.get("name") or "")
            self.play_songs([sd], 0)
            self.navigate("now")
            return
        if ek == "artist" or entry.get("browse_id") or entry.get("saavn_id") or entry.get("saavn_token"):
            if ek == "artist" and (self._is_online_or_local_entry(entry) or not self.client):
                self.navigate("artist", entry)
                return
            if ek == "album" and (self._is_online_or_local_entry(entry) or not self.client):
                self.navigate("album", entry)
                return
        if entry.get("query"):
            self.open_discover_topic(
                entry["query"], entry.get("source", "official"),
                auto_play=False, name=entry.get("name", ""), cover=entry.get("cover", "")
            )
            return
        self.navigate(ek, entry)

    def on_card_play(self, entry, kind):
        ek = entry.get("kind") or kind
        if ek == "liked" or entry.get("id") == "liked":
            if self.client:
                self.fetch_songs_for(entry, "liked", lambda songs: self.play_songs(songs, 0))
            else:
                songs = self.collect_all_liked_songs()
                if songs:
                    self.play_songs(songs, 0)
                else:
                    self.toast("No liked songs yet — tap ♥ on any song!", 1800)
            return
        if entry.get("track_data"):
            self.play_songs([dict(entry["track_data"])], 0)
            return
        if entry.get("local_path") and ek != "artist":
            sd = self._local_song_dict(entry["local_path"], raw_title=entry.get("local_title") or entry.get("name") or "")
            self.play_songs([sd], 0)
            return
        if entry.get("query") and ek not in ("artist", "album"):
            self.open_discover_topic(entry["query"], entry.get("source", "official"), auto_play=True)
            return
        self.fetch_songs_for(entry, ek, lambda songs: self.play_songs(songs, 0))

    def on_card_context(self, entry, kind, pos):
        ek = entry.get("kind") or kind
        menu = LiquidGlassMenu(self)
        menu.addAction("▶  Play", lambda: self.on_card_play(entry, ek))
        menu.addAction("⏭  Play next", lambda: self.fetch_songs_for(entry, ek, lambda s: self.add_to_queue(s, next_up=True)))
        menu.addAction("＋  Add to queue", lambda: self.fetch_songs_for(entry, ek, self.add_to_queue))
        menu.addSeparator()
        menu.addAction("Open", lambda: self.on_card_open(entry, ek))
        menu.exec(pos)

    def song_menu(self, songs, pos):
        if not songs:
            return
        s0 = songs[0]
        menu = LiquidGlassMenu(self)

        def _play_now():
            pg_songs = self.page_detail.songs if self.pages.currentWidget() is self.page_detail else []
            if len(songs) == 1 and pg_songs:
                sid = s0.get("id")
                for idx, tr in enumerate(pg_songs):
                    if (sid and tr.get("id") == sid) or tr is s0:
                        self.play_songs(pg_songs, idx)
                        return
            self.play_songs(list(songs), 0)

        menu.addAction("▶  Play", _play_now)
        menu.addAction("⏭  Play next", lambda: self.add_to_queue(songs, next_up=True))
        menu.addAction("＋  Add to queue", lambda: self.add_to_queue(songs))
        if len(songs) == 1:
            if s0.get("url") or s0.get("direct_url"):
                menu.addSeparator()
                menu.addAction(
                    "⬇  Download MP3 (320 kbps)",
                    lambda s=s0: self.download_track_from_url(
                        s.get("url") or s.get("direct_url"), "mp3_320",
                        custom_title=s.get("title", ""), cover_url=s.get("thumb") or s.get("cover", ""),
                        direct_url=s.get("direct_url", ""),
                    ),
                )
                menu.addAction(
                    "✦  Download FLAC (Lossless)",
                    lambda s=s0: self.download_track_from_url(
                        s.get("url") or s.get("direct_url"), "flac",
                        custom_title=s.get("title", ""), cover_url=s.get("thumb") or s.get("cover", ""),
                        direct_url=s.get("direct_url", ""),
                    ),
                )
                key = s0.get("url") or s0.get("direct_url")
                liked = is_stream_liked(key)

                def _tog_stream(k=key, t=s0.get("title", ""), nl=not liked, sd=s0):
                    set_stream_liked(k, t, nl, meta=sd)
                    self.toast("Added to Liked Songs" if nl else "Removed from Liked Songs", 1600)

                menu.addAction("♡  Remove from Liked Songs" if liked else "♥  Save to Liked Songs", _tog_stream)
            elif s0.get("local_path"):
                fp = s0["local_path"]
                liked = is_local_track_liked(fp)

                def _tog_local(p=fp, nl=not liked):
                    set_local_track_liked(p, nl)
                    self._update_track_list_like_icon(p, nl)
                    self.toast("Added to Liked Songs" if nl else "Removed from Liked Songs", 1600)

                menu.addSeparator()
                menu.addAction("♡  Remove from Liked Songs" if liked else "♥  Save to Liked Songs", _tog_local)
            elif self.client:
                menu.addSeparator()
                label = "♡  Remove from Liked Songs" if s0.get("starred") else "♥  Save to Liked Songs"
                menu.addAction(label, lambda s=s0: self.toggle_song_favorite(s))
        menu.exec(pos)

    def fetch_songs_for(self, entry, kind, callback):
        ek = (entry or {}).get("kind") or kind
        if entry.get("songs") and ek != "liked":
            callback(list(entry["songs"]))
            return
        if self._is_online_or_local_entry(entry) or not self.client:
            if ek == "liked" or entry.get("id") == "liked":
                songs = self.collect_all_liked_songs()
                callback(songs) if songs else self.toast("Nothing to play here")
                return
            if ek == "album":
                self.run_api(
                    lambda e=dict(entry): _fetch_online_album_tracks(e)[1],
                    lambda songs: callback(songs) if songs else self.toast("No tracks found for album"),
                )
                return
            if ek in ("artist", "artist_songs", "singer"):
                self.run_api(
                    lambda e=dict(entry): _fetch_online_artist_detail(e)[2],
                    lambda songs: callback(songs) if songs else self.toast("No tracks found for artist"),
                )
                return
        c = self.client
        if not c:
            return
        if ek == "album":
            fn = lambda: c.album(entry["id"])[1]
        elif ek == "playlist":
            fn = lambda: c.playlist(entry["id"])[1]
        elif ek == "liked":
            fn = lambda: self.collect_all_liked_songs(c.favorites())
        else:
            def fn():
                out = []
                for a in c.artist(entry["id"])[1]:
                    out.extend(c.album(a["id"])[1])
                return out
        self.run_api(fn, lambda songs: callback(songs) if songs else self.toast("Nothing to play here"))

    # ===================== play queue =====================
    def _local_song_dict(self, path: str, raw_title: str = "") -> dict:
        """Build a normalized song dictionary for a local offline audio track."""
        title = raw_title or os.path.splitext(os.path.basename(path))[0]
        artist, clean_t = split_track_title(title)
        base = os.path.splitext(path)[0]
        cov = next((base + ext for ext in (".jpg", ".jpeg", ".png", ".webp") if os.path.exists(base + ext)), "")
        return {
            "id": f"local:{path}",
            "title": clean_t or title,
            "raw_title": title,
            "artist": _humanize_name(artist) or "Offline",
            "album": "Offline Library",
            "duration": 0,
            "local_path": path,
            "cover": cov or (f"local://{path}" if path else ""),
            "local_cover": cov,
            "source": "offline",
            "starred": is_local_track_liked(path),
        }

    def new_queue_entry(self, song):
        self.queue_qid += 1
        e = self._local_song_dict(song) if isinstance(song, str) else dict(song)
        e["qid"] = self.queue_qid
        if not e.get("title"):
            e["title"] = e.get("raw_title") or "Track"
        if not e.get("id"):
            e["id"] = e.get("url") or e.get("direct_url") or e.get("local_path") or f"q:{self.queue_qid}"
        if not e.get("cover"):
            e["cover"] = e.get("thumb") or e.get("local_cover") or ""
        return e

    def queue_index(self):
        return next((i for i, e in enumerate(self.queue) if e["qid"] == self.queue_current), -1)

    def current_song_id(self):
        i = self.queue_index() if self.playback_mode == "queue" else -1
        return self.queue[i]["id"] if i >= 0 else None

    def play_songs(self, songs, start=0):
        if isinstance(songs, (dict, str)):
            songs = [songs]
        valid = [self._local_song_dict(s) if isinstance(s, str) else s for s in (songs or []) if s]
        if not valid:
            return
        idx = max(0, min(int(start), len(valid) - 1))
        unique, mapped = dedupe_tracks(valid, preserve_idx=idx)
        self.queue = [self.new_queue_entry(s) for s in unique]
        self.play_queue_index(mapped)

    def add_to_queue(self, songs, next_up=False):
        if isinstance(songs, (dict, str)):
            songs = [songs]
        songs = [self._local_song_dict(s) if isinstance(s, str) else s for s in (songs or []) if s]
        if not songs:
            return
        unique = dedupe_tracks(songs, existing=self.queue)[0]
        if not unique:
            self.toast("Already in queue", 1500)
            return
        entries = [self.new_queue_entry(s) for s in unique]
        idle = self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState
        if not self.queue:
            self.queue = entries
            if idle:
                self.play_queue_index(0)
                return
        elif next_up:
            cur_i = self.queue_index()
            at = (cur_i + 1) if cur_i >= 0 else 0
            self.queue[at:at] = entries
        else:
            self.queue.extend(entries)
        self.refresh_queue_view()
        if hasattr(self, "_prefetch_timer"):
            self._prefetch_timer.start(250)
        n = len(entries)
        first_title = entries[0].get("title", "track")
        self.toast(("Playing next: " if next_up else "Added to queue: ") + (first_title if n == 1 else f"{n} songs"))

    def _play_online_song_entry(self, tr: dict, qid: int | None = None):
        """Resolve and start an online track with sub-300ms local cache/HTTP range fast-path."""
        url = tr.get("url") or ""
        direct_url = tr.get("direct_url") or ""
        if not url and not direct_url:
            self.toast("Track has no playable source", 2000)
            return
        url = url or direct_url
        cov = tr.get("cover") or tr.get("thumb") or ""
        artist = tr.get("artist") or ""
        title = tr.get("title") or tr.get("raw_title") or "Official Audio"
        mode = "queue" if qid is not None else "discover"

        self.record_recent_pick({
            "id": str(tr.get("id") or url),
            "name": title,
            "artist": artist,
            "cover": cov,
            "track_data": {
                "id": tr.get("id") or url,
                "title": title,
                "artist": artist,
                "album": tr.get("album") or "",
                "url": url,
                "direct_url": direct_url,
                "cover": cov,
                "duration": int(tr.get("duration") or 0),
                "source": tr.get("source") or "official",
            },
        })
        self._stream_page_url = url
        self._stream_token += 1
        tok = self._stream_token
        self._pending_stream_meta = (cov, artist)
        self._pending_stream_raw_meta = (tr.get("raw_title") or title, int(tr.get("duration") or 0) * 1000)

        proxy = get_stream_proxy()
        key = hashlib.md5((direct_url or url).encode("utf-8")).hexdigest()[:16]
        cached = proxy.find_cached_file(key)
        if cached:
            self.handle_stream_ready(True, cached, title, "", mode=mode, artist_override=artist, token=tok, qid=qid)
            return
        if direct_url:
            ext = os.path.splitext(direct_url.split("?")[0])[1].lstrip(".").lower() or "m4a"
            play_target = proxy.play_url_for(key, direct_url, ext=ext)
            self.handle_stream_ready(True, play_target, title, "", mode=mode, artist_override=artist, token=tok, qid=qid)
            return
        now = time.monotonic()
        with _RESOLVED_URL_LOCK:
            hit = _RESOLVED_URL_CACHE.get(url)
            if hit and (now - hit["ts"]) < 7200:
                play_target = proxy.play_url_for(key, hit["direct_url"], ext=hit["ext"], headers=hit.get("headers"))
                self.handle_stream_ready(
                    True, play_target, hit["title"] or title, "", mode=mode,
                    artist_override=hit["artist"] or artist, token=tok, qid=qid
                )
                return

        self.toast(f"Loading {title}…", 1600)
        w = StreamUrlWorker(url, direct_url=direct_url, title=title, artist=artist, cover=cov)
        w.cover_meta.connect(lambda tu, ar, t=tok: setattr(self, "_pending_stream_meta", (tu, ar)) if t == self._stream_token else None)
        w.stream_ready.connect(
            lambda s, su, t, e, tok=tok, m=mode, ar=artist, tt=title, q=qid: self.handle_stream_ready(
                s, su, tt if tt else t, e, mode=m, artist_override=ar, token=tok, qid=q
            )
        )
        self._keep_worker(w)
        self.stream_worker = w
        w.start()

    def _prefetch_upcoming(self):
        """Warm URLs and SSD range caches for the next 2 tracks in queue for zero-wait Next clicks."""
        if self.playback_mode != "queue" or not self.queue:
            return
        cur = self.queue_index()
        if cur < 0:
            return
        n = len(self.queue)
        if n <= 1:
            return
        upcoming = []
        for offset in (1, 2):
            idx = (cur + offset) % n
            if idx == cur:
                continue
            cand = self.queue[idx]
            if cand.get("url") or cand.get("direct_url"):
                upcoming.append(dict(cand))
        if not upcoming:
            return
        self._prefetch_token += 1
        tok = self._prefetch_token

        def _warm():
            proxy = get_stream_proxy()
            for item in upcoming:
                if tok != self._prefetch_token:
                    return
                du = item.get("direct_url") or ""
                u = item.get("url") or du
                key = hashlib.md5((du or u).encode("utf-8")).hexdigest()[:16]
                if proxy.find_cached_file(key):
                    continue
                if du:
                    ext = os.path.splitext(du.split("?")[0])[1].lstrip(".").lower() or "m4a"
                    proxy.ensure_entry(key, du, ext=ext)
                else:
                    resolve_audio_stream(u, "", item.get("title", ""), item.get("artist", ""), item.get("cover", ""))

        threading.Thread(target=_warm, daemon=True).start()

    def play_queue_index(self, i):
        if not (0 <= i < len(self.queue)):
            return
        e = self.queue[i]
        self.queue_current = e["qid"]
        self.playback_mode = "queue"
        self._stall_attempts = 0
        self._prefetch_token += 1
        if self.audio_worker and self.audio_worker.isRunning():
            self.audio_worker.stop()
            self.audio_worker.wait(50)

        if e.get("local_path") and os.path.exists(e["local_path"]):
            self._stream_token += 1
            self._start_local_source(
                e["local_path"], raw_title=e.get("raw_title") or e.get("title") or "", keep_queue=True
            )
            self.refresh_queue_view()
            self.mark_current_song()
            self._prefetch_timer.start(350)
            return

        if e.get("url") or e.get("direct_url"):
            self._play_online_song_entry(e, qid=e["qid"])
            self.refresh_queue_view()
            self.mark_current_song()
            self._prefetch_timer.start(350)
            return

        if not self.client:
            self.toast("Connect OxygenCloud / server to play cloud tracks", 2200)
            return
        self._stream_token += 1
        self.current_filepath = ""
        self._eq_swap = None
        self._swapping_ui = False
        self._reset_track_progress()
        url = self.client.stream_url(e["id"])
        self.player.setSource(QUrl(url))
        self.player.play()
        self._play_started_monot = time.monotonic()
        self.on_new_source(url)
        self.current_source_name = "Library"
        self.set_display_title(e["title"], e.get("artist", ""))
        self.fetch_lyrics_for_track(e["title"], e.get("artist", ""), source=url,
                                    duration_ms=int((e.get("duration") or 0) * 1000), source_label="Library")
        self.cover_token += 1
        self._sync_heart_enabled(True)
        self._sync_heart_ui(bool(e.get("starred")))
        self.set_now_cover(None)
        if e.get("cover"):
            self.request_cover(e["cover"], 400, lambda pm, q=e["qid"]: self.set_now_cover(pm) if (pm is not None and self.queue_current == q) else None)
        self.start_audio_analysis(url)
        self.refresh_queue_view()
        self.mark_current_song()
        self.record_recent_pick({
            "id": str(e.get("id") or e.get("title")),
            "name": e.get("title") or "Library Track",
            "artist": e.get("artist") or "",
            "cover": e.get("cover") or "",
            "track_data": dict(e),
        })
        self._prefetch_timer.start(350)
        QTimer.singleShot(30000, lambda q=e["qid"], sid=e["id"]: self._scrobble_if_current(q, sid))

    def _scrobble_if_current(self, qid, song_id):
        c = self.client
        if c and self.queue_current == qid and self.playback_mode == "queue":
            self.run_api(lambda: c.scrobble(song_id), lambda _r: None, lambda _m: None)

    def on_non_queue_playback(self, mode):
        """A standalone song started outside the queue: switch mode cleanly."""
        self.playback_mode = mode
        self.queue_current = None
        self._sync_heart_enabled(True)
        self.set_now_cover(None)
        self.refresh_queue_view()
        self.mark_current_song()

    def mark_current_song(self):
        sid = self.current_song_id()
        for t in (self.page_detail.table, self.page_home.table, self.page_home.home_table, self.page_home.offline_table):
            t.mark_playing(sid)

    def refresh_cover_label(self):
        self.cover_label.setPixmap(rounded_pixmap(self.now_cover_pm, 46, 14.0))
        if hasattr(self, "np_cover_label"):
            mw = max(80, int(getattr(self, "_np_cov_max_w", getattr(self, "_np_cover_size", 320))))
            mh = max(80, int(getattr(self, "_np_cov_max_h", getattr(self, "_np_cover_size", 320))))
            fit_pm = rounded_pixmap_fit(self.now_cover_pm, mw, mh, 28.0)
            self.np_cover_label.setFixedSize(max(1, fit_pm.width()), max(1, fit_pm.height()))
            self.np_cover_label.setPixmap(fit_pm)

    def _animate_now_entrance(self):
        if not hasattr(self, "np_card") or SETTINGS.get("glass_fx", "full") == "off":
            return
        try:
            old_grp = getattr(self, "_np_enter_grp", None)
            if old_grp is not None:
                old_grp.stop()
            eff = QGraphicsOpacityEffect(self.np_card)
            eff.setOpacity(0.18)
            self.np_card.setGraphicsEffect(eff)
            end_pt = self.np_card.pos()
            start_pt = QPoint(end_pt.x(), end_pt.y() + 18)

            from PyQt6.QtCore import QParallelAnimationGroup
            grp = QParallelAnimationGroup(self)
            a_op = QPropertyAnimation(eff, b"opacity", grp)
            a_op.setDuration(300)
            a_op.setStartValue(0.18)
            a_op.setEndValue(1.0)
            a_op.setEasingCurve(QEasingCurve.Type.OutQuart)
            a_mv = QPropertyAnimation(self.np_card, b"pos", grp)
            a_mv.setDuration(320)
            a_mv.setStartValue(start_pt)
            a_mv.setEndValue(end_pt)
            a_mv.setEasingCurve(QEasingCurve.Type.OutQuart)
            grp.addAnimation(a_op)
            grp.addAnimation(a_mv)

            def done():
                try:
                    self.np_card.setGraphicsEffect(None)
                except RuntimeError:
                    pass
            grp.finished.connect(done)
            self._np_enter_grp = grp
            grp.start()
        except Exception:
            pass

    def _animate_cover_fade(self):
        if not hasattr(self, "np_cover_label") or SETTINGS.get("glass_fx", "full") == "off":
            return
        if self.pages.currentIndex() != 0:
            self.np_cover_label.setGraphicsEffect(None)
            return
        try:
            old = getattr(self, "_cov_fade_anim", None)
            if old is not None:
                old.stop()
            eff = QGraphicsOpacityEffect(self.np_cover_label)
            eff.setOpacity(0.18)
            self.np_cover_label.setGraphicsEffect(eff)
            a_op = QPropertyAnimation(eff, b"opacity", self)
            a_op.setDuration(280)
            a_op.setStartValue(0.18)
            a_op.setEndValue(1.0)
            a_op.setEasingCurve(QEasingCurve.Type.OutCubic)
            def done():
                try:
                    self.np_cover_label.setGraphicsEffect(None)
                except RuntimeError:
                    pass
            a_op.finished.connect(done)
            self._cov_fade_anim = a_op
            a_op.start()
        except Exception:
            pass

    def _active_track_palette_key(self) -> str:
        cur_id = self.current_song_id() if hasattr(self, "current_song_id") else None
        idx = self.queue_index() if getattr(self, "playback_mode", "") == "queue" else -1
        cov = ""
        if 0 <= idx < len(getattr(self, "queue", [])):
            cov = str(self.queue[idx].get("cover") or self.queue[idx].get("local_cover") or "")
        src = str(getattr(self, "current_source", "") or "")
        if cur_id:
            return f"id:{cur_id}|cov:{cov}"
        if cov:
            return f"cov:{cov}"
        if src:
            return f"src:{src}"
        return f"t:{getattr(self, 'current_title', '')}|{getattr(self, 'current_sub', '')}"

    def _resolve_song_tint(self) -> QColor | None:
        if not SETTINGS.get("dynamic_color", True):
            return None
        mode = str(SETTINGS.get("tone_sync_mode", "auto") or "auto")
        cov = getattr(self, "_current_cover_tint", None)
        cov_valid = cov is not None and QColor(cov).isValid() and QColor(cov).hsvSaturationF() >= 0.14
        if mode in ("auto", "color"):
            return cov if cov_valid else None
        aud = getattr(self, "_current_audio_tone", None)
        aud_valid = aud is not None and QColor(aud).isValid() and QColor(aud).hsvSaturationF() >= 0.14
        return aud if aud_valid else (cov if cov_valid else None)

    def _apply_effective_song_sync(self):
        tint = self._resolve_song_tint()
        if self.current_title in ("", "No track loaded"):
            tint = None
        self.backdrop.set_tint(tint)
        if hasattr(self, "np_card"):
            self.np_card.set_tint(tint)
        self.stage.tint = tint
        if hasattr(self.stage, "_wake_anim"):
            self.stage._wake_anim()
        self.stage.update()
        self.sync_app_accent(tint)

    def set_now_cover(self, pm):
        """Extract and cache the track's Material 3 palette strictly ONCE per track/cover."""
        clean_pm = trim_cover_bars(pm) if (pm is not None and not pm.isNull()) else pm
        had_cov = self.now_cover_pm is not None
        self.now_cover_pm = clean_pm
        self.refresh_cover_label()
        if clean_pm is not None and (not had_cov or SETTINGS.get("glass_fx", "full") != "off"):
            self._animate_cover_fade()
        tkey = self._active_track_palette_key()
        if clean_pm is not None:
            if tkey and tkey in _TRACK_PALETTE_CACHE:
                self._current_cover_tint = QColor(_TRACK_PALETTE_CACHE[tkey])
            else:
                col = dominant_color(clean_pm)
                self._current_cover_tint = QColor(col) if col is not None else None
                if tkey and self._current_cover_tint is not None:
                    if len(_TRACK_PALETTE_CACHE) >= 512:
                        _TRACK_PALETTE_CACHE.clear()
                    _TRACK_PALETTE_CACHE[tkey] = QColor(self._current_cover_tint)
        elif tkey and tkey in _TRACK_PALETTE_CACHE:
            self._current_cover_tint = QColor(_TRACK_PALETTE_CACHE[tkey])
        else:
            self._current_cover_tint = None
        self.backdrop.set_cover(clean_pm)
        if hasattr(self, "np_card"):
            self.np_card.set_cover(clean_pm)
        self.stage.set_cover(clean_pm)
        self._apply_effective_song_sync()
        if hasattr(self, "page_home") and hasattr(self.page_home, "refresh_hero"):
            self.page_home.refresh_hero()
        self._save_mpris_cover(clean_pm)

    def _on_video_tint(self, col):
        return

    def refresh_dynamic_color(self):
        if self.now_cover_pm is not None:
            self._current_cover_tint = dominant_color(self.now_cover_pm)
        else:
            self._current_cover_tint = None
        self._apply_effective_song_sync()
        self.page_detail.update()

    def refresh_queue_view(self):
        if not hasattr(self, "queue_list"):
            return
        ql = self.queue_list
        ql.set_queue_items(self.queue, playing_qid=self.queue_current)
        if self.queue:
            self.queue_count.setText(f"· {len(self.queue)} song" + ("s" if len(self.queue) != 1 else ""))
            self.queue_count.show()
        else:
            self.queue_count.setText("")
            self.queue_count.hide()
        self.style_nav()
        cur = self.queue_index()
        if cur >= 0 and cur < ql.count():
            ql.scrollToItem(ql.item(cur))

    def sync_queue_from_view(self):
        entries = [self.queue_list.item(i).data(Qt.ItemDataRole.UserRole) for i in range(self.queue_list.count())]
        if all(entries):
            self.queue = entries

    def queue_context_menu(self, pos):
        it = self.queue_list.itemAt(pos)
        if not it:
            return
        row = self.queue_list.row(it)
        menu = LiquidGlassMenu(self)
        menu.addAction("▶  Play", lambda: self.play_queue_index(row))
        menu.addAction("✖  Remove from queue", lambda: self.remove_from_queue(row))
        menu.exec(self.queue_list.mapToGlobal(pos))

    def remove_from_queue(self, row):
        if 0 <= row < len(self.queue):
            if self.queue[row]["qid"] == self.queue_current:
                self.queue_current = None
            del self.queue[row]
            self.refresh_queue_view()

    def clear_queue(self):
        self.queue = []
        self.queue_current = None
        self.refresh_queue_view()

    def toggle_queue(self):
        self.queue_panel.toggle()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.BackButton:
            self.go_back()
            event.accept()
            return
        super().mousePressEvent(event)

    # ===================== background video disabled (replaced by song-synced backdrop) =====================
    def init_bg_video(self):
        self._bg_token = 0
        self._bg_title = ""
        self.stage.set_video_frame(None)

    def apply_bg_settings(self):
        self.stage.update()

    def refresh_bg_video(self):
        self.stage.set_video_frame(None)

    def stop_bg_video(self):
        self.stage.set_video_frame(None)

    def start_bg_video(self, title: str, artist: str = "", page_url: str = ""):
        self.stage.set_video_frame(None)

    def resync_bg_video(self, force=True):
        pass

    # ===================== Material 3 Pixel Smooth Morphing Cursor System =====================
    def init_dot_cursor(self):
        self._dot_kind = None
        self._dot_key = None
        self._dot_active = False
        self._dot_blank = False
        self._dot_hover = 0.0
        self._dot_press = 0.0
        self._dot_drag_lock = None
        self._dot_last_extra = "normal"
        self._dot_last_pos = None
        self._dot_last_btn = None
        self._dot_last_goal = 0.0
        plat = QApplication.platformName().lower() if QApplication.instance() is not None else ""
        self._is_wayland = plat.startswith("wayland")
        self._dot_morph_from = "normal"
        self._dot_morph_to = "normal"
        self._dot_morph_step = 5
        self._dot_morph_timer = QTimer(self)
        self._dot_morph_timer.setInterval(16)
        self._dot_morph_timer.timeout.connect(self._tick_wayland_cursor_morph)
        self.cursor_overlay = M3CursorOverlay(self)
        # Pre-warm base cursor pixmaps so first hover/scrub/drag/scrollbar transform never stutters
        for _k, _hq in (("normal", 0), ("hover", 4), ("scrub", 0), ("drag", 0),
                        ("text", 0), ("scrollbar_v", 0), ("scrollbar_h", 0)):
            try:
                dot_cursor(_k, hover_q=_hq, press_q=0, angle_q=0)
            except Exception:
                pass
        app = QApplication.instance()
        if app is not None:
            app.installEventFilter(self)
        self.dot_timer = QTimer(self)
        self.dot_timer.timeout.connect(self.update_dot_cursor)
        self.dot_timer.start(33)
        self.update_dot_cursor(force=True)

    def _apply_native_cursor_morph(self, disp_kind: str, ang_q: int = 0, force: bool = False):
        if disp_kind != self._dot_morph_to or force:
            if disp_kind != self._dot_morph_to:
                self._dot_morph_from = self._dot_morph_to
                self._dot_morph_to = disp_kind
                self._dot_morph_step = 1
            else:
                self._dot_morph_step = 5
            cur = dot_cursor_morph(self._dot_morph_from, self._dot_morph_to, self._dot_morph_step, angle_q=ang_q)
            if self._dot_active:
                QApplication.changeOverrideCursor(cur)
            else:
                QApplication.setOverrideCursor(cur)
                self._dot_active = True
            self._dot_blank = False
            self._dot_key = ("wl", self._dot_morph_from, self._dot_morph_to, self._dot_morph_step, ang_q)
            if self._dot_morph_step < 5 and not self._dot_morph_timer.isActive():
                self._dot_morph_timer.start()

    def _tick_wayland_cursor_morph(self):
        if not SETTINGS.get("dot_cursor", True):
            self._dot_morph_timer.stop()
            return
        ang_q = int((time.monotonic() * 26.0) % 24) if self._dot_morph_to == "sync" else 0
        if self._dot_morph_step < 5:
            self._dot_morph_step += 1
        cur = dot_cursor_morph(self._dot_morph_from, self._dot_morph_to, self._dot_morph_step, angle_q=ang_q)
        if self._dot_active:
            QApplication.changeOverrideCursor(cur)
        else:
            QApplication.setOverrideCursor(cur)
            self._dot_active = True
        self._dot_key = ("wl", self._dot_morph_from, self._dot_morph_to, self._dot_morph_step, ang_q)
        if self._dot_morph_step >= 5 and self._dot_morph_to != "sync":
            self._dot_morph_timer.stop()

    def eventFilter(self, obj, event):
        try:
            et = event.type()
            if et in (QEvent.Type.MouseMove, QEvent.Type.MouseButtonPress, QEvent.Type.MouseButtonRelease,
                      QEvent.Type.Wheel, QEvent.Type.HoverMove, QEvent.Type.HoverEnter, QEvent.Type.Enter):
                if SETTINGS.get("dot_cursor", True) and hasattr(self, "cursor_overlay"):
                    is_win_handle = (obj is self.windowHandle())
                    is_child_widget = isinstance(obj, QWidget)
                    if not (is_win_handle or is_child_widget):
                        return super().eventFilter(obj, event)
                    pressed = bool(QApplication.mouseButtons() & Qt.MouseButton.LeftButton)
                    ev_pos = event.position().toPoint() if hasattr(event, "position") else (obj.rect().center() if is_child_widget else QPoint())
                    if is_win_handle:
                        local_pt = ev_pos
                        target_w = self.childAt(local_pt) or self
                        w_pos = target_w.mapFrom(self, local_pt)
                    elif obj.window() is self:
                        local_pt = obj.mapTo(self, ev_pos)
                        target_w = (obj if obj is not self else None) or self.childAt(local_pt) or self
                        # Refine container hits (labels inside buttons/cards/scrollbars) via childAt
                        deep = self.childAt(local_pt)
                        if deep is not None:
                            target_w = deep
                        w_pos = target_w.mapFrom(self, local_pt)
                    else:
                        local_pt = QPoint(-1, -1)
                        target_w = obj
                        w_pos = ev_pos
                    extra, hover_goal = self._detect_cursor_intent(target_w, pressed, w_pos)
                    self._dot_last_btn = pressed
                    self._dot_last_extra = extra
                    self._dot_last_goal = hover_goal
                    disp_kind = extra if extra != "normal" else ("hover" if hover_goal > 0.5 else "normal")
                    ang_q = int((time.monotonic() * 26.0) % 24) if disp_kind == "sync" else 0
                    # Use BlankCursor + GPU-smooth 60 Hz M3CursorOverlay inside main window on BOTH Wayland & X11
                    # (local_pt from HoverMove/Enter works seamlessly on Hyprland Wayland without QCursor.pos()!).
                    use_overlay = (
                        os.environ.get("QT_QPA_PLATFORM") != "offscreen"
                        and self.isVisible()
                        and self.rect().contains(local_pt)
                        and QApplication.activePopupWidget() is None
                        and QApplication.activeModalWidget() is None
                        and (is_win_handle or (is_child_widget and obj.window() is self))
                    )
                    if use_overlay:
                        if self._dot_morph_timer.isActive():
                            self._dot_morph_timer.stop()
                        if not self.cursor_overlay.isVisible():
                            self.cursor_overlay.show()
                        self.cursor_overlay.raise_()
                        self.cursor_overlay.set_pointer_state(disp_kind, pressed=pressed, local_pos=QPointF(local_pt), ang_q=ang_q)
                        if not self._dot_blank or not self._dot_active:
                            blank = QCursor(Qt.CursorShape.BlankCursor)
                            if self._dot_active:
                                QApplication.changeOverrideCursor(blank)
                            else:
                                QApplication.setOverrideCursor(blank)
                                self._dot_active = True
                            self._dot_blank = True
                        self._dot_key = ("overlay", disp_kind)
                    else:
                        if self.cursor_overlay.isVisible():
                            self.cursor_overlay.hide()
                        self._apply_native_cursor_morph(disp_kind, ang_q=ang_q)
            elif et in (QEvent.Type.Leave, QEvent.Type.HoverLeave, QEvent.Type.WindowDeactivate) and (obj is self or obj is self.windowHandle()):
                if hasattr(self, "cursor_overlay") and self.cursor_overlay.isVisible():
                    self.cursor_overlay.hide()
                if self._dot_morph_timer.isActive():
                    self._dot_morph_timer.stop()
                if self._dot_active:
                    QApplication.restoreOverrideCursor()
                    self._dot_active = False
                    self._dot_blank = False
        except RuntimeError:
            pass
        return super().eventFilter(obj, event)

    def _detect_cursor_intent(self, w, pressed: bool, gpos: QPoint | None = None) -> tuple[str, float]:
        if pressed and self._dot_drag_lock in ("scrub", "drag", "scrollbar_v", "scrollbar_h"):
            return self._dot_drag_lock, 0.0
        if not pressed:
            self._dot_drag_lock = None

        is_media_busy = (
            hasattr(self, "player")
            and self.player.mediaStatus() in (QMediaPlayer.MediaStatus.LoadingMedia, QMediaPlayer.MediaStatus.StalledMedia)
        )
        is_sync_busy = (
            is_media_busy
            or (getattr(self, "_eq_swap", None) is not None)
            or bool(getattr(self, "_lib_loading", False))
            or bool(getattr(self, "_search_busy", False))
            or bool(getattr(self, "_update_state", {}).get("busy", False))
        )

        # Walk up parent chain so child labels/icons/viewports inside buttons, cards, sliders & inputs transform properly
        cur = w
        found_hover = False
        for _ in range(7):
            if cur is None:
                break
            shape = cur.cursor().shape()

            # 07 · Scrollbar ("Line Guider") slim capsule pill hover
            if isinstance(cur, QScrollBar):
                st = "scrollbar_h" if cur.orientation() == Qt.Orientation.Horizontal else "scrollbar_v"
                if pressed:
                    self._dot_drag_lock = st
                return st, 0.0

            # 03 · Scrub · Playhead Needle (wave timeline & progress bars)
            if isinstance(cur, Fluid120HzProgressBar):
                if pressed:
                    self._dot_drag_lock = "scrub"
                return "scrub", 0.0

            # 04 · Drag · Precision Grip (volume sliders, EQ bands, resize handle)
            if (isinstance(cur, (FluidVolumeSlider, QSlider, SidebarResizeHandle))
                    or shape in (Qt.CursorShape.SplitHCursor, Qt.CursorShape.SizeHorCursor,
                                 Qt.CursorShape.SizeVerCursor, Qt.CursorShape.SizeAllCursor)):
                if pressed:
                    self._dot_drag_lock = "drag"
                return "drag", 0.0

            # 05 · Text · Pixel I-Beam (inputs / search bars)
            if shape == Qt.CursorShape.IBeamCursor or isinstance(cur, (QLineEdit, QTextEdit)):
                return "text", 0.0

            # 06 · Sync · Rotating Arc
            if (shape in (Qt.CursorShape.WaitCursor, Qt.CursorShape.BusyCursor)
                    or (cur is getattr(self, "server_btn", None) and getattr(self, "_lib_loading", False))
                    or (isinstance(cur, LyricsPanel) and getattr(cur, "loading", False))):
                return "sync", 0.0

            # 02 · Hover · Material Pill Halo (buttons, combos, cards, lyrics lines, list/table rows)
            if cur.isEnabled():
                if (shape == Qt.CursorShape.PointingHandCursor
                        or isinstance(cur, (QAbstractButton, QComboBox, MixCard, ArtistSpotCard, HomeHeroCard, TopResultCard))):
                    found_hover = True
                    break
                if isinstance(cur, LyricsPanel) and getattr(cur, "hover_idx", -1) >= 0:
                    found_hover = True
                    break
                if isinstance(cur, QAbstractItemView) and gpos is not None:
                    try:
                        # `gpos` may be widget-local (Wayland safe) when w is viewport/child, or global fallback
                        vp = cur.viewport()
                        vp_pt = gpos if (w is vp) else (vp.mapFrom(w, gpos) if (w is not None and w.window() is cur.window()) else vp.mapFromGlobal(gpos))
                        if cur.indexAt(vp_pt).isValid():
                            found_hover = True
                            break
                    except Exception:
                        pass
            if cur is self:
                break
            cur = cur.parentWidget()

        if found_hover:
            return "normal", 1.0
        if is_sync_busy:
            return "sync", 0.0
        return "normal", 0.0

    def update_dot_cursor(self, force=False):
        if not SETTINGS.get("dot_cursor", True):
            if hasattr(self, "cursor_overlay"):
                self.cursor_overlay.hide()
            if hasattr(self, "_dot_morph_timer") and self._dot_morph_timer.isActive():
                self._dot_morph_timer.stop()
            if self._dot_active:
                QApplication.restoreOverrideCursor()
                self._dot_active = False
                self._dot_blank = False
                self._dot_kind = self._dot_key = None
            return
        # On Wayland, QCursor.pos() returns (0,0) and breaks cursor state; eventFilter + _tick_wayland_cursor_morph drive everything!
        if getattr(self, "_is_wayland", False):
            if force:
                disp = self._dot_last_extra if self._dot_last_extra != "normal" else ("hover" if self._dot_last_goal > 0.5 else "normal")
                self._apply_native_cursor_morph(disp, ang_q=0, force=True)
            elif getattr(self, "_dot_morph_to", "normal") == "sync" and not self._dot_morph_timer.isActive():
                self._dot_morph_timer.start()
            return
        cur_pos = QCursor.pos()
        pressed = bool(QApplication.mouseButtons() & Qt.MouseButton.LeftButton)
        prev_pos = self._dot_last_pos
        moved = (cur_pos != prev_pos) or (pressed != self._dot_last_btn)
        was_sync = (getattr(self, "_dot_last_extra", "normal") == "sync")

        w = QApplication.widgetAt(cur_pos)
        local_pt = self.mapFromGlobal(cur_pos)
        use_overlay = (
            os.environ.get("QT_QPA_PLATFORM") != "offscreen"
            and self.isVisible()
            and self.rect().contains(local_pt)
            and QApplication.activePopupWidget() is None
            and QApplication.activeModalWidget() is None
            and (w is None or w.window() is self)
        )

        if not force and not moved and not was_sync and self._dot_hover == self._dot_last_goal and self._dot_press in (0.0, 1.0) and use_overlay == self._dot_blank:
            return
        if moved or force or was_sync or (use_overlay != self._dot_blank):
            self._dot_last_pos = cur_pos
            self._dot_last_btn = pressed
            local_for_w = w.mapFromGlobal(cur_pos) if w is not None else cur_pos
            extra, hover_goal = self._detect_cursor_intent(w, pressed, local_for_w)
            self._dot_last_extra = extra
            self._dot_last_goal = hover_goal
        else:
            extra, hover_goal = getattr(self, "_dot_last_extra", "normal"), self._dot_last_goal

        if extra in ("scrub", "drag", "text", "sync", "scrollbar_v", "scrollbar_h"):
            self._dot_hover = 0.0
            self._dot_last_goal = 0.0
        else:
            self._dot_hover += (hover_goal - self._dot_hover) * 0.5
            if abs(hover_goal - self._dot_hover) < 0.07:
                self._dot_hover = hover_goal
        self._dot_press += ((1.0 if pressed else 0.0) - self._dot_press) * 0.6
        if abs((1.0 if pressed else 0.0) - self._dot_press) < 0.07:
            self._dot_press = 1.0 if pressed else 0.0

        ang_q = int((time.monotonic() * 26.0) % 24) if extra == "sync" else 0
        disp_kind = extra if extra != "normal" else ("hover" if self._dot_hover > 0.05 else "normal")
        self._dot_kind = "press" if pressed else disp_kind

        if use_overlay and hasattr(self, "cursor_overlay"):
            self.cursor_overlay.set_pointer_state(disp_kind, pressed=pressed, local_pos=QPointF(local_pt), ang_q=ang_q)
            if not self.cursor_overlay.isVisible():
                self.cursor_overlay.show()
            self.cursor_overlay.raise_()
            if not self._dot_blank or not self._dot_active:
                blank = QCursor(Qt.CursorShape.BlankCursor)
                if self._dot_active:
                    QApplication.changeOverrideCursor(blank)
                else:
                    QApplication.setOverrideCursor(blank)
                    self._dot_active = True
                self._dot_blank = True
            self._dot_key = ("overlay", disp_kind)
            return

        if hasattr(self, "cursor_overlay") and self.cursor_overlay.isVisible():
            self.cursor_overlay.hide()
        self._dot_blank = False
        key = (extra, round(self._dot_hover * 4), round(self._dot_press * 4), 0, ang_q)
        if key == self._dot_key and self._dot_active and not force:
            return
        self._dot_key = key
        cur = dot_cursor(*key)
        if self._dot_active:
            QApplication.changeOverrideCursor(cur)
        else:
            QApplication.setOverrideCursor(cur)
            self._dot_active = True

    def init_mpris(self):
        self.mpris_bridge = None
        if not HAS_DBUS:
            return
        try:
            b = MprisBridge("org.mpris.MediaPlayer2.oxygenmusic", self)
            b.sig_play_pause.connect(self.toggle_playback)
            b.sig_play.connect(lambda: self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState and self.toggle_playback())
            b.sig_pause.connect(lambda: self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState and self.toggle_playback())
            b.sig_stop.connect(self.player.stop)
            b.sig_next.connect(self.play_next)
            b.sig_prev.connect(self.play_previous)
            b.sig_seek_rel_ms.connect(self._mpris_seek_rel)
            b.sig_set_pos_ms.connect(self.seek_to)
            b.sig_set_loop.connect(self._mpris_set_loop)
            b.sig_set_shuffle.connect(self._mpris_set_shuffle)
            b.sig_set_volume.connect(lambda v: self._sync_volume_ui(int(round(max(0.0, min(1.0, v)) * 100))))
            b.sig_raise.connect(lambda: (self.showNormal(), self.raise_(), self.activateWindow()))
            b.sig_quit.connect(QApplication.instance().quit)
            self.mpris_bridge = b
            b.start()
        except Exception:
            self.mpris_bridge = None

    def _mpris_seek_rel(self, delta_ms: int):
        cur_ms = self.player.position() if hasattr(self, "player") else 0
        dur_ms = max(0, getattr(self, "_current_dur_ms", 0))
        nxt = max(0, cur_ms + int(delta_ms))
        if dur_ms > 0:
            nxt = min(dur_ms, nxt)
        self.seek_to(nxt)

    def _mpris_set_loop(self, val: str):
        SETTINGS["repeat"] = "one" if val == "Track" else ("all" if val == "Playlist" else "off")
        save_settings()
        for btn in (self.btn_repeat, getattr(self, "np_btn_repeat", None)):
            if btn is not None:
                btn.set_mode(SETTINGS["repeat"])
        if self.mpris_bridge is not None:
            r = SETTINGS["repeat"]
            self.mpris_bridge.push_state(loop="Track" if r == "one" else ("Playlist" if r == "all" else "None"))

    def _mpris_set_shuffle(self, val: bool):
        SETTINGS["shuffle"] = bool(val)
        save_settings()
        for btn in (self.btn_shuffle, getattr(self, "np_btn_shuffle", None)):
            if btn is not None:
                btn.set_mode("on" if SETTINGS["shuffle"] else "off")
        if self.mpris_bridge is not None:
            self.mpris_bridge.push_state(shuffle=bool(SETTINGS["shuffle"]))

    def _save_mpris_cover(self, pm):
        try:
            if pm is not None and not pm.isNull():
                scaled = pm.scaled(300, 300, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
                from PyQt6.QtCore import QBuffer, QIODevice
                buf = QBuffer()
                buf.open(QIODevice.OpenModeFlag.WriteOnly)
                scaled.save(buf, "PNG")
                raw = bytes(buf.data())
                digest = hashlib.md5(raw).hexdigest()[:12]
                out_path = MPRIS_ART_DIR / f"cover_{digest}.png"
                if not out_path.exists():
                    for old in MPRIS_ART_DIR.glob("cover_*.png"):
                        try:
                            old.unlink()
                        except Exception:
                            pass
                    out_path.write_bytes(raw)
                self._mpris_art_uri = QUrl.fromLocalFile(str(out_path)).toString()
            else:
                self._mpris_art_uri = ""
            if getattr(self, "mpris_bridge", None) is not None:
                self.mpris_bridge.push_state(art_url=self._mpris_art_uri)
        except Exception:
            pass

    def init_tray(self):
        self.tray = QSystemTrayIcon(self.app_icon, self)
        menu = QMenu()
        menu.addAction("Toggle Dark / Light (Ctrl+T)", self.toggle_theme)
        menu.addAction("Customize… (Ctrl+,)", self.open_customize)
        menu.addAction("Check for Updates…", self.open_update_dialog)
        menu.addAction("Show / Hide", lambda: self.setVisible(not self.isVisible()))
        menu.addAction("Quit", QApplication.instance().quit)
        self.tray.setContextMenu(menu)
        self.tray.show()

    def set_display_title(self, text: str, sub: str = ""):
        self.current_title, self.current_sub = text, sub
        lbl = self.track_info_label
        fm = QFontMetrics(lbl.font())
        w = max(90, lbl.width() if lbl.width() > 30 else 135)
        body = f"<div style='font-weight:800; font-size:10.0pt;'>{html.escape(fm.elidedText(text, Qt.TextElideMode.ElideRight, w))}</div>"
        if sub:
            sub_col = m3_tokens(self.is_dark_mode)["on_surface_variant"].name()
            body += f"<div style='font-size:8.4pt; font-weight:700; color:{sub_col};'>{html.escape(fm.elidedText(sub, Qt.TextElideMode.ElideRight, w))}</div>"
        lbl.setTextFormat(Qt.TextFormat.RichText)
        lbl.setText(body)
        if hasattr(self, "np_title_lbl"):
            col_w = self.np_left_col.width() if hasattr(self, "np_left_col") and self.np_left_col.width() > 80 else self.np_card.width()
            nw = max(180, col_w - 20)
            nfm = QFontMetrics(self.np_title_lbl.font())
            self.np_title_lbl.setText(nfm.elidedText(text, Qt.TextElideMode.ElideRight, nw))
            self.np_title_lbl.update()
            self.np_title_box.update()
            if hasattr(self, "stage") and self.stage.isVisible():
                self.stage.repaint()
            if sub:
                sfm = QFontMetrics(self.np_artist_lbl.font())
                self.np_artist_lbl.setText(sfm.elidedText(sub, Qt.TextElideMode.ElideRight, nw))
                self.np_artist_lbl.show()
            else:
                self.np_artist_lbl.clear()
                self.np_artist_lbl.hide()
            if hasattr(self, "np_source_pill"):
                src_lbl = getattr(self, "current_source_name", "Source") or "Source"
                if src_lbl == "OxygenMusic":
                    src_lbl = "Source"
                pill_txt = f"{src_lbl} ▾"
                pfm = QFontMetrics(self.np_source_pill.font())
                self.np_source_pill.setText(pfm.elidedText(pill_txt, Qt.TextElideMode.ElideRight, 118))
                self.np_source_pill.setMaximumWidth(134)
        if hasattr(self, "page_home") and hasattr(self.page_home, "refresh_hero"):
            self.page_home.refresh_hero()
        if getattr(self, "mpris_bridge", None) is not None:
            self.mpris_bridge.push_state(
                title=text or "No track loaded",
                artist=sub or getattr(self, "current_source_name", "OxygenMusic") or "OxygenMusic",
                album=getattr(self, "current_source_name", "OxygenMusic") or "OxygenMusic",
            )

    def showEvent(self, event):
        super().showEvent(event)
        if not getattr(self, "_shown_once", False):
            self._shown_once = True
            if SETTINGS.get("glass_fx", "full") != "off":
                try:
                    self.setWindowOpacity(0.0)
                    anim = QPropertyAnimation(self, b"windowOpacity", self)
                    anim.setDuration(340)
                    anim.setStartValue(0.0)
                    anim.setEndValue(1.0)
                    anim.setEasingCurve(QEasingCurve.Type.OutCubic)
                    self._open_fade_anim = anim
                    anim.start()
                except Exception:
                    self.setWindowOpacity(1.0)
                QTimer.singleShot(40, self._animate_now_entrance)

    def _cleanup_on_exit(self):
        try:
            self._prefetch_token += 1
            self._stream_token += 1
            if hasattr(self, "_prefetch_timer"):
                self._prefetch_timer.stop()
            if hasattr(self, "_stall_timer"):
                self._stall_timer.stop()
            self.player.stop()
            if getattr(self, "mpris_bridge", None) is not None:
                self.mpris_bridge.stop_loop()
                self.mpris_bridge.wait(300)
            if getattr(self, "cloud_server", None) is not None:
                self.cloud_server.stop()
            if hasattr(self, "covers") and getattr(self.covers, "pool", None) is not None:
                self.covers.pool.waitForDone(350)
            if self.audio_worker and self.audio_worker.isRunning():
                self.audio_worker.stop()
            for w in list(getattr(self, "_workers", ())):
                if w.isRunning():
                    w.wait(400)
        except Exception:
            pass

    def closeEvent(self, event):
        if (not getattr(self, "_closing_anim_done", False)
                and self.isVisible()
                and SETTINGS.get("glass_fx", "full") != "off"
                and os.environ.get("QT_QPA_PLATFORM", "") != "offscreen"):
            self._closing_anim_done = True
            event.ignore()
            try:
                fade = QPropertyAnimation(self, b"windowOpacity", self)
                fade.setDuration(170)
                fade.setStartValue(float(self.windowOpacity()))
                fade.setEndValue(0.0)
                fade.setEasingCurve(QEasingCurve.Type.OutCubic)
                self._close_fade_anim = fade
                fade.finished.connect(self.close)
                fade.start()
                return
            except Exception:
                pass
        self._cleanup_on_exit()
        super().closeEvent(event)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.set_display_title(self.current_title, self.current_sub)
        if hasattr(self, "sidebar_container"):
            self.sidebar_container.set_width(self.sidebar_container.width())  # re-clamp to the new window width

    def connect_signals(self):
        self.player.positionChanged.connect(self._sync_pos_ui)
        self.player.durationChanged.connect(self._sync_dur_ui)
        self.player.playbackStateChanged.connect(self._on_playback_state_changed)
        self.player.mediaStatusChanged.connect(self.on_media_status_changed)
        if hasattr(self.player, "errorOccurred"):
            self.player.errorOccurred.connect(self._on_player_error)
        self.slider_progress.position_seek.connect(self.seek_to)
        if hasattr(self, "np_slider_progress"):
            self.np_slider_progress.position_seek.connect(self.seek_to)
        self.track_list.itemDoubleClicked.connect(lambda item: self.play_track_at_row(self.track_list.row(item)))

    def _on_playback_state_changed(self, st):
        swapping = bool(getattr(self, "_swapping_ui", False) and getattr(self, "_eq_swap", None) is not None)
        playing = (st == QMediaPlayer.PlaybackState.PlayingState) or swapping
        if hasattr(self, "_stall_timer"):
            if st == QMediaPlayer.PlaybackState.PlayingState and (
                self.player.source().toString().startswith("http") or bool(getattr(self, "eq_active_file", ""))
            ):
                self._stall_timer.start(2400)
            elif not swapping:
                self._stall_timer.stop()
        self.btn_play.set_playing(playing)
        self.slider_progress.set_playing(playing)
        if hasattr(self, "np_btn_play"):
            self.np_btn_play.set_playing(playing)
        if hasattr(self, "np_slider_progress"):
            self.np_slider_progress.set_playing(playing)
        if hasattr(self, "lyrics_panel"):
            self.lyrics_panel.set_playing(playing)
        self.stage.set_playing(playing)
        if hasattr(self, "page_home") and hasattr(self.page_home, "refresh_hero"):
            self.page_home.refresh_hero()
        if getattr(self, "mpris_bridge", None) is not None:
            mpris_st = "Playing" if st == QMediaPlayer.PlaybackState.PlayingState else (
                "Paused" if st == QMediaPlayer.PlaybackState.PausedState else "Stopped"
            )
            self.mpris_bridge.push_state(status=mpris_st)

    def show_library_context_menu(self, pos):
        item = self.track_list.itemAt(pos)
        if not item:
            return
        row = self.track_list.row(item)
        path = item.data(Qt.ItemDataRole.UserRole)
        raw_t = item.data(Qt.ItemDataRole.ToolTipRole) or item.text().replace("♫  ", "").replace("♥  ", "")
        sd = self._local_song_dict(path, raw_title=raw_t)
        menu = LiquidGlassMenu(self)
        menu.addAction("▶  Play Now", lambda: self.play_track_at_row(row))
        menu.addAction("⏭  Play next", lambda s=sd: self.add_to_queue([s], next_up=True))
        menu.addAction("＋  Add to queue", lambda s=sd: self.add_to_queue([s]))
        menu.addSeparator()
        liked = is_local_track_liked(path)
        like_action = QAction("♡  Remove from Liked Songs" if liked else "♥  Save to Liked Songs", self)
        like_action.triggered.connect(lambda: self.toggle_local_item_like(item))

        info_action = QAction("ℹ️ View Track Details", self)
        info_action.triggered.connect(lambda: self.show_track_details(item))
        
        delete_action = QAction("🗑 Delete Track from Library", self)
        delete_action.triggered.connect(lambda: self.delete_selected_track(item))
        
        menu.addAction(like_action)
        menu.addAction(info_action)
        menu.addSeparator()
        menu.addAction(delete_action)
        menu.exec(self.track_list.mapToGlobal(pos))

    def toggle_local_item_like(self, item):
        path = item.data(Qt.ItemDataRole.UserRole)
        if not path:
            return
        new = not is_local_track_liked(path)
        set_local_track_liked(path, new)
        self._update_track_list_like_icon(path, new)
        if self.current_filepath == path:
            self._sync_heart_ui(new, animate=True)
        self.toast("Added to Liked Songs" if new else "Removed from Liked Songs", 1600)

    def show_track_details(self, item):
        path = item.data(Qt.ItemDataRole.UserRole)
        title = item.data(Qt.ItemDataRole.ToolTipRole) or item.text().replace("♫  ", "").replace("♥  ", "")
        
        file_size = "Unknown"
        file_ext = Path(path).suffix.upper().replace(".", "")
        if os.path.exists(path):
            size_bytes = os.path.getsize(path)
            if size_bytes > 1024 * 1024:
                file_size = f"{size_bytes / (1024 * 1024):.2f} MB"
            else:
                file_size = f"{size_bytes / 1024:.2f} KB"

        details_msg = (
            f"<b>Title:</b> {title}<br><br>"
            f"<b>Format:</b> {file_ext} Audio<br>"
            f"<b>File Size:</b> {file_size}<br><br>"
            f"<b>File Path:</b><br>{path}"
        )
        
        QMessageBox.information(self, "Track Details", details_msg)

    def delete_selected_track(self, item):
        path = item.data(Qt.ItemDataRole.UserRole)
        title = item.data(Qt.ItemDataRole.ToolTipRole) or item.text().replace("♫  ", "").replace("♥  ", "")
        
        reply = QMessageBox.question(
            self, "Delete Track",
            f"Are you sure you want to delete '{title}' from your library and disk?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            if self.current_filepath == path:
                self.player.stop()
                self.player.setSource(QUrl())
                self.current_filepath = ""
                self.current_source = ""
                self._sync_heart_ui(False)
                self.set_display_title("No track loaded")
                self.set_now_cover(None)
            try:
                if os.path.exists(path):
                    os.remove(path)
                conn = sqlite3.connect(DB_PATH)
                conn.cursor().execute("DELETE FROM songs WHERE filepath = ?", (path,))
                conn.commit()
                conn.close()
                self.load_library_from_db()
            except Exception as e:
                QMessageBox.critical(self, "Error", f"Could not delete track:\n{e}")

    def on_media_status_changed(self, status):
        if self._eq_swap is not None:
            if self.player.source().toString() != self._eq_swap[2]:
                return
            if status == QMediaPlayer.MediaStatus.LoadingMedia:
                self._eq_swap[3] = True
                return
            if not self._eq_swap[3]:
                return  # Ignore stale teardown LoadedMedia before LoadingMedia of new source
        if status in (QMediaPlayer.MediaStatus.LoadedMedia, QMediaPlayer.MediaStatus.BufferedMedia):
            spd = float(getattr(self, "_vibe_speed", 1.0) or 1.0)
            if abs(self.player.playbackRate() - spd) > 0.01:
                try:
                    self.player.setPlaybackRate(spd)
                except Exception:
                    pass
        if status == QMediaPlayer.MediaStatus.StalledMedia:
            if hasattr(self, "_stall_timer"):
                self._stall_last_pos = int(self.player.position())
                self._stall_timer.start(450)
        elif status == QMediaPlayer.MediaStatus.BufferedMedia:
            self._stall_attempts = 0
            if hasattr(self, "_stall_timer") and not self.player.source().toString().startswith("http") and not self._eq_swap:
                self._stall_timer.stop()

        ready_for_swap = (
            status == QMediaPlayer.MediaStatus.BufferedMedia
            or (status == QMediaPlayer.MediaStatus.LoadedMedia and self.player.source().isLocalFile())
        )
        if self._eq_swap and ready_for_swap:
            pos, was_playing, _url, _seen = self._eq_swap
            self._eq_swap = None
            def _resume_swapped():
                self._swapping_ui = False
                if self._eq_swap is not None:
                    return
                if pos > 0:
                    self.player.setPosition(pos)
                if was_playing:
                    self.player.play()
                    self._stall_last_pos = -1
                    self._stall_attempts = 0
                    if hasattr(self, "_stall_timer"):
                        self._stall_timer.start(1600)
                    QTimer.singleShot(110, lambda: self.player.play() if self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState and self._eq_swap is None else None)
                else:
                    self._on_playback_state_changed(self.player.playbackState())
                self.cleanup_eq_cache()
            QTimer.singleShot(0, _resume_swapped)
        elif status == QMediaPlayer.MediaStatus.EndOfMedia:
            self._swapping_ui = False
            if hasattr(self, "_stall_timer"):
                self._stall_timer.stop()
            self.on_track_finished()

    def _recover_if_stalled(self):
        """Automatically unstick HTTP streams or post-swap audio so playback never freezes in middle."""
        if getattr(self, "_eq_swap", None) is not None:
            return
        if self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState and self.player.mediaStatus() != QMediaPlayer.MediaStatus.StalledMedia:
            return
        cur_src = self.player.source().toString()
        is_http = cur_src.startswith("http")
        is_eq = bool(getattr(self, "eq_active_file", "")) and self.player.source().isLocalFile()
        if not is_http and not is_eq:
            return
        if self._stall_attempts >= 4:
            if is_eq and self.current_source:
                self.eq_active_file = ""
                cur_pos = max(0, int(self.player.position()))
                tgt = self.current_source
                url = QUrl(tgt) if "://" in tgt else QUrl.fromLocalFile(tgt)
                self._eq_swap = [cur_pos, True, url.toString(), False]
                self.player.stop()
                self.player.setSource(url)
            return
        cur_pos = int(self.player.position())
        stalled_state = (self.player.mediaStatus() == QMediaPlayer.MediaStatus.StalledMedia)
        if not stalled_state and cur_pos > self._stall_last_pos:
            self._stall_last_pos = cur_pos
            if is_http:
                self._stall_timer.start(2600)
            return

        self._stall_attempts += 1
        if is_http and cur_src.startswith("http://127.0.0.1:"):
            stem = os.path.splitext(os.path.basename(cur_src.split("?", 1)[0]))[0]
            cached = get_stream_proxy().find_cached_file(stem)
            if cached and os.path.exists(cached):
                u = QUrl.fromLocalFile(cached)
                self._eq_swap = [max(0, cur_pos), True, u.toString(), False]
                self.player.stop()
                self.player.setSource(u)
                return
        # Kick Qt6 FFmpeg audio sink via Pause -> Play
        self.player.pause()
        QTimer.singleShot(45, self.player.play)
        self._stall_timer.start(1000)

    def _on_player_error(self, error, err_str: str = ""):
        if error == QMediaPlayer.Error.NoError:
            return
        page_url = getattr(self, "_stream_page_url", "")
        if page_url:
            with _RESOLVED_URL_LOCK:
                _RESOLVED_URL_CACHE.pop(page_url, None)
        if err_str:
            self.toast(f"Stream warning: {err_str[:80]}", 2200)

    def fmt(self, ms):
        s = ms // 1000
        m, s = divmod(s, 60)
        return f"{m}:{s:02d}"

    def _start_local_source(self, path: str, raw_title: str = "", keep_queue: bool = False):
        """Start local file playback, syncing library highlight, cover art, lyrics, and recent picks."""
        if not path or not os.path.exists(path):
            return
        title = raw_title or os.path.splitext(os.path.basename(path))[0]
        for i in range(self.track_list.count()):
            if self.track_list.item(i).data(Qt.ItemDataRole.UserRole) == path:
                self.track_list.setCurrentRow(i)
                title = self.track_list.item(i).data(Qt.ItemDataRole.ToolTipRole) or title
                break
        self.current_filepath = path
        self._eq_swap = None
        self._swapping_ui = False
        self._reset_track_progress()
        self._stall_attempts = 0
        self.player.setSource(QUrl.fromLocalFile(path))
        self.player.play()
        self._play_started_monot = time.monotonic()
        self.on_new_source(path)
        artist, clean_t = split_track_title(title)
        self.current_source_name = "Offline"
        self.set_display_title(clean_t or title, artist)
        if keep_queue:
            self.playback_mode = "queue"
            self._sync_heart_enabled(True)
            self.set_now_cover(None)
        else:
            self.on_non_queue_playback("library")
        self._sync_heart_ui(is_local_track_liked(path))
        self.fetch_song_cover(path)
        self.fetch_lyrics_for_track(clean_t or title, artist, source=path, source_label="Offline", raw_title=title)
        self.start_audio_analysis(path)
        base = os.path.splitext(path)[0]
        cov = next((base + ext for ext in (".jpg", ".jpeg", ".png", ".webp") if os.path.exists(base + ext)), "")
        self.record_recent_pick({
            "id": f"local:{path}",
            "name": clean_t or title,
            "artist": _humanize_name(artist) or "Offline",
            "local_path": path,
            "local_title": title,
            "local_cover": cov,
        })

    def play_local_file(self, path: str, raw_title: str = ""):
        self._start_local_source(path, raw_title=raw_title, keep_queue=False)

    def play_track_at_row(self, row: int):
        n = self.track_list.count()
        if not (0 <= row < n):
            return
        lib_songs = []
        for k in range(n):
            item = self.track_list.item(k)
            path = item.data(Qt.ItemDataRole.UserRole)
            title = item.data(Qt.ItemDataRole.ToolTipRole) or item.text().replace("♫  ", "").replace("♥  ", "")
            lib_songs.append(self._local_song_dict(path, raw_title=title))
        self.play_songs(lib_songs, row)

    def start_audio_analysis(self, source: str):
        self.audio_token += 1
        token = self.audio_token
        self.current_spectrum = None
        if self.audio_worker and self.audio_worker.isRunning():
            self.audio_worker.stop()
        src_s = str(source or "")
        if src_s.startswith("http://127.0.0.1:"):
            stem = os.path.splitext(os.path.basename(src_s.split("?", 1)[0]))[0]
            cached = get_stream_proxy().find_cached_file(stem)
            if cached and os.path.exists(cached):
                source = cached
                src_s = cached
        if HAS_AUDIO_BUFFER and getattr(self, "audio_buffer_output", None) is not None and src_s.startswith(("http://", "https://")):
            if src_s.startswith("http://127.0.0.1:"):
                QTimer.singleShot(2800, lambda s=src_s, t=token: self._retry_cached_analysis(s, t))
            return
        worker = AudioAnalysisWorker(source)
        worker.analysis_ready.connect(lambda spec, t=token: self.on_spectrum_ready(spec, t))
        self._keep_worker(worker)
        self.audio_worker = worker
        worker.start()

    def _retry_cached_analysis(self, source: str, token: int):
        if token != self.audio_token or self.current_spectrum is not None:
            return
        stem = os.path.splitext(os.path.basename(str(source).split("?", 1)[0]))[0]
        cached = get_stream_proxy().find_cached_file(stem)
        if cached and os.path.exists(cached):
            worker = AudioAnalysisWorker(cached)
            worker.analysis_ready.connect(lambda spec, t=token: self.on_spectrum_ready(spec, t))
            self._keep_worker(worker)
            self.audio_worker = worker
            worker.start()

    def on_spectrum_ready(self, spec, token: int):
        if token != self.audio_token:
            return
        self.stage.set_spectrum(spec)
        self.current_spectrum = spec
        if str(SETTINGS.get("tone_sync_mode", "auto") or "auto") == "tone" and self._current_audio_tone is None:
            tone = tone_color_from_spectrum(spec)
            if tone is not None:
                self._current_audio_tone = tone
                self._apply_effective_song_sync()
        self._maybe_auto_silence_offset()

    def toggle_playback(self):
        if self.player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.player.pause()
        else:
            if not self.player.source().isEmpty():
                self.player.play()
            elif self.queue:
                self.play_queue_index(0)
            elif self.track_list.count() > 0:
                self.play_track_at_row(0)

    def play_next(self):
        if self.queue:
            rep_mode = "all" if SETTINGS["repeat"] == "one" else SETTINGS["repeat"]
            cur = self.queue_index()
            if cur < 0:
                self.play_queue_index(0)
                return
            j = next_queue_position(cur, len(self.queue), SETTINGS["shuffle"], rep_mode)
            if j is not None:
                self.play_queue_index(j)
            return
        c = self.track_list.currentRow()
        if c + 1 < self.track_list.count():
            self.play_track_at_row(c + 1)
        elif self.track_list.count() > 0:
            self.play_track_at_row(0)

    def play_previous(self):
        if self.queue:
            i = self.queue_index()
            if i < 0:
                self.play_queue_index(0)
                return
            if self.player.position() > 3000 or i <= 0:
                self.seek_to(0)
            else:
                self.play_queue_index(i - 1)
            return
        c = self.track_list.currentRow()
        if self.player.position() > 3000:
            self.seek_to(0)
        elif c - 1 >= 0:
            self.play_track_at_row(c - 1)

    def start_online_search(self):
        q = self.attached_search.search_input.text().strip()
        if not q:
            self.attached_search.animate_dropdown(False)
            return
        
        self.attached_search.results_list.clear()
        self.attached_search.results_list.addItem(QListWidgetItem("Searching online..."))
        self.attached_search.animate_dropdown(True, target_height=60)

        w = SearchWorker(q)
        w.results_signal.connect(self.handle_search_results_finished)
        self._keep_worker(w)
        self.search_worker = w
        w.start()

    def handle_search_results_finished(self, success, res, err):
        self.attached_search.results_list.clear()
        if not success or not res:
            self.attached_search.results_list.addItem(QListWidgetItem("No results found."))
            self.attached_search.animate_dropdown(True, target_height=60)
            return

        for r in res:
            list_item = QListWidgetItem(self.attached_search.results_list)
            widget = SearchResultItemWidget(r['title'], r['duration'], r['url'], is_dark=self.is_dark_mode)
            widget.download_clicked.connect(self.download_track_from_url)
            
            list_item.setSizeHint(widget.sizeHint())
            self.attached_search.results_list.setItemWidget(list_item, widget)
            list_item.setData(Qt.ItemDataRole.UserRole, r['url'])
            list_item.setData(Qt.ItemDataRole.ToolTipRole, r['title'])

        calc_height = min(320, len(res) * 58 + 16)
        self.attached_search.animate_dropdown(True, target_height=calc_height)

    def stream_selected_online_track(self, item):
        url = item.data(Qt.ItemDataRole.UserRole)
        title = item.data(Qt.ItemDataRole.ToolTipRole) or "Online Stream"
        if not url:
            return
        self.attached_search.animate_dropdown(False)
        self.attached_search.search_input.setText("Loading stream...")
        self.play_songs([{
            "id": url,
            "title": title,
            "raw_title": title,
            "url": url,
            "source": "official",
        }], 0)

    def handle_stream_ready(self, success, stream_url, title, err, mode="stream", artist_override="", token=None, qid=None):
        if token is not None and token != self._stream_token:
            return
        if success and stream_url:
            self.current_filepath = ""
            self._eq_swap = None
            self._swapping_ui = False
            self._reset_track_progress()
            self._stall_attempts = 0
            self._play_started_monot = time.monotonic()
            src_qurl = QUrl.fromLocalFile(stream_url) if os.path.exists(str(stream_url)) else QUrl(stream_url)
            self.player.setSource(src_qurl)
            self.player.play()
            self.on_new_source(stream_url)
            thumb_url, uploader = getattr(self, "_pending_stream_meta", ("", ""))
            a, clean_t = split_track_title(title)
            in_queue = (qid is not None and self.queue_current == qid)
            if in_queue:
                self.playback_mode = "queue"
                self.current_source_name = "Official Audio"
            else:
                self.current_source_name = "Home" if mode == "discover" else "Stream"
            self.set_display_title(clean_t or title, artist_override or a or uploader)
            if in_queue:
                self._sync_heart_enabled(True)
                self.set_now_cover(None)
                self.refresh_queue_view()
                self.mark_current_song()
            else:
                self.on_non_queue_playback(mode)
            key = self._stream_page_url or stream_url
            self._sync_heart_ui(is_stream_liked(key))
            if thumb_url:
                self.fetch_song_cover("", image_url=thumb_url)
            else:
                self.set_now_cover(None)
            raw_meta_t, raw_meta_dur = getattr(self, "_pending_stream_raw_meta", ("", 0))
            self._pending_stream_raw_meta = ("", 0)
            self.fetch_lyrics_for_track(
                clean_t or title, artist_override or a or uploader, source=stream_url,
                duration_ms=int(raw_meta_dur or 0),
                source_label=self.current_source_name, raw_title=(raw_meta_t or title),
                page_url=getattr(self, "_stream_page_url", ""),
            )
            self.attached_search.search_input.clear()
            self.attached_search.search_input.setPlaceholderText('Search online music...')
            self.start_audio_analysis(stream_url)
        else:
            self.toast(f"Playback failed: {err or 'unavailable stream'}", 3200)
            if hasattr(self, "page_home"):
                self.page_home.status.setText(f"Could not play “{title}”: {err or 'stream unavailable'}")
            self.attached_search.search_input.clear()

    def download_track_from_url(self, url, dl_format=None, custom_title="", cover_url="", direct_url=""):
        self.attached_search.animate_dropdown(False)
        fmt = dl_format or SETTINGS.get("dl_format", "mp3_320")
        self.toast(f"Downloading ({fmt.upper().replace('_', ' ')})…", 2000)

        w = DownloadWorker(url, dl_format=fmt, custom_title=custom_title,
                           cover_url=cover_url, direct_url=direct_url)
        w.finished_signal.connect(self.handle_download_finished)
        self._keep_worker(w)
        self.download_worker = w
        w.start()

    def handle_download_finished(self, success, path, title):
        if success:
            try:
                conn = sqlite3.connect(DB_PATH)
                conn.cursor().execute(
                    "INSERT INTO songs (title, filepath) VALUES (?, ?) ON CONFLICT(filepath) DO UPDATE SET title = excluded.title",
                    (title, path),
                )
                conn.commit()
                conn.close()
                self.load_library_from_db()
                if HAS_CLOUD and oxygencloud_server is not None:
                    try:
                        oxygencloud_server.rescan_cloud_library()
                    except Exception:
                        pass
                art_d, clean_d = split_track_title(title or os.path.splitext(os.path.basename(path))[0])
                base_d = os.path.splitext(path)[0]
                cov_d = next((base_d + ext for ext in (".jpg", ".jpeg", ".png", ".webp") if os.path.exists(base_d + ext)), "")
                self.record_recent_pick({
                    "id": f"local:{path}",
                    "name": clean_d or title or os.path.basename(path),
                    "artist": _humanize_name(art_d) or "Offline",
                    "local_path": path,
                    "local_title": title,
                    "local_cover": cov_d,
                })
                if hasattr(self, "page_home"):
                    self.load_home()
                self.attached_search.search_input.clear()
                self.attached_search.search_input.setPlaceholderText('Search online music...')
                self.toast(f"Downloaded: {os.path.basename(path)}", 2800)
                if hasattr(self, "page_discover"):
                    self.page_discover.status.setText(f"Saved to Offline library: {os.path.basename(path)}")
            except Exception as e:
                QMessageBox.critical(self, "Error", str(e))
        else:
            QMessageBox.critical(self, "Download Failed", f"Could not download track:\n{path}")
            self.attached_search.search_input.clear()

    def load_library_from_db(self):
        self.track_list.clear()
        conn = sqlite3.connect(DB_PATH)
        for title, path, liked in conn.cursor().execute("SELECT title, filepath, COALESCE(liked, 0) FROM songs ORDER BY id DESC").fetchall():
            item = QListWidgetItem(title)
            item.setSizeHint(QSize(0, 48))
            item.setData(Qt.ItemDataRole.UserRole, path)
            item.setData(Qt.ItemDataRole.UserRole + 1, bool(liked))
            item.setData(Qt.ItemDataRole.ToolTipRole, title)
            self.track_list.addItem(item)
        conn.close()
        self._loaded.discard("home")
        if hasattr(self, "page_home") and not self.client and self.current_nav and self.current_nav[0] == "home":
            self.load_home()

    # ---- Oxygen AI Assistant & Official Alexa Integration ----
    def _speak_reply(self, msg: str):
        if not msg or not SETTINGS.get("assistant_tts", False):
            return
        eb = shutil.which("espeak-ng") or shutil.which("espeak")
        if not eb:
            return
        try:
            subprocess.Popen(
                [eb, "-s", "168", msg[:240]],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL,
                **_subproc_popen_kwargs(),
            )
        except Exception:
            pass

    def open_assistant_dialog(self, _checked=False):
        dlg = getattr(self, "_assistant_dlg", None)
        if dlg is not None and dlg.isVisible():
            dlg.raise_()
            dlg.activateWindow()
            return
        self._assistant_dlg = OxygenAssistantDialog(self)
        self._assistant_dlg.show()

    def open_alexa_dialog(self, _checked=False):
        dlg = getattr(self, "_alexa_dlg", None)
        if dlg is not None and dlg.isVisible():
            dlg.raise_()
            dlg.activateWindow()
            return
        self._alexa_dlg = AlexaSetupDialog(self)
        self._alexa_dlg.show()

    # ---- In-App Updater & Auto-Update ----
    def _sync_update_ui(self):
        st = getattr(self, "_update_state", {}) or {}
        info = st.get("info") or {}
        if hasattr(self, "page_home") and hasattr(self.page_home, "btn_hero_update"):
            btn = self.page_home.btn_hero_update
            if info.get("has_update"):
                btn.setText(f"Update v{info.get('latest_version')}")
                btn.show()
            else:
                btn.hide()
        dlg = getattr(self, "_customize", None)
        if dlg is not None and dlg.isVisible() and hasattr(dlg, "sync_update_state"):
            dlg.sync_update_state()

    def open_update_dialog(self, _checked=False, auto_check: bool = True):
        self.open_customize(section="updates")
        if auto_check and not (self._update_state or {}).get("busy"):
            self.check_for_updates(manual=True)

    def check_for_updates(self, manual: bool = False):
        if self._update_state.get("busy"):
            return
        self._update_state["busy"] = True
        self._update_state["status"] = "Checking GitHub for updates…"
        self._sync_update_ui()

        w = UpdateCheckWorker()
        w.checked.connect(lambda ok, info, err, m=manual: self._on_update_checked(ok, info, err, m))
        self._keep_worker(w)
        w.start()

    def _on_update_checked(self, ok: bool, info: dict, err: str, manual: bool):
        self._update_state["busy"] = False
        if not ok:
            self._update_state["status"] = err or "Update check failed."
            self._sync_update_ui()
            if manual:
                self.toast(self._update_state["status"], 2400)
            return
        self._update_state["info"] = info
        lv = info.get("latest_version") or APP_VERSION
        if info.get("has_update"):
            self._update_state["status"] = f"Update available: v{lv} (installed: v{APP_VERSION})"
            self._sync_update_ui()
            if SETTINGS.get("auto_download_update", False) and not self._update_state.get("artifact"):
                self.download_and_install_update(install_after=False)
            elif manual or SETTINGS.get("skipped_version") != lv:
                self.toast(f"OxygenMusic v{lv} is available — open Settings -> Updates to install", 3200)
        else:
            self._update_state["status"] = f"OxygenMusic v{APP_VERSION} is up to date."
            self._sync_update_ui()
            if manual:
                self.toast(self._update_state["status"], 2000)

    def download_and_install_update(self, install_after: bool = True):
        if self._update_state.get("busy"):
            return
        info = self._update_state.get("info")
        if not info:
            self._update_state["busy"] = True
            self._update_state["status"] = "Fetching latest release info…"
            self._sync_update_ui()
            w = UpdateCheckWorker()
            w.checked.connect(lambda ok, inf, err: (
                self._update_state.update({"busy": False, "info": inf if ok else None}),
                self.download_and_install_update(install_after) if ok and inf else (
                    self._update_state.update({"status": err or "Could not fetch update info."}),
                    self._sync_update_ui()
                )
            ))
            self._keep_worker(w)
            w.start()
            return

        art = self._update_state.get("artifact") or {}
        if (
            install_after
            and art
            and str(art.get("version") or "") == str(info.get("latest_version") or "")
            and (
                (art.get("pkg_path") and os.path.exists(str(art["pkg_path"])))
                or (art.get("src_dir") and os.path.isdir(str(art["src_dir"])))
            )
        ):
            self._start_update_install(art)
            return

        self._update_state["busy"] = True
        self._update_state["progress"] = 5
        self._update_state["status"] = f"Downloading v{info.get('latest_version', 'latest')}…"
        self._sync_update_ui()

        dw = UpdateDownloadWorker(info)
        dw.progress.connect(lambda pct, msg: (
            self._update_state.update({"progress": pct, "status": msg}),
            self._sync_update_ui()
        ))
        dw.finished_update.connect(lambda ok, art, err, inst=install_after: self._on_update_downloaded(ok, art, err, inst))
        self._keep_worker(dw)
        dw.start()

    def _start_update_install(self, artifact: dict, sudo_password: str = ""):
        ver = artifact.get("version") or "latest"
        self._update_state["busy"] = True
        self._update_state["progress"] = 100
        self._update_state["status"] = f"Installing verified v{ver}…"
        self._sync_update_ui()
        iw = UpdateInstallWorker(artifact, sudo_password=sudo_password)
        iw.needs_auth.connect(self._on_update_needs_auth)
        iw.finished_install.connect(self._on_update_installed)
        self._keep_worker(iw)
        iw.start()

    def _on_update_needs_auth(self, artifact: dict, reason: str):
        self._update_state["busy"] = False
        ver = (artifact or {}).get("version") or "latest"
        self._update_state["status"] = f"{reason} (v{ver})"
        self._sync_update_ui()
        pw, ok = QInputDialog.getText(
            self,
            f"Install OxygenMusic v{ver}",
            f"{reason}\n\nPassword:",
            QLineEdit.EchoMode.Password,
        )
        if ok and pw:
            self._start_update_install(artifact, sudo_password=pw)
            pw = ""
            return
        pw = ""
        pkg = (artifact or {}).get("pkg_path") or ""
        msg = f"Administrator permission needed for v{ver}.\nRun: sudo pacman -U \"{pkg}\"" if pkg else "Administrator permission needed."
        self._update_state["status"] = msg
        self._sync_update_ui()
        if pkg:
            QApplication.clipboard().setText(f'sudo pacman -U "{pkg}"')
            self.toast("Install canceled — pacman command copied to clipboard", 3200)

    def _on_update_downloaded(self, ok: bool, artifact: dict, err: str, install_after: bool):
        if not ok:
            self._update_state["busy"] = False
            self._update_state["progress"] = 0
            self._update_state["status"] = f"Download failed: {err}"
            self._sync_update_ui()
            self.toast(self._update_state["status"], 2800)
            return
        self._update_state["artifact"] = artifact
        ver = artifact.get("version") or "latest"
        if not install_after:
            self._update_state["busy"] = False
            self._update_state["progress"] = 100
            self._update_state["status"] = f"v{ver} downloaded — click Install v{ver} Now to apply."
            self._sync_update_ui()
            self.toast(f"Update v{ver} downloaded and ready to install!", 2600)
            return

        self._start_update_install(artifact)

    def _on_update_installed(self, ok: bool, needs_restart: bool, msg: str):
        self._update_state["busy"] = False
        self._update_state["needs_restart"] = bool(ok and needs_restart)
        self._update_state["status"] = msg
        self._sync_update_ui()
        if ok:
            self.toast(msg, 3200)
        else:
            pkg = (self._update_state.get("artifact") or {}).get("pkg_path")
            if pkg:
                QApplication.clipboard().setText(f'sudo pacman -U "{pkg}"')
            self.toast("Update not installed yet — check Settings -> Updates", 3200)

    def restart_application(self):
        self._cleanup_on_exit()
        bin_p = Path("/usr/bin/oxygenmusic")
        cur_p = Path(__file__).resolve()
        target = str(bin_p) if (bin_p.exists() and bin_p.resolve() == cur_p) else str(cur_p)
        os.execv(sys.executable, [sys.executable, target])

    def execute_ai_command(self, text: str, callback=None) -> str:
        """Parse and execute an Alexa-style song or playback command on OxygenMusic."""
        raw = str(text or "").strip()
        ql = raw.lower()

        def _done(msg: str) -> str:
            self._speak_reply(msg)
            self.toast(msg, 2200)
            return msg

        if not ql:
            return _done("Say or type a command such as 'play Aasa Kooda'.")

        if any(k in ql for k in ("open alexa", "alexa setup", "alexa skill", "connect alexa")):
            self.open_alexa_dialog()
            return _done("Opening Official Amazon Alexa Skill setup.")

        if any(k in ql for k in ("download update", "install update", "install latest update")):
            self.open_update_dialog(auto_check=False)
            self.download_and_install_update()
            return _done("Downloading the latest OxygenMusic update.")

        if any(k in ql for k in ("check update", "check for update", "update app", "auto update", "latest version", "update oxygen")):
            self.open_update_dialog(auto_check=True)
            return _done("Checking GitHub for OxygenMusic updates.")

        if ql in ("what song is playing", "what's playing", "current song", "song info"):
            t = self.current_title if self.current_title and self.current_title != "No track loaded" else ""
            if not t:
                return _done("Nothing is currently playing.")
            art = f" by {self.current_sub}" if self.current_sub else ""
            return _done(f"Now playing {t}{art}.")

        if any(k in ql for k in ("pause", "stop music", "stop song")) or ql == "stop":
            self.player.pause()
            return _done("Playback paused.")

        if ql in ("resume", "unpause", "continue", "play") or "resume music" in ql:
            self.toggle_playback() if self.player.playbackState() != QMediaPlayer.PlaybackState.PlayingState else None
            return _done("Resuming playback.")

        if any(k in ql for k in ("next song", "skip song", "next track")) or ql in ("next", "skip"):
            self.play_next()
            return _done("Skipped to the next song.")

        if any(k in ql for k in ("previous song", "prev song", "previous track")) or ql in ("previous", "prev"):
            self.play_previous()
            return _done("Playing the previous song.")

        if "shuffle on" in ql or ql == "shuffle":
            if not SETTINGS["shuffle"]:
                self.toggle_shuffle()
            return _done("Shuffle enabled.")
        if "shuffle off" in ql:
            if SETTINGS["shuffle"]:
                self.toggle_shuffle()
            return _done("Shuffle turned off.")

        if "repeat one" in ql or "loop song" in ql:
            SETTINGS["repeat"] = "all"
            self.cycle_repeat()
            return _done("Repeat one enabled.")
        if "repeat all" in ql or "loop all" in ql:
            SETTINGS["repeat"] = "off"
            self.cycle_repeat()
            return _done("Repeat all enabled.")
        if "repeat off" in ql:
            SETTINGS["repeat"] = "one"
            self.cycle_repeat()
            return _done("Repeat turned off.")

        # Volume control
        m_vol = re.search(r"volume(?:\s+to)?\s+(\d{1,3})", ql)
        if m_vol:
            v = max(0, min(100, int(m_vol.group(1))))
            self.vol_slider.setValue(v)
            return _done(f"Volume set to {v}%.")
        if "volume up" in ql or "louder" in ql:
            v = min(100, self.vol_slider.value() + 15)
            self.vol_slider.setValue(v)
            return _done(f"Volume increased to {v}%.")
        if "volume down" in ql or "quieter" in ql:
            v = max(0, self.vol_slider.value() - 15)
            self.vol_slider.setValue(v)
            return _done(f"Volume lowered to {v}%.")
        if "mute" in ql and "unmute" not in ql:
            self.vol_slider.setValue(0)
            return _done("Muted audio.")
        if "unmute" in ql:
            if self.vol_slider.value() == 0:
                self.vol_slider.setValue(75)
            return _done("Unmuted audio.")

        # Seek controls
        m_seek = re.search(r"(?:seek|jump|go)(?:\s+to)?\s+(\d+):(\d{2})", ql)
        if m_seek:
            ms = (int(m_seek.group(1)) * 60 + int(m_seek.group(2))) * 1000
            self.seek_to(ms)
            return _done(f"Jumped to {m_seek.group(1)}:{m_seek.group(2)}.")
        m_fwd = re.search(r"(?:forward|ahead|skip)\s+(\d+)\s*(?:sec|secs|second|seconds|s)?", ql)
        if m_fwd and "song" not in ql:
            sec = int(m_fwd.group(1))
            self.seek_to(max(0, int(self.player.position()) + sec * 1000))
            return _done(f"Skipped forward {sec} seconds.")
        m_rwd = re.search(r"(?:rewind|back)\s+(\d+)\s*(?:sec|secs|second|seconds|s)?", ql)
        if m_rwd and "song" not in ql:
            sec = int(m_rwd.group(1))
            self.seek_to(max(0, int(self.player.position()) - sec * 1000))
            return _done(f"Rewound {sec} seconds.")

        # AI Enhancement commands
        if "ai" in ql and any(k in ql for k in ("off", "disable", "turn off")):
            self.set_ai_enhance_enabled(False)
            return _done("AI Audio Enhancement turned off.")
        if "ai " in ql or "enhance" in ql or "master" in ql:
            for k in ("vocal", "bass", "hires", "studio"):
                if k in ql or (k == "hires" and "hi-res" in ql):
                    self.set_ai_enhance_profile(k)
                    return _done(f"AI Audio Enhancement switched to {k.title()} profile.")
            if any(k in ql for k in ("turn on", "enable", "ai enhance", "enhance audio")):
                self.set_ai_enhance_enabled(True)
                return _done("AI Audio Enhancement enabled.")

        # Dolby Atmos commands
        if "atmos" in ql:
            if any(k in ql for k in ("off", "disable")):
                self.set_atmos_enabled(False)
                return _done("Dolby Atmos turned off.")
            for k in ("headphone", "cinema", "live", "music"):
                if k in ql:
                    self.set_atmos_profile(k)
                    return _done(f"Dolby Atmos switched to {k.title()} spatial profile.")
            self.set_atmos_enabled(True)
            return _done("Dolby Atmos Spatial Audio enabled.")

        # Vibe / Sleep Timer / Seek / Download / Like / Views
        if "slowed" in ql:
            rvb = "reverb" in ql
            self.set_vibe_mode(0.85, rvb, "Late Night" if rvb else None, "Slowed + Reverb" if rvb else "Slowed")
            return _done("Slowed mode activated.")
        if "sped up" in ql or "nightcore" in ql:
            self.set_vibe_mode(1.16, False, None, "Sped Up")
            return _done("Sped up mode activated.")
        if "normal speed" in ql:
            self.set_vibe_mode(1.0, False, "Flat", "Normal")
            return _done("Reset speed and vibe to normal.")

        m_sleep = re.search(r"sleep(?:\s+timer)?\s+(?:for\s+)?(\d+)\s*(?:min|minute|minutes)?", ql)
        if m_sleep:
            mins = max(1, min(240, int(m_sleep.group(1))))
            self.set_sleep_timer("minutes", mins)
            return _done(f"Sleep timer set for {mins} minutes.")

        if "like" in ql and "liked" not in ql and "unlike" not in ql and "dislike" not in ql:
            self.toggle_like()
            return _done("Updated liked status.")
        if "unlike" in ql or "remove like" in ql:
            self.toggle_like()
            return _done("Updated liked status.")

        if "download" in ql:
            i = self.queue_index()
            if self.playback_mode == "queue" and 0 <= i < len(self.queue) and (self.queue[i].get("url") or self.queue[i].get("direct_url")):
                tr = self.queue[i]
                fmt = "flac" if "flac" in ql else ("m4a" if "m4a" in ql else "mp3_320")
                self.download_track_from_url(
                    tr.get("url") or tr.get("direct_url"), dl_format=fmt,
                    custom_title=f"{tr.get('artist', '')} - {tr.get('title', 'Track')}".strip(" -"),
                    cover_url=tr.get("cover") or "", direct_url=tr.get("direct_url") or "",
                )
                return _done(f"Downloading {tr.get('title', 'song')} as {fmt.upper().replace('_', ' ')}.")
            return _done("Play an online official song first to download it.")

        if "open queue" in ql or "show queue" in ql:
            if not self.queue_panel.is_open():
                self.toggle_queue()
            return _done("Opened your playback queue.")
        if "show lyrics" in ql or "open now playing" in ql:
            self.navigate("now")
            return _done("Opened Now Playing & Lyrics.")
        if "go home" in ql or "open home" in ql:
            self.navigate("home")
            return _done("Switched to Home.")

        # Liked Songs / Offline Library playback
        if any(k in ql for k in ("play liked", "my liked", "liked songs", "favorites", "favourite")):
            songs = self.collect_all_liked_songs()
            if songs:
                self.play_songs(songs, 0)
                return _done(f"Playing {len(songs)} liked songs starting with {songs[0]['title']}.")
            return _done("You have no liked songs saved yet.")

        if any(k in ql for k in ("offline mix", "play offline", "my offline", "my library", "downloaded songs")):
            self.play_offline_mix()
            return _done("Playing your offline library mix.")

        # Search query without autoplay
        if ql.startswith("search "):
            q = raw[7:].strip()
            if q:
                self.navigate("search", {"q": q, "source": "all"})
                return _done(f"Showing search results for {q}.")

        # Play / Queue / Play Next natural-language music search
        enqueue_only = False
        next_up = False
        query = raw
        m_next = re.match(r"^(?:play\s+next|queue\s+next)\s+(.+)$", ql)
        m_add = re.match(r"^(?:add|queue)\s+(.+?)(?:\s+to\s+queue)?$", ql)
        m_play = re.match(r"^(?:play|stream|put\s+on|listen\s+to)\s+(?:song\s+|track\s+)?(.+)$", ql)
        if m_next:
            enqueue_only = True
            next_up = True
            query = raw[len(raw) - len(m_next.group(1)):].strip()
        elif m_add:
            enqueue_only = True
            query = re.sub(r"\s+to\s+queue$", "", m_add.group(1), flags=re.I).strip()
        elif m_play:
            query = raw[len(raw) - len(m_play.group(1)):].strip()

        if query:
            w = DiscoverSearchWorker(query, source="official", limit=20)

            def _on_found(ok, res, err, q=query, enq=enqueue_only, nxt=next_up):
                if ok and res:
                    if enq:
                        self.add_to_queue([res[0]], next_up=nxt)
                        msg = f"Queued {res[0]['title']} by {res[0]['artist']}" + (" to play next." if nxt else ".")
                    else:
                        self.play_songs(res[:15], 0)
                        msg = f"Playing {res[0]['title']} by {res[0]['artist']}."
                else:
                    msg = f"Could not find {q}: {err or 'no matches'}"
                self._speak_reply(msg)
                self.toast(msg, 2200)
                if callback is not None:
                    callback(msg)

            w.results_signal.connect(_on_found)
            self._keep_worker(w)
            w.start()
            return f"Searching official studio tracks for '{query}'..."

        return _done("Try saying 'play Aasa Kooda', 'add Believer to queue', 'turn on AI enhance', or 'enable Dolby Atmos'.")

    def filter_library(self, text: str):
        for i in range(self.track_list.count()):
            item = self.track_list.item(i)
            item.setHidden(text.lower() not in (item.data(Qt.ItemDataRole.ToolTipRole) or item.text()).lower())

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in ("--update", "update"):
        upd_bin = shutil.which("oxyupdate") or "/usr/bin/oxyupdate"
        if os.path.exists(upd_bin):
            os.execv(upd_bin, [upd_bin] + sys.argv[2:])
        print(f"OxygenMusic v{APP_VERSION} — run 'oxyupdate' in terminal once installed.")
        sys.exit(0)
    if IS_WINDOWS:
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("OxygenMusic.Desktop.Player.2")
        except Exception:
            pass
    app = QApplication(sys.argv)
    app.setApplicationName("oxygenmusic")
    app.setApplicationDisplayName("OxygenMusic")
    app.setDesktopFileName("oxygenmusic")          # matches oxygenmusic.desktop (icon + taskbar grouping)
    window = OxygenMusic()
    window.show()
    sys.exit(app.exec())
