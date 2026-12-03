#!/usr/bin/env python3
"""
OxygenCloud Server — Self-hosted personal music cloud & artwork server for OxygenMusic.
Provides:
  - Native OxygenCloud REST API (/api/health, /api/songs, /api/art, /api/stream/<id>, /api/upload, /api/rescan)
  - OpenSubsonic-compatible REST API (/rest/*.view) so OxygenMusic's server library connects directly
  - HTTP 206 byte-range audio streaming for instant seeking across desktop & mobile browsers
  - Cached HD artwork & artist/singer portrait resolver (Deezer + iTunes India)
  - Built-in ColorOS 17 Liquid Glass Web Player at http://<host>:<port>/
"""

import hashlib
import html
import json
import mimetypes
import os
import re
import shutil
import socket
import sqlite3
import threading
import time
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlparse

import requests

APP_DIR = Path.home() / ".local" / "share" / "oxygenmusic"
CLOUD_STORAGE_DIR = APP_DIR / "cloud_storage"
CLOUD_ART_DIR = APP_DIR / "cloud_cache" / "art"
CLOUD_DB_PATH = APP_DIR / "oxygencloud.db"
LEGACY_DB_PATH = APP_DIR / "library.db"

AUDIO_EXTS = {".mp3", ".flac", ".m4a", ".aac", ".ogg", ".opus", ".wav", ".webm"}
_SYNC_LOCK = threading.Lock()
_ART_LOCKS: dict[str, threading.Lock] = {}
_ART_LOCKS_GUARD = threading.Lock()


def ensure_cloud_dirs():
    APP_DIR.mkdir(parents=True, exist_ok=True)
    CLOUD_STORAGE_DIR.mkdir(parents=True, exist_ok=True)
    CLOUD_ART_DIR.mkdir(parents=True, exist_ok=True)


def get_lan_ips() -> list[str]:
    ips = ["127.0.0.1"]
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        if ip and ip not in ips:
            ips.append(ip)
    except Exception:
        pass
    try:
        for res in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = res[4][0]
            if ip and not ip.startswith("127.") and ip not in ips:
                ips.append(ip)
    except Exception:
        pass
    return ips


def _split_meta_from_filename(raw: str) -> tuple[str, str]:
    base = Path(raw).stem
    base = re.sub(r'[｜|•].*$', '', base).strip()
    parts = [p.strip() for p in re.split(r'\s+-\s+', base, maxsplit=1) if p.strip()]
    if len(parts) == 2:
        art, title = parts[0], parts[1]
    else:
        art, title = "", base
    art = re.sub(r'(?i)\s*-?\s*(topic|vevo)$', '', art).lstrip('@').strip()
    # Ignore obvious movie prefix tokens like "O.M" unless no better tag exists
    if art.upper() in ("O.M", "OM", "OST"):
        art = "Sai Abhyankkar" if "fa fa" in title.lower() else "Tamil Hits"
    return art or "OxygenCloud", title or Path(raw).stem


def init_cloud_db():
    ensure_cloud_dirs()
    conn = sqlite3.connect(CLOUD_DB_PATH, timeout=10)
    cur = conn.cursor()
    cur.execute("""
        CREATE TABLE IF NOT EXISTS cloud_tracks (
            id TEXT PRIMARY KEY,
            title TEXT NOT NULL,
            artist TEXT NOT NULL,
            album TEXT NOT NULL,
            filepath TEXT UNIQUE NOT NULL,
            duration INTEGER DEFAULT 0,
            liked INTEGER DEFAULT 0,
            plays INTEGER DEFAULT 0,
            cover_path TEXT DEFAULT '',
            added_at REAL DEFAULT 0
        )
    """)
    conn.commit()
    conn.close()


def _find_sidecar_cover(filepath: str) -> str:
    stem = os.path.splitext(filepath)[0]
    for ext in (".jpg", ".jpeg", ".png", ".webp"):
        if os.path.exists(stem + ext):
            return stem + ext
    return ""


def _probe_duration_sec(filepath: str) -> int:
    try:
        from mutagen import File as MutagenFile  # optional
        mf = MutagenFile(filepath)
        if mf is not None and getattr(mf, "info", None) is not None:
            return max(0, int(round(float(mf.info.length or 0))))
    except Exception:
        pass
    return 0


def rescan_cloud_library() -> int:
    """Index songs from OxygenMusic library DB + APP_DIR + CLOUD_STORAGE_DIR."""
    init_cloud_db()
    with _SYNC_LOCK:
        legacy_meta: dict[str, tuple[str, int]] = {}
        if LEGACY_DB_PATH.exists():
            try:
                lconn = sqlite3.connect(LEGACY_DB_PATH, timeout=5)
                for title, fp, liked in lconn.cursor().execute(
                    "SELECT title, filepath, COALESCE(liked, 0) FROM songs"
                ).fetchall():
                    if fp:
                        legacy_meta[fp] = (title or "", int(liked or 0))
                lconn.close()
            except Exception:
                pass

        found: dict[str, tuple[str, int]] = {}
        for fp, meta in legacy_meta.items():
            if os.path.exists(fp):
                found[fp] = meta
        for root_dir in (APP_DIR, CLOUD_STORAGE_DIR):
            if not root_dir.exists():
                continue
            for p in root_dir.iterdir():
                if p.is_file() and p.suffix.lower() in AUDIO_EXTS:
                    fp = str(p)
                    if fp not in found:
                        found[fp] = (p.stem, 0)

        conn = sqlite3.connect(CLOUD_DB_PATH, timeout=10)
        cur = conn.cursor()
        existing = {row[0]: row for row in cur.execute("SELECT filepath, liked, plays, duration FROM cloud_tracks").fetchall()}

        # Remove missing files
        for fp in list(existing.keys()):
            if fp not in found:
                cur.execute("DELETE FROM cloud_tracks WHERE filepath = ?", (fp,))

        now = time.time()
        for fp, (raw_title, leg_liked) in found.items():
            tid = "trk_" + hashlib.md5(fp.encode("utf-8")).hexdigest()[:12]
            art, clean_t = _split_meta_from_filename(raw_title or Path(fp).stem)
            prev = existing.get(fp)
            liked = int(bool(leg_liked or (prev[1] if prev else 0)))
            plays = int(prev[2] if prev else 0)
            dur = int(prev[3] if (prev and prev[3] > 0) else _probe_duration_sec(fp))
            cov = _find_sidecar_cover(fp)
            album = "Liked Cloud Tracks" if liked else "OxygenCloud Library"
            cur.execute(
                """
                INSERT INTO cloud_tracks (id, title, artist, album, filepath, duration, liked, plays, cover_path, added_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(filepath) DO UPDATE SET
                    title = excluded.title,
                    artist = excluded.artist,
                    album = excluded.album,
                    duration = CASE WHEN excluded.duration > 0 THEN excluded.duration ELSE cloud_tracks.duration END,
                    cover_path = excluded.cover_path,
                    liked = MAX(cloud_tracks.liked, excluded.liked)
                """,
                (tid, clean_t, art, album, fp, dur, liked, plays, cov, now),
            )
        conn.commit()
        count = cur.execute("SELECT COUNT(*) FROM cloud_tracks").fetchone()[0]
        conn.close()
        return int(count)


def _fetch_art_bytes(kind: str, name: str, query: str = "") -> tuple[bytes, str] | None:
    """Resolve and cache real HD artist portraits (Deezer) or playlist/song art (iTunes India)."""
    ensure_cloud_dirs()
    key = hashlib.md5(f"{kind}|{name.lower().strip()}|{query.lower().strip()}".encode("utf-8")).hexdigest()[:16]
    cache_jpg = CLOUD_ART_DIR / f"{key}.jpg"
    if cache_jpg.exists() and cache_jpg.stat().st_size > 1000:
        return cache_jpg.read_bytes(), "image/jpeg"

    with _ART_LOCKS_GUARD:
        lock = _ART_LOCKS.setdefault(key, threading.Lock())
    with lock:
        if cache_jpg.exists() and cache_jpg.stat().st_size > 1000:
            return cache_jpg.read_bytes(), "image/jpeg"

        img_url = ""
        search_term = (query or name).strip()
        try:
            if kind in ("artist", "singer"):
                r = requests.get(
                    "https://api.deezer.com/search/artist",
                    params={"q": search_term, "limit": 1},
                    timeout=6,
                )
                if r.ok:
                    data = (r.json() or {}).get("data") or []
                    if data:
                        img_url = data[0].get("picture_xl") or data[0].get("picture_big") or data[0].get("picture_medium") or ""
            if not img_url:
                r = requests.get(
                    "https://itunes.apple.com/search",
                    params={"term": search_term, "media": "music", "entity": "song", "country": "in", "limit": 3},
                    timeout=6,
                )
                if r.ok:
                    results = (r.json() or {}).get("results") or []
                    if results:
                        raw_art = results[0].get("artworkUrl100") or ""
                        if raw_art:
                            img_url = raw_art.replace("100x100bb", "600x600bb")
            if not img_url and kind not in ("artist", "singer"):
                r = requests.get(
                    "https://api.deezer.com/search",
                    params={"q": search_term, "limit": 1},
                    timeout=6,
                )
                if r.ok:
                    data = (r.json() or {}).get("data") or []
                    if data:
                        alb = data[0].get("album") or {}
                        img_url = alb.get("cover_xl") or alb.get("cover_big") or ""
            if img_url:
                ir = requests.get(img_url, timeout=8)
                if ir.ok and len(ir.content) > 1000:
                    cache_jpg.write_bytes(ir.content)
                    return ir.content, ir.headers.get("Content-Type", "image/jpeg").split(";")[0]
        except Exception:
            pass
    return None


def _rows_to_songs(rows) -> list[dict]:
    out = []
    for tid, title, artist, album, fp, dur, liked, plays, cov, added in rows:
        cov_id = tid if cov and os.path.exists(cov) else f"q:{artist} {title}"
        out.append({
            "id": tid,
            "title": title,
            "artist": artist,
            "album": album,
            "duration": int(dur or 0),
            "liked": bool(liked),
            "starred": bool(liked),
            "plays": int(plays or 0),
            "filepath": fp,
            "cover": cov_id,
            "added_at": added,
        })
    return out


def _subsonic_song(s: dict) -> dict:
    ext = Path(s["filepath"]).suffix.lstrip(".").lower() or "mp3"
    return {
        "id": s["id"],
        "parent": "alb_" + hashlib.md5(s["album"].encode("utf-8")).hexdigest()[:10],
        "isDir": False,
        "title": s["title"],
        "album": s["album"],
        "artist": s["artist"],
        "track": 1,
        "duration": max(0, int(s["duration"])),
        "coverArt": s["id"],
        "suffix": ext,
        "contentType": mimetypes.guess_type(s["filepath"])[0] or "audio/mpeg",
        "starred": "2026-01-01T00:00:00Z" if s["liked"] else None,
        "type": "music",
    }


WEB_PLAYER_HTML = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<title>OxygenCloud · ColorOS 17 Liquid Glass</title>
<style>
:root { color-scheme: dark; }
*{box-sizing:border-box;font-family:-apple-system,'SF Pro Display','Inter',sans-serif;}
body{margin:0;min-height:100vh;background:radial-gradient(circle at 18% 15%,rgba(255,255,255,.08),transparent 42%),radial-gradient(circle at 82% 85%,rgba(235,0,41,.14),transparent 48%),#07080d;color:#f8fafc;padding:24px;}
.wrap{max-width:1040px;margin:0 auto;}
.glass{background:linear-gradient(145deg,rgba(255,255,255,.10),rgba(255,255,255,.03));backdrop-filter:blur(28px) saturate(165%);border:1px solid rgba(255,255,255,.16);border-radius:24px;box-shadow:0 24px 60px rgba(0,0,0,.52);}
.hero{padding:24px 28px;display:flex;align-items:center;justify-content:space-between;gap:16px;flex-wrap:wrap;margin-bottom:20px;}
h1{margin:0;font-size:26px;font-weight:800;letter-spacing:-.5px;}
.sub{color:rgba(226,232,240,.68);font-size:13px;margin-top:4px;}
.btn{border:1px solid rgba(255,255,255,.22);background:rgba(255,255,255,.12);color:#fff;padding:10px 18px;border-radius:999px;font-weight:600;cursor:pointer;font-size:13px;transition:.18s;}
.btn:hover{background:rgba(255,255,255,.22);transform:translateY(-1px);}
.btn.primary{background:linear-gradient(180deg,#fff,#e2e8f0);color:#0f172a;border:none;}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(290px,1fr));gap:14px;margin-bottom:90px;}
.card{padding:14px;display:flex;align-items:center;gap:14px;cursor:pointer;transition:.2s;}
.card:hover{background:rgba(255,255,255,.14);transform:translateY(-2px);}
.art{width:56px;height:56px;border-radius:14px;object-fit:cover;background:rgba(255,255,255,.08);flex-shrink:0;}
.meta{min-width:0;flex:1;}
.t{font-weight:700;font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}
.a{color:rgba(226,232,240,.65);font-size:12px;margin-top:3px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}
.bar{position:fixed;left:24px;right:24px;bottom:18px;max-width:1040px;margin:0 auto;padding:14px 20px;display:flex;align-items:center;gap:16px;}
audio{flex:1;height:36px;filter:invert(1) hue-rotate(180deg) opacity(.9);}
input[type=file]{display:none;}
</style>
</head>
<body>
<div class="wrap">
  <div class="glass hero">
    <div>
      <h1>OxygenCloud</h1>
      <div class="sub" id="stat">Personal Cloud Server · Streaming FLAC & MP3</div>
    </div>
    <div style="display:flex;gap:10px;align-items:center;">
      <label class="btn primary">+ Upload Song<input type="file" id="up" accept="audio/*" multiple/></label>
      <button class="btn" onclick="loadSongs()">Refresh</button>
    </div>
  </div>
  <div class="grid" id="list"></div>
</div>
<div class="glass bar">
  <img class="art" id="pArt" src=""/>
  <div style="min-width:160px;max-width:240px;">
    <div class="t" id="pTitle">Select a song</div>
    <div class="a" id="pArtist">OxygenCloud</div>
  </div>
  <audio id="aud" controls autoplay></audio>
</div>
<script>
async function loadSongs(){
  const r = await fetch('/api/songs'); const d = await r.json();
  document.getElementById('stat').textContent = `${d.songs.length} cloud songs ready · LAN streaming enabled`;
  const el = document.getElementById('list'); el.innerHTML = '';
  d.songs.forEach(s => {
    const c = document.createElement('div');
    c.className = 'glass card';
    const art = `/api/art?id=${encodeURIComponent(s.id)}&kind=song&name=${encodeURIComponent(s.title)}&q=${encodeURIComponent(s.artist+' '+s.title)}`;
    c.innerHTML = `<img class="art" src="${art}"/><div class="meta"><div class="t">${s.title}</div><div class="a">${s.artist}</div></div>`;
    c.onclick = () => {
      document.getElementById('pArt').src = art;
      document.getElementById('pTitle').textContent = s.title;
      document.getElementById('pArtist').textContent = s.artist;
      document.getElementById('aud').src = `/api/stream/${encodeURIComponent(s.id)}`;
    };
    el.appendChild(c);
  });
}
document.getElementById('up').addEventListener('change', async (e) => {
  for (const f of e.target.files) {
    await fetch(`/api/upload?filename=${encodeURIComponent(f.name)}`, { method:'POST', body: f });
  }
  loadSongs();
});
loadSongs();
</script>
</body>
</html>"""


class OxygenCloudHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, format, *args):
        return  # Keep OxygenMusic desktop stdout clean

    def _send_json(self, payload: dict, status: int = 200):
        body = json.dumps(payload).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(body)

    def _send_bytes(self, data: bytes, ctype: str, status: int = 200, cache_sec: int = 0):
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Access-Control-Allow-Origin", "*")
        if cache_sec > 0:
            self.send_header("Cache-Control", f"public, max-age={cache_sec}")
        self.end_headers()
        self.wfile.write(data)

    def _query_songs(self, where: str = "", params: tuple = (), order: str = "added_at DESC, title ASC", limit: int = 200) -> list[dict]:
        conn = sqlite3.connect(CLOUD_DB_PATH, timeout=10)
        q = f"SELECT id, title, artist, album, filepath, duration, liked, plays, cover_path, added_at FROM cloud_tracks {where} ORDER BY {order} LIMIT ?"
        rows = conn.cursor().execute(q, (*params, int(limit))).fetchall()
        conn.close()
        return _rows_to_songs(rows)

    def _stream_file(self, filepath: str):
        if not filepath or not os.path.exists(filepath):
            self.send_error(HTTPStatus.NOT_FOUND, "Audio file not found")
            return
        total = os.path.getsize(filepath)
        ctype = mimetypes.guess_type(filepath)[0] or "audio/mpeg"
        rng = self.headers.get("Range")
        start, end = 0, total - 1
        status = HTTPStatus.OK
        if rng and rng.startswith("bytes="):
            spec = rng[6:].split(",")[0].strip()
            s_part, _, e_part = spec.partition("-")
            if s_part:
                start = max(0, int(s_part))
                end = int(e_part) if e_part else total - 1
            elif e_part:
                start = max(0, total - int(e_part))
            end = min(end, total - 1)
            if start > end or start >= total:
                self.send_response(HTTPStatus.REQUESTED_RANGE_NOT_SATISFIABLE)
                self.send_header("Content-Range", f"bytes */{total}")
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            status = HTTPStatus.PARTIAL_CONTENT

        length = max(0, end - start + 1)
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if status == HTTPStatus.PARTIAL_CONTENT:
            self.send_header("Content-Range", f"bytes {start}-{end}/{total}")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()

        try:
            with open(filepath, "rb") as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(65536, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _handle_subsonic(self, action: str, qs: dict):
        base = {"status": "ok", "version": "1.16.1", "type": "OxygenCloud", "serverVersion": "1.0.0", "openSubsonic": True}
        songs = self._query_songs(limit=300)
        by_id = {s["id"]: s for s in songs}
        if action == "ping":
            self._send_json({"subsonic-response": base})
            return
        if action == "getAlbumList2":
            albums = {}
            for s in songs:
                aid = "alb_" + hashlib.md5(s["album"].encode("utf-8")).hexdigest()[:10]
                if aid not in albums:
                    albums[aid] = {"id": aid, "name": s["album"], "artist": s["artist"], "songCount": 0, "coverArt": s["id"], "year": 2026}
                albums[aid]["songCount"] += 1
            base["albumList2"] = {"album": list(albums.values())}
            self._send_json({"subsonic-response": base})
            return
        if action == "getAlbum":
            aid = (qs.get("id") or [""])[0]
            grp = [s for s in songs if ("alb_" + hashlib.md5(s["album"].encode("utf-8")).hexdigest()[:10]) == aid]
            name = grp[0]["album"] if grp else "OxygenCloud"
            base["album"] = {"id": aid, "name": name, "artist": grp[0]["artist"] if grp else "OxygenCloud",
                             "songCount": len(grp), "coverArt": grp[0]["id"] if grp else "", "song": [_subsonic_song(s) for s in grp]}
            self._send_json({"subsonic-response": base})
            return
        if action == "getArtists":
            groups = {}
            for s in songs:
                art_id = "art_" + hashlib.md5(s["artist"].encode("utf-8")).hexdigest()[:10]
                if art_id not in groups:
                    groups[art_id] = {"id": art_id, "name": s["artist"], "albumCount": 1, "coverArt": f"artist:{s['artist']}"}
            base["artists"] = {"index": [{"name": "A", "artist": list(groups.values())}]}
            self._send_json({"subsonic-response": base})
            return
        if action == "getArtist":
            art_id = (qs.get("id") or [""])[0]
            grp = [s for s in songs if ("art_" + hashlib.md5(s["artist"].encode("utf-8")).hexdigest()[:10]) == art_id]
            name = grp[0]["artist"] if grp else "Artist"
            aid = "alb_" + hashlib.md5((grp[0]["album"] if grp else "Cloud").encode("utf-8")).hexdigest()[:10]
            base["artist"] = {"id": art_id, "name": name, "coverArt": f"artist:{name}",
                              "album": [{"id": aid, "name": grp[0]["album"] if grp else "Songs", "artist": name, "songCount": len(grp), "coverArt": grp[0]["id"] if grp else ""}]}
            self._send_json({"subsonic-response": base})
            return
        if action == "getPlaylists":
            liked_cnt = sum(1 for s in songs if s["liked"])
            pls = [{"id": "pl_cloud_all", "name": "OxygenCloud Library", "songCount": len(songs), "coverArt": songs[0]["id"] if songs else ""},
                   {"id": "pl_cloud_liked", "name": "Cloud Liked Songs", "songCount": liked_cnt, "coverArt": next((s["id"] for s in songs if s["liked"]), "")}]
            base["playlists"] = {"playlist": pls}
            self._send_json({"subsonic-response": base})
            return
        if action == "getPlaylist":
            pid = (qs.get("id") or [""])[0]
            grp = [s for s in songs if s["liked"]] if pid == "pl_cloud_liked" else songs
            base["playlist"] = {"id": pid, "name": "Cloud Liked Songs" if pid == "pl_cloud_liked" else "OxygenCloud Library",
                                "songCount": len(grp), "entry": [_subsonic_song(s) for s in grp]}
            self._send_json({"subsonic-response": base})
            return
        if action == "getStarred2":
            base["starred2"] = {"song": [_subsonic_song(s) for s in songs if s["liked"]]}
            self._send_json({"subsonic-response": base})
            return
        if action in ("star", "unstar"):
            sid = (qs.get("id") or [""])[0]
            val = 1 if action == "star" else 0
            conn = sqlite3.connect(CLOUD_DB_PATH, timeout=5)
            conn.cursor().execute("UPDATE cloud_tracks SET liked = ? WHERE id = ?", (val, sid))
            conn.commit()
            conn.close()
            self._send_json({"subsonic-response": base})
            return
        if action == "scrobble":
            sid = (qs.get("id") or [""])[0]
            conn = sqlite3.connect(CLOUD_DB_PATH, timeout=5)
            conn.cursor().execute("UPDATE cloud_tracks SET plays = plays + 1 WHERE id = ?", (sid,))
            conn.commit()
            conn.close()
            self._send_json({"subsonic-response": base})
            return
        if action == "search3":
            q = ((qs.get("query") or [""])[0]).lower().strip()
            hits = [s for s in songs if q in s["title"].lower() or q in s["artist"].lower() or q in s["album"].lower()]
            base["searchResult3"] = {"artist": [], "album": [], "song": [_subsonic_song(s) for s in hits]}
            self._send_json({"subsonic-response": base})
            return
        if action == "stream":
            sid = (qs.get("id") or [""])[0]
            tr = by_id.get(sid)
            self._stream_file(tr["filepath"] if tr else "")
            return
        if action == "getCoverArt":
            cid = (qs.get("id") or [""])[0]
            if cid.startswith("artist:"):
                res = _fetch_art_bytes("artist", cid[7:], cid[7:])
            else:
                tr = by_id.get(cid)
                if tr and os.path.exists(tr.get("cover_path", "") if "cover_path" in tr else _find_sidecar_cover(tr["filepath"])):
                    cov_fp = _find_sidecar_cover(tr["filepath"])
                    self._send_bytes(Path(cov_fp).read_bytes(), mimetypes.guess_type(cov_fp)[0] or "image/jpeg", cache_sec=86400)
                    return
                res = _fetch_art_bytes("song", tr["title"] if tr else cid, f"{tr['artist']} {tr['title']}" if tr else cid)
            if res:
                self._send_bytes(res[0], res[1], cache_sec=86400)
            else:
                self.send_error(HTTPStatus.NOT_FOUND)
            return
        self._send_json({"subsonic-response": base})

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)

        if path == "/" or path == "/index.html":
            self._send_bytes(WEB_PLAYER_HTML.encode("utf-8"), "text/html; charset=utf-8")
            return

        if path.startswith("/rest/"):
            action = path[6:].split(".")[0]
            self._handle_subsonic(action, qs)
            return

        if path == "/api/health":
            rescan_cloud_library()
            songs = self._query_songs(limit=500)
            port = self.server.server_address[1]
            self._send_json({
                "ok": True,
                "service": "OxygenCloud",
                "version": "1.0",
                "songs": len(songs),
                "port": port,
                "urls": [f"http://{ip}:{port}" for ip in get_lan_ips()],
            })
            return

        if path == "/api/songs":
            rescan_cloud_library()
            songs = self._query_songs(limit=500)
            for s in songs:
                s.pop("filepath", None)
            self._send_json({"ok": True, "songs": songs})
            return

        if path == "/api/search":
            q = ((qs.get("q") or [""])[0]).lower().strip()
            songs = [s for s in self._query_songs(limit=500)
                     if not q or q in s["title"].lower() or q in s["artist"].lower()]
            for s in songs:
                s.pop("filepath", None)
            self._send_json({"ok": True, "songs": songs})
            return

        if path.startswith("/api/stream/"):
            sid = unquote(path[len("/api/stream/"):])
            rows = self._query_songs("WHERE id = ?", (sid,), limit=1)
            self._stream_file(rows[0]["filepath"] if rows else "")
            return

        if path == "/api/art":
            sid = (qs.get("id") or [""])[0]
            kind = (qs.get("kind") or ["playlist"])[0]
            name = (qs.get("name") or [""])[0]
            q = (qs.get("q") or [name])[0]
            if sid:
                rows = self._query_songs("WHERE id = ?", (sid,), limit=1)
                if rows:
                    cov = _find_sidecar_cover(rows[0]["filepath"])
                    if cov:
                        self._send_bytes(Path(cov).read_bytes(), mimetypes.guess_type(cov)[0] or "image/jpeg", cache_sec=86400)
                        return
                    if not q:
                        q = f"{rows[0]['artist']} {rows[0]['title']}"
            res = _fetch_art_bytes(kind, name or q, q or name)
            if res:
                self._send_bytes(res[0], res[1], cache_sec=86400)
            else:
                self.send_error(HTTPStatus.NOT_FOUND)
            return

        self.send_error(HTTPStatus.NOT_FOUND, "Not found")

    def do_POST(self):
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)
        length = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(length) if length > 0 else b""

        if path == "/api/rescan":
            n = rescan_cloud_library()
            self._send_json({"ok": True, "songs": n})
            return

        if path == "/api/upload":
            raw_name = (qs.get("filename") or [self.headers.get("X-Filename") or f"track_{int(time.time())}.mp3"])[0]
            safe_name = os.path.basename(unquote(raw_name)).strip() or f"track_{int(time.time())}.mp3"
            if Path(safe_name).suffix.lower() not in AUDIO_EXTS:
                safe_name += ".mp3"
            dest = CLOUD_STORAGE_DIR / safe_name
            ensure_cloud_dirs()
            dest.write_bytes(body)
            n = rescan_cloud_library()
            self._send_json({"ok": True, "saved": str(dest), "songs": n})
            return

        if path == "/api/like":
            try:
                data = json.loads(body.decode("utf-8") or "{}")
            except Exception:
                data = {}
            sid = data.get("id", "")
            liked = 1 if data.get("liked") else 0
            conn = sqlite3.connect(CLOUD_DB_PATH, timeout=5)
            conn.cursor().execute("UPDATE cloud_tracks SET liked = ? WHERE id = ?", (liked, sid))
            conn.commit()
            conn.close()
            self._send_json({"ok": True, "id": sid, "liked": bool(liked)})
            return

        self.send_error(HTTPStatus.NOT_FOUND)


class OxygenCloudServer:
    """Embeddable & standalone manager for OxygenCloud HTTP/OpenSubsonic server."""
    def __init__(self, host: str = "0.0.0.0", port: int = 8765):
        self.host = host
        self.port = port
        self.httpd = None
        self.thread = None

    def start(self) -> int:
        if self.httpd is not None:
            return self.httpd.server_address[1]
        rescan_cloud_library()
        for p in (self.port, 0):
            try:
                self.httpd = ThreadingHTTPServer((self.host, p), OxygenCloudHandler)
                self.port = self.httpd.server_address[1]
                self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
                self.thread.start()
                return self.port
            except OSError:
                continue
        raise RuntimeError("Could not bind OxygenCloud Server port")

    def stop(self):
        if self.httpd is not None:
            try:
                self.httpd.shutdown()
                self.httpd.server_close()
            except Exception:
                pass
            self.httpd = None

    def urls(self) -> list[str]:
        return [f"http://{ip}:{self.port}" for ip in get_lan_ips()]


def upload_local_file_to_cloud(src_path: str) -> str:
    """Copy a local audio track (+ sidecar cover if present) into OxygenCloud storage & re-index."""
    ensure_cloud_dirs()
    src = Path(src_path)
    if not src.exists():
        raise FileNotFoundError(src_path)
    dest = CLOUD_STORAGE_DIR / src.name
    if str(src.resolve()) != str(dest.resolve()):
        shutil.copy2(src, dest)
        for ext in (".jpg", ".jpeg", ".png", ".webp"):
            cs = src.with_suffix(ext)
            if cs.exists():
                shutil.copy2(cs, dest.with_suffix(ext))
    rescan_cloud_library()
    return str(dest)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description="OxygenCloud standalone music cloud server")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()
    srv = OxygenCloudServer(host=args.host, port=args.port)
    port = srv.start()
    print(f"OxygenCloud running on {', '.join(srv.urls())}")
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        srv.stop()
