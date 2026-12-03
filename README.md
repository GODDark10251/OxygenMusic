# OxygenMusic

A native Linux desktop music player built with PyQt6 for Arch / CachyOS and modern Wayland compositors (Hyprland / end4 / Quickshell), featuring **ColorOS 17 Liquid Glass** aesthetics, a built-in **OxygenCloud** local & LAN media server, synced multi-source lyrics, curated Tamil playlists & artists, real-time spatial audio visualizers, and high-bitrate streaming & downloads.

---

## Core Features

- **ColorOS 17 Liquid Glass Spatial UI:** Smooth translucent glass surfaces, fluid sliding animations, dynamic album-art color tinting, full-size album artwork framing, and a custom minimalist `OxygenMusic` emblem.
- **Built-in OxygenCloud Server (`oxygencloud_server.py`):** Automatic Subsonic-compatible local & LAN HTTP cloud server with artwork fetching, library rescanning, favorites sync, and track streaming.
- **Collection View for Playlists, Artists & Singers:** Opening any Home mix, artist, playback singer, or search opens cleanly inside the dedicated collection view (`DetailPage`) with header artwork, Play/Shuffle/Queue controls, and up to 35+ online tracks.
- **Online Streaming & 320 kbps MP3 / FLAC Downloads:** Search and stream directly from YouTube Music, SoundCloud, and Internet Archive FLAC, or save tracks locally at up to 320 kbps MP3 / lossless FLAC.
- **Synced Lyrics Engine:** Fetches time-synced LRC & plain lyrics online (with automatic instrumental detection for funk/phonk tracks) rendered in a smooth interactive Now Playing view.
- **Real-time Audio Visualizer:** Low-overhead FFT spectrum visualizer reactive to live playback.
- **MPRIS v2 D-Bus Integration:** Full media-key, desktop widget (`playerctl`, Quickshell / end4, Waybar), artwork URI, and track metadata broadcast on Linux.
- **Dark / Light Theme Toggle:** Press **`Ctrl+T`** to switch themes anytime.

---

## Running from Source

```bash
git clone https://github.com/GODDark10251/OxygenMusic.git
cd OxygenMusic
pip install -r requirements.txt
python3 oxygen_music.py
```

`ffmpeg` is required on `PATH` for MP3/FLAC conversion and audio decoding (`yt-dlp`).

## Installation on Arch Linux / CachyOS

```bash
git clone https://github.com/GODDark10251/OxygenMusic.git
cd OxygenMusic
makepkg -si
```

## Windows (`.exe`)

- **Pre-built executable:** Download `OxygenMusic-<version>-Windows.zip` from the [GitHub Releases](https://github.com/GODDark10251/OxygenMusic/releases) page (built automatically by [build_windows.yml](.github/workflows/build_windows.yml) with bundled `ffmpeg.exe` and `ffprobe.exe`).
- **Build locally on Windows:** Run `build_windows.bat` (or `pip install pyinstaller -r requirements.txt && pyinstaller --noconfirm oxygen_music.spec`) to generate `dist\OxygenMusic.exe`.
