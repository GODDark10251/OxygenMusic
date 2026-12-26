<div align="center">

<img src="docs/assets/oxygenmusic.svg" alt="OxygenMusic Logo" width="84" />

# OxygenMusic `v3.0.18`

**Free, Open-Source Desktop Music Player with ColorOS 17 Liquid Glass UI, 120 Hz Mist Visualizers, Dolby Atmos 3D Spatial Audio & Built-In Cloud Streaming**

[![Version](https://img.shields.io/badge/version-v3.0.18-f2b872?style=for-the-badge)](https://github.com/GODDark10251/OxygenMusic/releases/tag/v3.0.18)
[![License: MIT](https://img.shields.io/badge/license-MIT%20%C2%B7%20100%25%20Free-16c47f?style=for-the-badge)](LICENSE)
[![Platform](https://img.shields.io/badge/platform-Arch%20%7C%20Linux%20%7C%20Windows-0a84ff?style=for-the-badge)](#installation)
[![Live Showcase](https://img.shields.io/badge/Interactive%20Demo-GitHub%20Pages-8e5cff?style=for-the-badge)](https://goddark10251.github.io/OxygenMusic/)

<p>
  <img src="docs/assets/preview-now-playing-dark.png" alt="OxygenMusic v3.0.18 Dark Now Playing screen with Gaussian Mist visualizer, wavy capsule progress bar, and synced lyrics" width="100%" />
</p>

</div>

---

## Visual Showcase

| Light Liquid Glass & Peaks Bars (`Ctrl+T`) | Home Discover & Unified Library |
| :---: | :---: |
| <img src="docs/assets/preview-now-playing-light.png" alt="OxygenMusic Light Liquid Glass UI and Peaks Visualizer" /> | <img src="docs/assets/preview-home.png" alt="OxygenMusic Home page with Recently Played and Curated Mixes" /> |

| Dolby Atmos 3D, AI Enhance & Settings Studio | Try Interactive Effects in Your Browser |
| :---: | :---: |
| <img src="docs/assets/preview-settings-atmos.png" alt="OxygenMusic Dolby Atmos Spatial Audio Settings" /> | **[Launch Free Effects Playground (`docs/index.html`)](https://goddark10251.github.io/OxygenMusic/)** — test all 5 visualizers, dynamic cover palette locking, 10-band EQ & Dolby Atmos modes live |

---

## All Visual & Audio Effects (`v3.0.18`)

### Visual & UI Effects
- **ColorOS 17 Liquid Glass & Material 3 Expressive Themes:** Multi-layer translucent frosted panels, Dark / Light instant switching (`Ctrl+T`), and 7 accent presets (`Peach`, `Crimson`, `Rose`, `Amber`, `Emerald`, `Ocean`, `Violet`).
- **Locked Song Cover Palette + Live Tone Sync:** Extracts and caches a unified palette per track without mid-song flicker.
- **120 Hz PureVisualizerStage + Onset BPM Detector:** Five smooth optical modes synced to live FFT audio spectrums:
  - **Mist + Thick Bars (`aurora`)** — non-mirrored optical Gaussian-feathered atmospheric mist plumes
  - **Waves** — silky layered harmonic contours
  - **Peaks** — rounded bars with gravity-decayed floating peak caps
  - **Bars** & **Dots** — crisp reactive columns and orb nodes
  - 4 color behaviors: `Music sync`, `Theme accent`, `Rainbow`, `White / mono`
- **6-State Pixel Material 3 Cursor Morphing:** Wayland-native and X11 pointer system smoothly morphing between `Pointer`, `Squircle Halo`, `Playhead`, `Grip`, `I-Beam`, and `Sync Arc`.
- **Wavy Capsule Progress Scrubber & Kinetic Lyrics:** Smooth sine-wave seekbar (`WavyProgressBar`) paired with interactive time-synced LRC lyrics (click any line to seek or nudge timing offset).

### Studio DSP & Spatial Audio (`ffmpeg` Engine)
- **Dolby Atmos Spatial 3D (`48 kHz`):** 4 acoustic stages (`Music Spatial 3D`, `Headphone Binaural` with Bauer HRTF crossfeed, `Cinema Dome Surround`, `Arena Concert Hall`) plus adjustable soundstage width (`100–180%`), overhead 3D height/air reflections, and psychoacoustic deep bass.
- **Adaptive AI Audio Enhance:** Real-time mastering profiles (`AI Studio Master`, `AI Vocal Clarity`, `AI Deep Punch`, `AI Hi-Res Upscale` using `48 kHz / 28-bit` SoXR resampling).
- **10-Band Studio Equalizer:** Full `31 Hz – 16 kHz` frequency shaping with 10 presets (`Flat`, `Bass Boost`, `Phonk / 808`, `Late Night`, `Treble Boost`, `Vocal`, `Rock`, `Pop`, `Electronic`, `Acoustic`).

### Streaming, Server & Desktop Integration
- **Free Online Streaming & Local Downloads:** Search and stream or save tracks at up to `320 kbps` MP3, `M4A`, or lossless `FLAC` from YouTube Music, JioSaavn, SoundCloud, and Internet Archive FLAC.
- **Built-in OxygenCloud Server ([oxygencloud_server.py](oxygencloud_server.py)):** Automatic Subsonic-compatible local & LAN media server, Navidrome / Jellyfin client support, and one-click Alexa ASK Skill package export.
- **MPRIS v2 D-Bus & Auto-Updater (`oxyupdate`):** Native media keys, Waybar / Quickshell / end4 metadata + cover URI broadcasting, AI Song Assistant (`Ctrl+Space`), and built-in GitHub release updating.

---

## Installation

### Arch Linux / CachyOS
```bash
git clone https://github.com/GODDark10251/OxygenMusic.git
cd OxygenMusic
makepkg -si
```

### Universal Linux (AppImage / Portable Source)
- **GitHub CI builds ([build_linux.yml](.github/workflows/build_linux.yml)):** Generates `OxygenMusic-<version>-x86_64.AppImage` and portable `.tar.gz` with AppStream store metadata (`com.github.goddark10251.OxygenMusic.metainfo.xml`).
- **Run from source (any distro with `python` 3.11+ & `ffmpeg` on `PATH`):**
```bash
git clone https://github.com/GODDark10251/OxygenMusic.git
cd OxygenMusic
pip install -r requirements.txt
python3 oxygen_music.py
```

### Windows (`.exe`)
- **Pre-built release:** Download [`OxygenMusic-v3.0.18-Windows.zip`](https://github.com/GODDark10251/OxygenMusic/releases/download/v3.0.18/OxygenMusic-v3.0.18-Windows.zip) (or standalone `OxygenMusic.exe`) from [GitHub Releases](https://github.com/GODDark10251/OxygenMusic/releases/tag/v3.0.18) with bundled `ffmpeg.exe` & `ffprobe.exe` built by [build_windows.yml](.github/workflows/build_windows.yml).
- **Build locally:** Run `build_windows.bat` or `pip install pyinstaller -r requirements.txt && pyinstaller --noconfirm oxygen_music.spec`.

---

## Keyboard Shortcuts

| Shortcut | Action |
| :--- | :--- |
| `Ctrl+T` | Toggle Dark / Light Liquid Glass theme |
| `Ctrl+K` | Quick Online Search |
| `Ctrl+J` | Toggle Up Next Queue drawer |
| `Ctrl+B` | Toggle Library Sidebar |
| `Ctrl+,` | Open Customize & Effects Settings |
| `Ctrl+Space` | Open Ask AI / Alexa Song Assistant |
| `F5` | Refresh current view |

---

## Publishing the Showcase Site Free on GitHub Pages

1. Commit and push `docs/` and this `README.md` to `main` on `GODDark10251/OxygenMusic`.
2. In your GitHub repository go to **Settings -> Pages -> Build and deployment**, choose **Deploy from a branch**, select **`main`** and folder **`/docs`**, and click **Save**.
3. Your interactive site goes live for free at `https://goddark10251.github.io/OxygenMusic/`.

Want to share and submit OxygenMusic across Product Hunt, Hacker News, Reddit (`r/linux`, `r/unixporn`, `r/archlinux`), AUR, AppImageHub, and Awesome lists? See [PROMOTION_KIT.md](PROMOTION_KIT.md).
