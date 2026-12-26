# Global Free Growth & Launch Kit for OxygenMusic (`v3.0.18`)

Everything below uses free, organic open-source distribution channels with copy-paste-ready posts tailored for each platform.

---

## 1. GitHub Repository Setup (Highest Impact First)

1. Push the updated repository files (`LICENSE`, `README.md`, `docs/`, `com.github.goddark10251.OxygenMusic.metainfo.xml`, `CONTRIBUTING.md`, `.github/`) to `main` on `GODDark10251/OxygenMusic`.
2. **Enable GitHub Pages (Free Hosting):**
   - Go to **Settings -> Pages -> Build and deployment** -> select **GitHub Actions** (uses [pages.yml](.github/workflows/pages.yml)) or **Deploy from a branch (`main` / `/docs`)**.
   - Live URL: `https://goddark10251.github.io/OxygenMusic/`
3. **Set Repository "About" & Topics (Critical for GitHub Search):**
   - **Description:** `Free open-source PyQt6 music player with ColorOS 17 Liquid Glass UI, 120 Hz Mist visualizers, Dolby Atmos 3D DSP, AI Mastering, 10-band EQ & OxygenCloud server.`
   - **Website:** `https://goddark10251.github.io/OxygenMusic/`
   - **Topics (paste all):**
     `music-player`, `pyqt6`, `linux`, `wayland`, `hyprland`, `audio-visualizer`, `dolby-atmos`, `equalizer`, `subsonic`, `lyrics`, `flac`, `arch-linux`, `appimage`, `open-source`
4. **Cut Next Tag to Trigger Automatic Windows `.exe` + Linux `.AppImage` / `.tar.gz` Releases:**
   ```bash
   git tag v3.0.19   # or push workflows first before next release tag
   git push origin main --tags
   ```

---

## 2. Hacker News — `Show HN`

- **URL:** `https://goddark10251.github.io/OxygenMusic/` (or `https://github.com/GODDark10251/OxygenMusic`)
- **Title:**
  `Show HN: OxygenMusic – Open-source PyQt6 music player with 120 Hz mist visualizers and Dolby Atmos 3D DSP`
- **First Comment (Maker Note):**
  > Hi HN! I built OxygenMusic (MIT, Python + PyQt6 + FFmpeg) because most desktop players either wrap Chromium with high idle RAM or skip visualizers and spatial DSP altogether.
  >
  > A few technical details in v3.0.18:
  > - **120 Hz optical visualizers (`PureVisualizerStage`):** Non-mirrored multi-layer Gaussian-feathered mist plumes, curves, peaks, bars, and dots driven by FFT bands and beat onset BPM detection.
  > - **Track-locked Material 3 palette sync:** Extracts dominant artwork color once per track ID so UI panels stay stable without mid-song hue drift.
  > - **FFmpeg DSP pipeline (`EqRenderWorker`):** Live toggleable Dolby Atmos spatial presets (`music`, `headphone` binaural HRTF, `cinema`, `live`), 48 kHz SoXR AI mastering profiles, and a 10-band EQ.
  > - **Built-in OxygenCloud (`oxygencloud_server.py`):** Zero-setup Subsonic-compatible LAN streaming server + Navidrome/Jellyfin client, synced LRC lyrics, and Wayland/X11 MPRIS v2 integration.
  >
  > You can test the interactive visualizers/EQ live in the browser playground or run natively on Linux/Windows. Feedback on Wayland compositors, audio chains, or edge cases is very welcome!

---

## 3. Reddit Launches (Attach Recordings / Screenshots + Honest Technical Summary)

### `r/linux` / `r/opensource`
- **Title:** `I built OxygenMusic v3.0.18 (MIT) — a native PyQt6 music player with Liquid Glass themes, 120 Hz mist visualizers, Dolby Atmos 3D FFmpeg DSP, and a built-in Subsonic LAN server`
- **Highlights to paste:** Include `docs/assets/preview-now-playing-dark.png` and `docs/assets/preview-now-playing-light.png`, link to GitHub & interactive GitHub Pages demo, and invite testers on Ubuntu/Fedora AppImage and Arch `makepkg -si`.

### `r/unixporn` (Huge organic traffic on Linux!)
- **Title:** `[Hyprland / Wayland] OxygenMusic v3.0.18 — Cover-synced Material 3 & Liquid Glass music player with 120 Hz Gaussian mist visualizer + MPRIS/Quickshell support`
- **Tip:** Post during peak UTC hours (`13:00–17:00 UTC`) showing both Dark & Light (`Ctrl+T`) screenshots side by side alongside your Waybar/Quickshell rice.

### `r/archlinux`
- **Title:** `[Showcase] OxygenMusic v3.0.18 — Native PyQt6 player with PKGBUILD, oxyupdate, MPRIS v2, Dolby Atmos DSP & synced lyrics`

---

## 4. Product Hunt & Software Directories (Free Traffic & Backlinks)

### Product Hunt / AlternativeTo / SourceForge
- **Name:** `OxygenMusic`
- **Tagline (60 chars):** `Free PyQt6 music player with 120 Hz visualizers & Atmos 3D`
- **Short Pitch (260 chars):** `100% free open-source desktop music player featuring ColorOS 17 Liquid Glass Dark/Light UI, 120 Hz optical mist & spectrum visualizers, Dolby Atmos 3D FFmpeg DSP, AI 48 kHz mastering, 10-band EQ, synced LRC lyrics, and a built-in Subsonic server.`
- **AlternativeTo "Alternative to":** Tag `Spotify`, `Apple Music`, `Clementine`, `Strawberry Music Player`, `foobar2000`, `Feishin`, `MusicBee`.
- **Upload Order for Gallery Images:**
  1. `docs/assets/preview-now-playing-dark.png`
  2. `docs/assets/preview-now-playing-light.png`
  3. `docs/assets/preview-home.png`
  4. `docs/assets/preview-settings-atmos.png`

---

## 5. Free Awesome-Lists Pull Requests & Linux Package Hubs

Open clean, single-line PRs (matching each repo's `CONTRIBUTING.md`) to:
1. **`luong-komorebi/Awesome-Linux-Software`** (Audio -> Music Players)
2. **`vinta/awesome-python`** / **`PyQt6` showcase lists**
3. **AUR (`aur.archlinux.org/packages/oxygen-music`):** Publish the `PKGBUILD` pointing `source=("oxygen-music-$pkgver.tar.gz::https://github.com/GODDark10251/OxygenMusic/archive/refs/tags/v$pkgver.tar.gz")` and regenerate `.SRCINFO` with `makepkg --printsrcinfo > .SRCINFO` so Arch/CachyOS/Manjaro users can install in one command (`yay -S oxygen-music` / `paru -S oxygen-music`).
4. **AppImageHub:** Once the tagged Linux workflow (`build_linux.yml`) attaches `OxygenMusic-v*-x86_64.AppImage` + `com.github.goddark10251.OxygenMusic.metainfo.xml`, submit to `AppImage/appimage.github.io`.

---

## 6. 30-Second Vertical Video Script (YouTube Shorts / Instagram Reels / TikTok / X)

- **0:00–0:04 (Hook):** Screen recording of an ordinary flat player -> snap cut to `OxygenMusic v3.0.18` playing with warm coral cover glow and moving Gaussian mist waves. Overlay text: *"Tired of boring music players?"*
- **0:04–0:11 (Visual Magic):** Switch tracks cleanly to show instant palette transition + hit **`Ctrl+T`** to flip Dark -> Light Liquid Glass. Overlay: *"Free. Open-Source. Dynamic Cover Sync."*
- **0:11–0:19 (Audio & Cursor Effects):** Click **Dolby Atmos (`Music Spatial 3D`)**, **AI Enhance (`Studio Master`)**, and drag the **Wavy Progress Bar** while lyrics highlight live. Overlay: *"120 Hz Visualizers · Dolby Atmos 3D · AI Mastering."*
- **0:19–0:26 (Cross-Platform):** Quick split of Home library + `.AppImage` / Arch / `.exe` icons. Overlay: *"Zero ads. Zero subscriptions. Linux & Windows."*
- **0:26–0:30 (CTA):** Show GitHub Pages demo QR / URL `goddark10251.github.io/OxygenMusic` + *"Link in bio / pinned comment — 100% free on GitHub."*
