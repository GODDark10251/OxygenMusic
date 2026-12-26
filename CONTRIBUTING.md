# Contributing to OxygenMusic

Thank you for helping make **OxygenMusic** better and available for free worldwide!

## Local Setup

```bash
git clone https://github.com/GODDark10251/OxygenMusic.git
cd OxygenMusic
pip install -r requirements.txt
python3 oxygen_music.py
```

Ensure `ffmpeg` is installed on your `PATH`.

## Before Submitting a Pull Request

1. Verify Python compilation passes without warnings:
   ```bash
   python3 -m py_compile oxygen_music.py oxygencloud_server.py
   bash -n oxyupdate
   ```
2. Keep existing visualizer modes, Dolby Atmos DSP chains, EQ presets, and offline library compatibility intact.
3. Describe visual, Wayland/X11, or audio DSP changes clearly and attach before/after screenshots or screen recordings when modifying UI behavior.
