# -*- mode: python ; coding: utf-8 -*-
import os

block_cipher = None

binaries = []
for _exe in ('ffmpeg.exe', 'ffprobe.exe'):
    if os.path.exists(_exe):
        binaries.append((_exe, '.'))

datas = [
    ('oxygenmusic.svg', '.'),
    ('oxygencloud_server.py', '.'),
]
if os.path.exists('oxygenmusic.ico'):
    datas.append(('oxygenmusic.ico', '.'))

a = Analysis(
    ['oxygen_music.py'],
    pathex=[],
    binaries=binaries,
    datas=datas,
    hiddenimports=[
        'oxygencloud_server',
        'scipy.special.cython_special',
        'numpy',
        'yt_dlp',
        'mutagen',
        'PyQt6.QtMultimedia',
        'PyQt6.QtSvg',
    ],
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    win_no_prefer_redirects=False,
    win_private_assemblies=False,
    cipher=block_cipher,
    noarchive=False,
)

pyz = PYZ(a.pure, a.zipped_data, cipher=block_cipher)

exe = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.zipfiles,
    a.datas,
    [],
    name='OxygenMusic',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=False,
    upx_exclude=[],
    runtime_tmpdir=None,
    console=False,
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_env=None,
    icon='oxygenmusic.ico' if os.path.exists('oxygenmusic.ico') else None,
)
