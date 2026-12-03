@echo off
setlocal
echo Building OxygenMusic.exe for Windows...
python -m pip install --upgrade pip
python -m pip install pyinstaller -r requirements.txt
pyinstaller --noconfirm oxygen_music.spec
echo.
if exist dist\OxygenMusic.exe (
    echo Build complete: dist\OxygenMusic.exe
) else (
    echo Build failed.
    exit /b 1
)
