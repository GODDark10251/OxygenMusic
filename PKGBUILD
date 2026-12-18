# Maintainer: Chetham Gladwin <chethamgladwin@gmail.com>
pkgname=oxygen-music
pkgver=3.0.12
pkgrel=1
pkgdesc="Native Linux music player with ColorOS 17 Liquid Glass UI, built-in OxygenCloud server, synced lyrics, spatial visualizers, and HD MP3/FLAC streaming"
arch=("any")
url="https://github.com/GODDark10251/OxygenMusic"
license=("MIT")
depends=("python" "python-pyqt6" "python-scipy" "python-numpy" "ffmpeg" "yt-dlp" "python-requests" "python-cryptography" "python-ytmusicapi")
optdepends=(
    "python-mutagen: embedded cover art and tag inspection for OxygenCloud"
    "python-dbus: MPRIS v2 D-Bus integration for Hyprland/Quickshell/Waybar"
)
source=("oxygen_music.py" "oxygencloud_server.py" "oxyupdate" "oxygenmusic.desktop" "oxygenmusic.svg")
sha256sums=("SKIP" "SKIP" "SKIP" "SKIP" "SKIP")

package() {
    install -Dm755 "$srcdir/oxygen_music.py" "$pkgdir/usr/share/oxygenmusic/oxygen_music.py"
    install -Dm644 "$srcdir/oxygencloud_server.py" "$pkgdir/usr/share/oxygenmusic/oxygencloud_server.py"

    install -dm755 "$pkgdir/usr/bin"
    ln -s "/usr/share/oxygenmusic/oxygen_music.py" "$pkgdir/usr/bin/oxygenmusic"
    install -Dm755 "$srcdir/oxyupdate" "$pkgdir/usr/bin/oxyupdate"

    install -Dm644 "$srcdir/oxygenmusic.desktop" "$pkgdir/usr/share/applications/oxygenmusic.desktop"
    install -Dm644 "$srcdir/oxygenmusic.svg" "$pkgdir/usr/share/icons/hicolor/scalable/apps/oxygenmusic.svg"
}
