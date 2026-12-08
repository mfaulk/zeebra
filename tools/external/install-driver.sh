#!/usr/bin/env bash
# Install a built driver as a copy, not a symlink: build directories under /buildcache are swept,
# and a link into one dangles. The copy is staged beside the destination and renamed, so an old
# symlink is replaced and never written through.
set -euo pipefail
if [[ $# -ne 2 ]]; then
  echo "usage: install-driver.sh <built-binary> <destination>" >&2
  exit 2
fi
built="$1" dest="$2"
mkdir -p "$(dirname "$dest")"
staged="$(mktemp "$(dirname "$dest")/.$(basename "$dest").XXXXXX")"
trap 'rm -f "$staged"' EXIT
install -m 755 "$built" "$staged"
mv -f "$staged" "$dest"
