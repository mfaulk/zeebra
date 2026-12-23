#!/usr/bin/env bash
# Build the two external replays of #2001 into OUT, a scratch directory. Nothing third-party is
# vendored: Mathic and Memtailor are fetched at pinned commits into the external cache, and
# FLINT is found with pkg-config.
#
#   bash build.sh OUT
#
# Exit 0 with both binaries in OUT, 2 if a source or a library could not be had.
set -euo pipefail

readonly MATHIC_REPO=https://github.com/Macaulay2/mathic.git
readonly MATHIC_REV=62fe3187b25d3d9bfcf54530c74797db8d2c238a # LGPL-2.0-or-later, README.md
readonly MEMTAILOR_REPO=https://github.com/broune/memtailor.git
readonly MEMTAILOR_REV=722a30ce258eb38bee0a834406aed60a06f32d1d # BSD-3-Clause, license.txt

out="${1:?usage: build.sh OUT}"
here="$(cd "$(dirname "$0")" && pwd)"
cache="${ZEEBRA_EXTERNAL_CACHE:-$HOME/.cache/zeebra-external}"
prefix="${ZEEBRA_EXT_PREFIX:-$HOME/.local/opt/zeebra-ext}"
export PKG_CONFIG_PATH="$prefix/lib/pkgconfig${PKG_CONFIG_PATH:+:$PKG_CONFIG_PATH}"
mkdir -p "$out" "$cache"

fetch() { # repo rev directory
  if [ ! -d "$3/.git" ]; then
    git clone --quiet "$1" "$3" || { echo "build: cannot clone $1" >&2; exit 2; }
  fi
  if [ "$(git -C "$3" rev-parse HEAD)" != "$2" ]; then
    git -C "$3" fetch --quiet origin || true
    git -C "$3" checkout --quiet "$2" || { echo "build: $3 has no $2" >&2; exit 2; }
  fi
}

fetch "$MATHIC_REPO" "$MATHIC_REV" "$cache/m2-mathic"
fetch "$MEMTAILOR_REPO" "$MEMTAILOR_REV" "$cache/memtailor"
pkg-config --exists flint || { echo "build: pkg-config finds no flint" >&2; exit 2; }

"${CXX:-c++}" -std=c++17 -O3 -DNDEBUG -I"$here" \
  -I"$cache/m2-mathic/src" -I"$cache/memtailor/src" \
  -o "$out/mathic_replay" "$here/mathic_replay.cpp" \
  "$cache"/memtailor/src/memtailor/{BufferPool,Arena,MemoryBlocks}.cpp \
  "$cache/m2-mathic/src/mathic/DivMask.cpp"

# shellcheck disable=SC2046  # pkg-config's flags are meant to split
"${CC:-cc}" -std=c11 -O3 -DNDEBUG -I"$here" $(pkg-config --cflags flint) \
  -o "$out/flint_replay" "$here/flint_replay.c" $(pkg-config --libs flint)

printf 'mathic %s\nmemtailor %s\nflint %s\ncxx %s\n' "$MATHIC_REV" "$MEMTAILOR_REV" \
  "$(pkg-config --modversion flint)" "$("${CXX:-c++}" --version | head -1)" >"$out/versions.txt"
echo "$out"
