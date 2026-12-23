#!/usr/bin/env bash
# Build OpenF4 (#2006) at a pinned commit behind Zeebra's driver, and print the binary's path.
#
#   tools/external/provision-openf4.sh            # serial build
#   tools/external/provision-openf4.sh openmp     # OpenMP build, for a host whose compiler has it
#
# OpenF4 is GPL-3.0-or-later and runs only as a subprocess (src/grobner/external/openf4.rs,
# docs/research/external-provenance-policy.md). It is a header library plus libopenf4.cpp; the
# driver (openf4-driver/openf4_driver.cpp) is compiled with it into one executable, installed as
# $PREFIX/bin/openf4-driver with a .build sidecar naming the revision, compiler and flags.
# Upstream builds through autotools; neither host needs them, because the only generated header
# (config.h) carries feature switches, and this script writes the ones it wants:
#   USE_OPENMP   only for the `openmp` variant
# and none of upstream's HAVE_SSE*/HAVE_AVX switches, so the portable kernels are what runs on
# both hosts. Givaro and FFLAS-FFPACK are not used: primes stay below 2^32.
# Idempotent: an existing binary with a matching sidecar is kept.
#
# Exit status: 0 built or kept, 1 fetch or build failure, 2 usage.
set -euo pipefail

readonly REVISION=7155c6ec4e5f776e0e12202716dc7da58469e77b
readonly REPO=https://github.com/nauotit/openf4
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PREFIX="${ZEEBRA_EXT_PREFIX:-$HOME/.local/opt/zeebra-ext}"
SRC="${ZEEBRA_OPENF4_SRC:-$PREFIX/src/openf4}"
CXX="${CXX:-c++}"
VARIANT="${1:-serial}"

case "$VARIANT" in
  serial) CONFIG="" OMP_FLAGS="" ;;
  openmp) CONFIG="#define USE_OPENMP 1" OMP_FLAGS="-fopenmp" ;;
  *)
    echo "usage: $0 [serial|openmp]" >&2
    exit 2
    ;;
esac
if [ $# -gt 1 ]; then
  echo "usage: $0 [serial|openmp]" >&2
  exit 2
fi

# The same ISA floor as Zeebra's own x86_64 builds (.cargo/config.toml); elsewhere the compiler's
# default. Never -march=native, which would tie the comparison to the build machine.
case "$(uname -m)" in
  x86_64) ISA_FLAGS="-march=x86-64-v3" ;;
  *) ISA_FLAGS="" ;;
esac
# Upstream's --enable-optimisation default is -O3 with -DNDEBUG.
FLAGS="-std=c++11 -O3 -DNDEBUG $ISA_FLAGS $OMP_FLAGS"

mkdir -p "$PREFIX/bin" "$(dirname "$SRC")"
if [ ! -d "$SRC/.git" ]; then
  git clone --quiet "$REPO" "$SRC" || exit 1
fi
if ! git -C "$SRC" cat-file -e "$REVISION^{commit}" 2>/dev/null; then
  git -C "$SRC" fetch --quiet origin || exit 1
fi
git -C "$SRC" checkout --quiet --detach "$REVISION" || exit 1
if [ "$(git -C "$SRC" rev-parse HEAD)" != "$REVISION" ]; then
  echo "provision-openf4: checkout is not $REVISION" >&2
  exit 1
fi
if [ -n "$(git -C "$SRC" status --porcelain --untracked-files=no)" ]; then
  echo "provision-openf4: tracked upstream files are modified in $SRC" >&2
  exit 1
fi

# config.h lives outside the checkout, so the tree stays exactly the pinned commit.
config_dir="$PREFIX/src/openf4-config-$VARIANT"
mkdir -p "$config_dir"
printf '%s\n' "$CONFIG" > "$config_dir/config.h"

driver="$HERE/openf4-driver/openf4_driver.cpp"
driver_digest="$(shasum -a 256 "$driver" | cut -d' ' -f1)"
out="$PREFIX/bin/openf4-driver"
compiler="$("$CXX" --version | head -n 1)"
sidecar="revision=$REVISION
variant=$VARIANT
cxx=$compiler
flags=$FLAGS
config=${CONFIG:-empty} (autotools bypassed)
driver-sha256=$driver_digest"
if [ -x "$out" ] && [ "$(cat "$out.build" 2>/dev/null)" = "$sidecar" ]; then
  echo "$out"
  exit 0
fi

staged="$(mktemp "$PREFIX/bin/.openf4-driver.XXXXXX")"
trap 'rm -f "$staged"' EXIT
# shellcheck disable=SC2086 # FLAGS is a word list
"$CXX" $FLAGS -w "-I$config_dir" "-I$SRC" "-I$SRC/openf4/include" -o "$staged" \
  "$driver" "$SRC/openf4/src/libopenf4.cpp" || exit 1
chmod 755 "$staged"
mv -f "$staged" "$out"
printf '%s\n' "$sidecar" > "$out.build"
echo "$out"
