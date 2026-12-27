#!/usr/bin/env bash
# Build one arm's m34_matrix from an archive of a commit, in an empty directory, and pin it.
#   build.sh COMMIT base|lane|final|kband      writes build-<arm>.json beside this script
# `final` is the scored read's arm (scored.py); `base` and `lane` are the development A/B's.
# `kband` is K's re-read (k-reread.sh): the commit carries #2280's blocked sweep and is built with
# `--features research-band-trace`. Every other arm is the tree as it ships (no feature). Run when `tools/bench-job quiet-needed` exits 1.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
commit=$(git -C "$root" rev-parse --verify "$1^{commit}")
arm=$2
features=()
case "$arm" in
  base|lane|final) ;;
  kband) features=(--features research-band-trace) ;;
  *) echo "build.sh: arm is base, lane, final or kband" >&2; exit 64 ;;
esac
dir=/buildcache/cargo-target/zeebra-2457/build-$arm
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git -C "$root" archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 "${features[@]}" --example m34_matrix
binary=$CARGO_TARGET_DIR/release/examples/m34_matrix
sha=$(sha256sum "$binary" | cut -d' ' -f1)
python3 "$root/tools/pinned_store.py" put "$binary" --note "#2457 second lane, $arm arm at $commit" >&2
printf '{"arm": "%s", "commit": "%s", "sha256": "%s"}\n' "$arm" "$commit" "$sha" | tee "$here/build-$arm.json"
