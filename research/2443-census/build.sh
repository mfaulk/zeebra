#!/usr/bin/env bash
# Build one arm's m34_matrix from an archive of a commit, in an empty directory, and pin it.
#   build.sh COMMIT census|base      writes build-<arm>.json beside this script
# `census` adds `--features research-cascade-census`; `base` is the same tree as it ships.
# Run under the build lock, outside any publication job:
#   tools/bench-job quiet-needed    (exit 1 = go)
#   tools/bench-job build-lock -- research/2443-census/build.sh <commit> census
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
commit=$(git -C "$root" rev-parse --verify "$1^{commit}")
arm=$2
case "$arm" in
    census) features=(--features research-cascade-census) ;;
    base) features=() ;;
    *) echo "build.sh: arm is census or base" >&2; exit 64 ;;
esac
dir=/buildcache/cargo-target/zeebra-2443/build-$arm
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git -C "$root" archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 "${features[@]}" --example m34_matrix
binary=$CARGO_TARGET_DIR/release/examples/m34_matrix
sha=$(sha256sum "$binary" | cut -d' ' -f1)
python3 "$root/tools/pinned_store.py" put "$binary" --note "#2443 cascade census, $arm arm at $commit" >&2
printf '{"arm": "%s", "commit": "%s", "sha256": "%s", "features": "%s"}\n' \
    "$arm" "$commit" "$sha" "${features[*]:-}" | tee "$here/build-$arm.json"
