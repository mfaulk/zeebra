#!/usr/bin/env bash
# The census binary on top of #2725: an archive of COMMIT with #2627's instrument (the code diff
# 651f608f..measured/2627-census, which applies cleanly to 2b87c3b9) and --features
# research-one-thread, in an empty directory, pinned. Run under the build lock:
#   tools/bench-job build-lock -- research/2757-serial-pass/build-census.sh 2b87c3b9a
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
commit=$(git -C "$root" rev-parse --verify "$1^{commit}")
dir=/buildcache/cargo-target/zeebra-2757/build-census
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git -C "$root" archive "$commit" | tar -x -C "$dir/src"
git -C "$root" diff 651f608f measured/2627-census -- Cargo.toml examples src > "$dir/instrument.patch"
(cd "$dir/src" && git apply "$dir/instrument.patch")
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 --features research-one-thread --example m34_matrix
binary=$CARGO_TARGET_DIR/release/examples/m34_matrix
sha=$(sha256sum "$binary" | cut -d' ' -f1)
patch=$(sha256sum "$dir/instrument.patch" | cut -d' ' -f1)
python3 "$root/tools/pinned_store.py" put "$binary" --note "#2757 census on #2725, $commit + measured/2627-census" >&2
printf '{"arm": "census", "commit": "%s", "instrument": "651f608f..measured/2627-census (code), patch sha256 %s", "sha256": "%s", "features": "--features research-one-thread"}\n' \
    "$commit" "$patch" "$sha" | tee "$here/build-census.json"
