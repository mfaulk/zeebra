#!/usr/bin/env bash
# Build the candidate's m34_matrix from an archive of COMMIT in an empty target directory: the
# recipe of research/2624-baseline/build.sh (Z0's), under the shared build lock unless the caller
# already holds it (ZB_BUILD_LOCK_HELD=1). Pin the binary afterwards (tools/pinned_store.py put).
# usage: build.sh COMMIT
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
commit=$(git rev-parse --verify "$1^{commit}")
dir=/buildcache/cargo-target/zeebra-2626-cand
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
build=(cargo build --release --locked -j24 --example m34_matrix)
if [ "${ZB_BUILD_LOCK_HELD:-0}" = 1 ]; then "${build[@]}" >&2; else "$repo/tools/bench-job" build-lock -- "${build[@]}" >&2; fi
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" "$dir/m34_matrix"
printf '{"binary": "%s", "sha256": "%s", "commit": "%s"}\n' "$dir/m34_matrix" \
  "$(sha256sum "$dir/m34_matrix" | cut -d' ' -f1)" "$commit"
