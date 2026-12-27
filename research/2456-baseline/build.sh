#!/usr/bin/env bash
# Build Z0's m34_matrix from an archive of COMMIT in an empty target directory: M45's recipe
# (research/2161-integration/build.sh) under the shared build lock. Pin the binary afterwards
# (tools/pinned_store.py put); build-z0.json names the store's path.
# usage: build.sh COMMIT
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
commit=$(git rev-parse --verify "$1^{commit}")
dir=/buildcache/cargo-target/zeebra-2456
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
"$repo/tools/bench-job" build-lock -- cargo build --release --locked -j24 --example m34_matrix >&2
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" "$dir/m34_matrix"
printf '{"binary": "%s", "sha256": "%s", "commit": "%s"}\n' "$dir/m34_matrix" \
  "$(sha256sum "$dir/m34_matrix" | cut -d' ' -f1)" "$commit"
