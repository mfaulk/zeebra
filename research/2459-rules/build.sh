#!/usr/bin/env bash
# Build one tree's m34_matrix by research/2161-integration/build.sh's recipe, in an empty directory.
# usage: build.sh COMMIT DIR > build.json   (DIR under /buildcache/cargo-target; it is removed first)
set -euo pipefail
commit=$(git rev-parse --verify "$1^{commit}")
dir=$2
case "$dir" in /buildcache/cargo-target/zeebra-2459*) ;; *) echo "build.sh: refusing $dir" >&2; exit 64 ;; esac
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 --example m34_matrix >&2
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" "$dir/m34_matrix"
printf '{"binary": "%s", "sha256": "%s", "commit": "%s"}\n' "$dir/m34_matrix" \
  "$(sha256sum "$dir/m34_matrix" | cut -d' ' -f1)" "$commit"
