#!/usr/bin/env bash
# Build the final tree's m34_matrix and the sig_f4_study generator in an empty target directory.
# usage: build.sh COMMIT
set -euo pipefail
commit=$(git rev-parse --verify "$1^{commit}")
dir=/buildcache/cargo-target/zeebra-2161/final
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git archive "$commit" | tar -x -C "$dir/src"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 --example m34_matrix
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" "$dir/m34_matrix"
CARGO_TARGET_DIR=$dir/gen cargo build --release --locked -j24 --features research-sigf4 --example sig_f4_study
mkdir -p "$dir/bin"; cp "$dir/gen/release/examples/sig_f4_study" "$dir/bin/"
printf '{"binary": "%s", "sha256": "%s", "commit": "%s"}\n' "$dir/m34_matrix" \
  "$(sha256sum "$dir/m34_matrix" | cut -d' ' -f1)" "$commit"
