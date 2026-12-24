#!/usr/bin/env bash
# Build the row exporter `sparse_rows` against the S tree's library. The timing binaries are not
# built here: both are the pinned store's (README).
# usage: build.sh COMMIT   -> prints the exporter's path
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
commit=$(git rev-parse --verify "$1^{commit}")
dir=/buildcache/cargo-target/zeebra-2275/rows
rm -rf "$dir"; mkdir -p "$dir/src" "$dir/tmp"
git archive "$commit" | tar -x -C "$dir/src"
cp "$here/sparse_rows.rs" "$dir/src/examples/sparse_rows.rs"
cd "$dir/src"
export CARGO_TARGET_DIR=$dir/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR=$dir/tmp
cargo build --release --locked -j24 --example sparse_rows >&2
echo "$CARGO_TARGET_DIR/release/examples/sparse_rows"
