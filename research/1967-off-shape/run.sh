#!/usr/bin/env bash
# From the repository root. Reuse the exact digest implementation of #1039.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cargo build --release --lib
lib=${CARGO_TARGET_DIR:-target}/release
cat research/1967-off-shape/probe.rs > "$tmp/probe.rs"
sed -n '/^fn basis_m33</,/^}/p' examples/lex_pipeline.rs >> "$tmp/probe.rs"
rustc --edition=2021 -O -C lto=thin -L "dependency=$lib/deps" --extern "zeebra=$lib/libzeebra.rlib" "$tmp/probe.rs" -o "$tmp/probe"
"$tmp/probe"
