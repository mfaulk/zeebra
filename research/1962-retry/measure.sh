#!/usr/bin/env bash
# From the repository root, with a fresh CARGO_TARGET_DIR outside the checkout.
set -euo pipefail
: "${CARGO_TARGET_DIR:?set a private absolute target directory}"
d=research/1962-retry
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false
cargo build --locked --release --example lex_pipeline --example block_krylov_study
deps="$CARGO_TARGET_DIR/release/deps"
rustc --edition 2021 -O --crate-name retry "$d/retry.rs.in" -L "dependency=$deps" \
    --extern zeebra="$(echo "$deps"/libzeebra-*.rlib)" \
    --extern rand="$(echo "$deps"/librand-*.rlib)" -o "$CARGO_TARGET_DIR/retry"
python3 "$d/collect.py" "$CARGO_TARGET_DIR"
