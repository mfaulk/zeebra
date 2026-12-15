#!/usr/bin/env bash
# Bench stage. From the repository root: a new scratch directory, then the rows to run.
set -euo pipefail
study="$PWD/research/1966-operator"
mkdir "$1"
scratch=$(cd "$1" && pwd)
shift
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER="" CARGO_BUILD_JOBS=16
python3 -B tools/permutation_corpus.py catalog --task T-PT1 \
    --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
    poseidon2-rf2-rp3-s0@goldilocks > "$scratch/catalog"
python3 -B "$study/input.py" 3 < "$scratch/catalog" > "$scratch/rp3.rs"
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --release --lib --locked)
lib="$CARGO_TARGET_DIR/release"
RP3="$scratch/rp3.rs" rustc --edition 2021 -C opt-level=3 -C target-cpu=x86-64-v3 \
    -L "dependency=$lib/deps" --extern "zeebra=$lib/libzeebra.rlib" \
    "$study/matrix_free.rs" -o "$scratch/matrix_free"
for name in "$@"; do
    "$scratch/matrix_free" "$name"
done
