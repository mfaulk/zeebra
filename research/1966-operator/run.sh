#!/usr/bin/env bash
# From the repository root, with a new external scratch directory as argument.
set -euo pipefail
study="$PWD/research/1966-operator"
mkdir "$1"
scratch=$(cd "$1" && pwd)
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_BUILD_JOBS=5
python3 -B tools/permutation_corpus.py catalog --task T-PT1 \
    --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
    poseidon2-rf2-rp2-s0@goldilocks > "$scratch/catalog"
python3 -B "$study/input.py" < "$scratch/catalog" > "$scratch/rp2.rs"
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --release --lib --locked)
lib="$CARGO_TARGET_DIR/release"
RP2="$scratch/rp2.rs" rustc --edition 2021 -O -L "dependency=$lib/deps" \
    --extern "zeebra=$lib/libzeebra.rlib" "$study/probe.rs" -o "$scratch/probe"
for name in off k12 rp2 k13; do
    "$scratch/probe" "$name"
done
