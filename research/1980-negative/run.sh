#!/usr/bin/env bash
# Run from the repository root with a new external scratch path.
set -euo pipefail
study="$PWD/research/1980-negative"
mkdir "$1"
scratch=$(cd "$1" && pwd)
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_BUILD_JOBS=5
python3 -B tools/permutation_corpus.py catalog --task T-PT1 \
    --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
    poseidon2-rf2-rp2-s{0,6}@koalabear poseidon2-rf2-rp3-s1@koalabear \
    poseidon2-rf2-rp2-s0@goldilocks feistel-mimc-r{3,4,5,6,7}@w59 > "$scratch/panel"
python3 -B "$study/inputs.py" < "$scratch/panel" > "$scratch/systems.rs"
python3 -B "$study/prepare.py" "$scratch/final"
(cd "$scratch/final" && cargo build --locked --release --lib)
lib="$CARGO_TARGET_DIR/release"
rand=("$lib"/deps/librand-*.rlib)
SYSTEMS="$scratch/systems.rs" rustc --edition 2021 -O -L "dependency=$lib/deps" \
    --extern "zeebra=$lib/libzeebra.rlib" --extern "rand=${rand[0]}" "$study/probe.rs" -o "$scratch/probe"
"$scratch/probe" check > "$scratch/checks.jsonl"
python3 -B "$study/collect.py" "$scratch" > "$scratch/runs.jsonl"
python3 -B "$study/summary.py" "$scratch/runs.jsonl"
