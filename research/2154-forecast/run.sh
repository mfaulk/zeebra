#!/usr/bin/env bash
# From the repository root, with a new scratch directory (not under $HOME) as argument.
# Writes runs.jsonl and timing.csv into that directory; copy them here to refresh the records.
set -euo pipefail
study="$PWD/research/2154-forecast"
mkdir "$1"
scratch=$(cd "$1" && pwd)
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/build}" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-16}"
for r in rp2 rp3; do
    python3 -B tools/permutation_corpus.py catalog --task T-PT1 \
        --revision 922369a9ccc5677a7a8d7a59372e177a273e2557 \
        "poseidon2-rf2-$r-s0@goldilocks" > "$scratch/$r.json"
    python3 -B "$study/input.py" < "$scratch/$r.json" > "$scratch/$r.rs"
done
cargo build --release --lib --locked
lib="$CARGO_TARGET_DIR/release"
RP2="$scratch/rp2.rs" RP3="$scratch/rp3.rs" rustc --edition 2021 -C opt-level=3 \
    -L "dependency=$lib/deps" --extern "zeebra=$lib/libzeebra.rlib" "$study/probe.rs" \
    -o "$scratch/probe"
for r in rp2 rp3; do
    /usr/bin/time -v -o "$scratch/$r.time" "$scratch/probe" "$r" "${WORKERS:-16}" \
        >> "$scratch/runs.jsonl" &
    timer=$!
    sleep 1
    pid=$(pgrep -P "$timer" -x probe)
    tools/rss-guard.sh probe "$r" $((64 * 1024 * 1024)) --kill-pid "$pid" &
    guard=$!
    wait "$timer"
    kill "$guard" 2>/dev/null || true
    grep 'Maximum resident' "$scratch/$r.time"
done
ZB_2154_SHAPES=16807:1610,117649:10047 ZB_2154_TEAMS="${TEAMS:-1,8,16,32}" ZB_2154_REPS="${REPS:-3}" \
    cargo test --release --lib --locked -- --ignored --nocapture --exact \
    grobner::fglm::multiplication::tests::point_operator_scaling_timing \
    | grep -E '^[0-9]|^dimension' > "$scratch/timing.csv"
