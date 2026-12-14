# Guarded monomial keys on H6 (#268)

[Results](../../docs/research/monomial-representation.md#standard-h6-corpus).
Measured at `2c3b12afe3fcb8323fde6ff72b153fb400122a62` on an Apple M4 Pro,
macOS 15.7.3 arm64, rustc 1.95.0, unpinned, one worker, release without LTO,
2026-12-14 UTC. Use the same criterion as [the first study](../268-guarded/README.md).
Require exact answers and at least 20% lower paired median peak RSS per entry.
Keep the guard width fixed for every run.

The private build uses the standard H6 table in
`src/grobner/external/matrix_corpus.rs`. The labels and digest column at this
revision are in `pins.txt`. It replaces the example in the private copy only.
All runs use conventional F4 with serial symbolic and forward phases. Each of
the six permutations of stock, guard and tiny runs once per entry. Each arm
runs in a new process. The runner reads Darwin ru_maxrss in bytes immediately
after solving, before sorting terms, serializing coefficients or doing the
separate matrix recapture on the first repetition. Counts sum unique keys
per queue across batches. The collector compares complete sorted basis bytes
within each triple. The summary checks SHA-256 agreement across repetitions.

Verify the committed archive from the repository root with

```sh
python3 -B research/268-h6/summarize.py
python3 -B research/268-h6/test_summary.py
```

For a new run on macOS at the measured revision, use a fresh scratch directory.

```sh
set -eu
scratch=$(mktemp -d)
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_BUILD_JOBS=6
study=research/268-h6
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --release --locked --features research-sigf4 --example f4_matrix_corpus)
deps=$CARGO_TARGET_DIR/release/deps
rustc --edition 2021 --test -O research/268-guarded/key.rs -o "$scratch/test"
"$scratch/test"
rustc --edition 2021 --test -O -C overflow-checks=off -L "dependency=$deps" \
  --extern zeebra="$(ls "$deps"/libzeebra-*.rlib)" research/268-guarded/overflow.rs -o "$scratch/overflow"
"$scratch/overflow"
python3 -B "$study/collect.py" "$CARGO_TARGET_DIR/release/examples/f4_matrix_corpus" "$scratch/new.jsonl.gz"
python3 -B "$study/summarize.py" "$scratch/new.jsonl.gz"
```
