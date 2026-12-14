# Cross-batch hash reuse in conventional F4 (#1942)

Probe on the code at `fa68499c`, Apple M4 Pro, macOS 15.7.3 arm64,
rustc 1.95.0, release without LTO, one worker. Counts only.

Decision before collection. For each AIR row count every invocation of
`Monomial::hash` inside nonempty batches. A hit requires that the full
exponent array was hashed in a strictly earlier batch. Pool counts within
each row. Enter a table prototype only above 50% hits on **both** chains.
Report the symbolic-only share and a distinct-key view separately. Katsura-11
is a control. Check input and answer digests against the #1939 controls.

The [Plonky3 export instructions](../../tests/fixtures/air/README.md) supply
`$AIR`. The run reused the two #1909 catalogs in #1939's compact input
format. To regenerate from the root with the same fixture export:

```bash
set -eu
study=research/1942-reuse
scratch=$(mktemp -d)
export CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER=""
python3 -B "$study/prepare.py" "$scratch/work"
(cd "$scratch/work" && cargo build --locked --release --features research-sigf4 --example m34_matrix --example air_chain)
for h in 1 2; do
  python3 -B research/1939-width/catalog.py "$h" "$scratch/work/target/release/examples/air_chain" "$AIR" > "$scratch/height$h"
done
gzip -dc research/1935-f4-remainder-clocks/catalog-extra.json.gz > "$scratch/controls"
python3 -B "$study/collect.py" "$scratch" > "$scratch/replay.jsonl"
python3 -B "$study/summarize.py" "$scratch/replay.jsonl"
```

## Check the archived result

From the repository root, run the following without building the solver.

```bash
python3 -B research/1942-reuse/summarize.py
scratch=$(mktemp -d)
rustc --edition 2021 --test research/1942-reuse/check.rs -o "$scratch/check"
"$scratch/check"
```

Each line in `runs.jsonl.gz` contains one input and its ordered `reuse`
array. Each batch records the selected degree and independent `all` and
`symbolic` counts. See the [decision and counter definitions](../../docs/research/f4-hash-reuse.md).
