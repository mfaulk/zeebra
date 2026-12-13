# Weighted pair selection (#1989)

[Decision](../../docs/research/weighted-pair-selection.md) · [Tables](tables.md)

**Measured at:** `08b0a3739a359aab6bf5075a6c8ffc7da13d1ccf` plus the private
overlay in this directory. Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0,
default features, release without LTO, unpinned development measurements.

`fixtures.py` exports three M34 catalog records and one Feistel-MiMC model.
`prepare.py` copies the sources, adds a cached selection key to heap entries
and builds the driver from `driver.rs.in` and #1192's chain generator.
The private queue supports the conventional settings measured here. In particular,
Hilbert prediction, deferral and degree discards are off. The overlay does not
implement weighted versions of those operations.

`collect.py` launches a fresh process per fixture, key and measurement mode.
`runs.jsonl.gz` stores one line per process. Traced processes emit the dimensions
of each batch. Timed processes make eleven calls without matrix logging.
Each call records nanoseconds, batches, maximum rows and maximum columns.
The driver compares repeated bases exactly. The summary checks the SHA-256 of
the reduced basis across keys and modes, checks matrix counts and both maxima,
and requires the same sequence of dimensions for unit weights.

From the repository root, replay the committed table or measure into a new directory.

```bash
set -euo pipefail
d=research/1989-weighted
python3 "$d/summarize.py" | diff - "$d/tables.md"
scratch=$(mktemp -d)
python3 "$d/fixtures.py" "$scratch/data"
python3 "$d/prepare.py" "$scratch/work"
(cd "$scratch/work" && CARGO_TARGET_DIR="$scratch/work/target" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false cargo build --release --locked --example weighted)
python3 "$d/collect.py" "$scratch/work" > "$scratch/runs.jsonl"
python3 "$d/summarize.py" "$scratch/runs.jsonl"
```
