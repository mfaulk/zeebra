# Wiedemann retry census (#1962)

[Decision](../../docs/research/wiedemann-retry-batching.md) · [Tables](tables.md)

**Measured at:** `93191f94c0c8a67a7641ff0a9c0147904a8522cd` plus this standalone
driver. Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, default features,
release without LTO, driver built with `rustc -O`. Unpinned development measurements.

`runs.jsonl.gz` records stdout from two production examples for each strategy
(`block_krylov_study` for powers and `lex_pipeline` for the other two fixtures),
then one GF(2) replay. Each binary case prints dimension, attempt count and final
route. Samples give dimension, repetition, whether paired, and elapsed nanoseconds.
The summary compares basis digests between strategies within each named fixture.
The GF(2) driver asserts exact basis equality against classical conversion and checks
both lanes of each interleaved replay against the serial sequences before timing.

From the repository root, replay the committed record or run a new measurement
in a fresh directory with enough space for the release build.

```bash
set -euo pipefail
d=research/1962-retry
python3 "$d/summarize.py" | diff - "$d/tables.md"
export CARGO_TARGET_DIR=$(mktemp -d)
bash "$d/measure.sh" > "$CARGO_TARGET_DIR/runs.jsonl"
python3 "$d/summarize.py" "$CARGO_TARGET_DIR/runs.jsonl"
```
