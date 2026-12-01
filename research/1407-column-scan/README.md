# #1407: the column scan, records and scripts

Raw material for [`docs/research/reducer-column-scan.md`](../../docs/research/reducer-column-scan.md).

**Measured at:** `49897681` (tag `measured/1407-column-scan`), `examples/m34_matrix.rs`,
`--profile release-fat --features research-sigf4`, rustc 1.99.1. Development mode on the
Threadripper PRO 5995WX. `calibration-w1.jsonl.gz` is an earlier Thin-LTO session on an uncommitted
tree that read the rule's constant from `ZB_SCAN_K`; that knob is not in the tree.
**Across profiles:** everything outside `pinned/` is `release-fat`; `pinned/` is `release` (#1459).

| File | What it is |
|---|---|
| `ab.sh` | interleaved runner: arms `touched` (`--no-column-scan`), `scan` (default), `aa` (default again) |
| `w1.jsonl.gz`, `w16.jsonl.gz` | nine repetitions at 1 and 16 workers |
| `staged.jsonl.gz` | one `--stages` run per row, for `scan_batches`; not a timing record |
| `calibration-w1.jsonl.gz`, `calibration.md` | the constant's calibration, ratios against no scan |
| `summarize.py`, `tables.md` | the tables; fails on any digest disagreement between arms |
| `pinned/` | the publication-mode read of the note's §6, a `--release` build at `f9ebb826`: `manifest.py` writes `manifest.json` for `tools/bench-job`; `report.md` is `bench-job report --baseline touched --bound 1.02`; `journal.jsonl.gz` is the job's journal |

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1407 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
export TMPDIR="$CARGO_TARGET_DIR/tmp"; mkdir -p "$TMPDIR"
cargo build --profile release-fat --features research-sigf4 -j24 \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py build \
  --qualify "$CARGO_TARGET_DIR/release-fat/examples/m33_qualify" --out "$CARGO_TARGET_DIR/catalog.json"
export BIN="$CARGO_TARGET_DIR/release-fat/examples/m34_matrix" CATALOG="$CARGO_TARGET_DIR/catalog.json"
research/1407-column-scan/ab.sh "$CARGO_TARGET_DIR/w1.jsonl" 1 8 9 katsura-12@goldilocks eco-13@goldilocks
research/1407-column-scan/ab.sh "$CARGO_TARGET_DIR/w16.jsonl" 16 8-23 9 katsura-12@goldilocks eco-13@goldilocks
python3 research/1407-column-scan/summarize.py touched "$CARGO_TARGET_DIR"/w1.jsonl
```

The rows are those of the note's result table. To check the committed tables:

```sh
cd research/1407-column-scan
python3 summarize.py touched w1.jsonl.gz w16.jsonl.gz | diff - tables.md
python3 summarize.py base calibration-w1.jsonl.gz | diff - calibration.md
```
