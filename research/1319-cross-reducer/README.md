# #1319: cross-reducer run test (M36-C count)

The data behind [`docs/research/cross-reducer-run-test.md`](../../docs/research/cross-reducer-run-test.md).

**Measured at:** `695f82a1` (tag `measured/1319-cross-reducer`). Counts only.

| File | What it is |
|---|---|
| `runs.jsonl.gz` | 16 `sig_f4_study --run-test` records, the rows of #1296, written by `research/1296-run-test-census/run.py`. `statistics.run_test` is #1296's census and `statistics.run_test_cross` the cross-reducer one; each keeps its `total` only |
| `summarize.py` | The tables: both tests side by side, divergences, the decision rule |
| `tables.md` | `summarize.py`'s output |

## Reproduce

```sh
export CARGO_TARGET_DIR=... RUSTC_WRAPPER="" TMPDIR=$CARGO_TARGET_DIR/tmp   # see CLAUDE.md
cargo build --release --features research-run-test,external-runners --example sig_f4_study --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1162-m35-baseline/catalog.py build --qualify $B/m33_qualify --study $B/sig_f4_study \
  --out "$TMPDIR/m35-catalog.json"
python3 research/1296-run-test-census/run.py --study $B/sig_f4_study \
  --catalog "$TMPDIR/m35-catalog.json" --out "$TMPDIR/runs.jsonl"
python3 research/1319-cross-reducer/summarize.py runs.jsonl.gz > research/1319-cross-reducer/tables.md
```

`run.py` writes per-batch records too; the committed file drops them (the tables read totals).
