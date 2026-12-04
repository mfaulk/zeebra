# #1584: runs of 4 to 7 and a segmented pivot's per-run overhead

**Measured at:** `5d43c1bd` (tag `measured/1584-lane-run-overhead`): `main` at `e1afad9d` plus the
`segments_*` counts this directory's PR adds to `sigf4::lane_census`. `examples/m34_matrix.rs`
and `examples/m33_qualify.rs` built with `--release --features research-lane-census,external-runners`
(`CARGO_PROFILE_RELEASE_LTO=thin`, 16 codegen units), rustc 1.95.0, on an Apple M4 Pro laptop.

**Mode:** counts only. Every figure `tables.md` prints is a deterministic count, or a bound
computed from counts and #1414's time shares (measured at `942bd421`). The records have their
clocks and memory figures stripped (`research/1567-m38-counts/counts.py scrub`).

The finding is [`docs/research/m38-lane-run-overhead.md`](../../docs/research/m38-lane-run-overhead.md).

| File | What |
|---|---|
| `run.sh` | One `m34_matrix --engine adaptive --workers 1 --lane-census runs` attempt on each kernel row at 2³¹ − 1 |
| `records.jsonl.gz` | Every reply, times and memory removed |
| `table.py` | Checks the counts (and, given #1438's records, every digest and run bucket) and prints the tables |
| `tables.md` | `table.py`'s output on `records.jsonl.gz` and `research/1438-sparse-arm-runs/records-z0.jsonl.gz` |

## Reproduce

```bash
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER=""
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-lane-census,external-runners \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
research/1584-lane-run-overhead/run.sh $CARGO_TARGET_DIR/release/examples/m34_matrix \
  $CARGO_TARGET_DIR/catalog.json $CARGO_TARGET_DIR/records.jsonl
python3 research/1567-m38-counts/counts.py scrub $CARGO_TARGET_DIR/records.jsonl records.jsonl
python3 research/1584-lane-run-overhead/table.py records.jsonl \
  research/1438-sparse-arm-runs/records-z0.jsonl.gz
```

`catalog.py build` rewrites `research/1424-m37-panel/catalog-digests.json`; it came back unchanged.
