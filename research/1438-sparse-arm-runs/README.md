# #1438 step 1: the sparse arm's consecutive-column runs

**Measured at:** `0dc3909a` (tag `measured/1438-sparse-arm-runs`): `main` at `f527774b`, plus
#1437's `research-lane-census` instrument and the `runs` detail this directory's PR adds.
`examples/m34_matrix.rs` built with `--release --features research-lane-census,external-runners`
(Thin LTO, 16 codegen units), rustc 1.95.0, on an Apple M4 Pro laptop.

**Mode:** counts only. Every figure the tables print is a deterministic count, and every work
counter and basis digest matches #1414's x86-64 records (`table.py` checks it). The records also
hold the run's wall times; they are unpinned laptop reads under the census's extra pass, and
nothing here reads them. The last table's time shares are #1414's, measured at `942bd421`.

The finding is [`docs/research/m37-sparse-arm-runs.md`](../../docs/research/m37-sparse-arm-runs.md).

| File | What |
|---|---|
| `run.sh` | One `m34_matrix --engine sig --lane-census runs` attempt on each of the five rows |
| `records.jsonl.gz` | Every reply |
| `table.py` | Checks the counts (and, given #1414's records, the work and digests) and prints the tables |
| `tables.md` | `table.py`'s output on `records.jsonl.gz` and #1414's records |

## Reproduce

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1438 RUSTC_WRAPPER=""
cargo build --release --features research-lane-census,external-runners \
    --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py build \
    --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
research/1438-sparse-arm-runs/run.sh $CARGO_TARGET_DIR/release/examples/m34_matrix \
    $CARGO_TARGET_DIR/catalog.json $CARGO_TARGET_DIR/records.jsonl
python3 research/1438-sparse-arm-runs/table.py $CARGO_TARGET_DIR/records.jsonl \
    research/1414-lane-conversion-count/records.jsonl.gz
```

`catalog.py build` rewrites `research/1333-m36-panel/catalog-digests.json`; it should come back
unchanged. The five records used here were built with `catalog.record` and checked against that
file's pinned input digests.
