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

## The M37 scoreboard rows (2026-12-02)

**Measured at:** `14504b65` (tag `measured/1438-z0-rows`): `main` at `004440f8` plus the field-row
run count. `examples/m34_matrix.rs` built with `--release --features
research-lane-census,external-runners` (Thin LTO, 16 codegen units) on the Threadripper PRO
5995WX, unreserved.

**Mode:** counts only. Every figure `tables-z0.md` prints is a deterministic count. The records'
wall times were taken under the census's extra pass on a shared machine, and nothing reads them.

| File | What |
|---|---|
| `run-z0.sh` | One `m34_matrix --engine adaptive --lane-census runs` attempt on Katsura-12, Eco-13, MQ-12, Chandrasekhar-H 12 and Noon-9 at 2³¹ − 1 and 2⁶⁴ − 59 |
| `records-z0.jsonl.gz` | Every reply |
| `table_z0.py` | Checks the counts, and each basis digest against the Z0 scoreboard's records, and prints the tables |
| `tables-z0.md` | `table_z0.py`'s output on `records-z0.jsonl.gz` and `research/1424-m37-z0/r-5.jsonl.gz` |

The inputs are the M37 panel's records
([`research/1424-m37-panel`](../1424-m37-panel/README.md)), one `record.json` a row under
`<inputs>/<field>/<row>/`:

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1438 RUSTC_WRAPPER=""
cargo build --release --features research-lane-census,external-runners --example m34_matrix
research/1438-sparse-arm-runs/run-z0.sh $CARGO_TARGET_DIR/release/examples/m34_matrix \
    <inputs> $CARGO_TARGET_DIR/records-z0.jsonl
python3 research/1438-sparse-arm-runs/table_z0.py $CARGO_TARGET_DIR/records-z0.jsonl \
    research/1424-m37-z0/r-5.jsonl.gz
```

The ten attempts take about 100 s together.

## Reproduce (step 1's five rows)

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
