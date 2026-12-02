# #1414 step 1: the lane's conversions and the batches off it

**Measured at:** `942bd421` (tag `measured/1414-lane-census`): `main` at `41a6f456` plus the
`research-lane-census` instrument. `examples/m34_matrix.rs` built with
`--release --features research-lane-census` (Thin LTO, 16 codegen units,
`-C target-cpu=x86-64-v3`), rustc 1.99.1.

**Mode:** development. Threadripper PRO 5995WX, one pinned CPU (12), no reservation and no
`tools/bench-job`; load average 6.0 at the start and 3.7 at the end. Every time figure is a share
inside one attempt. No duration here is a record.

The finding is [`docs/research/m37-lane-conversion-count.md`](../../docs/research/m37-lane-conversion-count.md).

| File | What |
|---|---|
| `run.sh` | The 50 attempts: 5 rows × 3 repetitions × (`batches`, `arms`, uncounted `plain`) on `--engine sig`, then one `adaptive` attempt a row |
| `records.jsonl.gz` | Every `m34_matrix` reply, with `arm`, `rep` and `cpu` added |
| `table.py` | Checks the counts and prints the tables |
| `tables.md` | `table.py`'s output on `records.jsonl.gz` |

## Reproduce

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1414 RUSTC_WRAPPER=""
cargo build -j24 --release --features research-lane-census --example m34_matrix
cargo build -j24 --release --features research-sigf4 --example m33_qualify
python3 research/1333-m36-panel/catalog.py build \
    --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
research/1414-lane-conversion-count/run.sh $CARGO_TARGET_DIR/release/examples/m34_matrix \
    $CARGO_TARGET_DIR/catalog.json $CARGO_TARGET_DIR/records.jsonl 12
python3 research/1414-lane-conversion-count/table.py $CARGO_TARGET_DIR/records.jsonl
```

The catalog used was the M36 panel's, SHA-256 `1159f438…1861`, the digest
`research/1333-m36-panel/catalog-digests.json` pins.

`table.py` refuses the records unless, for each row, every attempt has the same census counts and
the same basis digest, the census's batches and products sum to the engine's own
(`SigF4Statistics::batches`, `lane_batches`, `coefficient_products`), and the dispatcher's
attempt took the signature route.

The instrument's own tests:

```bash
cargo test -j24 --lib --features research-lane-census lane_census
```
