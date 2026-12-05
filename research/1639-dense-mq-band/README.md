# #1639: the band on dense MQ

The note is [`docs/research/1639-dense-mq-band.md`](../../docs/research/1639-dense-mq-band.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `census.py` | `run` takes the records; `table` prints `tables.md` |
| `records.jsonl.gz` | 126 lines: 10 `split` (each batch, the band on and off), 20 `adaptive` (`band_rows` at 1 and 8 workers), 96 `pair` (the switch on against off, 12 pairs a cell) |
| `tables.md` | What `census.py table records.jsonl.gz` prints; CI's `research-sigf4-split` set holds the two together |

## The instrument

Under `research-sigf4-split` each batch's `BatchSplit` carries `band_rows`, the targets the
four-row band swept, and `lane_nonzeros` and `lane_sparse_nonzeros`, the reducer block's lane
nonzeros in all and in rows stored sparse: what `Engine::bands` reads. `m34_matrix --engine sig
--stages` prints them in `split_batches` with the batch's pass clocks. In the default build
`m34_matrix` prints `band_rows` on the F4 arms too, from `F4Statistics::signature_band_rows`.

```sh
cargo test --features research-sigf4-split --lib grobner::sigf4::tests::test_split_batches
cargo test --lib test_adaptive_solve_reports_the_rows_its_band_swept
```

`table` asserts what the note leans on: the switch changes no product, target, batch or basis;
a batch is swept exactly when half or more of its block's lane nonzeros are stored sparse; the
adaptive arm's `band_rows` at one worker is the `sig` arm's, and 0 at eight.

## Reproducing

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)). The counts are the same on any
machine; the clocks are the machine's.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
T=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
cargo build --release --locked --features research-sigf4-split --example m34_matrix
cp $T/m34_matrix m34_split
cargo build --release --locked --example m34_matrix
python3 research/1639-dense-mq-band/census.py run --split m34_split --matrix $T/m34_matrix \
  --catalog catalog.json --out research/1639-dense-mq-band/records.jsonl.gz
python3 research/1639-dense-mq-band/census.py table \
  research/1639-dense-mq-band/records.jsonl.gz > research/1639-dense-mq-band/tables.md
```
