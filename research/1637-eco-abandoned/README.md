# #1637: what the parallel cascade wastes at a promotion

The note is [`docs/research/1637-eco-abandoned.md`](../../docs/research/1637-eco-abandoned.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `census.py` | `run` takes each row at 1, 2, 4 and 8 workers, twice; `table` prints `tables.md` |
| `records.jsonl.gz` | One line per attempt, 24 in all: the reply's counters and its `abandoned_batches` |
| `tables.md` | What `census.py table records.jsonl.gz` prints; CI's `research-abandon-census` set holds the two together |

## The instrument

`sigf4::abandon_census` (feature `research-abandon-census`). When `Engine::claim` gives a batch up
at a promotion, the engine keeps the cascade's outcome for every target. The serial pass then
redoes the batch as it always does, and the census compares the two, target by target: the kind
and the row, cell for cell. A target is *settled* up to the first promoting row, *below* after it
with a signature below every promoted row's, *equal* above one with the same outcome from both
passes, *changed* otherwise. `m34_matrix --engine sig --stages` adds `abandoned_batches` to the
reply. Its tests:

```sh
cargo test --features research-abandon-census --lib grobner::sigf4::abandon_census
cargo test --features research-abandon-census --example m34_matrix
```

`table` asserts what the note leans on: the two runs of an attempt agree in every count, the
census is the same at 2, 4 and 8 workers, the basis is the same at every worker count, and no
settled or below target was changed.

## Reproducing

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)). The counts are the same on any
machine.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
T=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
cargo build --release --locked --features research-abandon-census --example m34_matrix
python3 research/1637-eco-abandoned/census.py run --matrix $T/m34_matrix \
  --catalog catalog.json --out research/1637-eco-abandoned/records.jsonl.gz
python3 research/1637-eco-abandoned/census.py table research/1637-eco-abandoned/records.jsonl.gz \
  > research/1637-eco-abandoned/tables.md
```

The run takes about a minute on an Apple M4 Pro.
