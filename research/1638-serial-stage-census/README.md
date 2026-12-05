# #1638: final interreduction and bookkeeping, by part

The note is
[`docs/research/1638-serial-stage-census.md`](../../docs/research/1638-serial-stage-census.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `census.py` | `run` takes each row three times at one worker, once at eight, and three times at one worker with the interreduction sweep in the 31-bit lane; `table` prints `tables.md` |
| `records.jsonl.gz` | One line per attempt, 28 in all: the reply's counters and its `stage_census` |
| `tables.md` | What `census.py table records.jsonl.gz` prints; CI's `research-stage-census` set holds the two together |

## The instrument

`sigf4::stage_census` (feature `research-stage-census`), reported by `m34_matrix --engine sig
--stages` as `stage_census`.

- **Final interreduction.** Clocks around the five parts of `Engine::interreduce_in_columns`
  (closure, column order, lane conversion, sweep, build), the closure's rounds, and each seed's
  products in the sweep.
- **Bookkeeping.** One line a batch (`round_fields` names its integers): the selection's sort
  and criteria, and the insertion's ranks and pair loops, each clocked. The pair loop's calls on
  the syzygy store are logged for the round and replayed when it ends, against a copy of the
  store taken when the insertion began: in the engine's order, the inserts alone, every query
  against the store before, the passing queries against the store after, every insert's
  signature against the store before, and the inserts that pass that read. `store_by_index`
  replays each signature index's calls alone.

The replays are best of three, and the build makes thirteen passes or so over each round's
store calls, so its call time is several times the engine's. Its tests:

```sh
cargo test --features research-stage-census --lib grobner::sigf4::stage_census
cargo test --features research-stage-census --example m34_matrix
```

`table` asserts what the note leans on: every count is the same in the three reads, at 1 and 8
workers, and with the sweep in the lane; the basis is the same in all of them; and each replay
ends with a store of the engine's size (asserted in the instrument itself).

## Reproducing

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)). The counts are the same on any
machine; the clock shares are the machine's.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
T=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
cargo build --release --locked --features research-stage-census --example m34_matrix
python3 research/1638-serial-stage-census/census.py run --matrix $T/m34_matrix \
  --catalog catalog.json --out research/1638-serial-stage-census/records.jsonl.gz
python3 research/1638-serial-stage-census/census.py table \
  research/1638-serial-stage-census/records.jsonl.gz > research/1638-serial-stage-census/tables.md
```

The run takes about ten minutes on an Apple M4 Pro.

`census.py` holds the bench host's 8-worker seconds for the call and the two stages, copied from
[`m39-t-scaling-attribution.md`](../../docs/research/m39-t-scaling-attribution.md) §3. They are
not read here.
