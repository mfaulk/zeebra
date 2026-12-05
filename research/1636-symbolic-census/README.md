# #1636: the dependency census of symbolic preprocessing

The note is [`docs/research/1636-symbolic-census.md`](../../docs/research/1636-symbolic-census.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `census.py` | `run` takes each row's census at one worker and at eight and three reads of the stage's clocks by part; `table` prints `tables.md` |
| `records.jsonl.gz` | One line per attempt: 10 census lines (5 rows, 1 and 8 workers) and 15 clock lines |
| `tables.md` | What `census.py table records.jsonl.gz` prints; CI's `research-symbolic-census` set holds the two together |

## The instrument

`sigf4::symbolic_census` (feature `research-symbolic-census`) files each search, row, term and
table insert of `Engine::symbolic` under the round of the closure it falls in. It is per thread
and off until `start`; `m34_matrix --engine sig --symbolic-census` turns it on and adds
`symbolic_census` to the reply: `round_fields` names a round's nine integers, and each batch
holds its columns, its handles and its rounds in order. Its tests:

```sh
cargo test --features research-symbolic-census --lib grobner::sigf4::symbolic_census
cargo test --features research-symbolic-census --example m34_matrix
```

The clocks by part are the existing `research-sigf4-split` build of `sig_f4_study`, run with
`--id-terms --lane` so that the stage is the default engine's.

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
cargo build --release --locked --features research-symbolic-census --example m34_matrix
cp $T/m34_matrix m34_census
cargo build --release --locked --features research-sigf4-split --example sig_f4_study
python3 research/1636-symbolic-census/census.py run --matrix m34_census --study $T/sig_f4_study \
  --catalog catalog.json --out research/1636-symbolic-census/records.jsonl.gz
python3 research/1636-symbolic-census/census.py table research/1636-symbolic-census/records.jsonl.gz \
  > research/1636-symbolic-census/tables.md
```

The run takes under five minutes on an Apple M4 Pro.

`census.py` holds the bench host's 8-worker seconds for the stage, copied from
[`m39-t-scaling-attribution.md`](../../docs/research/m39-t-scaling-attribution.md) §3. They are
not read here.
