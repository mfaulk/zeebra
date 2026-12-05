# #1654: the band census of the parallel cascade

The note is
[`docs/research/1654-cascade-band-census.md`](../../docs/research/1654-cascade-band-census.md).

**Measured at:** see the note's header.

| File | What |
|---|---|
| `census.py` | `run` takes each row at 1 worker and, at 4 and 8, uncounted, five times with claims of one target and twice with claims of four; `table` prints `tables.md` |
| `records.jsonl.gz` | One line per attempt, 68 in all: the reply's counters and its `cascade_census`, with every time and memory figure dropped |
| `tables.md` | What `census.py table records.jsonl.gz` prints; CI's `research-cascade-census` set holds the two together |

## The instrument

`sigf4::cascade_census` (feature `research-cascade-census`), off until `start` is called on the
thread that runs the solve. The parallel cascade (`sigf4::claim`) has two passes, phase A against
the reducer block and the cascade pass, and in each a worker claims the next target when it comes
free. The census logs every pivot application against its target and the worker that claimed it:
the column, the pivot's length, its arm, and whether it is a reducer's row or an earlier target's.
When the batch ends the log is grouped two ways.

- **Worker bands**: each worker's claims of a pass, four at a time in the order it made them.
- **Adjacent bands**: targets 4i to 4i + 3 in signature order.

A read is one pivot row in one band, and its lanes are the band's rows that applied it. A batch the
engine abandons at a promotion (#961) is counted apart from one it keeps.

`m34_matrix --engine sig --workers W --cascade-census N` adds `cascade_census` to the reply. `N`
is the adjacent targets a claim takes: 1 is the cascade as shipped, 4 makes every worker's claim
an adjacent band. `rows_digest` hashes every target's applications in rank order, so two attempts
with one digest did the same work on every target whatever the schedule was. A column whose
reducer the signature rule refuses to some rows has two pivots, the reducer and the earlier target
that leads there, so a read is named by its column and its source.

With the feature off none of it is compiled: the hooks in `claim.rs` and `Engine::claim` are each
behind `cfg(feature = "research-cascade-census")`. Its tests:

```sh
cargo test --features research-cascade-census --lib grobner::sigf4::cascade_census
cargo test --features research-cascade-census --lib grobner::sigf4::cascade_tests
cargo test --features research-cascade-census --example m34_matrix
```

`table` asserts what the note leans on:

- every attempt of a row returns the one-worker basis digest;
- counting moves no engine counter but the wait counts: each counted attempt's counters equal the
  uncounted attempt's at the same worker count;
- at one worker count every counted attempt of a row has one `rows_digest`, and every count
  outside the worker bands is the same with claims of one and of four, in every run;
- between 4 and 8 workers `work_digest`, the same hash with each pivot's arm left out, and the
  counted products are equal: the lane rule reads the worker count, so a batch can be on the
  lane at 4 workers and on field rows at 8 while the eliminations stay the same;
- the logged applications sum to the products the cascade's outcomes report, in kept and in
  abandoned batches, and the abandoned total is #1637's `cascade_products`;
- each grouping holds every application exactly once;
- with claims of four, the worker bands are the adjacent bands, count for count.

## Reproducing

The catalog is M37's panel, rebuilt, not committed
([`research/1424-m37-panel`](../1424-m37-panel/README.md)). Every count outside the worker bands is
the same on any machine; the worker bands depend on the schedule.

```sh
export CARGO_TARGET_DIR=<private target> RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
T=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $T/m33_qualify --out catalog.json
cargo build --release --locked --features research-cascade-census,research-abandon-census \
  --example m34_matrix
python3 research/1654-cascade-band-census/census.py run --matrix $T/m34_matrix \
  --catalog catalog.json --out research/1654-cascade-band-census/records.jsonl.gz
python3 research/1654-cascade-band-census/census.py table \
  research/1654-cascade-band-census/records.jsonl.gz > research/1654-cascade-band-census/tables.md
```

`run` appends to its output, so remove an old `records.jsonl.gz` first. Without
`research-abandon-census` the records lack `abandoned_cascade_products` and `table` skips that one
check.
