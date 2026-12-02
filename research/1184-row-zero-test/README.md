# #1184 item 2: a per-row sketch zero test in the signature engine (M37-E count)

The data behind [`docs/research/m37-row-zero-test-count.md`](../../docs/research/m37-row-zero-test-count.md).

**Measured at:** `8c1c0e95` (tag `measured/1184-row-zero-test`), `--release` (Thin LTO, 16 codegen
units), rustc 1.99.1. Counts only: no clock and no memory figure.

| File | What it is |
|---|---|
| `run.py` | One fresh `sig_f4_study --row-sketch` process a row: Eco-12/13, Katsura-12, Chandrasekhar-H 12, `mq-full-11-s0`, `mq-full-12-s0`, Noon-9, at `m31` (2³¹ − 1) and `w59` (2⁶⁴ − 59) |
| `assemble.py` | Joins `run.py`'s outputs in table order and keeps the fields the tables read |
| `runs.jsonl.gz` | The 14 records. `statistics.row_sketch` is the count (`sigf4::row_sketch::RowSketchBatch`): `total`, then each batch |
| `summarize.py` | The tables: the split against the engine and #1296, what the test rules, what a sketch costs, the net and the go rule, and a gate by batch |
| `tables.md` | `summarize.py`'s output |
| `prototype/` | The follow-up: the opt-in mode built on this count and its development read ([README](prototype/README.md)) |

In a record, arrays of two are `s = 1` then `s = 2` for `ruled`, `saved_products`, `false_zeros`
and `missed_zeros`, and the first and second sketch vector for `refresh_products` and
`propagate_products`. The cost of `s` vectors under the eager schedule is their `refresh_products`
and `propagate_products` plus `s · row_entries`; under the lazy one it is
`s · (lazy_products + row_entries)`.

## Reproduce

```sh
export CARGO_TARGET_DIR=... RUSTC_WRAPPER="" TMPDIR=$CARGO_TARGET_DIR/tmp   # see CLAUDE.md
cargo build --release -j24 --features research-run-test,external-runners --example sig_f4_study
B=$CARGO_TARGET_DIR/release/examples
IN=<input tree>    # research/m37-scoreboard/m37_scoreboard.py inputs: <field>/<row>/record.json
python3 research/1184-row-zero-test/run.py --study $B/sig_f4_study --inputs $IN --out "$TMPDIR/runs.jsonl"
python3 research/1184-row-zero-test/assemble.py "$TMPDIR/runs.jsonl" | gzip -n -9 \
  > research/1184-row-zero-test/runs.jsonl.gz
python3 research/1184-row-zero-test/summarize.py > research/1184-row-zero-test/tables.md
```

The whole set takes a few minutes; `mq-full-12-s0` is the long row. `summarize.py` asserts that each
record's split equals the engine's own counters, and compares it with
`research/1296-run-test-census/runs.jsonl.gz` where the rows coincide.
