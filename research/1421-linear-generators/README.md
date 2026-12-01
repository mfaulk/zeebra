# #1421: linear generators across the corpora

Evidence for [`docs/research/m37-linear-generator-count.md`](../../docs/research/m37-linear-generator-count.md).
Every figure is a count; nothing here was timed.

| File | What it is |
|---|---|
| [`run.sh`](run.sh) | Rebuilds every file below |
| [`rows.jsonl`](rows.jsonl) | One record per corpus row, from `examples/linear_generator_count.rs` |
| [`tables.md`](tables.md) | The same counts by cohort and by system |
| [`engines.py`](engines.py) | Step 2: solves each record as read and substituted with `m34_matrix` |
| [`engines.jsonl`](engines.jsonl) | Step 2's counts and reduced-basis digests, per row, engine and arm |
| [`engines.md`](engines.md) | Step 2's comparison table |

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1421 RUSTC_WRAPPER=""
bash research/1421-linear-generators/run.sh
```

The cohorts are the M36 panel (`research/1333-m36-panel`, rebuilt by its `catalog.py`), the
cross-library ladder and the #679 public corpus (`--builtin`), `research/wide-corpus/cases.json`,
and the M34 public and structural catalogs. `engines.py table` exits 1 if a reduced-basis digest
differs between the two arms of a completed row.
