# #1248: newest-element rewriting on the signature route, panel count read

Counts for [`docs/research/sigf4-newest-rewrite-panel.md`](../../docs/research/sigf4-newest-rewrite-panel.md).

**Measured at:** `c5fd7eff` (tag `measured/1248-newest-rewrite`). Release build with `lto=thin`, `codegen-units=16`, feature
`research-sigf4-variants`, on a macOS M-series laptop, one worker. Every figure used is an operation
count, which does not depend on the machine, the build profile or the load.

| File | What |
|---|---|
| `panel.py` | `rows`: the signature-routed rows of the M35 panel. `run`: each row under shipping F4, Schreyer / `⊴_rat` and Schreyer / `⊴_add`, one worker, one solve per process, 6 GiB live budget. `table`: `table.md` |
| `rows.txt` | `panel.py rows`: the 38 rows read and the 16 declared rows that are not signature-routed, with the route #1200 recorded for each |
| `runs.jsonl.gz` | 114 `sig_f4_study` records, three per row |
| `table.md` | `panel.py table` |

A row is signature-routed when `GradedEngine::Adaptive` took the signature route on it in #1200's
publication records (`research/1200-m35-publication/records.jsonl.gz`).

## Reproduce

```sh
export CARGO_TARGET_DIR=... RUSTC_WRAPPER="" TMPDIR=$CARGO_TARGET_DIR/tmp   # see CLAUDE.md
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 cargo build --release \
  --features research-sigf4-variants,external-runners --example sig_f4_study --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1162-m35-baseline/catalog.py build --qualify $B/m33_qualify --study $B/sig_f4_study \
  --out "$TMPDIR/m35-catalog.json"    # must leave catalog-digests.json unchanged; it did here
python3 research/1248-newest-rewrite/panel.py run --study $B/sig_f4_study \
  --catalog "$TMPDIR/m35-catalog.json" --out "$TMPDIR/runs.jsonl"
gzip -n -9 < "$TMPDIR/runs.jsonl" > research/1248-newest-rewrite/runs.jsonl.gz
python3 research/1248-newest-rewrite/panel.py table > research/1248-newest-rewrite/table.md
```

Shipping F4 stops at its default limits on Chandrasekhar-H 13 (all four primes), Noon-9 and
grid-5×5, so those rows have no F4 digest here. Both signature runs complete on every row.
