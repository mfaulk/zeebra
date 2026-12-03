# #1292: the rows dominated at birth, reduced past their blocked lead

Evidence for [`docs/research/blocked-lead-census.md`](../../docs/research/blocked-lead-census.md).

**Measured at:** `b1911718` (tag `measured/1292-blocked-lead`), `sig_f4_study` with
`--features research-sigf4-usage,research-sigf4-split`, one worker. Every figure is a count and does
not depend on the machine. `census.py` was written after that commit; nothing the binary is built
from was changed.

## Files

| File | What it is |
|---|---|
| `census.py` | `run` makes one fresh process per row; `tables` checks each record against its own `dropped_census` and renders the note's tables |
| `records/eco.jsonl.gz` | `sig_f4_study --digest-only --past-lead 100000000000` reports for Eco-12, Eco-13 and Eco-14 |
| `tables.md` | `census.py tables records/eco.jsonl.gz` |

## Reproduce

```bash
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-sigf4-usage,research-sigf4-split --example sig_f4_study
python3 research/1292-blocked-lead/census.py run \
  --bin $CARGO_TARGET_DIR/release/examples/sig_f4_study --out eco.jsonl
python3 research/1292-blocked-lead/census.py tables eco.jsonl
```

All three rows take about 27 minutes on a laptop, nearly all of it Eco-14's census, which is serial.
