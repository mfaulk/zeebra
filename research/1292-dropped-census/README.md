# #1292: the signature-basis elements Eco's reduced basis drops

Evidence for [`docs/research/dropped-element-census.md`](../../docs/research/dropped-element-census.md).

**Measured at:** `b0fd8628` (tag `measured/1292-dropped-census`), `sig_f4_study` with
`--features research-sigf4-usage,research-sigf4-split`, one worker. Every figure is a count and does
not depend on the machine.

## Files

| File | What it is |
|---|---|
| `census.py` | `run` makes one fresh process per row; `tables` renders the note's tables |
| `records/eco.jsonl.gz` | `sig_f4_study --digest-only` reports for Eco-12, Eco-13 and Eco-14 |
| `tables.md` | `census.py tables records/eco.jsonl.gz` |

## Reproduce

```bash
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-sigf4-usage,research-sigf4-split --example sig_f4_study
python3 research/1292-dropped-census/census.py run \
  --bin $CARGO_TARGET_DIR/release/examples/sig_f4_study --out eco.jsonl
python3 research/1292-dropped-census/census.py tables eco.jsonl
```

Eco-14 takes about 2 minutes and 8 GB of resident memory with both instruments on.
