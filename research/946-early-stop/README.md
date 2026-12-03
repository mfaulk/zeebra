# #946: when could the signature engine have stopped?

Evidence for [`docs/research/sigf4-early-stop-census.md`](../../docs/research/sigf4-early-stop-census.md).

**Measured at:** `27dcac03` (tag `measured/946-early-stop`), `sig_f4_study` with
`--features research-sigf4-usage,research-sigf4-split`, one worker. Every figure is a count and does
not depend on the machine. The row list, the tables and a filter in `census.py` were edited after
that commit; nothing the binary is built from was.

| File | What it is |
|---|---|
| `census.py` | `run` makes one fresh process per row, and an F4 run to compare the basis digest with; `tables` checks the records and renders the tables |
| `records/census.jsonl.gz` | one record per row: batches, the census per finished degree, digests |
| `tables.md` | `census.py tables records/census.jsonl.gz` |

`mq-random-9-s9`, `mq-random-10-s4` and the unplanted dense 12×24 row are the unit ideal, where the
engine stops at the constant. `run` skips them.

## Reproduce

```bash
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
cargo build --release --features research-sigf4-usage,research-sigf4-split --example sig_f4_study
python3 research/946-early-stop/census.py run \
  --bin $CARGO_TARGET_DIR/release/examples/sig_f4_study --out census.jsonl
python3 research/946-early-stop/census.py tables census.jsonl
```

The whole list takes under an hour on a laptop; the 20×40 row is a third of it.
