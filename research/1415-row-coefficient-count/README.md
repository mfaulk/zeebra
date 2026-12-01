# #1415 step 1: duplicated row coefficients and the library's peak, counted

Evidence for [`docs/research/m37-row-coefficient-count.md`](../../docs/research/m37-row-coefficient-count.md).

**Measured at:** `e69e49aa` (tag `measured/1415-count`), `examples/sig_f4_study.rs` with
`--release --features research-sigf4` for the sampled runs and `--release --features research-reuse`
for the counts. Counts are deterministic. Every resident-memory sample is development mode: one
process on one unreserved CPU of the bench host.

## Files

| File | What it is |
|---|---|
| `run.sh` | The 18 sampled runs and the 6 census runs, then the records and `tables.md` |
| `count.py` | The counted model of the call's three moments, and every table |
| `tables.md` | `count.py tables` over the records |
| `records/rss.jsonl.gz` | Three runs a row and arm of the plain build, `VmRSS` every 20 ms |
| `records/counts.jsonl.gz` | One run a row and arm with `--tail-store`: each batch's columns and entries |

The arms are the default and `--id-terms` (#1240). The sampling and the record format are
`research/1272-m35-gap-profile/profile.py`'s, unchanged.

## Reproduce

Inputs are #1163's (`research/1163-m35-confirmation/confirm.py inputs`). Pick an unreserved CPU
from `Cpus_allowed_list` first.

```bash
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1415 RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example sig_f4_study --example m33_qualify -j24
CARGO_TARGET_DIR=$CARGO_TARGET_DIR/reuse \
  cargo build --release --features research-reuse --example sig_f4_study -j24
python3 research/1163-m35-confirmation/confirm.py inputs \
  --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify --out $CARGO_TARGET_DIR/inputs
bash research/1415-row-coefficient-count/run.sh $CARGO_TARGET_DIR $CARGO_TARGET_DIR/inputs \
  $CARGO_TARGET_DIR/out 50
```

About 12 minutes, most of it the Chandrasekhar-H 13 census. `count.py` asserts that the sampled
and the counted runs of a row agree on its basis terms, matrix entries, batches and largest charge.
