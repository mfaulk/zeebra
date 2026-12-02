# #1417: handover product counts at 64-bit primes (M37-E)

The data behind [`docs/research/m37-handover-64-bit.md`](../../docs/research/m37-handover-64-bit.md).

**Measured at:** `208c2c01`. Development mode: unpinned, staged walls, 12 attempts side by side.
The product counts and digests are the evidence; no wall here decides a gate.

| File | What it is |
|---|---|
| `sweep.py` | Runs `m34_matrix --stages`, one process per attempt, one worker. Arms: `sig`, `mc`, and `handover` at `continue@D` |
| `sweep.jsonl` | 140 attempts: MQ-11 and MQ-12 at 2⁶⁴ − 59 and 2⁶⁴ − 353, Eco-13 at 2⁶⁴ − 59; boundaries 2–9, seeds 1–3 |
| `table.py` | One line per row and arm: products per leg, their ratio to the exact signature run, digest agreement, and the three least-product boundaries |

The 2⁶⁴ − 353 rows are untouched in M36's panel. #1417 names that prime, so this sweep counts
them; `research/1333-m36-panel`'s own readers still refuse them.

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1417
cargo build -j24 --release --features research-sigf4,external-runners --example m34_matrix --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1333-m36-panel/catalog.py build --qualify $B/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
python3 research/1417-m37-handover-64-bit/sweep.py --matrix $B/m34_matrix --catalog $CARGO_TARGET_DIR/catalog.json \
  --out sweep.jsonl [--rows ID,...] [--degrees 2-9] [--seeds 1-3] [--jobs 12]
python3 research/1417-m37-handover-64-bit/table.py sweep.jsonl
```

## The pinned read (`pinned/`)

**Measured at:** Zeebra `3778ffd4` (tag `measured/1424-z0`, package A's Z0 binary) and grobx
`8005a2a1`, both `--release`; `tools/bench-job` job `8d7bfa9be058` in publication mode on CPUs
8–23 under the exclusive reservation, 2026-12-02, one worker, 9 repetitions.

| File | What |
|---|---|
| `manifest.py` | writes the job's manifest from a Z0 manifest |
| `manifest.json` | the manifest as submitted |
| `report.md` | `tools/bench-job report 8d7bfa9be058 --baseline sig` |
