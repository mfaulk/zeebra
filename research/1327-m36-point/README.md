# #1327: point task with an exact and a Monte Carlo basis (M36-H)

The data behind [`docs/research/m36-point-solving.md`](../../docs/research/m36-point-solving.md).

**Measured at:** `85930476`. Development mode: unpinned walls, twelve attempts side by side; no
figure here decides a gate.

| File | What it is |
|---|---|
| `probe.sh` | Runs `m34_matrix --task point` on six development rows with `--engine adaptive` and `--engine mc --seed 1`, one worker, pinned one CPU each |
| `probe-dev.jsonl` | The twelve replies, coordinates and stage tables dropped. `grevlex_ns`, `fglm_ns` and `search_ns` are the stage clocks |

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1327
cargo build --release --features research-sigf4,external-runners --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py build --qualify $CARGO_TARGET_DIR/release/examples/m33_qualify \
  --out $CARGO_TARGET_DIR/catalog.json
B=$CARGO_TARGET_DIR/release/examples/m34_matrix C=$CARGO_TARGET_DIR/catalog.json bash research/1327-m36-point/probe.sh
```
