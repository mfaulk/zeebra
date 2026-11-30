# #1324: handover boundary sweep (M36-D)

The data behind [`docs/research/m36-handover.md`](../../docs/research/m36-handover.md).

**Measured at:** `8c4de347` (tag `measured/1324-handover`). Development mode: unpinned walls,
eight attempts side by side; no figure here decides a gate.

| File | What it is |
|---|---|
| `sweep.py` | Runs `m34_matrix` on development rows of the M36 panel, one process per attempt pinned to one CPU. Arms: `sig`, `adaptive`, `mc`, and `handover` at `continue@D` and `continue@fall` |
| `sweep.jsonl` | 96 attempts: eight rows, seed 1, boundaries 2–9 and `fall` |
| `seeds.jsonl` | 30 attempts: Eco-12, Eco-13 and Katsura-12 at boundaries 7 and 8, seeds 2 and 3 |
| `table.py` | One line per row and arm: wall, boundary reached, seed size, products, digest agreement |

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1324
cargo build --release --features research-sigf4,external-runners --example m34_matrix --example m33_qualify
B=$CARGO_TARGET_DIR/release/examples
python3 research/1333-m36-panel/catalog.py build --qualify $B/m33_qualify --out $CARGO_TARGET_DIR/catalog.json
python3 research/1324-m36-handover/sweep.py --matrix $B/m34_matrix --catalog $CARGO_TARGET_DIR/catalog.json \
  --panel research/1333-m36-panel/panel.json --out sweep.jsonl [--rows ID,...] [--degrees 2-9] [--seeds 1]
python3 research/1324-m36-handover/table.py sweep.jsonl
```

`sweep.py` refuses rows outside the panel's development split.
