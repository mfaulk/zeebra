# #1542: Eco-13's peak after shared coefficients

Note: [`docs/research/m38-eco13-peak.md`](../../docs/research/m38-eco13-peak.md).

| File | What it is |
|---|---|
| `count.py` | `run` executes `sigf4_held_bytes` once per row, field and arm; `tables` prints the note's tables (`count-tables.md`) |
| `records/count.jsonl.gz` | The count at `84b762ea`: exact heap peaks and every batch's held bytes, Eco-13 and Katsura-12 at `m31` and `w59` |
| `direction.sh`, `records/direction.jsonl.gz` | The laptop direction of the note's §4 at `20ad0d61`: call wall off and on, three rounds. Not a result |
| `manifest.py` | The pinned read's bench-job manifest: `m34_matrix --engine sig --column-basis` with and without `--narrow-columns`, and the PR's base, at 1 and 16 workers |

## Reproducing the count

```bash
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
git checkout 84b762ea
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4 --example sigf4_held_bytes
python3 research/1542-eco13-peak/count.py run \
  --bin $CARGO_TARGET_DIR/release/examples/sigf4_held_bytes --out count.jsonl
python3 research/1542-eco13-peak/count.py tables count.jsonl
```

The heap figures are a tracking allocator's (the sum of live allocation sizes), so they do not
depend on the load. The run named the control arm `main`; the committed records were relabeled
`off`, which `count.py` now writes.
