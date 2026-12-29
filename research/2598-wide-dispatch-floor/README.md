# #2598: where the transform tree pays over the wide tier on aarch64

**Measured at:** `ca7a97ae` (base: origin/main `4b4276cc` plus BN254, BLS12-381 and Pallas in
`transform_tree_ab mode=dispatch`), `cf42dae9` (the wide tier's interpolation floor at 352,
evaluation off) and `2c5b9cb4` (the floor at 336). Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS
15.7.3, rustc 1.95.0, 2026-12-28/29, `--release` (Thin LTO, 16 codegen units), one worker,
unpinned and unreserved, load average 3.5–9.3 (`records/gate/load.txt`), so these are
development figures. The tag `measured/2598-wide-dispatch-floor` (`2c5b9cb4`) keeps the commits
reachable after a squash merge. The write-up is
[`docs/research/2598-wide-dispatch-floor.md`](../../docs/research/2598-wide-dispatch-floor.md).

| File | What |
|---|---|
| `records/explore/coarse-bn254.txt`, `fine-<field>.txt`, `pow2-<field>.txt`, `big-bn254.txt` | the base build's exploratory reads: 129–8192, 192–448, around each power of two to 4608, and 16 384–65 536 |
| `records/gate/{base,new}-<field>-r<run>.txt` | `ab.sh`: base (`ca7a97ae`) and new (`cf42dae9`), 3 runs each alternating, 29 sizes from 20 to 16 384, and 65 536 for BN254 |
| `records/gate-summary.txt` | `summarize.py records/gate`: medians per build and the gate per size |
| `records/confirm/{base,final}-<field>-r<run>.txt` | base against `2c5b9cb4` at 320–384, 3 runs each alternating |
| `ab.sh`, `summarize.py` | the gate driver and its summary |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
for c in ca7a97ae cf42dae9 2c5b9cb4; do
  git checkout $c && cargo build --release --example transform_tree_ab
  cp "$CARGO_TARGET_DIR/release/examples/transform_tree_ab" ttab-$c
done
research/2598-wide-dispatch-floor/ab.sh ./ttab-ca7a97ae ./ttab-cf42dae9 gate
python3 research/2598-wide-dispatch-floor/summarize.py gate
for f in bn254 bls12-381 pallas; do for r in 1 2 3; do for c in ca7a97ae 2c5b9cb4; do
  ./ttab-$c $f mode=dispatch sizes=320,328,336,344,352,384 reps=3 rounds=3 > confirm-$c-$f-r$r.txt
done; done; done
```
