# #2616: the transform tree's loss just past each power of two

**Measured at:** `7fdcbe46` (new) against `d9fdab76` (base, origin/main at the branch point). Apple
M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-29, `--release` (Thin LTO,
16 codegen units), one worker, unpinned and unreserved. The load average was 4.6–26 during the gate
(`records/gate/load.txt`) because another session was building, so these are development figures.
The write-up is [`docs/research/2616-transform-remnant.md`](../../docs/research/2616-transform-remnant.md).

| File | What |
|---|---|
| `records/explore/p1` … `p4/<field>-s<floor>-r<round>.txt` | `probe.sh` on a `7fdcbe46` build with `probe.patch`: short floors 1 (the base rule) to 257, the dispatch floor forced to 0 |
| `records/gate/{base,new}-<field>-r<run>.txt` | `ab.sh`: base and new, 3 runs each alternating, wide tier and Goldilocks |
| `records/gate-summary.txt` | `summarize.py records/gate`: medians per build and the gate per size |
| `records/confirm/` and `confirm-summary.txt` | base against new at 192–320, 2048 and 16 384, 3 runs each alternating, load average 3.4–4.5 |
| `ab.sh`, `probe.sh`, `probe.patch`, `summarize.py`, `summarize_probe.py` | the drivers, the probe hook and the summaries |

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
for c in d9fdab76 7fdcbe46; do
  git checkout $c && cargo build --release --example transform_tree_ab
  cp "$CARGO_TARGET_DIR/release/examples/transform_tree_ab" ttab-$c
done
research/2616-transform-remnant/ab.sh ./ttab-d9fdab76 ./ttab-7fdcbe46 gate
python3 research/2616-transform-remnant/summarize.py gate
# The probe: apply the patch to 7fdcbe46 and build again.
git apply research/2616-transform-remnant/probe.patch && cargo build --release --example transform_tree_ab
research/2616-transform-remnant/probe.sh "$CARGO_TARGET_DIR/release/examples/transform_tree_ab" \
  bn254 129,257,513,1025,2049 "1 17 33 65 129" p1
python3 research/2616-transform-remnant/summarize_probe.py p1
```
