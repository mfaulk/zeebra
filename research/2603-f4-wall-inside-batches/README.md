# #2603: the wall read inside a conventional F4 batch

Records for [`docs/research/2603-f4-wall-inside-batches.md`](../../docs/research/2603-f4-wall-inside-batches.md).

**Measured at:** `ccf5d843` (the fix) against base `6fe7561c`, 2026-12-29, on a macOS arm64 laptop
(Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds, rustc 1.95.0, `--release`.
Unpinned: **development figures**.

| File | What |
|---|---|
| `overshoot-base.txt`, `overshoot-new.txt` | `overshoot.sh`'s lines: cell, wall, workers, outcome, the arm's engine wall and the overshoot (engine wall − wall), base and branch |
| `timings.txt` | `ab.py`'s tables: median wall of each `zeebra` binary on the guard rows under `--engine f4`, the ratio, whether the printed bases are byte-identical, each arm's spread |
| `overshoot.sh` | runs `extfield_arm --engine zeebra-f4` once per line of `cell wall workers` on stdin (#2600's script with the engine changed) |
| `extfield_arm.rs` | #2010's arm with a `zeebra-f4` engine (`GradedEngine::Conventional`), the field `p2147483647` and width 13 |
| `overshoot_inputs.rs` | writes dense MQ-18 and MQ-20 (#945's family, planted, seed 0) and Katsura-12 over 2^31 − 1 in #2010's fixture format; the `zeebra` CLI serves 2^31 − 1 only to 14 variables |
| `ab.py`, `guard_inputs.rs` | #2600's interleaved A/B script and guard-row writer, unchanged but for a comment |

Recipe (each binary built once on each commit, `cargo build --release --bin zeebra --example
extfield_arm --example overshoot_inputs --example guard_inputs`, with this directory's `.rs` files
copied into `examples/`):

```bash
D=research/2603-f4-wall-inside-batches; F=research/2010-extension-field-compare
python3 -B $F/fixtures.py write fx && python3 -B $F/fixtures.py check fx
./overshoot_inputs fx          # adds dense-mq-18@p31, dense-mq-20@p31, katsura-12@p31
printf 'dense-mq-20@p31 20 1\nmq-n20-m40@gf16 20 1\nkatsura-12@p31 16 1\n' \
  | $D/overshoot.sh ./extfield_arm-<commit> overshoot-<commit>.txt
./guard_inputs guard
ZEEBRA_BASE=./zeebra-base ZEEBRA_NEW=./zeebra-new python3 -B $D/ab.py 9 1 f4 guard/*.ms
ZEEBRA_BASE=./zeebra-base ZEEBRA_NEW=./zeebra-new python3 -B $D/ab.py 9 8 f4 guard/*.ms
ZEEBRA_EXTRA="--time-limit 1000" ZEEBRA_BASE=... ZEEBRA_NEW=... python3 -B $D/ab.py 9 1 f4 guard/{katsura-11,eco-12,hmq-12-s0}.ms
```

Binary SHA-256: base `extfield_arm` `8579159c…`, branch `813247aa…`; base `zeebra` `a4023b57…`,
branch `a1397b10…`. The base `extfield_arm` was rebuilt on base after the arm gained its prime
field, while the worktree already held the new, then unreferenced `src/linalg/stop.rs`; no code
read it, so the binary behaves as base.
