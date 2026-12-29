# #2600: the wall read inside a signature-engine batch

Records for [`docs/research/2600-wall-inside-steps.md`](../../docs/research/2600-wall-inside-steps.md).

**Measured at:** `8774e499` (the fix, on base `8d93de81`; rebased unchanged onto `f3ca5ff3` as
`ab595a6f`) against base `8d93de81`, 2026-12-28, on a macOS arm64 laptop (Apple M4 Pro, 14 cores,
48 GB) shared with another agent's builds, rustc 1.95.0, `--release` (thin LTO). Unpinned:
**development figures**.

| File | What |
|---|---|
| `overshoot-base.txt`, `overshoot-new.txt` | `overshoot.sh`'s lines: cell, wall, workers, outcome, the arm's engine wall and the overshoot (engine wall − wall), base and branch |
| `timings.txt` | `ab.py`'s tables: median wall of each `zeebra` binary on the guard rows, the ratio, whether the printed bases are byte-identical, each arm's spread |
| `overshoot.sh` | runs #2010's `extfield_arm` once per line of `cell wall workers` on stdin |
| `ab.py` | #2511's interleaved A/B script, with `$ZEEBRA_EXTRA` for extra CLI arguments |
| `guard_inputs.rs` | writes Katsura-11, Cyclic-7, Eco-12, MQ10 and homogeneous MQ n = 12 (seed 0) over 2^31 − 1 in msolve format |

Recipe (each binary built once on each commit, `cargo build --release --bin zeebra --example
extfield_arm --example guard_inputs`, with `extfield_arm.rs` and `guard_inputs.rs` copied into
`examples/`):

```bash
D=research/2600-wall-inside-steps; F=research/2010-extension-field-compare
python3 -B $F/fixtures.py write fx && python3 -B $F/fixtures.py check fx
printf 'mq-n18-m36@gf16 10 1\nbilinear-8x8-m18@gf16 20 1\nmq-n20-m40@gf16 20 1\n' \
  | $D/overshoot.sh ./extfield_arm-<commit> overshoot-<commit>.txt
./guard_inputs guard
ZEEBRA_BASE=./zeebra-base ZEEBRA_NEW=./zeebra-new python3 $D/ab.py 9 1 adaptive guard/*.ms
ZEEBRA_BASE=./zeebra-base ZEEBRA_NEW=./zeebra-new python3 $D/ab.py 9 8 adaptive guard/*.ms
ZEEBRA_EXTRA="--time-limit 1000" ZEEBRA_BASE=... ZEEBRA_NEW=... python3 $D/ab.py 9 1 adaptive guard/{katsura-11,eco-12,hmq-12-s0}.ms
```

Binary SHA-256: base `extfield_arm` `607304fd…`, branch `d61278e9…`; base `zeebra` `980154e1…`,
branch `dc892dd8…`. The base arm was built with `.unverified()` removed, since `8d93de81` predates
it (#2599); it touches only the OpenF4 arm.
