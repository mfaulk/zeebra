# A per-batch rule for conventional F4's lane pass (#1308)

The note is [`docs/research/f4-lane-rule.md`](../../docs/research/f4-lane-rule.md).

**Measured at:** Zeebra `a82d2357`, `sig_f4_study` built `--release --features research-sigf4` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. Apple M4 Pro laptop
(macOS, arm64), one worker, **unpinned**, 2026-12-01. The clocks are laptop ratios only. The
deciding §9.1 read is a bench-host job.

| File | What |
|---|---|
| `train.jsonl.gz` | The threshold sweep, `--lane-min-reuse` 0, 10, 20, 40, 80, 160 against the lane off, 2 rounds, on rows outside #1273's controls |
| `controls.jsonl.gz` | #1273's control families at 2³¹ − 1 and three at Goldilocks, thresholds 0 and 40, 5 rounds |
| `sweep.sh` | The reads |
| `summarize.py` | Prints every figure the note states |

## Reproducing

```sh
export RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --features research-sigf4 --example sig_f4_study
export BIN=$CARGO_TARGET_DIR/release/examples/sig_f4_study
D=research/1308-lane-rule
$D/sweep.sh train.jsonl 2 "0 10 20 40 80 160" "m31 noon-7" "goldilocks noon-9" \
  "goldilocks katsura-11" "m31 eco-11" "goldilocks mq-random-10-s0"
$D/sweep.sh controls.jsonl 5 "0 40" "m31 noon-6" "m31 noon-8" "m31 katsura-8" "m31 cyclic-6" \
  "m31 cyclic-7" "m31 mq-random-9-s9" "m31 mq-random-10-s10" "goldilocks noon-8" \
  "goldilocks katsura-8" "goldilocks cyclic-7"
python3 $D/summarize.py
```
