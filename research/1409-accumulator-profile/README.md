# Conventional F4's accumulator share, and the 64-bit lane (#1409)

The note is [`docs/research/m37-f4-accumulator-profile.md`](../../docs/research/m37-f4-accumulator-profile.md).

**Measured at:** Zeebra `c2cb9c26` for the stage clocks and samples, and `c69dfa1a` for the lane
A/B. Both were built `--release --features research-sigf4` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. Apple M4 Pro laptop
(macOS, arm64), one worker, **unpinned**, 2026-12-01. The clocks are laptop ratios only.

| File | What |
|---|---|
| `stages.jsonl.gz` | Stage clocks of conventional F4 (`mq10_profile 2147483647 --stages`; `sig_f4_study --engine f4 --stages`) |
| `samples.txt` | Top-of-stack function counts from macOS `sample` at 1 ms, per run |
| `lane-ab.jsonl.gz` | `sig_f4_study --engine f4` with and without `--lane`, from one binary, interleaved, with the digest and row operations |
| `summarize.py` | Prints every figure the note states |

## Reproducing

```sh
export RUSTC_WRAPPER="" CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --features research-sigf4 --example mq10_profile --example sig_f4_study
B=$CARGO_TARGET_DIR/release/examples

$B/mq10_profile 2147483647 --stages
$B/sig_f4_study --generate --field goldilocks --name katsura-11 --engine f4 --workers 1 --digest-only --stages [--lane]
# likewise katsura-10, katsura-12, eco-12, mq-random-11-s0 at goldilocks, katsura-11 at w59,
# and mq-random-11-s0 at m31 (stages and samples only)

# A profile: start the run in the background and sample its pid.
sample <pid> 10 1 -mayDie -file out.txt
python3 research/1409-accumulator-profile/summarize.py
```
