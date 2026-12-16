# Shared sparse reducer rows in the 31-bit lane

The opt-in `SigF4Options::shared_lane_reducers` keeps the basis element's
coefficient array and stores only the reducer's column handles. It uses
two-byte handles when the batch fits, including a batch of exactly 65,536
columns. Dense reducers keep lane-owned storage. The scalar pass and the band
kernels read the same coefficients in either layout.

One paired attempt per row and worker count used macOS arm64 and the
`ci-release` profile at `3dde5bab` plus this patch. All rows used Mersenne31.
The basis digests and the recorded elimination work counts matched between
layouts at each worker count. The timings were unpinned and taken alongside
other development work.

| Row | Workers | Peak heap, current | Peak heap, shared | Shared / current wall |
|---|---:|---:|---:|---:|
| Eco-13 | 1 | 161.3 MB | 120.2 MB | 0.94× |
| Eco-13 | 8 | 182.1 MB | 142.0 MB | 0.97× |
| Eco-12 | 1 | 40.1 MB | 30.5 MB | 1.00× |
| Eco-12 | 8 | 47.3 MB | 37.9 MB | 0.97× |
| Katsura-12 | 1 | 70.3 MB | 53.3 MB | 1.50× |
| Katsura-12 | 8 | 78.0 MB | 54.2 MB | 3.41× |

At one worker, Eco-13's batch 16 reducer storage dropped from 67,743,648
to 19,020,058 bytes. Of that storage, index bytes dropped from 32,506,572
to 16,289,554. Process-heap savings were 25.5% at one worker and 22.0% at eight.
Katsura-12 warrants checking for a slowdown in the pinned x86 comparison.
The acceptance gate still needs the pinned 1- and 16-worker read.

For reproduction, build with `cargo build --profile ci-release --features
research-sigf4 --example sigf4_held_bytes` and run
`research/1595-shared-lane-rows/laptop.sh
target/ci-release/examples/sigf4_held_bytes /path/to/new-output`.
The paired records, including the per-batch held-byte counts, are in
`laptop.json.gz`.

## x86 laptop-stage read (2026-12-16)

Reported in [`docs/research/shared-lane-reducers.md`](../../docs/research/shared-lane-reducers.md).
`x86.sh` interleaves two `sigf4_held_bytes` binaries, base `01ad8fc8` and head `5b54cbb0` (the
per-product indirect call removed), with the switch off and on. It runs five rounds with the arm
order rotated, on six rows at 2^31 - 1, at 1 and 16 workers. Each binary was built with
`cargo build -j24 --release --features research-sigf4 --example sigf4_held_bytes`,
`CARGO_INCREMENTAL=0`, in its own empty target directory, with rustc 1.99.1. The host was an AMD
Threadripper PRO 5995WX running Linux, unpinned, at load average 6.5–13.9. The records, one
object per run and each printed across several lines, are in `x86.jsonl.gz`.
`python3 x86_summary.py x86.jsonl.gz` checks digests and counters across the four arms and prints
the tables.
