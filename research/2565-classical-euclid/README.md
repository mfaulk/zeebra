# #2565: the classical Euclidean routes in reused buffers

Reported by
[`docs/research/2565-classical-euclid-buffers.md`](../../docs/research/2565-classical-euclid-buffers.md).

**Machine and build.** Apple M4 Pro (aarch64), 48 GB, 14 cores, macOS 15.7.3, rustc 1.95.0,
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every
arm, one worker, unpinned and unreserved, 2026-12-27. Other agents were compiling: load average
7–12 (`records/load-*.txt`). Development figures.

**Commits.** `f120a46d` is the base (origin/main, with #2560's aarch64 constants). `4dee216f` is
the in-place classical routes with `xgcd` carrying `u` below 1024 / 512 / 128. `51b911bd` moves
those thresholds to 768 / 384 / 128 and the aarch64 `partial_bezout` crossover to 384 / 512 / 192.
The tag `measured/2565-classical-euclid` (`51b911bd`, with `4dee216f` beneath it) keeps both
reachable after a squash merge.

| File | Built from | What | Rounds |
|---|---|---|--:|
| `classical_ab.rs` | each arm | the A/B instrument, copied into `examples/` to build: `gcd_classical_unstable`, `xgcd_classical_unstable` and `partial_bezout_classical_unstable` on seeded inputs, median of 9 batches of at least 4 ms, with a hash of each output | |
| `ab.sh`, `summarize.py` | | runs two builds of the instrument per round, order alternating; summarizes the median per-round speed-up and checks the output hashes | |
| `records/gate-51b911bd.tsv` | `f120a46d` against `51b911bd` | the gate: the three classical routes, 32 to 2048, KoalaBear and Goldilocks | 5 |
| `records/gate-4dee216f.tsv` | `f120a46d` against `4dee216f` | the same, before the threshold move | 5 |
| `records/sweep-4dee216f/` | `4dee216f` | #2560's `sweep.sh` without `resultant` (`sweep.sh` here): `gcd_crossover` and `bezout_crossover`, KoalaBear, Goldilocks, BN254 `Fr` | 3 |
| `records/sweep-51b911bd/` | `51b911bd` | `bezout_crossover` alone, after the threshold move | 2 |
| `records/carry-u.tsv`, `carry-u-bn254.tsv` | `4dee216f`'s kernel with the threshold read from `ZB_CARRY_U` (not committed) | `xgcd` dividing `u` out (`base`) against carrying it (`new`) at every degree | 3 |
| `records/fused-sum.tsv`, `fused-loop.tsv` | rejected kernels (not committed) | the linear-quotient step in one pass: `low * d[i] + high * d[i-1]` (`fused-sum`), and two sub-assignments in one loop (`fused-loop`), each against the two-pass kernel (`base`). `fused-sum`'s `xgcd` rows also differ in the `u` threshold; read its `gcd` and `partial_bezout` rows | 2 |
| `records/summary-*.md` | | `summarize.py`'s output for each TSV, and #2560's `summarize.py` for each sweep directory | |

To re-run:

```sh
export CARGO_TARGET_DIR=<scratch>
cp research/2565-classical-euclid/classical_ab.rs examples/
git checkout f120a46d && cargo build --release --example classical_ab && cp "$CARGO_TARGET_DIR/release/examples/classical_ab" base
git checkout 51b911bd && cargo build --release --example classical_ab --example gcd_crossover --example bezout_crossover
cp "$CARGO_TARGET_DIR/release/examples/classical_ab" new
research/2565-classical-euclid/ab.sh ./base ./new 5 gate.tsv && python3 research/2565-classical-euclid/summarize.py gate.tsv
B="$CARGO_TARGET_DIR/release/examples" research/2565-classical-euclid/sweep.sh 3 sweep
python3 research/2560-half-gcd-resweep/summarize.py sweep
```
