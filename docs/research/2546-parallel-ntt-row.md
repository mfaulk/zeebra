# #2546: the parallel transform on the field's own row, on a team that grows with it

**Verdict:** adopted. `evaluate_parallel` and `interpolate_parallel` now run the packed row
over BabyBear and KoalaBear and give each team member at least a grain of points (2^14 on a
4-byte or packed row, 2^13 on 8 bytes, 2^9 on BN254). No team of 2, 4 or 8 is slower than one
thread at any size from 2^12 to 2^20 over BabyBear, KoalaBear or Goldilocks (worst median
1.005, where both routes are the serial one); before, a team over the 31-bit fields was slower
than one thread at every size up to 2^20 for 2 workers and up to 2^16 for 8. Development
figures; the 16–64-worker read is #1208's bench-host session.

**Measured at:** Zeebra `73e88768` (tag `measured/2546-parallel-ntt-row`) against `ee1507f5`,
its parent (`main` at `b2e14af1` plus the two instruments). Apple M4 Pro (aarch64, 14 cores,
48 GB), macOS 15.7.3, rustc 1.95.0, `--release` with thin LTO and 16 codegen units, unpinned and
unreserved, no concurrent build (load average 2.5–4.5), 2026-12-27. The two commits are two
binaries run alternately, three runs each. Records:
[`research/2546-parallel-ntt-row/`](../../research/2546-parallel-ntt-row/README.md).

**Issue:** #2546, from #2428's laptop stage
([`2428-primitive-axes.md`](2428-primitive-axes.md) §3). Neighbour of #1208 and #2545.

## 1. What changed

- The parallel path calls the blocked driver with `Packed`, the field's own row
  (`FiniteField::butterfly_row`), instead of `Scalar`. Over a field without packed butterflies
  that row is the scalar loop, so only BabyBear and KoalaBear on aarch64 change kernel.
- The team is `min(workers, n / grain)`, and the serial transform when that is 1 or `n < 2^12`.
  The grain is per element size (`src/fft/parallel.rs`, `grain`).
- Two instruments: `examples/ntt_workers.rs` times the public parallel routes against the serial
  ones, and `ntt_layout against-workers=N` gives the other arm its own team.

## 2. Where a team pays

`ntt_layout`, a team of K on a row against one thread on the same row (ratio below 1: the team
is faster). The first size at which the team wins:

| row | 2 | 4 | 8 | grain |
|---|--:|--:|--:|--:|
| packed, BabyBear and KoalaBear | 2^15 (0.91) | 2^16 (0.47–0.67) | 2^17 (0.54–0.57) | 2^14 |
| scalar, Goldilocks | 2^14 (0.75) | 2^14 (0.66) | 2^15 (0.74) | 2^13 |
| scalar, BN254 Fr | 2^10 (0.91) | 2^11 (0.66) | 2^12 (0.65) | 2^9 |

The overhead is about the team's start and barriers, 18, 38 and 105 µs at 2, 4 and 8 members on
this laptop whatever the field, so the crossover sits where one member's share of the serial
time exceeds it: one grain per member. The packed row goes 2^14 per member at every team size,
which is why one grain suffices. Goldilocks's grain is taken against the blocked driver on one
worker, which is what #2545 makes its serial transform; against today's reference kernel the
team would pay earlier. BN254 keeps the 2^12 floor it had, so a wide field gains only that a
team is capped at `n / 2^9` members. A 16-byte field was not measured; its grain, 2^11, is
between the 8-byte and the 32-byte one.

## 3. The routes, before and after

`ntt_workers min=12 max=20 workers=2,4,8 rounds=5`: `evaluate_parallel` ÷ `evaluate`, the median
of three runs, each the median of five interleaved rounds. Forward:

| field | n | 2 | 4 | 8 |
|---|--:|--:|--:|--:|
| babybear | 2^12 | 3.69 → 1.00 | 5.79 → 1.00 | 14.45 → 1.00 |
| babybear | 2^13 | 2.50 → 1.00 | 3.03 → 1.00 | 7.55 → 1.00 |
| babybear | 2^14 | 1.76 → 1.00 | 1.73 → 1.00 | 3.73 → 1.00 |
| babybear | 2^15 | 1.39 → 0.90 | 1.19 → 0.89 | 1.94 → 0.86 |
| babybear | 2^16 | 1.32 → 0.72 | 0.88 → 0.59 | 1.28 → 0.58 |
| babybear | 2^17 | 1.22 → 0.64 | 0.77 → 0.47 | 0.78 → 0.63 |
| babybear | 2^18 | 1.12 → 0.62 | 0.67 → 0.36 | 0.56 → 0.41 |
| babybear | 2^19 | 1.13 → 0.58 | 0.63 → 0.37 | 0.50 → 0.35 |
| babybear | 2^20 | 1.09 → 0.55 | 0.60 → 0.33 | 0.42 → 0.28 |
| koalabear | 2^12 | 3.83 → 1.00 | 5.70 → 1.00 | 14.78 → 1.00 |
| koalabear | 2^13 | 2.50 → 1.00 | 3.06 → 1.00 | 7.47 → 1.00 |
| koalabear | 2^14 | 1.62 → 1.00 | 1.62 → 1.00 | 3.54 → 1.00 |
| koalabear | 2^15 | 1.32 → 0.83 | 1.12 → 0.82 | 1.92 → 0.84 |
| koalabear | 2^16 | 1.28 → 0.72 | 0.90 → 0.59 | 1.27 → 0.58 |
| koalabear | 2^17 | 1.24 → 0.63 | 0.77 → 0.47 | 0.76 → 0.64 |
| koalabear | 2^18 | 1.17 → 0.58 | 0.67 → 0.38 | 0.56 → 0.42 |
| koalabear | 2^19 | 1.14 → 0.58 | 0.68 → 0.39 | 0.50 → 0.38 |
| koalabear | 2^20 | 1.09 → 0.56 | 0.61 → 0.33 | 0.42 → 0.28 |
| goldilocks | 2^12 | 1.09 → 1.00 | 1.47 → 1.00 | 3.86 → 1.00 |
| goldilocks | 2^13 | 0.76 → 1.00 | 0.75 → 1.00 | 1.77 → 1.00 |
| goldilocks | 2^14 | 0.53 → 0.53 | 0.44 → 0.50 | 0.89 → 0.51 |
| goldilocks | 2^15 | 0.41 → 0.40 | 0.30 → 0.30 | 0.43 → 0.29 |
| goldilocks | 2^16 | 0.33 → 0.33 | 0.22 → 0.22 | 0.26 → 0.25 |
| goldilocks | 2^17 | 0.32 → 0.31 | 0.19 → 0.19 | 0.16 → 0.16 |
| goldilocks | 2^18 | 0.34 → 0.34 | 0.20 → 0.20 | 0.17 → 0.16 |
| goldilocks | 2^19 | 0.29 → 0.29 | 0.17 → 0.17 | 0.12 → 0.12 |
| goldilocks | 2^20 | 0.28 → 0.28 | 0.15 → 0.15 | 0.10 → 0.10 |

Inverse (`interpolate_parallel` ÷ `interpolate`): after the change every cell reads within 0.07
of the forward one and none is above 1.00; before, the same pattern as forward
(`summarize.py`).

- Over the 31-bit fields every cell that was above 1 is now at or below it. Where the team is
  cut to one member the ratio is 1.00 by construction. A team of 2 at 2^20 goes from 1.09 to
  0.55 and a team of 8 from 0.42 to 0.28.
- Over Goldilocks the cells that ran a team before read the same; the team of 8 at 2^14 goes
  from 0.89 to 0.51 because it is cut to two. **2^13 at 2 and 4 workers went from 0.75 to 1.00**:
  the team beat the reference kernel there, and the grain was set against the blocked driver on
  one worker, which #2545 makes the serial route. Until #2545 lands, a caller with 2–4 workers
  at 2^13 over Goldilocks gets the serial transform, about 1.3× slower than before at that one
  size.

## 4. Gate

*No team size slower than serial at any n the parallel path accepts, on BabyBear, KoalaBear and
Goldilocks at 2^12–2^20 on this laptop.* Met: the worst median of runs is 1.005 (KoalaBear,
2^12, two workers, where both arms are the serial transform); the worst single run is 1.11
(Goldilocks 2^12, eight workers, the same). The 16–64-worker read belongs to #1208's bench-host
session. On x86 the 31-bit row is scalar, which costs more per element than the packed one, so
a team pays there from a smaller size and the 2^14 grain errs toward the serial transform; the
bench host should confirm it.
