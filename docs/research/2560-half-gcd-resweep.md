# #2560: the half-GCD crossovers and base case, re-swept after #2549

**Verdict:** adopted, on aarch64 only. #2549's faster half-GCD moves every constant down. On
KoalaBear and Goldilocks the base case goes from 64 to 256, which makes half-GCD 5–18% faster.
The crossovers fall as follows: `gcd` from 6144 / 3072 / 1536 to 1024 / 2048 / 1024; `resultant`
from 3072 / 3584 / 1024 to 1024 / 1792 / 1024; `xgcd` from 384 / 256 / 192 to 64 everywhere;
`partial_bezout` from 512 / 768 / 256 to 64 / 64 / 192; Berlekamp–Massey from 384 / 3072 / 1536
to 512 / 1024 / 1024. In the band each move hands to half-GCD, the dispatched `gcd` and
`resultant` run 1.1–2.6× faster, and `xgcd` up to 1.7×. Above the old crossovers they run
4–12% faster from the base case alone. No route whose code changed reads slower at any swept
degree. x86-64 keeps every old value behind `#[cfg(not(target_arch = "aarch64"))]` until the
bench host re-reads the sweep (#2566). Development figures.

**Measured at:** Zeebra `df9c06b9` against its base `fb4f17b7` (the head of #2549's PR #2558,
not yet merged when this ran). Apple M4 Pro (aarch64), 14 cores, macOS 15.7.3, rustc 1.95.0,
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every
arm, one worker, unpinned and unreserved, 2026-12-27. Another agent was compiling during most
runs: load average 2–9, and 24 for the last minute of the five-round gate. These are
**development figures**. After #2558 merged, the change was rebased onto `5561ef6b` (main, now
with #2564's worker counts) as `36aad17d`. One more round of every sweep there
(`sweep-rebased/`) agrees with the three rounds within 5% at every degree from 192 to 6 144,
and the base-case table within 1%. The rows that moved more are far from any crossover:
Goldilocks `gcd` at 32–129 (half-GCD's lead up 10–12%), Goldilocks `gcd` at 8 192–12 288
(±15%), and KoalaBear `xgcd` and `partial_bezout` at 16 384, where half-GCD gained after #2564.
No constant would change. Records:
[`research/2560-half-gcd-resweep/`](../../research/2560-half-gcd-resweep/README.md).

**Issue:** #2560, from #2549 ([`2549-allocation-churn.md`](2549-allocation-churn.md)).
**Before it:** [`fast-univariate.md`](fast-univariate.md) §4.5 (`gcd`, #194),
[`2548-resultant-half-gcd-dispatch.md`](2548-resultant-half-gcd-dispatch.md) (`resultant`),
[`certified-wiedemann.md`](certified-wiedemann.md) § Reconstruction (`partial_bezout`,
Berlekamp–Massey). **Follow-ups:** #2565 (the classical routes step in place) and #2566 (the
bench host's x86-64 read).

## 1. Method

- **Sweeps.** `examples/gcd_crossover`, `resultant_crossover` and `bezout_crossover` each time
  the classical and the half-GCD route of one primitive on the same seeded pair, alternating the
  arm order on every repetition, and print classical ÷ half-GCD (above 1, half-GCD wins).
  `sweep.sh` runs all three on KoalaBear, Goldilocks and BN254 `Fr`, three rounds. This PR adds
  1280, 2560, 3584 and 5120 to `gcd_crossover`'s degrees, and a `base-half` mode. That mode
  times half-GCD alone at nine base cases, rotating which goes first on every repetition.
  Classical Euclid is the same at every base case and would only add noise.
- **Gate.** `gate.sh` builds the #1206 harness's `gcd`, `xgcd` and `resultant` jobs from 64 to
  16 384 and runs each through the dispatched entry point. Both binaries run each job, the order
  alternating per round, with `reps=3`, and the outputs are compared byte for byte. It ran
  three rounds and then five. For `partial_bezout` and Berlekamp–Massey, which the harness lacks,
  `bezout_crossover` ran from both binaries, two rounds each. Its classical arm is the same code
  in both, so a ratio that moves means the half-GCD arm moved.

## 2. The base case

`gcd_crossover base-half`, three rounds. Each cell is half-GCD's time at that base case over its
time at 64, as the median of three rounds. Base cases between powers of two behave like the power
of two below them on these sizes (96 ≈ 64, 384 ≈ 256), because the recursion halves the degree.

| field | n | 32 | 128 | 256 | 512 | 1024 |
|:--|--:|--:|--:|--:|--:|--:|
| KoalaBear | 1 024 | 1.12 | 0.89 | **0.82** | 0.85 | 0.84 |
| KoalaBear | 4 096 | 1.08 | 0.91 | **0.88** | 1.22 | 1.77 |
| KoalaBear | 16 384 | 1.06 | 0.94 | **0.91** | 1.23 | 1.94 |
| Goldilocks | 1 024 | 1.10 | 0.92 | **0.87** | 0.77 | 0.78 |
| Goldilocks | 4 096 | 1.06 | 0.96 | **0.95** | 0.99 | 1.29 |
| Goldilocks | 16 384 | 1.05 | 0.96 | **0.95** | 1.00 | 1.37 |
| BN254 `Fr` | 1 024 | 1.01 | 1.01 | 1.10 | 1.08 | 1.06 |
| BN254 `Fr` | 4 096 | 1.01 | 1.02 | 1.13 | 1.40 | 2.05 |
| BN254 `Fr` | 8 192 | 1.01 | 1.02 | 1.12 | 1.39 | 2.14 |

256 is best or within 1% of best on both narrow fields from 2 048 up. At 1 024, Goldilocks does
better still at 512, but there that means not recursing at all, and 512 loses from 4 096 up.
BN254 keeps 64. The reason is #2549's base case, which steps in place and so costs only its
arithmetic. Over a 4- or 8-byte field that arithmetic is cheap, and a Karatsuba product beats it
only at larger sizes. Over BN254 one multiplication costs about 15 times as much, so products pay
off sooner. `HALF_GCD_BASE_CASE_BY_WIDTH = [256, 256, 64]` on aarch64. Every half-GCD route uses
it: `gcd`, `xgcd`, `partial_bezout`, `resultant` and Berlekamp–Massey.

## 3. The crossovers

Classical ÷ half-GCD with the 256 base case, median of three rounds (`summary-sweep.md` has
min and max; every spread is within ±3% except where noted). `n = deg f`, `deg g = n − 1`.

| n | `gcd` KB | `gcd` GL | `gcd` BN | `resultant` KB | `resultant` GL | `resultant` BN |
|--:|--:|--:|--:|--:|--:|--:|
| 512 | 1.22 | 1.17 | 0.95 | 1.11 | 1.08 | 0.91 |
| 768 | 1.02 | 1.02 | 1.04 | 0.95 | 0.96 | 1.00 |
| 1 024 | 1.19 | 1.03 | **1.11** | **1.13** | 0.98 | **1.06** |
| 1 280 | **1.18** | 1.09 | 1.21 | 1.15 | 1.09 | 1.16 |
| 1 536 | 1.16 | 1.03 | 1.27 | 1.12 | 1.02 | 1.22 |
| 1 792 | | | | 1.49 | **1.12** | 1.32 |
| 2 048 | 1.56 | 1.18 | 1.52 | 1.56 | 1.21 | 1.45 |
| 2 560 | 1.49 | **1.32** | 1.66 | 1.48 | 1.28 | 1.59 |
| 3 072 | 1.66 | 1.27 | 1.76 | 1.67 | 1.29 | 1.68 |
| 4 096 | 2.43 | 1.67 | 2.33 | 2.45 | 1.76 | 2.22 |
| 6 144 | 2.65 | 1.94 | 2.73 | 2.69 | 1.90 | 2.57 |

Bold marks the first row the new crossover dispatches to half-GCD. The crossover compares the
*smaller* degree, which is `n − 1`, so the row `n = 1 024` stays classical under a crossover of
1 024.

- **`gcd`.** On KoalaBear, half-GCD wins at every swept degree from 1 024 up, by at least 16%. 768
  is a tie. The constant goes from 6 144 to 1 024. On Goldilocks, it wins by 9–32% from 1 280 up
  and ties (1.03) at 1 024 and 1 536. The constant goes from 3 072 to 2 048, the first degree
  where every row above clears 3%. On BN254 `Fr`, half-GCD wins by 11% at 1 024 and 4% at 768.
  The constant goes from 1 536 to 1 024.
- **`resultant`.** KoalaBear wins by 12–15% from 1 024 to 1 536 and loses at 768, so its
  crossover goes from 3 072 to 1 024. Goldilocks reads 0.98 at 1 024, 1.09 at 1 280, 1.02 at
  1 536 (range 0.98–1.04), and 1.12 from 1 792. Its crossover goes from 3 584 to 1 792. BN254
  `Fr` stays at 1 024, where it already wins by 6% and ties at 768.
- **`xgcd`.** Half-GCD wins from 64, the smallest degree swept: by 1.70× on KoalaBear, 1.59× on
  Goldilocks and 1.15× on BN254 `Fr`. All three tiers go to 64 (from 384 / 256 / 192).
- **`partial_bezout`.** On the narrow fields half-GCD wins from 64 (1.37–1.48×). On BN254 `Fr` it
  loses at 64 (0.90), ties at 96 and 128 (1.02–1.03), and wins by 12% from 192. The table goes from
  512 / 768 / 256 to 64 / 64 / 192.
- **Berlekamp–Massey.** Its classical route is a dot-product recurrence, not classical
  `partial_bezout`, so it holds out longer. On KoalaBear the old crossover, 384, *lost* (0.85 with
  either base case), and half-GCD wins from 512 (1.09). On Goldilocks it wins by 26% from 1 024,
  where the old crossover was 3 072. On BN254 `Fr` it wins by 10% from 1 024, where the old
  crossover was 1 536. The table goes from 384 / 3 072 / 1 536 to 512 / 1 024 / 1 024.

Below the crossovers, half-GCD at a degree no larger than its base case is the in-place base case
alone. It beats classical `gcd` there too, by 1.19–1.34× on KoalaBear from 32 to 512, because
classical `gcd` still allocates a remainder per step. The constants above do not chase that.
Sending a degree-40 `gcd` through the half-GCD machinery to buy back an allocation is the wrong
fix. #2565 gives the classical routes the in-place step instead, after which these crossovers
should be read again.

## 4. Before and after

The dispatched routes, `fb4f17b7` against `df9c06b9`. Each cell is after ÷ before, the median of
the per-round ratios over five rounds (`summary-gate-r5.md`; the three-round run,
`summary-gate-r3.md`, agrees). No output differed.

| field | primitive | 128 | 256 | 512 | 1 280 | 1 536 | 2 048 | 3 072 | 4 096 | 6 144 | 8 192 | 16 384 |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear | `gcd` | 1.00 | 1.00 | 0.99 | 0.94 | 0.87 | 0.63 | 0.61 | 0.41 | 0.38 | 0.90 | 0.91 |
| KoalaBear | `resultant` | 0.99 | 0.98 | 0.98 | 0.88 | 0.90 | 0.64 | 0.62 | 0.88 | 0.88 | 0.89 | 0.91 |
| KoalaBear | `xgcd` | 0.58 | 0.64 | 0.86 | 0.85 | 0.86 | 0.89 | 0.87 | 0.90 | 0.88 | 0.91 | 0.89 |
| Goldilocks | `gcd` | 0.99 | 1.00 | 1.00 | 1.00 | 0.99 | 1.00 | 0.79 | 0.94 | 0.94 | 0.94 | 0.95 |
| Goldilocks | `resultant` | 0.99 | 1.00 | 1.00 | 1.00 | 1.00 | 0.82 | 0.80 | 0.93 | 0.94 | 0.94 | 0.96 |
| Goldilocks | `xgcd` | 0.60 | 0.61 | 0.92 | 0.93 | 0.92 | 0.94 | 0.92 | 0.95 | 0.94 | 0.96 | 0.97 |
| BN254 `Fr` | `gcd` | 1.00 | 0.99 | 1.00 | 0.83 | 0.80 | 1.00 | 1.02 | 1.00 | 1.00 | 1.00 |  |
| BN254 `Fr` | `resultant` | 1.01 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 | 0.99 | 1.00 |  |
| BN254 `Fr` | `xgcd` | 0.85 | 1.00 | 1.00 | 1.00 | 1.02 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |  |

Every row whose route or base case changed is at or below 1.00. A few rows read 1.02–1.03, and
one reads 1.13 (BN254 `xgcd` at 64, 0.25 ms, one round at 2.8×). In each of them both binaries
run the same code: the route is classical on both sides, or the BN254 half-GCD is unchanged. They
are the load swings of the run, not the change. Gate met: no dispatched route slower near the old
or new crossovers beyond 1.02×, as development figures.

`partial_bezout` and Berlekamp–Massey (`bezout-ab/`, median of two rounds per binary): every
narrow-field half-GCD ratio rose. Berlekamp–Massey on KoalaBear went from 0.98 to 1.10 at 512
and from 1.45 to 1.67 at 1 024; `partial_bezout` on Goldilocks from 1.33 to 1.42 at 768. BN254,
whose base case did not change, moved within ±4%.

## 5. Not done here

- **x86-64.** The constants are `cfg`-gated on `target_arch = "aarch64"`. Every other target
  keeps 64 and the old crossovers, so CI and the bench host behave as before. Route ranking has
  differed between the two machines before. #2566 asks the bench host to run `sweep.sh` and
  `gate.sh` pinned, and to drop the split if both machines agree.
- **Below 64.** No sweep reaches below degree 64, so `xgcd` and `partial_bezout` stop there. The
  sweeps do not show that half-GCD loses lower down.
- **Structured inputs.** The sweeps use random coprime pairs. `gcd_crossover planted` and the
  harness's other input structures were not re-timed.
