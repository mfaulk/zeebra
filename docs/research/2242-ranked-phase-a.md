# #2242: the ranked cascade's Eco loss was phase A run without its band

**Verdict:** adopted in part: the fix is adopted, and on bilinear inputs the ranked cascade is the default through `SignatureTuning::ranked_on_bilinear` (#2378, [`m45-s-combined.md`](m45-s-combined.md) §4). The unconditioned `ranked_cascade` stays opt-in after the pinned guard read: BabyBear Eco-14 at 8 workers still reads 1.036 [1.032, 1.040] of the kept cascade ([`m45-s-signature.md`](m45-s-signature.md) §4). When written: The fix is adopted, and `SignatureTuning::ranked_cascade` stays off until a pinned guard read. On BabyBear Eco-14 at eight workers the ranked cascade read 1.184× the kept cascade (#2242). The whole loss is in two batches, degrees 10 and 11, where two candidate reducer rows share a signature. There the ranked cascade dropped the band for the whole batch, phase A included, and phase A took 2.1–2.3× as long. Phase A reduces against admitted reducers only, and no promotion reaches it, so it now bands on every batch; only the cascade pass takes one row to a claim. On a laptop, Eco-14 goes from 1.095× of the switch-off call to 0.995×, and Eco-13 from 1.012× to 0.982×. Bilinear 4×12, which has such batches too, goes from 0.740× to 0.659×. Every row keeps one basis digest. These are development figures: the 1.02× guard gate is the bench host's to read.
**Status:** laptop stage done, 2026-12-22.
**Measured at:** Zeebra `4d21ec49` (the fix) against `2d4da7d0` (`main`), `m34_matrix` built
`--release --locked` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, no feature. Apple M4 Pro
(14 cores, 48 GB), macOS, eight workers, **no pinning and no reservation: every second is a
development figure.**
**Records:** [`research/2242-ranked-phase-a/`](../../research/2242-ranked-phase-a/README.md).
**Issue:** #2242, from [`2242-2244-default-flips.md`](2242-2244-default-flips.md). Plan:
`MILESTONE-FOUR-HOUR-BARRIER.md` §3 C and §4.

## 1. Where the loss was

Eco-14 at BabyBear, eight workers, one call each way on `main`. Elimination is 5.19 s with the
switch off and 5.89 s with it on, and the difference is two batches:

| Degree | Targets | Elimination off (s) | On (s) | On ÷ off |
|--:|--:|--:|--:|--:|
| 9 | 2,236 | 0.544 | 0.569 | 1.05 |
| 10 | 1,832 | 1.098 | 1.339 | 1.22 |
| 11 | 1,141 | 1.163 | 1.552 | 1.33 |
| 12 | 556 | 1.010 | 1.019 | 1.01 |
| 13 | 253 | 0.551 | 0.556 | 1.01 |

A per-batch print of the claim's own clocks (a throwaway instrument, not committed) splits those
two batches:

| Degree | Arm | Banded | Promoted rows | Phase A (ms) | Cascade pass (ms) |
|--:|---|---|--:|--:|--:|
| 10 | off, kept cascade | yes | 28, reduced after | 266 | 678 |
| 10 | on | **no** | 28 | 558 | 673 |
| 11 | off, kept cascade | yes | 8, reduced after | 347 | 673 |
| 11 | on | **no** | 8 | 800 | 701 |

The cascade pass is level. Phase A is not, and the reason is the rule in `engine.rs`'s `ranked`:
a band announces its rows out of rank order, so a batch with two candidate reducer rows of one
signature runs the ranked cascade one row to a claim (#2156 §1, *the serial `taken` rule*).
`main` applied that to the whole claim. At degrees 9 and 12 the candidates are distinct, the batch
bands, and the two arms agree.

On this input the kept cascade (#1649) has nothing to lose to: every promoted row ends as a
non-element, so it keeps each batch at the cost of 11–86 ms of serial reduction, and never falls
back. The ranked cascade can at best tie it here.

## 2. The change

`Claim::one_row_pass` separates the two decisions. `Claim::band` is again "this batch's lane
bands", as it is without the switch, and phase A sweeps four (or eight) targets to a claim. Where
candidate signatures repeat, `one_row_pass` makes `ranked.rs`'s `take` hand out one row at a time
in the cascade pass. Those rows start from their phase-A rows, which is what a row given back by a
band already did. Rows, outcomes, counters and the basis are unchanged; `band_rows` now counts
these batches.

- `ranked_tests::test_ranked_cascade_bands_phase_a_where_candidate_signatures_repeat`: Eco-8 under
  graded lex at Mersenne31, where such batches occur, counts every target as banded (173 of 222
  before).
- `…test_synthetic_ranked_claims_match_the_serial_pass_with_promotions` runs the new mode beside
  the other three: every target's and promoted row's outcome and exact row against the serial
  oracle, 1–16 and 32 workers, with and without adverse schedules.

## 3. The read

Eight workers, three arms rotated per repetition, one fresh process per attempt. The ratio is the
median of per-repetition ratios to the switch-off arm, with the least and greatest in brackets.
`main` is `2d4da7d0`; the fix is `4d21ec49`.

| Row | Reps | Off (s) | On, `main` (s) | ÷ off | Band rows | On, fix (s) | ÷ off | Band rows |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@babybear` | 5 | 1.227 | 1.239 | 1.012 [1.007, 1.015] | 4,562 | 1.204 | 0.982 [0.975, 0.991] | 5,313 |
| `eco-14@babybear` | 5 | 7.450 | 8.202 | 1.095 [1.093, 1.103] | 7,855 | 7.402 | 0.995 [0.985, 1.003] | 10,828 |
| `eco-12@babybear` | 3 | 0.264 | 0.270 | 1.019 [0.997, 1.024] | 2,451 | 0.268 | 1.016 [0.991, 1.023] | 2,451 |
| `gen-chandrasekhar-h-11@babybear` | 3 | 0.176 | 0.180 | 1.021 [1.011, 1.022] | 0 | 0.179 | 1.016 [1.007, 1.021] | 0 |
| `gen-chandrasekhar-h-12@babybear` | 3 | 0.746 | 0.754 | 1.011 [1.007, 1.022] | 4,719 | 0.752 | 1.013 [1.008, 1.014] | 4,719 |
| `gen-chandrasekhar-h-13@babybear` | 3 | 3.360 | 3.365 | 1.004 [1.000, 1.010] | 12,805 | 3.374 | 1.004 [0.997, 1.013] | 12,805 |
| `katsura-12@babybear` | 3 | 0.271 | 0.253 | 0.939 [0.921, 0.940] | 985 | 0.251 | 0.925 [0.921, 0.931] | 1,049 |
| `mq-full-11-s0@babybear` | 3 | 0.164 | 0.164 | 1.013 [0.999, 1.029] | 50 | 0.166 | 1.011 [1.006, 1.021] | 50 |
| `mq-full-12-s0@babybear` | 3 | 0.825 | 0.824 | 0.996 [0.989, 1.008] | 60 | 0.822 | 0.997 [0.991, 1.005] | 60 |
| `noon-9@babybear` | 3 | 0.358 | 0.344 | 0.973 [0.955, 0.978] | 0 | 0.341 | 0.970 [0.951, 0.974] | 0 |
| `noon-10@babybear` | 3 | 2.101 | 2.022 | 0.962 [0.959, 0.964] | 0 | 2.021 | 0.964 [0.958, 0.965] | 0 |
| `katsura-13@babybear` | 3 | 1.225 | 1.210 | 0.988 [0.984, 0.997] | 2,525 | 1.222 | 1.001 [0.993, 1.004] | 2,605 |
| `gen-chandrasekhar-h-14@babybear` | 3 | 15.267 | 15.380 | 1.007 [1.002, 1.018] | 27,703 | 15.481 | 1.014 [1.006, 1.023] | 27,703 |
| `bilinear-6x6-s1@babybear` | 3 | 0.876 | 0.615 | 0.704 [0.692, 0.706] | 5,207 | 0.615 | 0.703 [0.697, 0.705] | 5,207 |
| `bilinear-7x7-s1@babybear` | 3 | 40.886 | 24.646 | 0.606 [0.603, 0.607] | 20,698 | 24.499 | 0.600 [0.599, 0.606] | 20,698 |
| `bilinear-4x12-s1@babybear` | 3 | 24.469 | 18.031 | 0.740 [0.737, 0.746] | 6,769 | 16.076 | 0.659 [0.657, 0.665] | 20,424 |

- **Eco.** The two rows that failed #2242's gate are level with the switch off or ahead of it.
- **Bilinear 4×12.** The fix is 0.89× of the ranked cascade on `main` (18.03 s → 16.08 s), with
  20,424 band rows against 6,769. 6×6 and 7×7 have no such batch and do not move.
- **The other guards** have the same band rows before and after, except Katsura-12 and -13
  (64 and 80 more), and read within the laptop's noise of `main`'s switch-on arm. Several
  sub-second rows sit at 1.01–1.02× of the switch-off arm under both builds; this machine cannot
  resolve the 1.02× gate on them, and #2242's pinned read passed them on `main`.

## 4. What is left for the bench host

- **The guard read.** #2242's three-arm read of M40's 24 guards at 1 and 8 workers, on a tree with
  this change, decides the default. Only Eco-13 and Eco-14 at eight workers failed it before.
- **Bilinear 9×9.** Whether its degree-10 batch has repeated candidate signatures is not known.
  If it does, it ran one row to a claim in #2137 and #2159, and this change bands its phase A.
  A 1,200 s development run with `--stages` shows it: `band_rows` rises past the target count of
  degrees 1–9.
