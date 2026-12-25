# A per-batch rule for conventional F4's lane pass (#1308)

**Verdict:** rejected as a default: the conventional engine's per-batch lanes (`F4Lanes::prime31_lane`, `prime64_lane`) stays opt-in after M45's pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: one attempt's peak at 1.817× its pair on Katsura-11 at one worker, over the 1.25 gate (#2326). When written: The laptop passed the controls for the per-batch rule. Default adoption awaits the pinned read.

**Status:** the laptop stage: the counter, the rule, its tests and a laptop control table.
`prime31_lane` and `prime64_lane` stay off at every preset until a bench-host §9.1 read.
**Measured at:** Zeebra `a82d2357`, `sig_f4_study` built `--release --features research-sigf4` with
thin LTO and 16 codegen units. Apple M4 Pro laptop, one worker, unpinned, 2026-12-01.
**Data:** [`research/1308-lane-rule/`](../../research/1308-lane-rule/README.md).

## 1. The problem

Conventional F4's serial structured forward pass can run in a lane: the 31-bit one
(`F4Options::prime31_lane`, #1183) or the 64-bit one (`F4Options::prime64_lane`, #1409). Forced on,
it loses on Noon. #1273 measured 7–9% on Noon-6 and Noon-8 at the bench host. On this laptop it
lost 15–30% on Noon-6, Noon-8 and Noon-9 at both 2³¹ − 1 and Goldilocks. Elsewhere it wins by
0.55–0.79×. The signature engine has a per-batch rule for its lane, but this pass had none.

## 2. What the pass can count

The forward pass already counts row operations (`EliminationStatistics::row_operations`), and
the matrix gives its rows. Row operations per matrix row separate the two kinds of row over a
whole run. Noon-8 at 2³¹ − 1 does 7.6 per row and Noon-9 at Goldilocks 28. Cyclic-7 does 66,
MQ-10 78, Katsura-10 160, Eco-12 217 and Katsura-11 313. Row operations per input entry do not
separate them: Cyclic-7 has 0.43 and Noon-9 0.51. Putting a batch's pivots in lane form is a pass
over them, and only rows that are reduced many times repay it.

## 3. The rule

`F4Options::forward_lane_min_reuse` is set to 40 at every preset (`F4Options::FORWARD_LANE_MIN_REUSE`).
When a lane is switched on, a batch's serial forward pass takes it only if the batch before it did
at least 40 row operations per matrix row. A run's first batch never does, and `0` admits every
batch. `ReducerCache`, which the main loop already carries between batches, holds the last
batch's count. No public signature changes. The worker passes and the Faugère–Lachartre order
are unchanged.

Tests: `test_forward_lane_follows_the_previous_batch_reuse` covers the admission at, below and
above the threshold, for each lane's own switch, for a field outside both lanes, and at 0.
`test_forward_lane_rule_keeps_the_f4_basis` covers thresholds 1, 40 and 1000 on Katsura-6 at
Mersenne31 and Cyclic-5 at Goldilocks. The existing basis tests now set the threshold to 0, so
they still put every batch in the lane.

## 4. Choosing the threshold

These rows are outside #1273's controls. Each cell is the paired median of lane ÷ lane off over 2
rounds.

| Row | Base | 0 | 10 | 20 | 40 | 80 | 160 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Noon-7, 2³¹ − 1 | 0.109 s | 1.069 | 0.942 | 0.907 | 0.909 | 0.925 | 0.918 |
| Noon-9, Goldilocks | 4.937 s | 1.253 | 1.234 | 1.183 | 1.010 | 1.010 | 1.015 |
| Katsura-11, Goldilocks | 6.340 s | 0.615 | 0.670 | 0.681 | 0.694 | 0.596 | 0.591 |
| Eco-11, 2³¹ − 1 | 0.762 s | 0.738 | 0.841 | 0.848 | 0.852 | 0.876 | 0.873 |
| MQ-10 seed 0, Goldilocks | 0.093 s | 0.684 | 0.676 | 0.738 | 0.754 | 0.819 | 0.998 |

At 40, Noon-9 stops losing (1.010, against 1.183 at 20) and the gains elsewhere mostly stay. At 80,
MQ-10 keeps less of its gain (0.82). So the threshold is 40.

## 5. The controls under the rule

These are #1273's control families, 5 rounds each. `--generate` builds 2³¹ − 1 but not BabyBear, so
BabyBear is replaced by three of the families at Goldilocks.

| Row | Base | Forced (0) | Rule (40) |
|---|---:|---:|---:|
| Noon-6, 2³¹ − 1 | 0.015 s | 1.154 | 1.002 |
| Noon-8, 2³¹ − 1 | 0.994 s | 1.298 | 0.980 |
| Katsura-8, 2³¹ − 1 | 0.015 s | 0.735 | 0.907 |
| Cyclic-6, 2³¹ − 1 | 0.003 s | 1.058 | 1.010 |
| Cyclic-7, 2³¹ − 1 | 0.164 s | 0.637 | 0.737 |
| MQ-9 seed 9, 2³¹ − 1 | 0.000 s | 0.928 | 0.963 |
| MQ-10 seed 10, 2³¹ − 1 | 0.765 s | 0.551 | 0.832 |
| Noon-8, Goldilocks | 0.838 s | 1.206 | 0.981 |
| Katsura-8, Goldilocks | 0.013 s | 0.791 | 0.915 |
| Cyclic-7, Goldilocks | 0.168 s | 0.776 | 0.855 |

Under the rule no control is above 1.010. That worst case is Cyclic-6, a 3 ms solve whose rounds
range from 0.40 to 2.6, which is noise at this scale. Every control the forced pass won, the rule
still wins. The rule does give back part of the gain, for example MQ-10 at 0.83 against 0.55: the
first batch and the batches after a light one stay in the field.

## 6. What is left

- The bench-host §9.1 read on #1273's controls and held-out rows (`research/1273-lane31-default/read.py`)
  at both worker counts, BabyBear included. If it passes, `prime31_lane` and `prime64_lane` go on by
  default, which is the issue's *Done when*.
- Step 4, the reducer-block copy behind the forced pass's peak-RSS rise. The 64-bit lane added 23%
  on Goldilocks Katsura-11 (#1409).
