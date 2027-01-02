# #2767: a four-lane blocking test speeds up Cyclic-7's pair update and slows it at 11 and 20 variables

**Verdict:** pending. On the laptop the four-lane blocking test is not worth adopting as a straight
replacement. It gains where it was designed to: Cyclic-7's pair update reads **0.65×** of `main` at
one worker and 0.64× at eight, and the call 0.94× and 0.90×. Katsura-7's pair update reads 0.80×,
on a 3 ms call. It loses at the other widths measured: Katsura-11 (11 variables) **1.78×**, the 4 × 5
grid colouring (20 variables) 1.33–1.35×, and a planted dense quadratic system in 20 variables
1.16–1.18×. Those calls move by less than the noise, because the pair update is 0.4–7% of them.
Pair counts, pair tests and every basis digest are the same on both arms. Whether to adopt it, and
up to which width, needs the bench host's pinned read (§5).

**Measured at:** Zeebra `320629f3` (this change) against `a918c165` (`main`), both built with the
`m34-narrow-shapes` feature and the same shape patch (`research/2767-four-lane-blocking/README.md`).

**Machine and mode:** Apple M4 Pro laptop, unpinned: development figures, not a timing record. The
first pass (§3) ran while another agent's release builds were running (load average 12–17). The
second pass (§4) started each pair only while no `rustc` was running.

**Records:** [`research/2767-four-lane-blocking/`](../../research/2767-four-lane-blocking/README.md).

**Issue:** #2767, split from #2205. Related: #2201 ([`2201-pair-update-gate.md`](2201-pair-update-gate.md)), #2511 ([`2511-equal-lcm-partner.md`](2511-equal-lcm-partner.md)).

## 1. What changed

Criterion M blocks the pair `(g, h)` when some other lead `LM o` divides `lcm(LM h, LM g)`. Before
this change `blocks_pair` tested that in one of two ways:

- up to 16 variables it formed `lcm(LM h, LM o)` and tested whether that divides the candidate's lcm.
  This is `divides`, which can exit early.
- above 16 variables it tested `LM o` directly, 16 exponents at a time (`divides_blocked`), with a
  scalar loop for the tail.

This change ports #2205's comparison (branch `perf/2201-pair-update`, `25ce24b9`). Below four
variables it uses plain `divides` on `LM o`. From 4 to 32 variables it compares groups of four `u32`
exponents with no early exit, and the last group overlaps the one before it when `N` is not a
multiple of four. Above 32 variables nothing changes. No form builds an lcm any more, so the pair
update's lcm counter (`pair_lcms`) drops its per-test term at 16 variables or fewer: Cyclic-7 goes
from 6,631,061 to 363,257. #2511's equal-lcm rule (`ties_without_coprimality`) is unchanged, and
still forms its one lcm after a block.

Tests check the pair set against the published update at widths 3, 4, 7, 16, 17, 31, 32, 33 and 130.
They also check the blocking test against `divides` with the one exceeding exponent at every
position, the overlapped tail included.

## 2. Rows

All rows use conventional F4 (`--engine f4`) with `--stages`, over 2³¹ − 1.

| Row | Variables | Call at 1 worker (s) | Pair update share |
|---|--:|--:|--:|
| Cyclic-5 | 5 | 0.001 | 6% |
| Cyclic-7 | 7 | 0.13 | 18% |
| Katsura-7 | 7 | 0.003 | 3% |
| Katsura-11 | 11 | 3.5 | 0.4% |
| `zb-col-grid-4x5@p31`, the 4 × 5 grid colouring | 20 | 0.88 | 0.5% |
| `pmqt-20-s1`, 60 planted dense quadratics | 20 | 7.3 | 7% |

The two 20-variable rows are the width range in which #2205 replaced the scalar tail. Planted MQ-20
with 40 equations ran past 120 s and was dropped.

## 3. First pass: nine pairs a cell, under load

Median ms for each arm, and the median of the per-pair ratios four-lane ÷ `main` with a 95%
bootstrap interval ([`tables-loaded.md`](../../research/2767-four-lane-blocking/tables-loaded.md)).

| Row | Workers | Pair update main / four-lane (ms) | Ratio [95%] | Call main / four-lane (ms) | Ratio [95%] |
|---|--:|--:|--:|--:|--:|
| Cyclic-5 | 1 | 0.08 / 0.07 | 0.953 [0.946, 1.109] | 1.13 / 1.20 | 1.050 [0.963, 1.158] |
| Cyclic-5 | 8 | 0.07 / 0.07 | 0.965 [0.871, 1.091] | 1.14 / 1.19 | 1.008 [0.957, 1.136] |
| **Cyclic-7** | 1 | 22.86 / 14.99 | **0.652 [0.645, 0.690]** | 128.64 / 121.47 | 0.941 [0.928, 1.017] |
| **Cyclic-7** | 8 | 23.30 / 15.01 | **0.640 [0.606, 0.650]** | 89.76 / 80.75 | 0.900 [0.841, 0.909] |
| Katsura-7 | 1 | 0.08 / 0.07 | 0.801 [0.792, 0.819] | 3.08 / 3.11 | 1.003 [0.992, 1.019] |
| Katsura-7 | 8 | 0.08 / 0.07 | 0.811 [0.773, 0.848] | 3.23 / 3.23 | 1.003 [0.952, 1.017] |
| **Katsura-11** | 1 | 14.67 / 26.12 | **1.776 [1.729, 1.857]** | 3509.46 / 3609.47 | 1.001 [0.990, 1.060] |
| **Katsura-11** | 8 | 17.62 / 33.71 | **1.773 [1.650, 2.063]** | 1392.20 / 1467.31 | 1.009 [0.932, 1.171] |
| Grid 4 × 5 | 1 | 4.10 / 6.16 | 1.348 [1.026, 1.787] | 876.85 / 892.41 | 1.047 [0.864, 1.225] |
| Grid 4 × 5 | 8 | 4.12 / 5.41 | 1.328 [1.300, 1.384] | 379.29 / 380.07 | 1.004 [0.990, 1.076] |
| pmqt-20 | 1 | 505.02 / 599.03 | 1.176 [1.141, 1.378] | 7319.96 / 7452.32 | 1.011 [0.828, 1.196] |
| pmqt-20 | 8 | 634.96 / 742.99 | 1.162 [1.147, 1.173] | 3980.69 / 4028.70 | 1.048 [0.993, 1.065] |

Every attempt completed. In each cell both arms return the same basis digest and the same pair
counters (`pairs_inserted`, `pair_divisibility_tests`, `pair_coprimality_tests`, `pair_prefiltered`,
`pair_updates`). At eight workers the elimination counters (`row_operations`,
`pivot_inversions` and others) vary from run to run within each arm, so that variation comes from
the team's scheduling and not from this change.

## 4. Second pass: quiet machine

Pending: it waits until no other agent's build is running on the laptop, and this section will
report it when it has run.

## 5. Reading, and what the bench host must run

The comparison with no early exit wins at 5 to 7 variables, where at most two groups of four cover
a lead. It loses to the formed-lcm `divides` at 11 variables, and to `divides_blocked` at 20. In both
cases most blocking tests fail, and an early exit after the first exceeding exponent is cheaper
than comparing every group. On the laptop this change would be worth having only up to about eight
variables. As written, with the four-lane test up to 32 variables, it slows the pair update on three
of the six rows.

The adoption rule in #2767 asks for a Cyclic-7 pair-update gain on the bench host and no guard call
past 1.02×. The bench host should run:

1. A pinned paired read of `320629f3` against `a918c165` (or their rebased equivalents), `--stages`
   and timed twins, at 1 and 8 workers: Cyclic-5, Cyclic-7, Katsura-7, Katsura-11, plus a row with
   17–32 variables (the grid and `pmqt-20` rows here, or a corpus row at that width). #2201's
   `plan.py` already carries the named rows.
2. If Katsura-11 and the 17–32 variable rows lose there as they do here, a variant that uses the
   four-lane test only up to eight variables and keeps `main`'s tests above that. That variant
   is not measured here.
