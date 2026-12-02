# M37 B, corrective iteration, step 1: the 31-bit lane's sparse arm in consecutive runs (#1438)

**Status:** census done, 2026-12-01. **The go rule is met to the letter, on Katsura and dense MQ,
and the prototype is not built.** Dense MQ passes on a sparse arm that is 3% of its call, so only
Katsura could reach the acceptance's 1.2×. The issue also sequences the prototype after #1407,
which is still open.

**Measured at:** `0dc3909a` (tag `measured/1438-sparse-arm-runs`) for the counts: `main` at
`f527774b` plus #1437's `research-lane-census` instrument and this note's `runs` detail. The time
shares in §3 are #1414's, measured at `942bd421` (`m37-lane-conversion-count.md`).

**Mode:** counts. Every figure in §1 and §2 is a deterministic count, taken on an Apple M4 Pro
laptop. Each work counter and basis digest is identical to #1414's x86-64 records, so the counts
do not depend on the machine. No time figure here was measured on the laptop.

**Data:** [`research/1438-sparse-arm-runs/`](../../research/1438-sparse-arm-runs/README.md).
**Hypothesis:** O7 of [`cpu-performance-review.md`](cpu-performance-review.md) (§4.1, §5).

## 1. Result

Rows: the M36 panel's development rows at 2³¹ − 1, signature engine, one worker, serial cascade,
shipping options (`m34_matrix --engine sig`), as #1414 counted them. A **run** is a maximal set of
a sparse-stored pivot's columns, right of its lead, with consecutive column indices. Each
application of a pivot is counted, so a run weighs as many products as it has columns, once per
application.

| Row | Family | Sparse ÷ lane products | Mean run | Runs ≥ 4 | **Runs ≥ 8** | Runs ≥ 16 |
|---|---|---:|---:|---:|---:|---:|
| eco-12 | Eco | 0.900 | 3.06 | 54.5% | **7.4%** | 1.5% |
| eco-13 | Eco | 0.941 | 3.18 | 56.8% | **8.2%** | 0.8% |
| katsura-12 | Katsura | 0.610 | 5.08 | 80.5% | **52.0%** | 37.0% |
| gen-chandrasekhar-h-12 | Chandrasekhar-H | 0.897 | 2.58 | 54.1% | **13.6%** | 3.7% |
| mq-full-11-s0 | dense MQ | 0.027 | 17.47 | 97.3% | **96.0%** | 83.3% |

The shares are of sparse-arm products. The go rule asks that runs of 8 or more hold at least half
of them on two families. Katsura (52.0%) and dense MQ (96.0%) pass. Eco and Chandrasekhar-H, where
the sparse arm is 90–94% of the lane's products, have 7–14%.

The full distribution:

| Row | 1 | 2 | 3 | 4–7 | 8–15 | 16–31 | 32–63 | ≥ 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 6.2% | 18.2% | 21.1% | 47.2% | 5.9% | 1.1% | 0.4% | 0.0% |
| eco-13 | 5.1% | 17.4% | 20.7% | 48.5% | 7.5% | 0.5% | 0.2% | 0.0% |
| katsura-12 | 4.8% | 6.2% | 8.5% | 28.5% | 15.0% | 27.2% | 9.8% | 0.0% |
| gen-chandrasekhar-h-12 | 18.1% | 12.7% | 15.1% | 40.5% | 9.9% | 2.6% | 0.5% | 0.5% |
| mq-full-11-s0 | 2.6% | 0.0% | 0.0% | 1.3% | 12.7% | 6.6% | 27.9% | 48.8% |

Eco and Chandrasekhar-H sit in runs of 2 to 7. Over 40% of their sparse products are in runs of
4–7: a run fills one or two 4-lane vectors, and each run needs its own start and length.

## 2. Why the letter of the rule is not enough

The rule is a screen for the acceptance criterion: 1.2× at one worker on two families. Dense MQ
passes the screen without being able to meet the criterion. Its pivots are stored dense when their
span is dense enough, so 97.3% of its lane products already go through the dense arm. The sparse
rows that remain are long and nearly dense, which is why their runs are long. They are 2.7% of the
lane's products.

## 3. What runs of 8 or more could save

The bound charges the sparse arm's time to its products evenly, using #1414's `arms` shares
(median of 3, x86-64, development mode). It then removes the share of time in runs of 8 or more
outright ("free"), or cuts it to a quarter ("4×"). Neither is reachable. A run still costs a load,
a store and a reduction per cell, and the runs are where the scalar arm already has the best
locality. So both columns are upper bounds.

| Row | Sparse arm, of the call | In runs ≥ 8 | Bound: runs free | Bound: runs 4× faster |
|---|---:|---:|---:|---:|
| eco-12 | 44.0% | 7.4% | 1.03× | 1.02× |
| eco-13 | 58.0% | 8.2% | 1.05× | 1.04× |
| katsura-12 | 41.1% | 52.0% | 1.27× | 1.19× |
| gen-chandrasekhar-h-12 | 33.9% | 13.6% | 1.05× | 1.04× |
| mq-full-11-s0 | 3.2% | 96.0% | 1.03× | 1.02× |

Only Katsura clears 1.2×, and only if its long runs cost nothing. No second family comes within
reach, so segmented pivots at runs of 8 or more cannot meet the acceptance on two families.

With a segment threshold of 4 instead, the same bounds are 1.32×, 1.49× and 1.22× (runs free) on
Eco-12, Eco-13 and Chandrasekhar-H, and 1.22×, 1.33× and 1.16× at 4×. That route is O7 with runs of 4–7 handled one vector at a time:
the shape the CPU review advises against (#1196's 4-lane band), with mean runs of about 3. It is not
what #1438 proposed, and it would need its own census of per-run overhead before code.

## 4. Decision

- **Census:** done (step 1).
- **Go rule:** met to the letter (Katsura 52.0%, dense MQ 96.0%). On substance, only one family can
  pass: dense MQ's sparse arm is 2.7% of its lane products and 3.2% of its call.
- **Prototype (step 3):** not built. The issue sequences it after #1407, which is still open (PR
  #1439), and by §3 the bound on a second family is 1.03×.
- **Step 4** (bench-host reads at 2³¹ − 1 and BabyBear through `tools/bench-job`): not run, since
  there is no prototype to read.

The owner decides whether to close #1438 on this census or keep it open behind #1407.

## 5. What was counted

`sigf4::lane_census` (#1414) gains `Detail::Runs`, read by `m34_matrix --lane-census runs`. At each
pivot consultation that finds a lane row stored sparse, it walks the row's column list
(`LaneRow::census_sparse_columns`, `cfg`-gated in `src/linalg/lane.rs`) and adds each maximal run of
consecutive columns to a bucket by length. The buckets' products sum to the sparse arm's products,
and `table.py` checks that. The walk is a second pass over the pivot, so a `runs` attempt's clocks
are not read. A default build compiles none of it.

Tests: `lane_census::tests::test_run_count_splits_maximal_runs` (the bucketing) and
`test_runs_partition_the_sparse_arms_products` (counting runs changes no other count, and the runs
hold every sparse-arm product, on Eco-7 with the lane forced), plus `m34_matrix`'s
`lane_census_runs_sum_to_the_sparse_arm`.
