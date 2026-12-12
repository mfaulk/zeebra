# M37 B, corrective iteration, step 1: the 31-bit lane's sparse arm in consecutive runs (#1438)

**Verdict:** rejected. The sparse-arm run bound supports a gain on at most one family, short of the two-family adoption rule.

**Status:** census done, 2026-12-01. **The go rule is met to the letter, on Katsura and dense MQ,
and the prototype is not built.** Dense MQ passes on a sparse arm that is 3% of its call, so only
Katsura could reach the acceptance's 1.2×. The issue also sequences the prototype after #1407,
which is still open. §6 repeats the census on the M37 scoreboard's rows through the dispatcher,
at 2³¹ − 1 and 2⁶⁴ − 59, on 2026-12-02, with the same reading.

**Measured at:** `0dc3909a` (tag `measured/1438-sparse-arm-runs`) for the counts: `main` at
`f527774b` plus #1437's `research-lane-census` instrument and this note's `runs` detail. The time
shares in §3 are #1414's, measured at `942bd421` (`m37-lane-conversion-count.md`). §6's counts:
`14504b65` (tag `measured/1438-z0-rows`), which is `main` at `004440f8` plus the field-row run
count; they are deterministic counts and no clock was read.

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

## 6. The M37 scoreboard rows, through the dispatcher (2026-12-02)

**Go rule, set before the counts:** at least half of the sparse arm's products, on two families,
fall in runs of 8 or more consecutive columns. A go justifies an implementation issue. A no-go is
a recorded reject.

Rows: Katsura-12, Eco-13, dense MQ-12, Chandrasekhar-H 12 and Noon-9, as the Z0 scoreboard runs
them (`m34_matrix --engine adaptive --workers 1`, `m37-z0-scores.md`), at 2³¹ − 1 and, for
contrast, at 2⁶⁴ − 59. Every row takes the signature route. A 64-bit field has no lane, so
`Detail::Runs` now splits field-row pivots into runs as well (`LaneCensus::field_runs`). Every
basis digest is the Z0 scoreboard's. On the three rows §1 also counted, every count is the one
§1 reports, from another machine and the other entry point.

### 6.1 The sparse arm at 2³¹ − 1

| Row | Z0 E31 | Sparse-arm products | Of all products | 1 | 2–3 | 4–7 | 8–15 | 16–31 | ≥ 32 | **Runs ≥ 8** | Runs ≥ 8, of all products |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-12 | 1.953 | 886,567,409 | 60.7% | 4.8% | 14.7% | 28.5% | 15.0% | 27.2% | 9.8% | **52.0%** | 31.6% |
| eco-13 | 2.086 | 4,043,525,367 | 93.6% | 5.1% | 38.1% | 48.5% | 7.5% | 0.5% | 0.2% | **8.2%** | 7.7% |
| mq-full-12-s0 | 1.689 | 267,350,758 | 2.2% | 1.9% | 0.0% | 0.2% | 10.4% | 2.2% | 85.2% | **97.9%** | 2.1% |
| gen-chandrasekhar-h-12 | 1.806 | 1,332,519,360 | 89.5% | 18.1% | 27.8% | 40.5% | 9.9% | 2.6% | 1.1% | **13.6%** | 12.1% |
| noon-9 | 2.051 | 0 | 0.0% | – | – | – | – | – | – | **–** | 0.0% |

The run-length columns and "Runs ≥ 8" are shares of the sparse arm's products. The last column is
the same products as a share of every product the cascade spends on the row. E31 is the Z0 median
of exact ÷ `grobx-gated` at one worker (`research/1424-m37-z0/score.md`, measured at `3778ffd4`).

Noon-9 has no sparse arm: the reuse rule (#1273) keeps all 17 of its batches on field rows. Its
field-row pivots are counted in §6.2.

### 6.2 Field-row pivots at 2⁶⁴ − 59, and Noon-9 at 2³¹ − 1

| Row | Field-row products | 1 | 2–3 | 4–7 | 8–15 | 16–31 | ≥ 32 | Runs ≥ 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-12@w59 | 1,460,142,845 | 4.6% | 14.7% | 27.5% | 14.1% | 27.3% | 11.8% | 53.2% |
| eco-13@w59 | 4,320,103,539 | 4.9% | 37.9% | 48.8% | 7.6% | 0.6% | 0.2% | 8.4% |
| mq-full-12-s0@w59 | 12,269,906,657 | 0.1% | 0.0% | 0.0% | 0.8% | 0.8% | 98.2% | 99.9% |
| gen-chandrasekhar-h-12@w59 | 1,489,616,166 | 17.9% | 28.9% | 39.8% | 9.5% | 2.5% | 1.4% | 13.4% |
| noon-9@w59 | 17,448,049 | 56.3% | 20.9% | 13.5% | 5.7% | 2.0% | 1.6% | 9.3% |
| noon-9@m31 | 17,448,049 | 56.3% | 20.9% | 13.5% | 5.7% | 2.0% | 1.6% | 9.3% |

The product totals are the same at both fields on every row, so the run structure belongs to the
matrices and not to the field. At 2³¹ − 1 the lane's dense storage already takes the rows with the
longest runs: 97.8% of MQ-12's products and 38.8% of Katsura-12's go through the dense arm.
Katsura's sparse arm keeps the same shape as the whole (52.0% against 53.2%). Eco, Chandrasekhar-H
and Noon have 8–13% of their products in runs of 8 or more at either field. Over half of Noon-9's
products are single columns.

### 6.3 Verdict

**The rule is met to the letter and by one family in substance.** Katsura (52.0%) and dense MQ
(97.9%) pass. MQ-12's sparse arm is 2.2% of its products, so its long runs are 2.1% of the row's
work. Katsura's are 31.6%. The other three rows have 0–12.1% of their work in such runs.

This is §2's reading on the scoreboard's rows, with MQ-12 for MQ-11 and Noon-9 added. §3's bound
used #1414's arm times for Katsura-12, Eco-13 and Chandrasekhar-H 12, and those rows' counts have
not changed: 1.27× on Katsura-12 if its runs of 8 or more cost nothing, 1.05× on the other two.
No time share was measured for MQ-12 or Noon-9 here. By products, MQ-12's bound is under 1.03× and
Noon-9's is 1.00×.

Segmented pivots at runs of 8 or more can therefore meet package B's adoption rule (1.2× on two
families at 2³¹ − 1) on at most one family. The rule as written is a go, so the prototype that
#1438 listed as its steps 3–4 is filed as #1486, which states this bound. Whether to build it for
Katsura alone is the orchestrator's decision, to be taken before any code.

## Instrument retired

The research features this note names (`research-lane-census`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
