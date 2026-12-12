# M38 R, step 1: runs of 4 to 7 and the per-run overhead of a segmented pivot (#1584)

**Verdict:** rejected. Short runs cannot amortize the per-run overhead under the go rule.

**Status:** count done, 2026-12-03. **The go rule is not met: reject.** With runs of 4 to 7 going
2× faster and the counted per-run overhead charged, the bound reaches 1.10× on Eco only (1.114×
on the shipped loop, 1.091× on top of an S step at 1.25×). Katsura-12 and Chandrasekhar-H 12 stay
under 1.10× even if the segments cost nothing. R is not entered on this rule.

**Measured at:** `5d43c1bd` (tag `measured/1584-lane-run-overhead`): `main` at `e1afad9d` plus the
`segments_*` counts this note adds to `sigf4::lane_census`. `m34_matrix` built with `--release
--features research-lane-census,external-runners` (Thin LTO, 16 codegen units), rustc 1.95.0. The
time shares the bound uses are #1414's, measured at `942bd421`
([`m37-lane-conversion-count.md`](m37-lane-conversion-count.md) §4).

**Mode:** counts. Every figure in §1 and §2 is a deterministic count taken on an Apple M4 Pro
laptop. Every basis digest and every sparse-arm run bucket is the one #1438 counted on the bench
host at `14504b65` ([`m37-sparse-arm-runs.md`](m37-sparse-arm-runs.md) §6.1), so the counts do
not depend on the machine. No time or memory figure was read here.

**Data:** [`research/1584-lane-run-overhead/`](../../research/1584-lane-run-overhead/README.md);
every table is in its generated `tables.md`.
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §3 (B2), §4 (package R), §6
(R's entry and go rules).

## 0. What was counted

Rows: the kernel rows at 2³¹ − 1, as the Z0 scoreboard runs them (`m34_matrix --engine adaptive
--workers 1 --lane-census runs`): Eco-13, Katsura-12, Chandrasekhar-H 12, dense MQ-12, and Noon-9,
which has no sparse arm (the reuse rule keeps all 17 of its batches on field rows). Every row takes
the signature route.

At each pivot consultation that finds a lane row stored sparse, the census splits the row's
columns into maximal runs of consecutive columns, as #1438 did, and now also counts them as a
**segmented pivot** with a threshold of 4 would store them (`SegmentCount`, `cfg`-gated under
`research-lane-census`; a default build compiles none of it, and `src/linalg/lane.rs` is untouched).
It counts twice: every application (`segments_applied`, what the kernel's time sees) and every
stored pivot once in each batch that applies it (`segments_stored`, what memory holds).

**The layout assumed.** A sparse pivot becomes:

- **segments:** every run of 4 or more consecutive columns, as an 8-byte header (start column
  and length, two `u32`) and its values, one `u32` each, concatenated in segment order;
- **remainder:** the entries in runs of 1 to 3, as today (a `u32` column and a `u32` value).

An application walks the segments, then the remainder. The order does not matter: each column is
touched once, and `cells += negated · pivot` commutes across columns. A segment of length `L` is
`⌊L/4⌋` four-column steps (the dense arm's AVX2 step, `u32` values widened to four `u64` cells)
and a scalar tail of `L mod 4` entries, each the shipped scalar step.

## 1. Runs per pivot

"A pivot" is a stored pivot, counted once in each batch that applies it. The last three columns
are shares of the sparse arm's products, so each pivot weighs as often as it is applied.

| Row | Sparse applications | Stored pivots | Entries a pivot | Runs 4–7 a pivot | Entries in them | Runs ≥ 8 a pivot | Entries in them | Remainder a pivot | 4–7, of products | ≥ 8, of products | Remainder, of products |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13 | 13,845,001 | 105,228 | 358.5 | 33.87 | 165.3 | 3.23 | 34.6 | 158.6 | 48.5% | 8.2% | 43.2% |
| katsura-12 | 1,061,907 | 28,344 | 494.4 | 28.61 | 139.4 | 16.10 | 252.9 | 102.1 | 28.5% | 52.0% | 19.5% |
| gen-chandrasekhar-h-12 | 4,201,218 | 66,752 | 413.4 | 30.38 | 150.2 | 4.92 | 77.4 | 185.8 | 40.5% | 13.6% | 45.9% |
| mq-full-12-s0 | 374,122 | 3,518 | 513.4 | 1.02 | 6.2 | 13.67 | 489.9 | 17.3 | 0.2% | 97.9% | 1.9% |
| noon-9 | 0 | 0 | – | – | – | – | – | – | – | – | – |

On Eco and Chandrasekhar-H a pivot holds about 30 runs of 4 to 7 and a remainder of 160–190
entries; a threshold of 4 leaves 43–46% of their products scalar. Katsura's runs of 4 to 7 are
28.5% of its products, behind its runs of 8 or more (52.0%). Dense MQ's sparse pivots are nearly
all long runs.

## 2. The per-run overhead

Per sparse-arm application unless stated.

| Row | Headers read an application | Segments per 100 products | Runs of 4 / 5 / 6 / 7 | Entries changing form | Left in scalar tails | Bytes a stored pivot, now → segmented | Bytes read an application | Runs 4–7: instructions, segmented ÷ scalar | All segments: the same |
|---|---:|---:|---|---:|---:|---|---:|---:|---:|
| eco-13 | 31.47 | 10.8 | 45.3% / 28.2% / 16.8% / 9.7% | 47.2% | 9.6% | 2,868 → 2,365 (−17.5%) | −17.6% | 0.49 | 0.47 |
| katsura-12 | 74.99 | 9.0 | 42.9% / 34.6% / 18.2% / 4.4% | 71.2% | 9.3% | 3,955 → 2,744 (−30.6%) | −31.3% | 0.48 | 0.37 |
| gen-chandrasekhar-h-12 | 29.64 | 9.3 | 42.4% / 28.3% / 18.2% / 11.1% | 45.3% | 8.8% | 3,307 → 2,679 (−19.0%) | −17.7% | 0.50 | 0.45 |
| mq-full-12-s0 | 15.71 | 2.2 | 6.2% / 12.2% / 31.1% / 50.5% | 94.5% | 3.6% | 4,107 → 2,240 (−45.5%) | −46.9% | 0.60 | 0.25 |
| noon-9 | – | – | – | – | – | – | – | – | – |

- **Segment headers read:** one a segment a application, 9–11 for every 100 products on Eco,
  Katsura and Chandrasekhar-H.
- **Branches a run:** two the scalar loop does not have, the segment loop's and the tail's
  (`L mod 4` zero or not, then the tail loop). A run of 4 to 7 is exactly one four-column step,
  so its vector loop is straight-line. The tail branch's outcome is data-dependent: on Eco and
  Chandrasekhar-H the lengths 4, 5, 6 and 7 split about 44 / 28 / 17 / 10, so a run of 4 (no tail)
  is under half of them.
- **Entries whose step changes form:** those in a four-column step, 45–47% of the products on Eco
  and Chandrasekhar-H and 71% on Katsura. Another 9–10% sit in segments' tails and keep the scalar
  step, now behind a branch.
- **Extra bytes a pivot:** none. A segment entry drops its 4-byte column, so a segment of 4 or
  more drops at least 16 bytes of columns for its 8-byte header, and every pivot shrinks: by 17–19% on Eco
  and Chandrasekhar-H, 31% on Katsura. The enum's inline size grows by two `Vec`s; that is not heap.
- **Instruction model.** The last two columns charge 12 instructions a scalar step (the shipped
  loop, [`cpu-performance-review.md`](cpu-performance-review.md) §5.2), 10 a four-column step (the
  dense arm's 8 ops of §5.1 with the cell load and store), 8 a segment (one header load, the length
  split, two address computations, segment-loop control, the tail test and branch) and 4 an
  application with a segment (loop setup and the multiplier's and bound's broadcasts). By
  instructions alone, runs of 4 to 7 come out at about half their scalar cost with the overhead
  included: the go rule's 2× is what the instruction count allows, not a margin under it. The
  model counts no mispredicted branch and no cycle.

## 3. The bound

The call's speedup on top of S if the runs named go 2× faster than the step they replace, and the
layout pays the counted overhead of §2 (8 instructions a segment and 4 an application with one, at
12 to the shipped scalar step). `s` is the sparse arm's share of the call with the shipped loop:
#1414's development reads at `942bd421`, which predate #1407, #1434 and #1415; MQ-12 was not
timed there, and MQ-11's share stands in. `r` is S's per-entry ratio on the sparse arm: 1.00 is the
shipped loop, 1.25 is S's step-1 pass mark. #1572's screen has no bench-host result yet, so no
variant's ratio is used. With `T = 1 − s + s/r` the call with S, `E` and `N` the entries and
segments sped up, `A` the applications with a segment and `P` the sparse arm's products:

    bound = T / (T − (s/r)·(E/P)·(1 − 1/2) + s·(8N + 4A)/(12P))

Break-even is the instructions a segment may cost before the bound falls to 1.10× ("–": under
1.10× even at no cost). "All ≥ 4" also speeds the runs of 8 or more, which a threshold-4 layout
segments too; the go rule does not credit them.

| Row | `s` | r = 1.00: 4–7, no overhead | r = 1.00: **4–7, counted** | r = 1.00: break-even | r = 1.00: all ≥ 4, counted | r = 1.25: sparse arm with S on | r = 1.25: 4–7, no overhead | r = 1.25: **4–7, counted** | r = 1.25: break-even | r = 1.25: all ≥ 4, counted |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13 | 58.0% | 1.164× | **1.114×** | 10.3 | 1.140× | 52.5% | 1.146× | **1.091×** | 6.6 | 1.113× |
| katsura-12 | 41.1% | 1.062× | **1.044×** | – | 1.164× | 35.8% | 1.054× | **1.034×** | – | 1.133× |
| gen-chandrasekhar-h-12 | 33.9% | 1.074× | **1.053×** | – | 1.076× | 29.1% | 1.063× | **1.040×** | – | 1.059× |
| mq-full-12-s0 | 3.2% (MQ-11) | 1.000× | **1.000×** | – | 1.015× | 2.6% | 1.000× | **1.000×** | – | 1.012× |
| noon-9 | 0.0% | 1.000× | **1.000×** | – | 1.000× | 0.0% | 1.000× | **1.000×** | – | 1.000× |

Noon-9 has no sparse arm, so the layout cannot move it; MQ-12's sparse arm is too small to.

## 4. Verdict

**Go rule** (plan §6): the counted per-run overhead leaves a bound of at least 1.10× on two
families, with runs of 4 to 7 going 2× faster, on top of S. **Not met; R is rejected.**

- **One family at most.** On the shipped loop only Eco clears 1.10× (1.114×), with 2.3
  instructions a segment to spare over the counted 8 (break-even 10.3): less than one mispredicted
  tail branch costs, and the tail's outcome is data-dependent (§2). On top of an S step at 1.25×,
  Eco falls to 1.091× and nothing passes.
- **Not an overhead question for the other two.** Katsura-12 (1.062×) and Chandrasekhar-H 12
  (1.074×) are under 1.10× with segments that cost nothing: their runs of 4 to 7 are too small a
  share of a too-small arm. No layout that only speeds runs of 4 to 7 can pass on two families.
- **R's entry rule points the same way.** With S at 1.25× the sparse arm falls to 52.5% of the
  call on Eco, 35.8% on Katsura and 29.1% on Chandrasekhar-H, so on #1414's shares only Eco keeps
  the 40% R needs to be entered. #1568 re-takes those shares on current `main`; the formula of §3
  re-reads the bound from them without a new count.

**What the rule does not credit.** A threshold-4 layout segments runs of 8 or more as well. If
those go 2× faster too ("all ≥ 4"), Eco and Katsura clear 1.10× at both values of `r` (1.140× and
1.164×; 1.113× and 1.133×). Katsura's share there is its runs of 8 or more: that is #1486's case
(segmented pivots at runs of 8, Katsura alone, bound 1.27× if free), not B2's bet that short runs
pay. Whether to re-open R as one threshold-4 layout judged on all its runs is the orchestrator's
decision; this count does not change #1486's own standing, and the Katsura pass rests on its
entry share, which S would take under 40%.

**Not done here:** the prototype (R's step 2) and the pinned read (step 3), which the issue
leaves for after S's adoption and which this verdict does not call for.

## Instrument retired

The research features this note names (`research-lane-census`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
