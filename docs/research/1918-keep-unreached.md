# Keeping the rows no promotion reaches in a batch the cascade gives up (#1918, build)

**Verdict:** pending. Built behind `SignatureTuning::keep_unreached`, off by default. The redo of
a batch the parallel cascade gives up at a promotion now keeps every target no promotion reaches
and reduces only the others. Bases, batches and outcome counters are unchanged at 1, 2, 4 and 8
workers, in tests and on every timed row. With the ranked cascade off, the laptop's 8-worker
call reads 0.925× on bilinear 5×5, 0.861× on 6×6, 0.823× on 7×7 and 0.965× on 4×12 at BabyBear
against `main`. The guard rows read 0.974–1.005×. The default stays off for two reasons. On
bilinear inputs the dispatcher takes the ranked cascade, which gives no batch up and was faster
still on all four rows (7×7: 18.6 s against 33.3 s). On the rows where the switch would act by
default, Eco and Cyclic, it saves nothing measurable. A pinned read is left to the bench host.

**Status:** the build step of #1918, 2026-12-28. The switch, its tests and the `m34_matrix` flag
land. No default moved.

**Measured at:** `aaa07a37` (tag `measured/1918-keep-unreached`) against `main` `e02d70a4`.
Mode: development figures, Apple M4 Pro laptop (14 cores, 48 GB), unpinned, no reservation,
another agent's builds running at times. rustc 1.95.0, the crate's `release` profile,
`--features research-sigf4`, `m34_matrix --engine adaptive`, interleaved pairs.
Records: [`research/1918-keep-unreached/`](../../research/1918-keep-unreached/README.md).

**Issue:** #1918. Follows [`1918-promotion-reach.md`](1918-promotion-reach.md), whose §7 named
this build, and [`1649-keep-cascade.md`](1649-keep-cascade.md).

## 1. What was built

Above one worker the adaptive route's signature engine reduces a batch with the parallel
cascade, whose target set is fixed. When the serial pass would promote a reducer row (#961) and
`keep_cascade`'s walk finds a promoted row that ends as an element, `Engine::claim` gives the
batch up and `Engine::eliminate` redoes it on the calling thread. Before this change the redo
reduced every row again. With `keep_unreached` on:

- **The cascade records what each row applied.** `Claim` (one-row claims and band claims) pushes
  into `Outcome::applied` the index of each earlier target whose final row a row applied, and,
  in a band, each earlier row of its own band (the sweep's `applied` bits). Nothing is recorded
  with the switch off. The ranked cascade records nothing either: it gives no batch up.
- **`claim` hands the cascade's rows to the redo** (`Claimed::Redo(Some(outcomes))`) in place of
  dropping them.
- **The redo applies the frontier rule** of the first step's §2, in signature order. A target
  is reduced again when either holds:
  1. the cascade applied to it a target the redo has reduced again;
  2. its cascade row has an entry at the lead of an element the redo has made: a promoted row's,
     or a reduced-again target's.

  Every other target takes its cascade row, kind and products as they are. It is not reduced,
  it runs the promotion test as a reduced row does, and it is charged to the live budget as one.
  Phase A still runs for every target, on the team, as before.

`reduce_promoted` is unchanged. The first step found that a closure foreseen from the cascade's
outcomes gives the reached set, but it needs the walk to continue past the first promoted element
and has no proof behind it. The frontier rule needs neither: each target is decided when its
turn comes, from rows that are already final.

## 2. Why a kept row is the serial pass's

Fix a target `t` and let `P` be the pivots the serial pass offers it: the reducer rows its
signature admits and the final rows of the elements of smaller signature. They have distinct
leads, each with coefficient one. Reducing `t` gives the one vector of `r_t + span(P)` that is
zero at every lead of `P`. If two such vectors existed, their difference would be a combination
of `P` that is zero at every lead, and the pivot with the least lead among those used would
leave its coefficient at its own lead.

The cascade's row `v` is in `r_t + span(Q)`, where `Q` is the reducers and earlier targets it
applied. If no target it applied was reduced again, every member of `Q` is in `P` with the same
row, so `v` is in `r_t + span(P)`. `v` is zero at the cascade's own leads. The redo's leads
beyond those are the leads of the elements it made: promoted rows, and targets it reduced again.
Where a reducer row is admissible, the reducer is the pivot in both runs. So if `v` is also zero
at the redo's new leads, `v` is the serial pass's row, and the kind follows from the row. The
rule treats every reduced-again target as changed, which can only reduce more, so it never keeps
a row it should have reduced. Recording an application that was not used would be safe for the
same reason.

On top of the argument, there is a checked mode. Under `check_signatures` the redo also reduces
each kept row and asserts that it equals the cascade's, kind and entries.

## 3. Equality

- **Tests, written first** (`src/grobner/sigf4/keep_unreached_tests.rs`). Each run with the
  switch on, with and without `check_signatures`, is compared with the redo-everything path:
  basis, pair trace, batch trace (every row of every batch, in order, with its kind), the
  outcome counters and the batches given up. The tests also require that some row is kept, some
  is redone, and that the products discarded drop. Rows: bilinear 3×3 (two seeds) and 4×4, Eco-8,
  Katsura-7, Chandrasekhar-H 6, dense MQ 6 and Noon-5. Fields and teams: BabyBear at 1, 2, 4 and
  8 workers; Mersenne31 and KoalaBear forced into the 31-bit lane, with and without the cascade's
  band; 32003 in the small lane; Goldilocks in field rows. Graded lex on Katsura-6 and Eco-7. At
  one worker the cascade is forced on, so the switch acts there too.
- **Digests.** All 112 timed pairs of §4 and the 14 pairs of §5 agree on the basis digest, at
  every team.
- **Counts** (`--engine sig --stages`). They are the same at 2, 4 and 8 workers. On the bilinear
  rows they match the first step's unreached and reached targets exactly.

| | 5×5 | 6×6 | 7×7 | 4×12 | Katsura-11 | Cyclic-7 | Eco-12 | Eco-13 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Batches given up | 4 | 5 | 6 | 11 | 3 | 16 | 2 | 2 |
| Targets kept | 415 | 1,698 | 7,061 | 6,731 | 73 | 94 | 11 | 12 |
| Targets redone | 151 | 537 | 1,954 | 3,181 | 6 | 506 | 46 | 56 |

On 7×7 at 8 workers the products discarded with the cascade's rows fall from 81.1 G to 19.0 G.
`coefficient_products` stays the same, because a kept row brings its cascade products with it.

## 4. Timings

The adaptive route's call, `main` against the branch with `--keep-unreached`, interleaved. The
bilinear rows run with `--no-ranked-on-bilinear` on both arms, so that their batches go to the
kept cascade, as in the first step. Guard rows are at 2³¹ − 1, because `sig_f4_study --generate`
has no BabyBear Katsura, Cyclic or Eco.

| Row | Workers | Pairs | `main` s | Branch s | Branch ÷ `main` | Pair range |
|---|--:|--:|--:|--:|--:|--:|
| bilinear-5x5-s1@babybear | 1 | 7 | 0.0602 | 0.0609 | 1.011 | 1.007–1.020 |
| | 4 | 7 | 0.0426 | 0.0398 | 0.935 | 0.912–0.948 |
| | 8 | 7 | 0.0395 | 0.0365 | **0.925** | 0.894–0.953 |
| bilinear-6x6-s1@babybear | 1 | 5 | 1.944 | 1.953 | 1.005 | 1.004–1.006 |
| | 4 | 7 | 1.111 | 0.996 | 0.897 | 0.891–0.900 |
| | 8 | 7 | 0.850 | 0.731 | **0.861** | 0.849–0.875 |
| bilinear-7x7-s1@babybear | 1 | 1 | 102.6 | 102.5 | 0.999 | |
| | 4 | 3 | 55.73 | 48.26 | 0.866 | 0.851–0.873 |
| | 8 | 3 | 40.81 | 33.60 | **0.823** | 0.809–0.825 |
| bilinear-4x12-s1@babybear | 1 | 1 | 76.71 | 76.98 | 1.003 | |
| | 4 | 3 | 35.53 | 34.63 | 0.975 | 0.960–0.987 |
| | 8 | 3 | 24.22 | 23.37 | **0.965** | 0.959–0.975 |
| katsura-11@m31 | 1 / 4 / 8 | 5 | 0.147 / 0.070 / 0.058 | 0.147 / 0.070 / 0.059 | 0.999 / 0.996 / 1.005 | 0.931–1.025 |
| cyclic-7@m31 | 1 / 4 / 8 | 5 | 0.075 / 0.056 / 0.053 | 0.074 / 0.055 / 0.051 | 0.996 / 0.992 / 0.974 | 0.945–1.012 |
| eco-12@m31 | 1 / 4 / 8 | 5 | 0.485 / 0.293 / 0.257 | 0.487 / 0.292 / 0.258 | 1.003 / 0.998 / 1.005 | 0.942–1.013 |
| eco-13@m31 | 1 / 4 / 8 | 3 / 5 / 5 | 2.645 / 1.463 / 1.200 | 2.653 / 1.459 / 1.205 | 1.003 / 0.998 / 1.005 | 0.993–1.013 |

- **The balanced shapes gain what the count foretold.** The first step put the serial pass at
  30% of 7×7's 8-worker call and the kept share at 61.7% of its products. That predicts about a
  fifth off the call; the read is 0.823×. 4×12 keeps only 9.9% of its pass, and reads 0.965×.
- **At one worker the switch does nothing.** The adaptive route runs no cascade there. The
  residual is codegen; 5×5's 1.011 is on a 60 ms call. The first build of this branch put the
  checked mode's second `reduce_pivots` inside `Engine::eliminate`'s loop. That cost 3–7% at
  one worker, where nothing else had changed (Eco-12 1.056, Eco-13 1.066, 6×6 1.074). The
  check now lives in a `#[cold]` function, and the table is from that build.
- **Memory.** Peak resident on 7×7 at 8 workers, `--engine sig`, one run each: 2.51 GB on
  `main`, 2.41 GB on the branch. The redo holds the cascade's rows of the targets it has not
  reached yet. These are not charged to the live budget, since each is charged when it is kept.
  They did not raise the peak here.

## 5. Against the ranked cascade

On bilinear inputs the default route sets the ranked cascade (`ranked_on_bilinear`, #2277),
which takes promoted rows into the cascade and gives no batch up. The branch binary alone, 8
workers: the default route against `--no-ranked-on-bilinear --keep-unreached`.

| Row | Pairs | Ranked (default) s | Kept cascade + `keep_unreached` s | Ratio |
|---|--:|--:|--:|--:|
| bilinear-5x5-s1@babybear | 5 | 0.0316 | 0.0363 | 1.148 |
| bilinear-6x6-s1@babybear | 5 | 0.485 | 0.735 | 1.515 |
| bilinear-7x7-s1@babybear | 2 | 18.65 | 33.27 | 1.784 |
| bilinear-4x12-s1@babybear | 2 | 14.55 | 23.46 | 1.613 |

The ranked cascade is well ahead on all four rows. This build therefore does not change what the
default route does on bilinear inputs. What it does change, with the switch on:

- the non-bilinear rows whose batches the kept cascade still gives up (Eco, Cyclic), where §4
  finds nothing to gain;
- the forced signature engine (`sig_f4` with `SigF4Options::default()`, where `ranked_cascade`
  is off), and any caller who turns `ranked_on_bilinear` off.

## 6. The default, and what remains

**Off.** The equality holds and the laptop read gains wherever the switch acts on a batch with
much to keep. On the default route, though, that is never the case: bilinear takes the ranked
cascade, and on the guard rows it acts on, nothing moves. Turning it on there buys nothing
measurable now, and holding the cascade's rows through the redo is a memory change. That is
cheap on the rows read here, but no ceiling-bound row was read. Both points are for a pinned
read on the bench host to settle:

- a pinned read of the guard set, at 8 and 32 workers, with the switch on, including a 64-bit
  guard and a memory-bound row;
- if the ranked cascade's default ever narrows, the balanced bilinear shapes with
  `--no-ranked-on-bilinear`, where this switch pays.

Two refinements were not built:

- **Phase A for kept targets.** The redo still prereduces every target against the reducer
  block, on the team. Prereducing only the targets reached would need the reached set ahead of
  time, which is the closure the first step foresaw.
- **Starting from the cascade row.** A target redone only by condition 2 above, having applied
  no reduced-again row, could be reduced from its cascade row instead of its phase-A row. The
  vector it reaches is the same. The stored row is not: if the cascade made it monic and the
  redo ends it singular, the unnormalized row would be scaled, and the batch trace would show
  that.

## 7. What was run, and the instrument

- **Tests.** `keep_unreached_tests` (five tests), red first on the missing option and counters,
  then green. The whole lib suite in debug, the optimized `sigf4` tests, the
  `research-promotion-reach` commands of `tools/ci-research.sh`, `m34_matrix`'s new flag test,
  and `scripts/preflight` (the PR body lists them).
- **Timed.** §4 and §5. Not run: a pinned or bench-host read, 16 or 32 workers, BabyBear guard
  rows, a 64-bit guard.
- **The instrument stays.** `research-promotion-reach` (`# Owner: #1918`) leaves when #1918
  closes, and a pinned read remains. Under its feature the engine never keeps a row
  (`PromotionReach::ON`), so its counts still see every row of the redo.
