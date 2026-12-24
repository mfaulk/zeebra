# What a promotion reaches in an abandoned batch, counted (#1918, first step)

**Verdict:** pending. The counts support a build that keeps the rows no promotion reaches: on all 26 batches the parallel cascade gives up on bilinear 5×5, 6×6, 7×7 and 4×12 at BabyBear, none of the 15,905 unreached targets differs from the row the cascade left, and the cascade's outcomes foresee the reached set exactly, with no row escaping and none over-reached. Such a build removes 60.9%, 60.7% and 61.7% of the serial pass's products on the balanced shapes and 9.9% on 4×12. Promotion depth is 1, 1 and 2 on the balanced shapes' largest batch and 13 on 4×12's. Nothing is built.

**Status:** the first step of #1918 done, 2026-12-24. Counts only. No default moved, and the
default build is unchanged: the count is a recorder hook that is zero-sized without its feature.
The instrument stays in the tree for the build (§8).

**Measured at:** `6339228e` (tag `measured/1918-promotion-reach`). Mode: counts only; no timing or
memory figure was taken, and none here is a result. Apple M4 Pro laptop, rustc 1.95.0, the
crate's `release` profile, `--features research-promotion-reach`. The counts are exact and repeat.
Records: [`research/1918-promotion-reach/`](../../research/1918-promotion-reach/README.md).

**Issue:** #1918. Follows [`1224-bilinear-serial-pass-count.md`](1224-bilinear-serial-pass-count.md)
§5, which found the reached share, and [`1649-keep-cascade.md`](1649-keep-cascade.md), whose
argument it applies to a row.

## 1. What is asked

Above one worker a batch goes to the parallel cascade, whose target set is fixed. When design 1
would promote a reducer row (#961) and the promoted row ends as an element, `Engine::claim` gives
the batch up, and `Engine::eliminate`'s loop redoes every row on the calling thread: bilinear's
serial pass. #1224 marked a row of that redo **reached** if it is a promoted row or applies the
final row of a reached row, and argued that every other row ends as the cascade left it. The
issue's three open questions, in its words:

- *Equality is argued, not tested.*
- *Which rows are reached is known only after the redo.* A build has to find them from the
  cascade's outcomes.
- *How many rounds* a redo of the reached rows takes, if they are given back to the cascade with
  the promoted rows as targets.

## 2. Definitions

A batch has its **targets**, in signature order, and the redo adds the **promoted rows** among
them. A row is either. The **pass's products** are the multiply-accumulates of the serial loop
alone, as in #1224; the team's pass against the reducer block before it is not counted.

**The cascade's side**, all of it known when the batch is given up:

- Each target's **cascade row**: the outcome the cascade published, in field form.
- Which earlier targets the cascade **applied** to each target. The cascade does not record
  this. The count gets it by reducing every target again on one thread against the admissible
  reducers and the cascade's own elements; the rows that replay makes are compared with the
  cascade's, and a difference is a *replay mismatch*.
- The **foreseen promoted rows**: the walk of `Engine::reduce_promoted` (#1649), carried on past
  the first promoted row that ends as an element. It goes through the targets in signature
  order, takes each cascade element as it stands, promotes by the engine's own test, and reduces
  each promoted row against the admissible reducers, the cascade's elements of smaller signature
  and the promoted elements before it. Up to the first promoted element this is design 1. Past
  it the cascade's rows are not known to be design 1's, so a foreseen row may end elsewhere than
  the redo's.

**The redo's side**, from hooks in the loop: each row's end, its lead, its products in the pass,
which rows' final rows it applied, and for a promoted row its **trigger**, the row whose element
promoted it.

From the two:

- **Reached** (#1224): a promoted row, or a row that applies the final row of a reached row.
- **Foreseen**: a target whose cascade row has a nonzero in the lead column of a foreseen
  promoted element of smaller signature, or to which the cascade applied a foreseen target.
  Nothing of the redo enters. A reached target that is not foreseen **escapes**; a foreseen
  target that is not reached is **over-reach**.
- **Changed**: a target whose redo row is not its cascade row, compared entry for entry, kind
  included. The premise is that no unreached target is changed.
- **Frontier**: the targets a redo in signature order has to reduce again, each known when its
  turn comes: its cascade row has a nonzero in the lead column of a *new* element of smaller
  signature (a promoted row's, or a changed target's), or the cascade applied to it a target
  that has since changed. A changed target outside the frontier is a *frontier miss*.
- **Wave**, and a batch's **promotion depth**, its greatest wave. The cascade is round 0. An
  unreached row has wave 0. A reached target has the greatest wave among the rows it applies. A
  promoted row has that, or one more than its trigger's wave, whichever is greater: it is not a
  row at all until its trigger's final row is known. So the depth is the fewest rounds after the
  cascade in which a build that learns of promotions from final rows can finish the batch, and a
  lower bound for one that gives the reached rows back to a cascade.

**Why the frontier is enough.** A row's final row is its own row less the one combination of its
pivots that leaves it zero in every pivot's lead column; pivots have distinct leads, so the
combination is unique. A target outside the frontier applied, in the cascade, only pivots that
the redo leaves as they were, and its cascade row is zero in the lead of every pivot the redo
adds for it. The same combination therefore serves, and the row is the cascade's. This is #1649's
argument for a row. The count tests it: frontier misses.

The counting is `zeebra::grobner::sigf4::promotion_reach`, on plain indices, with seven unit
tests on small inputs; the engine fills it through `recorder::PromotionReach`.

## 3. The reached set, foreseen and shown

`bilinear-KxL-s1@babybear` (#1034's census rows: `K + L` planted affine bilinear quadrics, full
support, seed 1), the default graded route at 8 workers, as #1224 ran them. The dispatcher takes
the signature engine and the parallel cascade on all four.

| | 5×5 | 6×6 | 7×7 | 4×12 |
|---|--:|--:|--:|--:|
| Batches given up, of all | 4 of 10 | 5 of 12 | 6 of 14 | 11 of 15 |
| Rows (promoted) | 633 (67) | 2,465 (230) | 9,802 (787) | 11,846 (1,934) |
| Pass products | 7,524,805 | 413,974,702 | 25,247,359,929 | 18,166,051,491 |
| Reached rows, as the redo shows | 218 | 767 | 2,741 | 5,115 |
| Foreseen rows, from the cascade's outcomes | 218 | 767 | 2,741 | 5,115 |
| **Foreseen ⊇ reached** | **yes** | **yes** | **yes** | **yes** |
| Reached targets that escape | 0 | 0 | 0 | 0 |
| Foreseen targets not reached | 0 | 0 | 0 | 0 |
| Share of the pass in reached rows | 39.1% | 39.3% | 38.3% | 90.1% |
| Share in foreseen rows | 39.1% | 39.3% | 38.3% | 90.1% |
| **Share a build keeps** | **60.9%** | **60.7%** | **61.7%** | **9.9%** |
| Share before the first promoted element | 5.9% | 5.9% | 6.4% | 6.6% |

The row and reached counts are #1224's, batch for batch. Its shares (41.5%, 39.5%, 38.3%, 90.4%)
weighted each batch by its loop clock; these are of products, and no clock was read.

**The foreseen set is the reached set, row for row, on every one of the 26 batches.** It is so
although the foreseen promoted rows are not all right. They are as many as the redo's in every
batch, but in 12 of the 26 some end elsewhere than the redo's: on 4×12's degree-6 batch 871 of
1,249 end as the redo's do and 378 do not. No target escapes for it.

In 21 of the 26 batches the reached targets are simply every target after the first promoted
element, and #1649's argument needs no closure there: the rows before that element are kept. The
five others are the largest batch of each row and 4×12's degree-8 batch, which hold 89%, 92%,
94% and 80% of the four passes. In them a promotion reaches fewer targets than come after it: 86
of 321 on 5×5's degree-7 batch, 318 of 1,178 on 6×6's degree-8 batch, 1,184 of 4,383 on 7×7's
degree-9 batch, and 1,932 of 3,007 and 117 of 169 on 4×12's degree-6 and degree-8 batches. The
last row of the table is what keeping only the rows before the first promoted element gives: a
tenth of the closure's share on the balanced shapes and two thirds of it on 4×12.

## 4. Whether an unreached row ends as the cascade left it

| | 5×5 | 6×6 | 7×7 | 4×12 |
|---|--:|--:|--:|--:|
| Targets | 566 | 2,235 | 9,015 | 9,912 |
| Unreached targets | 415 | 1,698 | 7,061 | 6,731 |
| **of them, differing from the cascade's row** | **0** | **0** | **0** | **0** |
| Reached targets | 151 | 537 | 1,954 | 3,181 |
| of them, differing | 86 | 303 | 1,202 | 2,278 |
| Share of the pass in changed targets and promoted rows | 21.4% | 20.2% | 20.9% | 85.1% |
| Frontier targets | 151 | 537 | 1,954 | 3,181 |
| Changed targets outside the frontier | 0 | 0 | 0 | 0 |
| Replay mismatches | 0 | 0 | 0 | 0 |

**The premise holds: 0 of 15,905 unreached targets differ.** The comparison is of whole rows,
with the kind.

Two more things the comparison shows:

- **A reached row is not always a changed row.** In the largest batch of each balanced shape
  24% to 36% of the reached targets change (21 of 86, 84 of 318, 432 of 1,184), and on 4×12's
  later batches as few as 10 of 401. A likely reason, which the count does not test: a promoted
  row is a reducer row that a later target could already use at its old lead, so promoting it
  adds nothing to the space that target is reduced by, and the target changes only when the
  leads do. The changed targets and the promoted rows hold about a fifth of the pass on the
  balanced shapes. That is a floor for any build, not a rule one could apply: which reached
  rows change is known after they are reduced.
- **The frontier is the reached set in every batch**, by count and by products. It is found row
  by row with nothing foreseen, and it missed no changed target.

## 5. Promotion depth

| | 5×5 | 6×6 | 7×7 | 4×12 |
|---|---|---|---|---|
| Batches by depth | 1, 3, 4, 8 | 1, 5, 7, 7, 10 | 2, 4, 7, 10, 12, 14 | 1 (four), 2 (three), 3, 6, 9, 13 |
| Largest batch: degree, share of the pass | 7, 89.3% | 8, 92.2% | 9, 93.7% | 6, 73.7% |
| Its rows (promoted) | 367 (22) | 1,398 (84) | 5,357 (324) | 4,464 (1,249) |
| **Its depth** | **1** | **1** | **2** | **13** |
| Its promoted rows by trigger: unreached target / reached target / promoted row | 22 / 0 / 0 | 84 / 0 / 0 | 294 / 0 / 30 | 233 / 910 / 106 |
| Pass products in batches of depth 1 / 2 / more | 89.3% / 0.0% / 10.7% | 92.2% / 0.0% / 7.8% | 0.0% / 93.7% / 6.3% | 10.8% / 13.2% / 76.0% |

**On the balanced shapes the batch that holds the pass is shallow.** On 5×5 and 6×6 every
promoted row of it is triggered by a target no promotion reaches, so every promotion is visible
in the cascade's outcomes and one more round finishes the batch. On 7×7 30 of the 324 promoted
rows are triggered by promoted rows, and all 1,184 reached targets wait for that second wave.
The deep batches there are the small low-degree ones: depth 14 at degree 3 on 7×7, with 21
promoted rows.

**4×12's degree-6 batch is deep and wide.** Its 1,249 promoted rows come in 13 waves, and only
233 are triggered by a row the cascade got right; 910 are triggered by reached targets. Its
waves, as shares of that batch's products:

| Wave | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Promoted rows | 53 | 213 | 39 | 28 | 246 | 28 | 246 | 28 | 212 | 28 | 92 | 28 | 8 |
| Reached targets | 14 | 2 | 300 | 0 | 296 | 0 | 236 | 0 | 174 | 0 | 182 | 0 | 728 |
| Share of the batch | 0.5% | 2.9% | 2.6% | 0.6% | 9.9% | 1.0% | 14.5% | 1.4% | 15.5% | 1.7% | 11.7% | 2.0% | 31.1% |

Every batch and every wave is in
[`tables.md`](../../research/1918-promotion-reach/tables.md).

## 6. Worker count and repeatability

The counts do not depend on the worker count. On 5×5 and 6×6 the batch records at 2, 4 and 8
workers are equal field for field but for the team, and on 7×7 and 4×12 those at 4 and 8 are.
The cascade's rows are design 1's without promotions whatever the team, and the redo is one
thread's. Each row's 8-worker run was also taken once from the tree before its last lint change, a
type alias in the instrument, and printed the same bytes.

## 7. What this says about the issue's questions

- **Equality** is tested and holds: no unreached target differs, on 26 batches.
- **Which rows are reached is known before the redo**, on these rows exactly. It takes two
  things the engine does not have today. The cascade must say which earlier targets each target
  applied, one index per application of a batch row. And `reduce_promoted`'s walk must go on past
  the first promoted element, whose cost this count did not take. The foreseen set is not proved
  to contain the reached set: a changed target's new lead, and a promoted row foreseen with the
  wrong lead, seed nothing in it. Neither mattered on any batch here, 378 wrongly foreseen rows
  in one batch included. The frontier has the argument of §2 behind it and needs no foresight,
  so a redo in signature order can apply it as it goes and treat the foreseen set as a plan, not
  as a proof.
- **Rounds.** One or two for the batch that holds the pass on the balanced shapes, 13 for 4×12's.

So there are two builds, and the counts speak to each:

1. **Keep the unreached rows and redo the reached ones on the calling thread**, by the frontier
   rule. Depth does not enter. It removes the kept share of the pass's products: 60.9%, 60.7%
   and 61.7% on the balanced shapes, 9.9% on 4×12. The pass is 30% of the 8-worker call on 7×7
   and 42% of the 32-worker call on 4×12 (#1224's note §1, `m42-t-team-idle-count.md` §2), so if
   products turn into seconds at one rate this is near a fifth of the first call and a
   twentieth of the second.
2. **Give the reached rows back to the cascade with the promoted rows as targets.** On the
   balanced shapes the batch with 89–94% of the pass needs one or two rounds and has 37–39% of
   its products in reached rows, so this is worth a design there. On 4×12 it needs at least 13
   rounds on the batch with 74% of the pass, where 95% of the products are reached anyway.

Neither moves bilinear 4×12, as the issue said. The ranked cascade (#2156,
[`2156-ranked-cascade.md`](2156-ranked-cascade.md)) admits promoted rows into the cascade and
gives no batch up; it is opt-in and waits on a pinned guard read
([`2242-ranked-phase-a.md`](2242-ranked-phase-a.md)). Where it is on, there is no abandoned batch
for either build to act on. A build here is for the default path as long as that switch is off.

## 8. What was run, what was not, and the instrument

- **Run.** `signature_promotion_reach <KxL> --workers W` at `6339228e`: 5×5 and 6×6 at 2, 4 and 8
  workers, 7×7 and 4×12 at 4 and 8. The seven unit tests of the counting, and the example's test,
  which runs bilinear 4×4 at two workers and holds the identities above on each batch. Whether
  the tests were written before the code: together with it, not first.
- **Not counted.** Other seeds and fields, bilinear 8×8, and Eco, whose batches #1649 keeps or
  gives up ([`1637-eco-abandoned.md`](1637-eco-abandoned.md)). The products of the walk that
  foresees. The redo's pass against the reducer block, which a build could also skip for a kept
  row. Seconds of any kind.
- **What came back from #1224's instrument** (`sigf4::pass_count` on the tag
  `measured/1224-serial-pass-count`): its definition of reached and where its hooks sat in
  `Engine::eliminate`'s loop (a row's start, an application of an earlier row, a promotion, a
  row's end). The bidegree classes, the groups and the environment switch did not: the hooks are
  now a `recorder` trait, and the engine body has no `cfg`.
- **The instrument stays.** `research-promotion-reach` names #1918 as its owner in `Cargo.toml`,
  and the issue is open for the build. It replays each abandoned batch's cascade on one thread
  and holds its rows, so it is off in every timed binary.
