# M43 — The Parallel Frontier: What Runs on One Thread at 32 Workers, and the Frontier Against the Comparands

**Status:** reported 2026-12-15 (§13), scored *remainder halved* and *level at 32*: L's lane,
K's team for the pair loop and R's `sparse_cubic_linear` adopted; at 32 workers Zeebra is 1.00
and 0.93 of grobx on planted MQ-20 (from 1.67 and 3.57); *workers pay at 32* missed on bilinear
4×12 alone (0.73); the frontier tiers and 56 workers missed. Accepted 2026-12-12 with the
default in each of §11's decisions.
**Tracking issue:** #1912.
**Predecessor:** M42 — Solving at Scale
([`MILESTONE-SOLVING-AT-SCALE.md`](MILESTONE-SOLVING-AT-SCALE.md); tracker #1808, report §13):
scored *rules*; *workers pay at 32* and *frontier moved* missed.
**Planning base:** `main` at `5ea457bc` (2026-12-12), release 0.8.0. Z0 is frozen by package A.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`) and msolve 0.11.0,
M42's pins, unchanged.
**Measured at:** `73c40399` beside `610eb940` (M42 §13: the panel, P and the frontier table),
`d3a2bfdb` (the pair loop's team, [`m42-t-team-idle-count.md`](research/m42-t-team-idle-count.md)),
`6f22e1e7` (the small-field read and the serial remainder,
[`1787-small-field-gap.md`](research/1787-small-field-gap.md) §8; #1898) and `28f72318` (the AIR
chain's routes, [`1855-grobx-air-chain.md`](research/1855-grobx-air-chain.md)), all built with
`--release`. This plan measures nothing: every figure is quoted from the note, issue or report
named beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M43`.

**Focus.** M42 fixed the rules and found that workers stop paying before the machine runs out.
On planted MQ-20 the part of the call outside symbolic preprocessing, elimination and
interreduction is 5.7 s at 32 workers where grobx's is 1.1 s, and it is most of the gap. One
thread of bookkeeping holds 29–46% of the 32-worker call on three rows. Bilinear takes 0.79 of
its 8-worker time at 32. Conversion at quotient dimension 16,807 does not gain past 16 workers.
And the frontier is still mostly unread: eleven of seventeen ladders end on a rung nobody has
attempted, and no comparand has run a rung under the selected tier, so no frontier row says who
gets further. M43 takes the one-thread terms off the 32-worker call and then runs the frontier
with grobx and msolve on the same rungs.

## 1. Objective

Make 32 workers pay on every workstation row, and publish a frontier per family in which each
rung carries Zeebra's outcome beside each comparand's.

| Score | Zeebra arm | Comparand arm |
|---|---|---|
| S32: the 32-worker call over the 8-worker call | the default route on every workstation row | reported beside it: grobx's and msolve's own 32 ÷ 8 |
| W at equal counts | the dispatcher at 1, 8, 16 and 32 workers | grobx `exact_reduction` at the same count; msolve reported |
| Frontier | the largest rung completed inside the selected tier, per family | the same rung under the same tier, each comparand that accepts the row |
| P (held) | M42's definition and rows | M42's frozen baseline |
| C (reported) | order conversion at 8, 16 and 32 workers | as M42 |
| Above 32 (reported) | one 56-worker read of the panel, if package X qualifies it | none |
| M42's panel, M40's guard rows (guards) | M42's definitions | M42's |

M42's definitions carry over: the two outputs and two clocks (`T-GB`, `T-PT1`), a workstation
row, guarantee matched to guarantee, medians with a paired bootstrap, `--release` on both sides
of every ratio (#1459).

**Two changes to the scores.**

- **Scaling is scored at equal counts.** M41 and M42 read W fastest against fastest, which
  grobx's slowdown past 16 threads flatters. S32 and W at 32 against 32 are the scores here;
  fastest against fastest is published beside them.
- **A frontier rung is a pair of outcomes.** M42's selected-tier column has no comparand
  (M42 §13.7). A rung counts toward a tier of §7 only when each comparand's outcome on it is
  recorded: completed, a typed stop, or refused.

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| The serial remainder on planted MQ | MQ-20 at GF(31) with the small lane forced: the remainder is 8.1 s at one worker and 5.7 s at 32, 57% of the 10.1 s call; grobx's is 1.1 s. It is 4.7 s of the 5.6 s gap at 32 workers. At 2³¹ − 1 elimination falls from 94% of the call to 52% | #1898; `1787-small-field-gap.md` §8 |
| Equal counts on planted MQ-20 | At 2³¹ − 1: 1.31 of grobx at one worker, 1.84 at 8, 1.62 at 32. At GF(31) with the lane: 1.54, 2.19, 1.96 | `1787-small-field-gap.md` §8 |
| Bookkeeping on one thread | 31% of the 32-worker call on bilinear 4×12 at BabyBear, 29% on planted MQ-20 at GF(31), 46% at 2³¹ − 1 | `m42-t-team-idle-count.md` §2 |
| The pair loop's team | `SignatureTuning::pairs_team`, off: 1.33× on bilinear, 1.15× and 1.09× on the two MQ-20 rows at 32 workers, 1.00–1.01× on three rows with small bookkeeping. Guards not read; the marks and the exact rejection split merged after (#1879) | M42 §13.2; #1874 |
| Bilinear | 32 ÷ 8 is 0.79; a serial pass is 42% of the call and bookkeeping 31%; msolve leads by 1.56 | M42 §13.8; #1224 |
| Five other workstation rows | 32 workers take 0.30–0.50 of the 8-worker time | M42 §13.4 |
| Conversion at D = 16,807 | 210 s of the 326 s call at 32 workers, flat from 16 to 32; the scalar sequence is 135 s on a team of 16. `dependence_workers` is built and off | M42 §13.3; #1845 |
| Dense conversion | The operation-count routing rule became the default after M42's report (#1835). The border ceiling is opt-in: Katsura-14 completes in the discovery tier with it, at 6.24× of its operators against a 6× gate | M42 §13.6; #1778 |
| The small lane | Off by default at GF(31) and GF(32003). Forced, the one-worker ratio to grobx goes from 6.96 to 1.54 on planted MQ-20 and from 5.97 to 1.27 on MinRank q = 8, and MinRank is 0.63 of grobx at 32 workers. The interreduction lane (#1840) was not on in that read | `1787-small-field-gap.md` §8; #1843 |
| The frontier | Two families moved a rung under the selected tier (bilinear 8×8 at BabyBear, MinRank d=3 q=9). Two attempts ran to the 4-hour wall and returned no stage split. Eleven ladders end on an unattempted rung | M42 §13.7; #1764 |
| The frontier's two stops | Poseidon2 R_P = 4 at Goldilocks held 76–78 GiB on one thread from the 33rd minute, read before the routing rule existed. The AIR chain at height 2 reached 135.1 GiB on the signature route | M42 §13.7 |
| The AIR chain's route | The dispatcher sends both rows to the signature engine, which does not finish. Conventional F4 returns a verified point in 8.6 s at height 1 and 37.8 s at height 2 (development reads). `sparse_cubic` picks that route from two workers and is off. grobx's basis is 17 and 38 times faster | `1855-grobx-air-chain.md`; #1895, #1878 |
| Above 32 workers | No clean arm: the reservation's park thread flags every 64-worker attempt | #1762, #1795 |

**The machine** is M41's: Threadripper PRO 5995WX, 64 cores, eight CCDs, one NUMA node, 502 GB.

## 3. Central bets

- **B1, the remainder is serial by omission.** Pair generation, the criteria, matrix
  construction and the basis update were never put on the team because at 8 workers they were
  small. grobx does the same work in a fifth of the time. The bet is that two named terms hold
  most of it and that each has a team form that returns the same basis.
- **B2, the built teams pay once their guards are read.** The pair loop's team and the
  dependence team exist behind switches. The bet is that each is a default flip with a pinned
  read, as M42 §13.11 says.
- **B3, bilinear's serial pass is structure the engine does not use.** The bet is that a
  multidegree split of the batch (#1224) either removes the pass or makes it a per-block job,
  and that the count shows which before anything is built.
- **B4, small fields become scaling rows once the lane is on.** The lane is built and held out
  on one Noon read. The bet is that #1843's reuse rule admits it by default with no guard row
  lost, and that what is left on planted MQ is B1's remainder.
- **B5, the frontier is where Zeebra's scaling shows.** grobx is slower at 32 threads than at 8
  or 16 on every M41 row. The bet is that on at least two families Zeebra completes a rung
  inside the tier that a comparand does not, or completes it sooner.
- **B6, the frontier's stops are routes, not engines.** Both M42 stops were read on a route the
  dispatcher no longer takes or should not take. The bet is that three off-by-default rules
  move those ladders before any kernel does.

**Not a bet:** a basis-speed gain on sparse structured systems (grobx's 17–38× on the AIR chain
gets an attribution in package C and no build); a byte-wide lane (#1792, a laptop complement);
dense MQ at one worker; a probabilistic route; NUMA placement; a scored figure above 32 workers.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| 0 | #1907; #1696 | Prerequisites. A stage split of the signature call's remainder in the reply (pairs, criteria, matrix build, row extraction, basis update), so #1898's attribution needs no research feature. A stage heartbeat written as an attempt runs, so an attempt killed at the wall leaves a split. Comparand arms that run under the selected tier with typed stops | — | smoke only |
| A | #1908 | Freeze Z0. The panel at 1, 8, 16 and 32 workers with the new split, each comparand at the same counts. Proposes final values for §7's provisional bars. Declares the frontier's rung list and order from §11.6 | 0 | yes |
| L | #1843; #1840 | The small lane by default at GF(31) and GF(32003) under the reuse rule, and the interreduction lane's bench-host read. Read first, because it changes what N measures at GF(31) | A | the pinned read |
| N | #1898 | The serial remainder. Attribute it at 1, 8 and 32 workers on planted MQ-20 at GF(31) and 2³¹ − 1, say which terms are serial by nature, then one build on each term that meets the go rule, largest first, at most two | 0, L | yes |
| K | #1874 | The pair loop's team by default: the guards against Z0, the row under the 1.10× bar read again after #1879, then the flip | A | the pinned read |
| M | #1224; #1034 | Bilinear's serial pass. Count what the pass does per batch and what a multidegree split would leave of it; one build if the count supports it | A | the pinned read |
| V | #1845; #1778 | Conversion's teams. The pinned read of `dependence_workers` on every conversion row, a team that outlives a reduction, and the border ceiling's last read | A | the pinned read |
| R | #1878, #1895; #1850, #1858 | The routes the frontier needs. Adoption reads of `sparse_cubic` and of the two rules for Kipnis–Shamir MinRank and sparse overdetermined bilinear inputs, under M42's regret rule | A | the pinned read |
| C | #1909; #1895 | Attribution only: where grobx's 17× and 38× on the AIR chain's basis come from (work, throughput or route). A note and a go or no-go for the next plan | R | a short read |
| X | #1795; #1762 | A 56-worker arm on seven CCDs. Qualify it; read the panel once at 56 at integration | — | yes |
| F | #1910; #1764, #1443–#1451 | The frontier campaign. Every ladder's next rung under the selected tier at the final routes, then each comparand on the same rung. Appends both columns to the frontier table | L, K, R adopted or rejected; 0's arms | yes |
| I | #1911 | Integrate, confirm on the held-out rows, write §13, prepare the release | all | yes |

**Counts first.** N, M and C each begin with a count that decides whether a build is entered.
K, V, L and R are adoption reads of code that is already merged behind a switch.

**In flight at this plan.** #1895 is claimed. Its work stands; its adoption read is R's and is
taken against package A's baseline.

**Laptop track (`laptop-dev`).** Every package but A, F and I has a stage that needs no bench
hour. Timings taken there are development figures and are labelled so.

| Package | On the laptop | On the bench host |
|---|---|---|
| 0 | The remainder's stage split, the heartbeat, the comparand tier arms, their tests | A smoke on one row |
| L | #1843's rule on the equality corpus and the Noon rows at small rungs; digest equality | The pinned read at 1, 8 and 32 |
| N | The attribution at 1 and 8 workers on MQ-16 and -18; each build behind its switch; digest equality on the equality corpus | The attribution at 32 on MQ-20; the pinned read |
| K | #1874's remaining compaction on the calling thread; the guards at small rungs | The guards against Z0; the pinned read |
| M | The per-batch count on bilinear 5×5 to 7×7; the prototype behind its switch (#1224) | Bilinear 4×12 and 8×8 |
| V | A team that outlives a reduction; equality of the lex basis at D ≤ 2,048 | Rows at D ≥ 4,096 |
| R | The forced-route counts at small rungs; the rules' conditions; digest equality | The regret read on panel and frontier rows |
| C | The work counts of both engines on height 1 | The throughput read |
| X | The arm's manifest and its flagging test | The qualification |
| A, F, I | Nothing | All of it |

**Laptop complements**, labelled `laptop-dev`, counted toward no score:

| Issue | What | Why it is here |
|---|---|---|
| #1443, #1444, #1445, #1446, #1447, #1448 | Inputs, controls and task contracts for the dense MQ, Katsura, Eco, Noonburg, Cyclic and Reimer ladders | Package F runs only a rung whose input and contract are already verified |
| #1449, #1450, #1451 | Bilinear to 8+8 with an unbalanced control; planted MQ at GF(31) past 20 variables; generalized MinRank fixtures | The same, for the three families nearest the frontier |
| #1788, #1789 | A scored small-field panel; a planted MinRank generator in three modellings | L makes these rows competitive; they need a declared panel before the next plan can score them |
| #1792 | A byte-wide elimination lane for primes under 256 | The 1.5× kernel gap left at one worker once the lane is on |
| #1228 | Checkpoint and resume for long computations | A four-hour attempt that dies at the wall loses everything today |
| #1538, #1496 | Stop once the minimal leads are pairwise coprime; the sketch zero test at 16 workers | Each removes one-thread work from the signature call |
| #1040 | Reprofile the retained parallel symbolic code | The symbolic stage does not fall past 8 workers (M41 §13.5) |
| #1189 | An AO-field panel against grobx | The permutation rows the frontier adds need a panel to stand in |

**Writers are sequential** where they share a function: the signature route's pair loop and
basis update, K and then N; the dispatcher, R only; the lane's admission, L only; the classical
walk, V only. M works in its own module until its adoption. Each package comments its files on
the tracker before it starts.

**Outside the milestone:** a scored read above 32 workers; a basis-speed build for sparse
structured systems; small-field kernels beyond the lane's default; the probabilistic quadrants;
lex route selection (#1188); a second conversion algorithm.

## 5. Panel

- **Scaling rows, scored for S32 and W:** M42's six workstation rows (dense MQ, planted MQ-20
  at 2³¹ − 1 and GF(31), bilinear 4×12, MinRank d=3 q=8, Poseidon2), and the two rungs that
  completed under the selected tier at M42 if they fit a session: bilinear 8×8 at BabyBear and
  MinRank d=3 q=9. Package A declares which are development and which confirmation.
- **Frontier ladders:** the seventeen of M42 §13.7 and the two with a new next rung (bilinear
  9×9, MinRank d=3 q=10). A ladder whose complement did not verify the next rung's input is
  not entered and is reported so.
- **`T-PT1` rows, held for P:** M42's, against its frozen baseline. A seed with no base-field
  point is not a P row (M42 §5, #1827).
- **Conversion rows, reported for C:** Katsura-13 to -15 at 2⁶⁴ − 353 and Feistel-MiMC 9
  rounds, as M42 read them, and the D = 16,807 point row.
- **Guards:** M42's panel at one worker and M40's 24 guard rows.
- **Worker counts:** 1, 8, 16 and 32, each on whole CCDs with SMT siblings idle. The 56-worker
  arm takes seven CCDs and runs in a declared window only.
- **Tier.** The campaign manifest's, unchanged: discovery is 30 minutes and 64 GiB, a selected
  attempt 4 hours and 256 GiB, with M41 §5's promotion rule. A comparand's attempt has the same
  limits and the worker count at which that comparand was fastest on the rung below.

## 6. Gates (pre-declared)

M42 §6 carries over: the guards against Z0 (1.02×), the memory gate (1.10× of Z0's peak, and no
completed rung stops), the frontier rule, the speed-claim rule (nine clean pairs on a held-out
row), the regret rule, conversion equality, and "a failed go rule is a reject". New here:

- **L's adoption.** #1843's rule on by default: no M40 guard row and no Noon row slower than
  1.02× of Z0, every digest unchanged, and the one-worker call on planted MQ-20 at GF(31) and
  MinRank q = 8 at most 0.30 of Z0's.
- **N's go rule.** A named term holds at least 10% of the 32-worker call on planted MQ-20 at
  both fields and is not serial by nature. **Adoption:** at least 1.10× on the 32-worker call
  on both rows, no row slower than 1.02× at one worker, inside the memory gate, every digest
  unchanged.
- **K's adoption.** M42 T's, read in full: at least 1.10× at 32 workers on the rows whose
  bookkeeping is 20% or more, the guards against Z0, and the memory gate.
- **M's go rule.** The count puts at least 20% of bilinear's 32-worker call in work a
  multidegree split removes or divides among blocks. **Adoption:** at least 1.10× at 32 workers
  on bilinear 4×12 and 8×8, the same basis, and no non-bilinear row changes route.
- **V's adoption.** Conversion at D = 16,807 at 32 workers takes at most 0.75 of its 16-worker
  time, the lex basis is the default route's, and no conversion row is slower than 1.02× of Z0.
- **R's adoption.** M42's regret rule on every panel row and every frontier row a rule fires
  on, at 1, 8, 16 and 32 workers.
- **X's qualification.** Three attempts of one panel row at 56 workers, none flagged, with the
  spread of the 32-worker cell or less.
- **The comparand rule (F).** A comparand runs the rung Zeebra attempted, under the same tier,
  whether Zeebra completed it or not. Its outcome is completed, timeout, memory, refused or
  error, and a refusal names the limit. Guarantee is matched to guarantee.
- **A frontier row is a completion claim.** Attempts are single and labelled so. A time ratio
  from one enters no speed claim.
- **Z0 is frozen before L, K, V, R, N or M changes a default.**

## 7. Success tiers

- **Research delivered:** 0, A and I complete; every package has an adopt, defer or reject;
  the frontier table has a comparand column.
- **Lane on:** L adopted.
- **Remainder halved:** on planted MQ-20 at both fields the remainder at 32 workers is at most
  half of Z0's.
- **Workers pay at 32:** M41's bar, 0.60 of the 8-worker time on every workstation row,
  bilinear included.
- **Level at 32:** at 32 workers against 32, at most 1.25 of grobx on both planted MQ-20 rows
  and no panel row worse than at Z0.
- **Frontier moved:** three families complete a rung above M42's table, each with every
  comparand's outcome on that rung.
- **Every ladder attempted:** no ladder ends on a rung classed *held* or *selected*.
- **Frontier led:** on two families Zeebra completes, inside the tier, a rung that neither
  comparand completes inside it.
- **A clean read above 32:** stretch; the panel at 56 workers with no attempt flagged.
- **Katsura-15 converts:** stretch, under the selected tier.

The 0.30, 0.75 and 1.25 bars have no measurement behind them and are accepted provisionally:
package A proposes final values from Z0 once, before any build is entered (§11.5).

## 8. Budget and stopping

64 bench-session hours, none whole-box: 0 1, A 6, L 3, N 5, K 2, M 4, V 4, R 3, C 1, X 3,
F 24 (Zeebra's attempts 14, the comparands' 10), I 6, reserve 2. M42 spent about 28.5 of 40.
A selected attempt is capped at its tier and counts whether it completes or not. Package F
orders rungs by the headroom of the rung below, stops entering Zeebra attempts at 14 hours, and
records the rungs it did not reach. Three repetitions a confirmation cell.

A go rule that fails returns its hours. One initial experiment and one corrective iteration per
package. Insufficient evidence at the cap is *defer*. Every build is `--release` and finishes
inside ten minutes (#1462). A job that is submitted is watched until it runs.

## 9. Order

```
0 (laptop) ──► A ─┬─► L ──► N (attribute ─► build? ─► pinned) ───────────┐
                  ├─► K (guards ─► flip) ──► N's second term ────────────┤
                  ├─► M (count ─► build? ─► pinned) ─────────────────────┼─► F ──► I
                  ├─► V (pinned ─► flip) ────────────────────────────────┤
                  ├─► R (regret read ─► flip) ──► C (attribution) ───────┤
                  └─► X (qualify) ───────────────────────────────────────┘
```

0, the ladder complements and the laptop stages of L, N, K, M, V and R start now. A's baseline
comes before any of them changes a default. L lands before N's attribution at GF(31), and K
before N builds on the pair loop. F starts when L, K and R each have a verdict, so that every
rung is read on the final routes, and does not wait for N or M.

## 10. Risks

- **The remainder may be serial by nature.** Signature order constrains what the pair loop and
  the basis update may do out of turn. Then N ends as an attribution, and *remainder halved*
  and *level at 32* are missed with the reason named.
- **N and K write the same loop.** K's flip goes first; N's first build is chosen from the
  terms K does not touch.
- **The lane changes Z0 under N.** If L is rejected, N is read with the lane forced on both
  sides and says so.
- **The frontier is hours, not engineering.** Twenty-four hours hold about six attempts if
  each runs to the wall. The order by headroom and the 14-hour stop are the protection; the
  tier *every ladder attempted* is the first to go.
- **A comparand may refuse a rung.** grobx's driver refused the AIR chain until #1855; msolve's
  acceptance of 64-bit rows is per row. A refusal is an outcome and is recorded with its limit.
- **A lead on the frontier is one attempt.** It is a completion claim. A speed claim on the
  same rung needs the speed-claim rule and its hours, which this plan does not allot.
- **The frontier rule may end the permutation ladders early.** A rung at or past a published
  attack is not run here.
- **Seven CCDs leave one for everyone else.** X's window is declared and announced; if no
  window can be had, X is deferred and nothing else moves.
- **Bilinear may need both M and K.** The serial pass is 42% and bookkeeping 31%; neither alone
  reaches 0.60. The tier is read after both.

## 11. Owner decisions (2026-12-12)

The owner chose the focus and accepted the plan with the default in each of the others. Each
alternative named is the one not taken.

1. **Focus: the serial remainder at 32 workers, scored on the frontier against the
   comparands.** The alternative was basis speed on sparse structured systems
   (#1895, #1878), which enters as package C's attribution only.
2. **The small lane's default is a package of this milestone** (L), because it turns planted
   MQ at GF(31) into the row N works on. The alternative keeps small fields a complement, as
   M42 §11.7 did.
3. **Every scored read stops at 32 workers.** 56 workers are read once at integration if X
   qualifies, in a declared window. The alternative scores 56 and settles #1762 first.
4. **Comparands run under the selected tier**, at up to four hours an attempt. The alternative
   runs them in the discovery tier only and reports a longer Zeebra attempt as a completion
   with no pair.
5. **The bars of §7 are provisional** until package A proposes final values from Z0.
6. **Which rungs F attempts first.** Default, in this order, each subject to the promotion and
   frontier rules: Poseidon2 R_P = 4 at Goldilocks on the current route; the AIR chain at
   heights 2 and 3 on R's route; planted MQ-22 at 2³¹ − 1 and MQ-24 at GF(31); MinRank d=3
   q = 10 and d=2 q = 11 at GF(32003); bilinear 9×9 at BabyBear and 8×8 at Goldilocks; dense
   MQ-16 at 2³¹ − 1 and Goldilocks; Feistel-MiMC at 10 rounds.
7. **The budget:** 64 hours, 24 of them on the frontier.
8. **Package C builds nothing.** The alternative gives it one build and takes the hours from F.

## 12. Report

Written by I as §13 of this file, in M42 §13's form, with three additions: the S32 table with
each comparand's own 32 ÷ 8 beside Zeebra's, W at 32 against 32, and a comparand column in the
frontier table.

## 13. Integration report (#1911)

**Three defaults flipped, and on both planted MQ-20 rows Zeebra at 32 workers is now at or
ahead of grobx.** L's small-prime lane, K's team for the pair loop and R's `sparse_cubic_linear`
are on at the final tree. At 32 workers against 32 its call is 1.00 and 0.93 of the grobx cells
package A read at Z0 on planted MQ-20 at 2³¹ − 1 and GF(31) (0.59 and 0.49 paired against
grobx in this session, nine pairs), from 1.67 and 3.57 at Z0. The remainder at 32 workers is
0.18 of Z0's on both rows, and the GF(31) row's call is 0.27 of Z0's at 32 workers and 0.22 at 8.
**Workers pay at 32 is missed a third time, on bilinear 4×12 alone**: 0.73 of its 8-worker time,
from 0.81 at Z0. Every other workstation row is inside 0.60.
**The frontier moved on three ladders with both comparands beside it, and on none did an
engine get further than another.** Planted MQ-22 at 2³¹ − 1, planted MQ-24 at GF(31) and
MinRank d=2 q = 11 are completed by Zeebra, grobx and msolve; Zeebra's two stops (Poseidon2
R_P = 4, bilinear 9×9) are the comparands' stops too. Whether two planted MQ ladders are two
families is the owner's (#2140); this report scores the tier on the reading that they are one.
**Guards, digests and the memory gate hold at F**: 48 of 48 guard cells within 1.02 of Z0, one
digest a row on 32 rows, and L's memory cell 1.006 of Z0 by median on nine pairs (1.117 on the
largest attempt).

### 13.0 Header

- **F, the final tree:** `origin/main` at `6c1e9ad3` (tag `measured/1911-final`), which holds
  the milestone's three default flips: L's small-prime lane (#2059), K's `pairs_team` (#2061)
  and R's `sparse_cubic_linear` (#2078). The scored arm is package A's `zeebra-gb` command line
  (`m34_matrix --task gb --engine adaptive` with the discovery tier's flags and the ceiling
  stated). Built as plan §8 has it: a `git archive` of the commit, an empty target directory,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (SHA-256 `55c3a0ab…`).
- **Z0:** `9b61b171` (tag `measured/1908-z0`), package A's frozen binary (`61f7bcd6…`), not
  rebuilt. Read in the same jobs as F with the arm order rotated.
- **After F:** #2131 (package X's corrective note) merged while this read ran. It changes no
  source file and is in no figure here.
- **Comparands** were run again in this session: grobx 0.202.1 `0ac297af` and msolve 0.11.0,
  M42's pins, through Z0's `comparand_arm`, each on its own clock. Every W ratio of §13.4 is
  paired inside one job, which M42's were not. §13.9 says why the 32-worker grobx cells are
  also read against package A's.
- **Host and mode:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-14
  20:11 UTC onward, through `tools/bench-job` on reserved CCDs 1–4 (CPUs 8–39), whole CCDs, SMT
  siblings idle. At most 32 workers; no whole-box session. **Publication mode** for every job
  but one six-attempt diagnostic; no attempt flagged.
- **Repetitions:** nine pairs on the level rows, the held-out seed and L's memory cell; three
  elsewhere; one at one worker, on Poseidon2's Z0 arm and on the comparand cells that take
  minutes. An interval over three pairs understates the spread.
- **Measured at:** `6c1e9ad3` beside `9b61b171` (§13.3–§13.6). Every other figure is quoted
  from the note named beside it and keeps that note's commit and mode.
- **Evidence:** [`research/1911-integration/`](../research/1911-integration/README.md) and
  [`m43-i-integration.md`](research/m43-i-integration.md), whose §1 was committed before the
  first attempt; every figure of §13.3–§13.6 is in the generated `tables.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** (0, A and I complete; every package has an adopt, defer or reject; the frontier table has a comparand column) | **met** | §13.2; §13.7 |
| **Lane on** (L adopted) | **met** | #2059. One worker at F: 82.3 s and 91.1 s on the lane's two rows (L's gate: 0.218 and 0.210 of Z0, bar 0.25) |
| **Remainder halved** (at most half of Z0's at 32 workers on both planted MQ-20 rows) | **met** | 0.181 [0.178, 0.182] at 2³¹ − 1 and 0.179 [0.175, 0.183] at GF(31), three pairs: 1.12 s and 1.10 s against 6.18 s (§13.6) |
| **Workers pay at 32** (0.60 of the 8-worker time on every workstation row) | **missed, on bilinear 4×12 alone** | bilinear 4×12 0.732 [0.728, 0.732] (Z0 0.807); the other six rows 0.325–0.508 (§13.3) |
| **Level at 32** (at most 1.25 of grobx at 32 against 32 on both planted MQ-20 rows; no panel row worse than at Z0) | **met**, on both of A1's readings | Paired, nine pairs: 0.592 [0.577, 0.632] and 0.491 [0.483, 0.526]; against package A's grobx cells (amendment A1, the less favourable reading): 1.00 and 0.93. Held-out seed 0.497. F ÷ Z0 at 32 workers: 0.270–0.995 on six rows, 1.014 (one pair) on Poseidon2 (§13.4) |
| **Frontier moved** (three families a rung above M42's table, each with every comparand's outcome) | **missed on the conservative reading: two families**; met if each family-field ladder is a family (#2140) | Planted MQ at 2³¹ − 1 (22) and at GF(31) (24), MinRank d=2 q = 11: Zeebra, grobx and msolve complete each (§13.7) |
| **Every ladder attempted** (no ladder ends on a rung classed *held* or *selected*) | **missed** | Six ladders end on a rung nobody attempted (§13.7) |
| **Frontier led** (on two families Zeebra completes a rung neither comparand completes) | **missed** | No rung separates the engines on the seven with a comparand outcome (§13.7) |
| **A clean read above 32** (stretch) | **missed** | X did not qualify the 56-worker arm: spread 7.17% against 2.13% on nine pairs (#2130) |
| **Katsura-15 converts** (stretch) | **not attempted** | – |
| **Guards** (§6), F against Z0 | **hold, 52 of 52 cells** | 48 guard cells: largest median 1.005; the four one-worker panel cells read 0.989–1.005 (§13.5) |
| **Memory gate** (1.10× of Z0's peak) | **holds by the median on every cell**; L's cell is 1.117 on its largest attempt | L's cell 1.006 by median (nine pairs); largest median elsewhere 1.045 (§13.5) |

**M43 is scored _remainder halved_ and _level at 32_.** *Research delivered*, *lane on*,
*remainder halved* and *level at 32* are met; *workers pay at 32* is missed on one row of
seven; the three frontier tiers and the stretch tier above 32 are missed, *frontier moved* on
the conservative reading of a family (#2140).

### 13.2 Package dispositions

Every figure is the package's own, at the commit and in the mode its note names. Hours are
bench-session hours of child wall from the note's records.

| Package | Disposition | Gate figures, and what changed along the way | PR |
|---|---|---|---|
| 0 #1907; #1696 | **done** | The signature call's remainder split by stage in the reply (selection, pairs, criteria, extraction, update, with elimination's setup and settle on the calling thread), a heartbeat that leaves a split when an attempt is killed at its wall, and `comparand_arm`: grobx and msolve under a tier's limits with a typed outcome. Smoke only | #1919 |
| A #1908 | **done**: Z0 frozen at `9b61b171` | The panel at 1, 8, 16 and 32 workers with each comparand at the same counts; the remainder's split; three bars proposed (L 0.25, V 0.75, level 1.25 on nine pairs) and accepted by the owner on 2026-12-13; the rung list. Dev mode beside other sessions. 5.45 hours of 6 | #1997 |
| L #1843; #1840 | **adopt**: `SMALL_PRIME_LANE_BY_DEFAULT = true`. **Reject**: #1840's interreduction lane as a default | One worker against Z0: 0.218 on planted MQ-20 at GF(31) and 0.210 on MinRank d=3 q=8 (bar 0.25). Noon rows 0.970–1.013, the 24 guard rows 0.989–1.009, every digest Z0's. Memory at 8 workers on the GF(31) row: 1.08 of Z0 by median and 1.15 on the largest attempt; the owner accepted the median reading and asked for the re-read of §13.5. The interreduction lane reads 1.03–1.06 on every Noon row at one worker. 2.06 hours of 3 | #1921, #2039, #2059 (`68580740`) |
| N #1898 | **reject, no build** | Go rule (a term with 10% of the 32-worker call on planted MQ-20 at both fields) not met on the default routes at `b49e7e85`: criteria 10.4% and 7.0%, pairs 4.1% and 2.7%, selection 5.2% and 3.5%, setup 5.1% and 6.5%, settle 6.7% and 5.0%. `setup + settle` together read 11.8% and 11.6% against the 12% the laptop stage declared for that build; the owner let the declared 12% stand. 0.21 hours of 5 | #2012, #2080 |
| K #1874 | **adopt**: `pairs_team` on by default | 32 workers, nine pairs, against Z0: 0.766 on bilinear 4×12, 0.617 on planted MQ-20 at 2³¹ − 1, 0.756 at GF(31) (0.521 with L's lane on), against a bar of 0.909. No guard cell over 1.002 at 1, 8 or 16 workers; largest peak 1.09 of Z0's; every digest Z0's. The remainder at 32 workers on the two planted rows falls from 6.57 s and 6.33 s to 1.13 s and 1.16 s. 1.42 hours of 2 | #2014, #2039, #2061 (`d41c5a01`) |
| M #1224; #1034 | **reject on the go rule**, nothing built | A multidegree split removes or divides 2.4% of the serial pass on bilinear 4×12 (3.8–9.2% on 5×5 to 7×7), about 1% of the 32-worker call against the rule's 20%. A laptop count; no bench hour of 4 | #1917 |
| V #1845; #1778 | **reject**: `dependence_workers` stays 1 | Gate: conversion at D = 16,807 at 32 workers is 0.986 [0.969, 0.987] of its 16-worker time against 0.75. The row takes the Wiedemann route, which never reads the switch, so the gate could not have been met by it. Guards, memory and digests pass. On the forced walk the team works (Katsura-13's stage at 8 members 0.254 of one thread), and a team of 16 is 1.39 slower with 32 CPUs than with 16 (#2134). `wiedemann_workers` at 32 is 1.094 of 16. The border ceiling's last read: Katsura-14's walk completes three times at 5.27–5.78× its operators at 8 workers (gate 6×) and reads 6.08–6.62× at 16; the ceiling stays opt-in on #1778. 3.66 hours of 4 | #1922, #2054 |
| R #1878, #1895; #1850, #1858 | **adopt**: `sparse_cubic_linear` on by default. **Reject as fitted**: `bilinear_conventional`. **Defer**: `sparse_bilinear_conventional`, not read | Regret rule, worst cell of the adopted rule: 1.022, 1.019, 1.024 and 1.022 of the fastest forced route at 1, 8, 16 and 32 workers, where the default read 1.85–2.08 at one worker on the eight Poseidon2 KoalaBear systems. `bilinear_conventional` passes 52 of 52 Kipnis–Shamir cells and reads 1.409 and 1.118 on `gen-phosphorylation-7@p31`, a millisecond call. Guards 24 of 24 at or under 1.02 at one worker; 56 digests unchanged. Measured at `0fa5007c`. 2.45 hours of 3 | #1906, #1999, #2067, #2078 (`b49e7e85`) |
| C #1909 | **done**: attribution, no build | Zeebra ÷ grobx on the AIR chain's basis at heights 1 and 2: 16.9 and 29.9 at one worker, 15.1 and 27.6 at 32. Nothing in the call runs on a team. The pair update is the largest stage (27% and 39%); elimination is 0.7–1.6%. No-go on an elimination or route build; the go stays on #1916, narrowed to the pair update and term sorts (#1938). 0.15 hours of 1 | #1915, #2126 |
| X #1795; #1762 | **not qualified**: no 56-worker arm | The spread clause fails twice. Three pairs: 3.28% at 56 workers against 3.07% at 32 on the process wall. The corrective nine pairs: 7.17% against 2.13%. No attempt flagged and one digest on all 24. 0.39 hours of 3. Whether the clause stands is the owner's (#2130) | #1914, #2128, #2131 |
| F #1910; #1764 | **done** | Eleven rungs attempted by Zeebra at 32 workers under the selected tier: nine completed, two stopped at the 4-hour wall. The comparands' hours ended at rung 7 (§13.7). 10.53 of 14 Zeebra hours, 9.93 of 10 comparand hours | #2051, #2082 |
| I #1911 | **done**: this report | §13.3–§13.6 | this PR |

N, M and C each began with a count, and N and M ended on it. V and X each used the one
corrective iteration plan §8 allows.

### 13.3 The panel at F: S32

Median library call in seconds at F (publication mode, three attempts a cell unless marked
`¹`, one read), and each engine's own 32 ÷ 8, paired by repetition inside one job. The
comparands ran in the same jobs on their own clocks. Below 0.60 is the tier.

| Row | F at 1 | 8 | 16 | 32 | Peak at 32 (GiB) | **S32, F** | Z0 | grobx | msolve |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | 120.6¹ | 20.0 | 11.6 | 7.85 | 1.6 | **0.394** [0.387, 0.399] | 0.519 | 0.902 | 1.283 |
| planted MQ-20, GF(31) | 82.3¹ | 12.6 | 7.9 | 5.26 | 0.9 | **0.414** [0.414, 0.417] | 0.346 | 1.212 | 0.577 |
| MQ-14, BabyBear | 263.2¹ | 45.9 | 26.1 | 18.0 | 10.1 | **0.392** [0.388, 0.395] | 0.408 | 3.084 | not read (A: 32 ÷ 16 0.83¹) |
| MQ-13, Goldilocks | 123.4¹ | 17.9 | 9.5 | 5.79 | 2.8 | **0.325** [0.324, 0.331] | 0.328 | 0.842 | refused |
| MinRank d=3 q=8, GF(32003) | 91.1¹ | 17.6 | 11.6 | 8.97 | 4.7 | **0.508** [0.505, 0.517] | 0.304 | 5.165 | 0.449¹ |
| bilinear 4×12, BabyBear | 73.7¹ | 29.7 | 23.6 | 21.8 | 1.3 | **0.732** [0.728, 0.732] | 0.807 | 1.244¹ | 0.682 |
| Poseidon2 R_P = 3, Goldilocks | not read | 303.5 | 169.2 | 111.8 | 7.6 | **0.369 [0.360, 0.374]** | 0.357¹ | 0.796¹ | refused |

- **Six rows are inside 0.60 and bilinear 4×12 is not.** K's team takes it from 0.807 to 0.732
  in the same job; M's count said a multidegree split holds about 1% of the call, and nothing
  else of the milestone touches the row's serial pass (#1224).
- **F ÷ Z0, three pairs at 8 / 16 / 32 workers** (`tables.md` §4): planted MQ-20 at 2³¹ − 1
  0.810 / 0.712 / 0.617; at GF(31) 0.224 / 0.251 / 0.270; MQ-14 0.986 / 0.965 / 0.945; MQ-13
  0.995 / 0.990 / 0.995; MinRank 0.281 / 0.352 / 0.476; bilinear 0.821 / 0.768 / 0.747. On the
  lane's two rows the 8-worker call fell more than the 32-worker call, so their S32 rose from
  Z0's while both calls got faster.
- **grobx is slower at 32 workers than at 8 on four of six rows** (MQ-14 3.08, MinRank 5.17,
  bilinear 1.24, planted MQ-20 at GF(31) 1.21) and msolve on one (planted MQ-20 at 2³¹ − 1,
  1.28). Package A read the same shape at Z0 except on the GF(31) row (§13.9).

### 13.4 W at 32 against 32, and the level

Zeebra's call over the comparand's own clock; below 1 Zeebra is faster. Paired inside one job
where both arms ran in it (pairs in brackets where more than three); `¹` is median over median
across two jobs of this session. Last column: A1's reading, F's median over package A's
comparand median at Z0.

| Row | Comparand | At 8 | **At 32** | Z0 at 32 | F at 32 ÷ A's cell |
|---|---|--:|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | grobx | 1.369 | **0.590** [0.579, 0.618] (12) | 0.959 | **1.00** |
| | msolve | 0.674 | **0.208** | 0.338 | 0.21 |
| planted MQ-20, GF(31) | grobx | 1.475 | **0.497** [0.485, 0.524] (12) | 1.850 | **0.93** |
| | msolve | 0.587 | **0.420** | 1.566 | 0.41 |
| MQ-14, BabyBear | grobx | 1.596 | **0.201** | 0.217 | 0.19 |
| MQ-13, Goldilocks | grobx | 0.403 | **0.156** | 0.158 | 0.16 |
| MinRank d=3 q=8 | grobx | 1.185 | **0.118** | 0.249 | 0.12 |
| | msolve | 0.075¹ | **0.085¹** | – | 0.09 |
| bilinear 4×12 | grobx | 0.145¹ | **0.085¹** | – | 0.08 |
| | msolve | 1.117 | **1.201** [1.101, 1.203] | 1.611 | 1.18 |
| Poseidon2 R_P = 3 | grobx | 0.662 (one pair) | **0.308 (one pair)** | 0.303 | 0.30 |
| held-out planted MQ-20, GF(31) | grobx | – | **0.497** [0.437, 0.520] (9) | 1.846 | not read at Z0 |

- **The level tier is met on both readings.** Nine pairs a row in job 1: 0.592 and 0.491, and
  neither interval holds 1.25. Against package A's grobx cells (7.84 s and 5.63 s): 1.00 and
  0.93. The held-out seed reads 0.497 paired, and 0.273 [0.269, 0.278] of Z0's call where the
  development seed reads 0.270.
- **No panel row is worse than at Z0 at 32 workers**: F ÷ Z0 is 0.270–0.995 on six rows, three
  pairs, and 1.014 (one pair) on Poseidon2 (§13.6). The comparand is one binary on both sides of each
  of these ratios.
- **Zeebra leads at 32 against 32 on every cell but bilinear against msolve** (1.20, from 1.61
  at Z0). At 8 workers it still trails grobx on four rows (1.19–1.60) and msolve on bilinear
  (1.12): its lead at 32 on MQ-14, MinRank and bilinear is grobx losing time past 8 workers.
- **grobx's 32-worker cell on the planted rows read 1.7–1.9× slower here than in package A's
  session** (13.2–13.4 s and 10.4–10.6 s against 7.84 s and 5.63 s), in three jobs and in both
  modes; its 8-worker cells agree with A's to 1% on four rows, and msolve's 32-worker cells to
  2% on four. The paired figure flatters Zeebra by that factor, which is why A1 scores the
  tier on the other reading (#2139).
- **Fastest against fastest**: 0.59 and 0.61 against grobx on the planted rows (grobx at 32
  and 8), 0.63 on MQ-14, 0.60 on MinRank, 0.16 on MQ-13; 0.27 and 0.42 against msolve on the
  planted rows; 1.20 against msolve on bilinear.

### 13.5 Guards and the memory gate

F ÷ Z0 on M40's 24 guard rows, three pairs a cell, publication mode.

| Rows | Workers | Cells | Call: range of cell medians | Over 1.02 | Peak: largest median ratio |
|---|--:|--:|---|--:|--:|
| 13 at BabyBear | 1 | 13 | 0.958–1.002 | 0 | 1.007 |
| | 8 | 13 | 0.537–0.958 | 0 | 1.005 |
| 11 at 2⁶⁴ − 59 | 1 | 11 | 0.993–1.005 | 0 | 1.003 |
| | 8 | 11 | 0.671–0.993 | 0 | 1.003 |

- **All 48 cells hold**, the 64-bit rows included, which M42's integration did not read. At 8
  workers every guard row is faster than at Z0, by up to 1.86×: K's team reaches them.
- **The memory gate holds on every cell by the median of the paired peak ratios.** The largest
  is 1.045 (planted MQ-20 at 2³¹ − 1, 8 workers, three pairs); the guards are within 1.007 and
  the other panel cells within 1.031.

**L's 8-worker cell** (planted MQ-20 at GF(31), nine pairs, the re-read the owner asked for):

| | Attempts, MiB | Median |
|---|---|--:|
| Z0 | 709, 711 × 8 | 711 |
| F | 689, 691, 691, 692, 715, 716, 743, 769, 794 | 715 |

- **By median: 1.006 of Z0, inside 1.10.** On twelve pairs, with the panel job's three, 1.026.
- **By the largest attempt: 1.117, outside it.** One attempt of nine is over 1.10. L read 1.08
  and 1.15 on three pairs.
- **The flip stands on the owner's reading, and no owner action is filed.** What the cell shows
  is a spread: F's peak varies by 15% between attempts of one input where Z0's varies by 0.3%.
- **Recommendation: the gate should name its statistic.** Plan §6 says "1.10× of Z0's peak"
  and does not say of which attempt. Proposed wording for the next plan: *the median of the
  paired peak ratios is at most 1.10, and no attempt is over 1.25*; the second clause keeps a
  bound on the largest attempt, which is what a memory ceiling meets. Under it this cell
  passes (1.006; 1.117).

### 13.6 The remainder at 32 workers, one worker, and Poseidon2

**The remainder** (job 2, staged arms, three pairs; the stages are package 0's):

| Row | Call, Z0 → F (s) | Elimination | Remainder | of which criteria | F ÷ Z0, remainder |
|---|---|---|---|---|---|
| planted MQ-20, 2³¹ − 1 | 12.96 → 7.93 | 6.49 → 6.52 | 6.18 → 1.12 | 5.29 → 0.55 | **0.181** [0.178, 0.182] |
| planted MQ-20, GF(31) | 19.83 → 5.44 | 13.36 → 4.02 | 6.18 → 1.10 | 5.28 → 0.56 | **0.179** [0.175, 0.183] |

K's team took the criteria from 5.3 s to 0.55 s on both rows; L's lane took elimination at
GF(31) from 13.4 s to 4.0 s. At 2³¹ − 1 elimination is now 82% of the 32-worker call.

**One worker** (job 10, single reads): F ÷ Z0 0.997, 1.005, 0.999 and 0.989 on planted MQ-20 at
2³¹ − 1, MQ-14, MQ-13 and bilinear, the four rows the lane does not reach. The lane's rows read
82.3 s and 91.1 s, against 379.1 s and 438.2 s in package A's single reads at Z0.

**Poseidon2 R_P = 3 at Goldilocks** (jobs 11 and 13, the default `SparseHighDegree` route on both binaries): F
reads 303.5, 169.2 and 111.8 s at 8, 16 and 32 workers, three reads a cell, and 32 ÷ 8 is 0.369
[0.360, 0.374]. F ÷ Z0 at 32 is 1.014 on the one pair the declaration allowed (Z0's arm is one
read): under the 1.02 bound and not separated from it, with the three F reads over Z0's at
1.010–1.030. No flip of M43 changes this row's route.

### 13.7 The frontier, with the comparand column

M42's table (M42 §13.7) with package F's campaign beside it
([`m43-f-frontier.md`](research/m43-f-frontier.md) §2). **Nothing in this table was read at the
final tree.** F ran at `b49e7e85` (tag `measured/1910-f`), `main` after the three flips; the
final tree differs from it in no default. Zeebra at 32 workers, staged; a comparand at the count
it was fastest at on the rung below; the selected tier (4 hours, 256 GiB); twelve jobs, all
publication mode; **one attempt a cell, so no time here is a speed claim** (plan §6). A
comparand's time is its engine's own clock.

| Family, field | Largest rung completed through M42 | M43's rung | Zeebra | grobx | msolve | Counts for §7 |
|---|---|---|---|---|---|---|
| R3 dense MQ, 2³¹ − 1 | 15 | 16 | **completed**, 904.8 s, 174.9 GiB | not attempted | not attempted | no: no comparand outcome |
| R3 dense MQ, BabyBear | 15 | 16, held | not entered | – | – | unattempted |
| R3 dense MQ, Goldilocks | 15 | 16 | **completed**, 2,168.3 s, 184.0 GiB | not attempted | refuses the field | no: grobx not attempted |
| R3 dense MQ, 2⁶⁴ − 59 | 15 | 16, held | not entered | – | – | unattempted |
| R3 planted MQ, 2³¹ − 1 | 20 | 22 | **completed**, 74.2 s, 6.4 GiB | at 32: **completed**, 77.1 s, 1.2 GiB | at 16: **completed**, 208.0 s, 1.6 GiB | **yes** |
| R3 planted MQ, 64-bit | 18 | 20, selected | not entered | – | – | unattempted |
| R3 planted MQ, GF(31) | 22 | 24 | **completed**, 265.6 s, 12.5 GiB | at 32: **completed**, 193.4 s, 5.1 GiB | at 32: **completed**, 1,332.2 s, 10.8 GiB | **yes** |
| R6 bilinear, 31-bit | 8×8 at BabyBear (M42, selected tier) | 9×9 at BabyBear | **time stop** at the wall, 104.8 GiB (flagged) | at 16: stopped by the campaign's budget at 5,655 s; not a tier outcome | at 32: **time stop** at the wall, 131.1 GiB | no: not completed |
| R6 bilinear, 64-bit | 7×7, 4×12 | 8×8 at Goldilocks | **completed**, 4,929.0 s, 32.3 GiB | not attempted | refuses the field | no: grobx not attempted |
| R5 MinRank d=3, GF(32003) | q = 9 (M42, selected tier) | q = 10 | not entered: no verified input (#1451) | – | – | unattempted |
| R5 MinRank d=2, GF(32003) | q = 10 | q = 11 | **completed**, 7.2 s, 3.8 GiB | at 8: **completed**, 11.9 s, 2.6 GiB | at 32: **completed**, 114.9 s, 1.0 GiB | **yes** |
| R5 MinRank d=2, 2³¹ − 1 | q = 10 | q = 11, selected | not entered | – | – | unattempted |
| R7 Poseidon2 R_F=2, Goldilocks | R_P = 3 | R_P = 4 | **time stop** at the wall, 53.4 GiB | at 16: **time stop** at the wall, 16.5 GiB | refuses the field | no: not completed |
| R7 Poseidon2 R_F=2, KoalaBear | R_P = 3 | R_P = 4, selected | not entered | – | – | unattempted |
| R7 Poseidon2 R_F=2, 2³¹ − 1 | R_P = 0 | R_P = 2 | not entered | – | – | unattempted |
| R7 Feistel-MiMC, 2⁶⁴ − 59 | 9 rounds | 10 rounds (lex) | **completed**, 69.2 s, 0.1 GiB | not attempted | not entered: the arm reads `T-GB` rows | no: grobx not attempted |
| R8 Poseidon2 AIR chain, BabyBear | height 1 | height 3 | **completed**, 23.5 s, 14.8 GiB | at 16: driver error, `input exceeds the 8 MiB driver limit` | at 32: **completed**, 52.9 s, 13.2 GiB | see below |
| | | height 4 | **completed**, 54.1 s, 33.5 GiB | not entered (the ladder rule) | at 32: **completed**, 114.9 s, 30.1 GiB | no: grobx not entered |

- **Three ladders complete a rung above M42's table with both comparands' outcomes on it**:
  planted MQ at 2³¹ − 1 (22 variables), planted MQ at GF(31) (24) and MinRank d=2 at GF(32003)
  (q = 11). Each was checked against M42's row: M42 has 20, 22 and q = 10 as the largest rung
  completed and the next rung *not entered*. On all three grobx and msolve complete too, and
  Zeebra's and grobx's `reduced-basis-v1` digests are equal. **They are two families by system
  type** (planted MQ, MinRank d=2), and three by M42's count of a family per ladder (*Family,
  field*). §13.1 scores *frontier moved* on the first reading, the less favourable; the owner
  decides which stands (#2140).
- **The AIR chain would be a fourth, by plan §6's wording.** Zeebra and msolve complete height
  3; the pinned grobx driver's reader stops on the input size, which the arm types `error`, and
  plan §6 lists *error* among a comparand's outcomes. It says nothing about grobx's engine, and
  the tier does not need it, so it is not counted. Height 2 completes in 12.0–12.8 s at Z0
  (`m43-a-z0.md` §5) where M42 stopped at the wall: the route changed (#1906), not the engine.
- **Four more ladders moved with no comparand beside them**: dense MQ-16 at 2³¹ − 1 and at
  Goldilocks, bilinear 8×8 at Goldilocks and Feistel-MiMC at 10 rounds. The comparands' ten
  hours ended at rung 7 of eleven, so grobx has no outcome on these and they count toward no
  tier. They are Zeebra's first completions of each.
- **No rung separates the engines.** On the seven rungs with a comparand outcome, no comparand
  completed a rung Zeebra stopped on and Zeebra completed no rung that both comparands stopped
  on. Both of Zeebra's walls (Poseidon2 R_P = 4, bilinear 9×9) are walls for the comparand
  that ran them to a tier outcome.
- **The two stops are named.** Poseidon2 R_P = 4: one thread in the dense accumulator's
  reduction (`linalg::dense::accumulator::eliminate_rows`) on every batch from the 95th second.
  Bilinear 9×9: batch 10's elimination, open 9,440 s with 32 threads busy; batch 9 held one
  thread for about an hour in `linalg::lane::LaneWorkspace::reduce`.
- **Six ladders end on a rung nobody has attempted**: dense MQ-16 at BabyBear and at 2⁶⁴ − 59,
  planted MQ-20 at 64 bits, MinRank d=2 q = 11 at 2³¹ − 1 and Poseidon2 R_P = 4 at KoalaBear,
  all classed held or selected, and MinRank d=3 q = 10, which has no verified input. None was
  on plan §11.6's list but the last. Poseidon2 at 2³¹ − 1 was not entered either; its first
  uncompleted rung is classed *timeout* from the discovery tier.
- No permutation rung at or past a published attack was run.

### 13.8 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| Bilinear at 32 workers | 32 ÷ 8 is 0.73; msolve leads at 32 against 32 by 1.20 and at 8 by 1.12 | §13.3, §13.4; #1224, #1850 |
| Planted MQ at 2³¹ − 1, the call | elimination is 6.5 s of a 7.9 s call at 32 workers, unchanged from Z0; grobx's whole call read 7.8 s in package A's session | §13.6; #2139 |
| Equal counts below 32 | 1.19–1.60 of grobx at 8 workers on four rows | §13.4 |
| The AIR chain | 15–30× grobx's basis at heights 1 and 2, and nothing in the call runs on a team | `m43-c-throughput.md`; #1916, #1938 |
| The frontier | two walls on one thread (Poseidon2 R_P = 4, bilinear 9×9); six ladders not attempted; no rung where Zeebra leads | §13.7; #2136, #2137 |
| Conversion at D = 16,807 | flat from 16 to 32 workers on the Wiedemann route; the walk's team is slower on 32 CPUs than on 16 | §13.2 (V); #1845, #1969, #2134 |
| Above 32 workers | no clean arm | #1795, #2130 |

### 13.9 Deviations, caveats, negative results and follow-ups

**Deviations from the plan.**

- **Issue #1911 asks for M42's P rows and the conversion rows; neither was read.** No package
  of M43 changed a conversion or point-task default (V is rejected), and the two need M42's
  pipeline arms and comparand pipeline beside a nine-pair level read in six hours. Declared
  before the read (`m43-i-integration.md` §1.4). M42's figures stand as M42's, at `73c40399`.
- **56 workers were not read.** Package X did not qualify the arm (#2130), so plan §11.3's
  single integration read above 32 was not taken and no whole-box session ran in M43.
- **One worker is read once a cell**, and Z0 beside it on the four rows L's lane does not
  reach; the lane's two rows are quoted from L's gate. Poseidon2 at one worker and msolve on
  MQ-14 at BabyBear were not read.
- **The level tier is read two ways** (amendment A1, committed after job 1 and before any
  other): paired against grobx in this session, and against package A's grobx cells, because
  grobx's 32-worker call on the planted rows read 1.7–1.9× slower here than at Z0. The tier is
  scored on the reading less favourable to Zeebra.
- **The final runner's build took 11 m 27 s**, over plan §8's ten minutes; `-j24` beside
  another session's build.
- **N built nothing and M built nothing.** N's go rule failed on the default routes at the
  flipped tree, with `setup + settle` at 11.6–11.8% against a declared 12%; the owner let the
  declared figure stand. Their nine hours were returned.
- **F's comparand hours ended at rung 7 of eleven**, so four of Zeebra's completions have no
  comparand outcome and count toward no tier (§13.7).
- **Not read at F:** the regret table (R's read at `0fa5007c` stands; no route default merged
  after it), the frontier, and every scaling row that does not fit a session (bilinear 8×8 at
  BabyBear, MinRank d=3 q=9).

- **The read was finished by a second session.** The first ended after job 10, at about 00:30 UTC, with jobs 11 to 13 queued in a shell that kept running; the second ingested them with the first's scripts, ran declared job 13 (`conversion`, since 1.5 hours remained), released the reservation at 01:56 UTC and wrote the note from §2.5 and this section from the drafts the first had committed. No declared rule changed.
- **The point task at D = 16,807 was read at F**, as declared job 13: 377.0 s at 16 workers and 325.4 s at 32, one read each, where M42's F read 388.1 s and 326.5 s. No conversion row of M42 was read (above).

**Caveats on the figures.**

- **grobx's 32-worker cell is not stable across sessions, and it decides how the level tier
  reads.** Its 8-worker cells agree with package A's to 1% on four rows. At 32 workers the
  planted rows read 13.2–13.4 s and 10.4–10.6 s in three jobs here against 7.8 s and 5.6 s in
  package A's, whose job ran beside other sessions; the mode is not the cause (A1's
  diagnostic). grobx is slower at 32 workers than at 8 on four of the six rows read here. A W
  ratio at 32 against 32 measures that as much as it measures Zeebra (#2139).
- **Pair counts.** Nine pairs on three level rows and L's memory cell; three on the panel, the
  remainder and the guards; one at one worker and on Poseidon2's Z0 arm. Only the level rows
  meet the speed-claim rule, and their claim is against Z0, not against grobx.
- **The adoption reads of L, K, R and V are dev mode beside other sessions**, as their notes
  say; this read is the publication-mode confirmation of L and K on the panel, not of R, whose
  rows are not on it.
- **A frontier row is one attempt** and a completion claim (§6).
- **The memory gate has two readings and the plan's wording picks neither** (§13.5).

**Negative results.**

- **Workers pay at 32 is missed a third time, on bilinear alone.** K's team moves it from 0.81
  to 0.73. M's count says a multidegree split is not the rest.
- **N found no single term to build on**: after K, no stage of the remainder holds 10% of the
  32-worker call on both planted rows.
- **V's switch cannot move the row its gate names**, and a dependence team of 16 is slower on
  32 CPUs than on 16 (#2134).
- **No rung separates the engines** (§13.7): *frontier led* is missed with nothing near it.
- **Poseidon2 R_P = 4 and bilinear 9×9 stop at the 4-hour wall**, each on one thread
  (#2136, #2137).
- **X: the 56-worker arm's spread is 3.4× the 32-worker arm's** on nine pairs.
- **#1936's laptop gain on the AIR chain's pair update is not visible on this host** (#2018).

**The merged tree's tests.** On `6c1e9ad3` before any timing: the coverage assertion with
`ZEEBRA_REQUIRE_MSOLVE=1` passes (403 of 403); `tests/external_comparands.rs --ignored` 9 of
9; the runner's examples pass; the optimized suite 4,697 of 4,697; the equality corpus passes.
Of the eleven ignored `grobner::external::` live tests four pass: five fail on drivers the
bench host does not have, and two on contracts that are stale and fail at Z0 as well
(#2135). The nightly of 2026-12-14, on `077b4248`, holds all three flips and is green; #2065,
the failure issue of the night before, is still open.

**Open owner decisions.**

| Decision | Where |
|---|---|
| Does *frontier moved* count the two planted MQ ladders as two families? The report scores two (missed); three would make it met | #2140 |
| The memory gate's statistic: the median of the paired peak ratios (the owner's reading of 2026-12-13) or the largest attempt. Proposed for the next plan: the median at most 1.10 and no attempt over 1.25 (§13.5) | the next plan |
| Does the spread clause keep the 56-worker arm unqualified? Nine pairs read 7.17% at 56 workers against 2.13% at 32, with no attempt flagged | #2130 (blocks #1795) |
| Publishing 0.9.0: the release is prepared in its own pull request and left open (§13.9, *Release*) | the `chore(release)` pull request |
| What M42's Z0 read left open, still open: the P baseline's reach, the rungs not entered | #1764 |

**Follow-ups.**

| Follow-up | Where |
|---|---|
| The AIR chain's basis is 15–30× grobx's and gains nothing from workers; C's go is the pair update and the term sorts | #1916, #1938; the team for conventional F4's pair update, #1955 |
| #1936's laptop gain on the pair update is not visible on this host (0.52 s and 3.64 s against the laptop's 0.26 s and 1.85 s); no paired before and after here | #2018 |
| `bilinear_conventional` rejected as fitted on a millisecond row; Kipnis–Shamir MinRank still goes to the signature engine | #1850 |
| `sparse_bilinear_conventional` not read | #1858 |
| The walk's term in the routing rule; `dependence_workers` needs a gate on a row that reaches the walk | #1845 |
| The Wiedemann route's team at 32 is 1.094 of 16; one team for the conversion | #1969 |
| A dependence team of 16 is 1.39 slower with 32 CPUs than with 16 | #2134 |
| The border ceiling: under 6× at 8 workers on Katsura-14, over it at 16 | #1778 |
| `comparand_arm`'s `call_ns` is the process wall and holds grobx's digest of the basis | #2027 |
| `m34_matrix` runs 663–711 s after the call returns on dense MQ-16, and peaks 24–33 GiB above the call | #2133 |
| Poseidon2 R_P = 4: one thread in the dense accumulator's reduction, to the wall | #2136 |
| Bilinear 9×9: batch 9 an hour on one thread, batch 10 to the wall; 8×8 at Goldilocks 35 minutes on one thread | #2137; #1224, #1918 |
| The comparand column on rungs 8 to 11, and a grobx driver that reads the AIR chain | #2138 |
| The ladders with no verified next rung | #1451 (MinRank d=3 q = 10), #1449 |
| A clean arm above 32 workers | #1795, #1762, #2130 |
| grobx's 32-worker cell reads 1.7–1.9× apart between sessions on one binary; which cell a 32-against-32 ratio uses | #2139 |
| Two ignored live contracts are stale and four drivers are unprovisioned on the bench host (§13.9) | #2135 |
| The 2026-12-13 nightly failure issue is still open; the 2026-12-14 nightly is green | #2065 |

**Release.** Prepared as 0.9.0 in its own `chore(release)` pull request (#2141), left open and
not tagged: cut from `main` at `746eed89`, whose crate sources are the measured tree's (the one
commit after `6c1e9ad3` is X's corrective note). The fragments in `changelog.d/` carry Breaking
entries (the three default flips and new public fields on `SignatureTuning` and
`DispatchFeatures`), so the version is a new `y`. `cargo publish --dry-run` and the CI test
profile pass on it. Publishing is the owner's decision.

### 13.10 Budget

Bench-session hours of child wall against §8 (64, none whole-box), from each package's note.

| Package | Spent | Budget | What |
|---|--:|--:|---|
| 0 | 0 | 1 | smoke only, on the laptop |
| A | 5.45 | 6 | Z0, the panel at 1–32 workers with both comparands, the remainder, guards; dev mode |
| L | 2.06 | 3 | the lane's gate and guards |
| N | 0.21 | 5 | one attribution; the go rule failed and the rest returned |
| K | 1.42 | 2 | nine pairs at 32 workers, the guards |
| M | 0 | 4 | a laptop count; the go rule failed |
| V | 3.66 | 4 | the gate's row, the walk's team, Katsura-14's border ceiling |
| R | 2.45 | 3 | the regret read at 1–32 workers, the guards |
| C | 0.15 | 1 | the AIR chain at heights 1 and 2 |
| X | 0.39 | 3 | two windows of 7 and 20 minutes, three and nine pairs |
| F | 20.46 | 24 | Zeebra 10.53 of 14, the comparands 9.93 of 10 |
| I | 4.67 | 6 | 20:11–01:56 UTC under one reservation of CCDs 1–4; 14 jobs, 591 attempts, none flagged |
| **Total** | **40.92** | **64** | the 2-hour reserve was not drawn |

The figures are each package's own, from its note's records. F's two halves ran as two queues and are charged separately (10.53 and 9.93). The read of package I stopped at 4.67 of its 6 hours with every declared job run, job 13 (`conversion`) included; the reservation was released at 01:56 UTC with no job queued. M43 spent 40.9 of its 64 hours: N's and M's go rules failed and returned 8.8 hours between them, and X used 0.39 of 3.

### 13.11 What the next plan stands on

- **The serial remainder was the gap on planted MQ, and it is gone.** The criteria stage went
  from 5.3 s to 0.55 s at 32 workers; with L's lane Zeebra is at grobx's cell or ahead of it on
  both rows. What is left on the 2³¹ − 1 row is elimination, 82% of the call, and it already
  scales (32 ÷ 8 0.39).
- **Bilinear is the one row where workers stop paying**, and neither K's team nor a multidegree
  split reaches it. Its serial pass (#1224) is what is left, and msolve leads it at every count.
- **grobx's 32-worker cell is not a stable denominator.** A ratio at 32 against 32 needs the
  comparand's cell read in the same session and its spread across sessions stated, or a rule
  for which cell scores (#2139). The same holds for any tier written against it.
- **The frontier no longer separates the engines where all three ran.** A lead needs either a
  rung past both comparands' walls or a speed claim on a rung all three complete, and the
  speed-claim rule's hours were not in this plan. The comparands' hours ended at rung 7 of 11:
  four of Zeebra's completions have no comparand beside them (#2138).
- **Both frontier walls are one thread**: the dense accumulator's reduction on Poseidon2 R_P = 4
  and the lane's pivot reduction on bilinear 9×9 (#2136, #2137). Each is a named kernel stage,
  not a memory stop.
- **The memory gate should name its statistic** (§13.5): the median of the paired peak ratios
  at most 1.10 and no attempt over 1.25 is the wording proposed.
- **Measurement.** Publication mode ran every job here and in F, which #2066 made possible. The
  56-worker arm is not usable for a scored read until #2130 is decided.
