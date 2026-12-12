# M43 — The Parallel Frontier: What Runs on One Thread at 32 Workers, and the Frontier Against the Comparands

**Status:** accepted 2026-12-12 with the default in each of §11's decisions.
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
