# M42 — Solving at Scale: Conversion, Routing Rules and the Frontier Not Yet Attempted

**Status:** accepted 2026-12-09 with the default in each of §11's decisions.
**Tracking issue:** #1808.
**Predecessor:** M41 — Workstation Scale
([`MILESTONE-WORKSTATION-SCALE.md`](MILESTONE-WORKSTATION-SCALE.md); tracker #1738, report §13):
scored *research delivered*, no engine change adopted.
**Planning base:** `main` at `c8f515a7` (2026-12-09), release 0.7.0. Z0 is frozen by package A.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`) and msolve 0.11.0,
M41's pins, unchanged.
**Measured at:** `ec045bdb` beside `8acc419b` (M41 §13: the panel and the guards), `8acc419b`
(the stage table and the dispatcher's route,
[`m41-c-stage-table.md`](research/m41-c-stage-table.md))
and `8548a407` (conversion, [`m41-f-conversion-ladder.md`](research/m41-f-conversion-ladder.md)),
all built with `--release`. This plan measures nothing: every figure is quoted from the note,
issue or report named beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M42`.

**Focus.** M41 moved the scoreboard to rows that need the machine and found that the engine's
kernels are not what stops Zeebra there. Three other things do. Rules written for rows of
milliseconds misroute rows of minutes: one holds MinRank to eight workers, one spends 65–83% of
a Poseidon2 call on an attempt it abandons, one stops MQ-15 under a ceiling that admits it.
Fourteen of seventeen family frontiers are attempts that were never made. And a basis is not a
solution: order conversion stops a point task at quotient dimension 8,192 to 16,807, on memory
and on two one-thread stages, before the basis does. M42 fixes the rules, runs the frontier, and
builds for the step from a basis to a point.

## 1. Objective

Return a verified point on workstation rows faster than the best route that exists today, and
publish a frontier per family whose stops are real stops.

| Score | Zeebra arm | Comparand arm |
|---|---|---|
| P: one verified base-field point (`T-PT1`) | the default route, at the fastest of 1, 8, 16 and 32 workers | the best eligible baseline, frozen by package A (M41 §1's definition) |
| C (reported): order conversion from a supplied basis | the default conversion, same counts | msolve's and grobx's conversion where each runs the row |
| Frontier (reported) | largest rung completed inside the selected tier | the same rung, each comparand |
| W31, W64 (held) | dispatcher at 1 worker, at 8, and at the fastest of 1, 8, 16 and 32 | grobx `exact_reduction` at the same counts |
| WS (reported) | as W31 | the better of grobx and msolve |
| E31, X31, E64 and M41's panel (guards) | M41's definitions and rows | M41's |

M41's definitions carry over: the two outputs and two clocks (`T-GB`, `T-PT1`), a workstation
row (60 s at one worker at Z0, or 8 GiB), guarantee matched to guarantee, medians with a paired
bootstrap, publication mode, `--release` on both sides of every ratio (#1459).

**Two changes to the scores.**

- **P is scored** (§11.2). M41 reported it and never had a denominator: no comparand pipeline
  was run on a point row (#1764). Package A freezes the baseline before any build.
- **W is stated at equal counts.** M41 met W31 because grobx is slower at 32 threads than at 8
  or 16, not because Zeebra gained (M41 §13.8). The bars are read at one worker and at 8 as
  well as fastest against fastest, as package A proposed (`m41-a-z0.md` §6).

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| Standing on workstation rows | Each engine at its fastest count up to 32: 0.14–1.00 of grobx's exact time on three 31-bit rows, 0.18–0.34 on two at Goldilocks. At one worker MQ-14 is 1.58 and planted MQ-20 1.32 | M41 §13.3 |
| The team cap | MinRank d=3 q=8 takes 63 s at 8, 16, 32 and 64 workers; 18.9 s at 32 with the signature route forced. A term-count condition on the cap merged after M41's read (#1796) and has no pinned read | M41 §13.3; #1784 |
| The abandoned attempt | Poseidon2 R_P = 3 at Goldilocks: 521.3 s at 32 workers, of which 415.9 s is a signature attempt that stops on live bytes; F4 alone is 105.4 s | `m41-c-stage-table.md` §8; #1769 |
| The derived live share | Stops dense MQ-15 at four fields where the tier's explicit limits complete it | #1759 |
| The frontier | Of seventeen ladders with a next rung, three stopped on the discovery tier's wall and fourteen were not attempted. None is a memory stop or an engine failure. No basis ladder has run under the selected tier | M41 §13.6; #1764 |
| Dense conversion | Katsura-13 (D = 4,096) converts in the discovery tier. Katsura-14 (D = 8,192) converts only under the selected tier at 8 workers: 1,286 s, 117 GiB peak for 4.5 GiB of operators | M41 §13.6; #1778 |
| One-thread conversion stages | The dependence stage is 63–79% of conversion on Katsura-13 and -14 at 4 to 16 workers and grows with D³. The Wiedemann scalar sequence stops Poseidon2 R_P = 3 (D = 16,807) at 25,024 of about 33,600 products, 44 ms each | #1779 |
| The point task above 8 workers | Poseidon2 R_P = 2: the basis stage gains 1.13× from 8 to 64 workers and conversion is 6.4–6.5 s at every count. The reply carries no stage clocks for the signature run | `m41-c-stage-table.md` §8 |
| The Wiedemann route's operator | The route now builds its one operator alone (#1239). Its routing rule was calibrated when both routes paid for every operator, and it declines Katsura-13 and -14 as `DenseOperator`, so the dense ladder ran the classical walk | #1233; `m41-f-conversion-ladder.md` §6 |
| What bounds 32 workers | 32 workers take 0.33–0.50 of the 8-worker time on four of six rows. The symbolic stage does not fall past 8 workers. Bilinear 4×12 is 0.79: a serial pass and bookkeeping are 75–77% of its call | M41 §13.3, §13.5 |
| Krylov steps above 16 workers | The sparse matrix-vector kernel is synchronization-bound above 16–32 workers | `sparse-matvec-throughput.md` |
| 64 workers | No attempt is clean: the reservation's park thread flags every one | #1762 |
| Small fields | 2.23× and 4.19× behind grobx on two rows; a candidate tracker is filed and unscheduled | M41 §13.3; #1793 |

**The machine** is M41's: Threadripper PRO 5995WX, 64 cores, eight CCDs, one NUMA node, 502 GB.

## 3. Central bets

- **B1, the cheapest gains are rules, not kernels.** Three rules cost 3.3× on MinRank, 4.9× on
  Poseidon2 R_P = 3 and a whole rung on dense MQ. The bet is that a dispatcher sized by the
  input's predicted work, not by its variable count, removes all three with no engine change.
- **B2, the frontier is further than the table says.** No ladder has stopped on memory or on
  the engine. The bet is that the selected tier moves at least three families up a rung and
  that the first real stops name the next milestone's work.
- **B3, operator construction's memory is bookkeeping, not mathematics.** It holds 26× its
  output and grows with the worker count. The bet is that it can be bounded near 4× with no
  loss at 8 workers, which puts Katsura-14 inside 64 GiB.
- **B4, the two one-thread stages decide time to a point.** At D = 16,807 the scalar sequence
  costs more than twice the basis. The bet is that the sequence parallelises up to the
  matrix-vector kernel's 16–32 worker bound and that the dependence stage can follow it.
- **B5, dense rows are routed to the wrong walk.** The Wiedemann route already builds one
  operator where the classical walk builds N. The bet is that a re-derived routing rule sends
  dense rows to it and that it is the faster route there.
- **B6, 32 workers are bounded by one or two named terms.** The symbolic stage's remainder and
  bilinear's serial pass are the candidates. Package T counts before it builds.

**Not a bet:** 64 workers (§11.3); small fields (a laptop complement, #1793); dense MQ at one
worker (package Q missed its bar; §11.6); per-worker memory and bookkeeping on the team (M41
rejected both on their go rules); a probabilistic route; NUMA placement.

## 4. Work packages

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| 0 | #1803; #1799, #1680 | Prerequisites. Drivers that run msolve's and grobx's whole pipeline to a verified point on `T-PT1` rows. Stage clocks in the point task's reply (basis, operators, sequence, dependence, extraction, check). Forced-route arms for every panel row, so the dispatcher can be read against its own alternatives | — | smoke only |
| A | #1804; #1764 | Freeze Z0 and the P baseline. Development and confirmation rows declared first. Then the selected-tier rungs: at most six attempts, chosen from the rungs M41 §13.6 classes *held* or *selected*, one per family where the promotion rule admits it, each behind the frontier rule | 0 | yes |
| R | #1805; #1784, #1769, #1759 | Rules sized to the row. Count first: for every panel and guard row, the dispatcher's choice beside each forced route and team size. Then one rule for the team size, one for when an attempt is abandoned or never started, and a derived live share that does not stop a rung its ceiling admits | 0 | the pinned read |
| W | #1233 | The one-operator build is merged (#1239). Re-derive the routing rule that declines Katsura as `DenseOperator`, from #1017's operation counts, and read both routes forced on the conversion rows | 0's arms | the pinned read |
| O | #1778 | Bound operator construction's memory: one closure of reducer multiples shared across border batches, or batches sized by a byte budget. Count where the 26× is held before building | — | the pinned read |
| S | #1779 | The scalar sequence's operator-vector product on the team, with the worker count chosen by measurement. Then a count of the dependence stage: what share is a dense elimination that can be blocked or split, and one build if the count supports it | — | the pinned read |
| T | #1806; #1798, #1734 | What bounds 32 workers. Per stage and per row at 8, 16 and 32: thread-seconds idle, and the two largest one-thread terms. One build on the largest term that holds on two rows. Bilinear's serial pass is in the count | A's rows | yes |
| I | #1807 | Integrate, confirm on the held-out rows, write §13, append the frontier table, prepare the release | all | yes |

**Counts first.** R, O, S and T each begin with a count that decides whether a build is entered.

**In flight at acceptance.** O (#1778) and S (#1779) were claimed before this plan was written,
and the team cap's condition (#1784) merged in #1796. Their work stands. Their adoption reads
are taken against package A's baseline and follow §6.

**Laptop track (`laptop-dev`).**

| Package | On the laptop | On the bench host |
|---|---|---|
| 0 | The drivers, the stage clocks, the forced-route arms, their tests | A smoke on one row |
| R | The count at small rungs, the rules behind their switches, digest equality on the equality corpus | The count on workstation rows; the pinned read |
| W | The routing rule from operation counts; equality of the two routes at small D | Rows at D ≥ 4,096 |
| O | The byte count from the tracking allocator at D ≤ 2,048; the bound; equality tests | Katsura-13 and -14 |
| S | The team product behind its switch; the dependence count; equality tests | Every row at D ≥ 4,096 |
| T | The idle-time instrument and its tests; the build behind its switch | The count and the pinned read |
| A, I | Nothing | All of it |

**Complements**, labelled `laptop-dev`, counted toward no score:

| Issue | What | Why it is here |
|---|---|---|
| #1787, #1789, #1791 | Small-field attribution, a MinRank modelling generator, GF(16) and GF(256) readiness | They need no bench hour and decide whether #1793 is ever scheduled |
| #1224, #1034 | Multidegree F4 on verified bilinear inputs | Bilinear is the one row that 32 workers do not help and msolve leads by 1.54 |
| #1795 | A 56-worker arm on seven CCDs | The only clean way to a figure above 32; read once, at integration, if it qualifies |
| #1800, #1801 | The command line's time outside the engine; a count of reductions per product at BN254 | Each was a complement of M41 that was never filed |
| #1747 | References for Anemoi and the BabyBear and BN254 models | An owner decision that widens the permutation frontier |

**Writers are sequential** where they share a function: the dispatcher and `limits.rs`, R only;
`QuotientAlgebra`'s construction, O only; the Wiedemann route, W, then S; the signature
route's stages, T after R. Each package comments its files on the tracker before it starts.

**Outside the milestone:** every read at 64 workers; small-field kernels; the interreduction
lane; the probabilistic quadrants; lex route selection (#1188); a second conversion algorithm.

## 5. Panel

- **`T-PT1` families, scored for P:** R7 permutation models (Poseidon2 at Goldilocks and
  KoalaBear, Feistel-MiMC at 2⁶⁴ − 59) and R8 the coupled AIR chain, with planted MQ as the
  dense control. Package A declares which rungs are development and which confirmation.
- **A seed with no base-field point is not a P row (#1827).** A permutation row is a CICO
  slice, not a planted system: with as many constraints as free inputs its variety has about
  one point over the base field on average, and none with probability about 1/e. Before a P
  row's first timed read, each arm that runs it reads existence. If they agree that it has no
  point over its field, the row is kept and reported as the time to decide (outcome
  `no-base-field-point`, as M41's records already carry it), enters no P figure, and the next
  seed of the same shape that has a point takes its place: s2, then s3, …, skipping s1, the
  confirmation seed; an empty confirmation seed is replaced by the first seed with a point that
  no development row uses. The choice reads existence only, never a time. A model with no seed
  (Feistel-MiMC) has no replacement, and its rung is reported the same way. The campaign
  manifest marks such a row `"base_field_point": false` and its replacement `"replaces"`, and
  `tools/campaign_manifest.py check` enforces the rule. `pt-poseidon2-rf2-rp2-s0@koalabear` is
  such a row: Zeebra, grobx and Singular agree that none of its 729 points lies in KoalaBear,
  and s6 replaces it. At R_P = 3, s1 has none and s3 is the confirmation seed
  (`koalabear-point-seeds.md`).
- **Conversion rows, reported for C:** Katsura-13 to -15 at 2⁶⁴ − 353 (dense) and Feistel-MiMC
  9 rounds (sparse), as M41 F read them.
- **`T-GB` rows, held and guarded:** M41's seven panel rows and M40's 24 guard rows.
- **Worker counts:** 1, 8, 16 and 32, each on whole CCDs with SMT siblings idle. Thirty-two
  workers take four CCDs, so no session is whole-box and other agents keep four CCDs.
- **Tier.** The campaign manifest's, unchanged: discovery is 30 minutes and 64 GiB, a selected
  attempt 4 hours and 256 GiB, with M41 §5's promotion rule. A selected attempt runs at 16
  workers unless the rung below was fastest at 32.
- **Limits are explicit.** Every read states the tier's limits until R's derived share passes
  its adoption (#1759).

## 6. Gates (pre-declared)

M41 §6 carries over: the guards against Z0 (1.02×), the memory gate (1.10× of Z0's peak, and no
completed rung stops), the frontier rule, the speed-claim rule (nine clean pairs on a held-out
row), and "a failed go rule is a reject". New here:

- **The regret rule (R's adoption).** On every panel row and every count, the dispatcher's call
  is within 1.10× of the fastest forced route at that count. On the equality corpus every
  digest is unchanged, and no M40 guard row is slower than 1.02× of Z0.
- **R's derived share.** With only a ceiling stated, every rung that completes under the
  tier's explicit limits completes, or stops with a typed stop under the ceiling.
- **Conversion equality.** A conversion change returns the same lex basis as the route it
  replaces on the equality rows, and every point is checked by the row's independent verifier.
- **W's adoption.** On every conversion row the default conversion route is within 1.10× of
  the faster forced route, and no row's conversion is slower than 1.02× of Z0.
- **O's go rule.** The count names one structure holding at least half of the peak.
  **Adoption:** peak RSS at 8 workers at most 6× the operators' bytes on Katsura-13 and -14,
  Katsura-14 completes in the discovery tier, and operator construction is no slower than 1.05×.
- **S's adoption.** The scalar sequence at its fastest count takes at most 0.50 of its
  one-thread time on a held-out row with D ≥ 4,096. **The dependence build's go rule:** the
  count puts at least 60% of the stage in work that can be split.
- **T's go rule.** One term holds at least 20% of the 32-worker call on two workstation rows.
  **Adoption:** at least 1.10× on the 32-worker call on those rows, inside the memory gate.
- **P's baseline is frozen before W, O, S or R merges.** A P ratio follows the speed-claim
  rule's pairing; with fewer pairs it is labelled a single read.

## 7. Success tiers

- **Research delivered:** 0, A and I complete; P has a frozen baseline; every package has an
  adopt, defer or reject; the frontier table has a selected-tier column.
- **Rules:** R adopted. MinRank d=3 q=8 and Poseidon2 R_P = 3 meet the regret rule at 32 workers.
- **Frontier moved:** three families complete a rung above M41's, and every family's first
  uncompleted rung has an outcome class other than *held* or *selected*.
- **Conversion fits:** Katsura-14 converts inside the discovery tier.
- **A point at 16,807:** Poseidon2 R_P = 3 at Goldilocks returns a verified point inside the
  discovery tier at the default route.
- **P met:** on held-out rows of two families, one of them R7 or R8, time to a verified point
  is at most 0.67 of the frozen baseline's.
- **Workers pay at 32:** M41's bar, 0.60 of the 8-worker time on every workstation row.
- **W held:** W31 and W64 at the fastest counts are no worse than at Z0, and the one-worker and
  8-worker readings are published beside them.
- **Katsura-15 converts:** stretch, under the selected tier.

The 0.67, 6× and 0.50 bars have no measurement behind them and are accepted provisionally:
package A proposes final values from Z0 once, before any build is entered (§11.5).

## 8. Budget and stopping

40 bench-session hours, none whole-box: 0 1, A 14 (of which at most 10 on selected attempts),
R 4, W 2, O 3, S 4, T 4, I 6, reserve 2. M41 spent about 29 of 48. A selected attempt is capped
at its tier and counts whether it completes or not; package A stops entering them at 10 hours
and records the rungs it did not reach. Three repetitions a confirmation cell; frontier rungs
are single attempts and labelled so.

A go rule that fails returns its hours. One initial experiment and one corrective iteration per
package. Insufficient evidence at the cap is *defer*. Every build is `--release` and finishes
inside ten minutes (#1462). A job that is submitted is watched until it runs: M41's package Q
held two CCDs for ten idle hours.

## 9. Order

```
0 (laptop) ────► A ─┬─► R (count ─► rules ─► pinned) ──► T (count ─► build? ─► pinned) ─┐
                    ├─► O (count ─► bound ─► pinned) ───────────────────────────────────┼─► I
                    ├─► S (team product ─► dependence count ─► build?) ─────────────────┤
                    └─► W (rule ─► both routes forced ─► pinned) ───────────────────────┘
```

0 starts now and needs no bench hour; so do the laptop stages of R, W, O and S. A's baseline
comes before any of them merges. R lands before T's count, because the team cap and the
abandoned attempt would otherwise be what T measures.

## 10. Risks

- **The baseline may be Zeebra's own route.** If no comparand returns a verified point on a
  row, P is a ratio to Z0. It is then a gain of this milestone and not a standing, and §13
  says which.
- **A comparand's pipeline may not accept a row.** Whether msolve runs a 64-bit prime is not
  checked here; if it does not, Goldilocks rows have grobx or nothing.
  Package 0 finds out before A spends an hour.
- **Selected attempts are four hours each.** Six of them are more than the 10 hours allotted
  if most run to the wall. A orders them by the headroom of the rung below.
- **The frontier rule may stop the permutation ladder first.** A rung at or past a published
  attack is not run here. That family's frontier then ends on the rule, and is reported so.
- **R changes the default route on rows no gate reads.** The equality corpus and the guards
  are the protection; a row whose route changes is listed in R's note.
- **O and S were started before the baseline exists.** Their builds may merge behind switches;
  a default changes only after A's baseline is frozen and the read is taken against it.
- **The dependence stage may not split.** It is cubic dense linear algebra on a matrix that is
  built as it is reduced. Then S adopts the sequence alone and the stage stays the bound on
  the classical route.
- **The panel is still small.** Seven `T-GB` rows and about five `T-PT1` rows, one seed each.
  Package A adds a second seed where a row is under ten minutes.
- **Capping at 32 leaves *the machine pays* unscored again.** That is accepted (§11.3).

## 11. Owner decisions (2026-12-09)

The owner accepted the plan with the default in each. Each alternative named is the one not
taken.

1. **Focus: solving, routing rules and the frontier.** The alternatives are a small-field
   milestone (#1793) or another one-worker milestone on dense MQ.
2. **P is scored.** M41 decision 8 kept it reported, twice. The alternative keeps it reported
   and scores only the tiers of §7 that name a row.
3. **Every scored read stops at 32 workers**, with no whole-box session; 56 workers are read
   once at integration if #1795 qualifies. The alternative keeps 64 in the panel and settles
   #1762 first.
4. **W is stated at one worker, at 8, and fastest against fastest**, as package A proposed.
   The alternative keeps fastest against fastest alone.
5. **The bars of §7 are provisional** until package A proposes final values from Z0.
6. **The interreduction lane stays off.** Package Q read it at 1.11–1.15× against a 1.15× bar.
   The alternative adopts it below the bar after the full nine-pair read.
7. **Small fields are laptop complements only** this milestone.
8. **The budget:** 40 hours, at most six selected attempts in 10 of them.
9. **Which rungs A attempts under the selected tier.** Default: dense MQ-16 at 2³¹ − 1 and at
   Goldilocks, MinRank d=3 q=9, bilinear 8×8 at BabyBear, Poseidon2 R_P = 4 at Goldilocks and
   the AIR chain at height 2, each subject to the promotion and frontier rules.

## 12. Report

Written by I as §13 of this file, in M41 §13's form, with two additions: the P table against
the frozen baseline, and a selected-tier column in the frontier table.
