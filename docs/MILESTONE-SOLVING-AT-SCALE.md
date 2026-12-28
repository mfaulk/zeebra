# M42 — Solving at Scale: Conversion, Routing Rules and the Frontier Not Yet Attempted

**Status:** reported 2026-12-11 (§13), scored *rules*: R's three rules and S's team of sixteen
adopted, W, O and T deferred behind switches, *P met* missed with one family of two. Accepted
2026-12-09 with the default in each of §11's decisions. §13's own figures are measured at
`73c40399` beside `610eb940`.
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
  (`koalabear-point-seeds.md`, moved out in #2534).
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

## 13. Integration report (#1807)

**Two packages changed a default, and on one family they turn a deficit into a lead.** On
Poseidon2 at Goldilocks the default route returns a verified point in 4.2 s where grobx's exact
pipeline takes 29.0 s: 0.146 [0.145, 0.146] of the frozen baseline on a held-out seed, nine
pairs, from 1.03–1.06 at Z0. R's rule removed an abandoned attempt from the basis and S's team
took the scalar sequence off one thread. The same row at quotient dimension 16,807 now returns
a point in 5.4 minutes, inside the discovery tier, where no pipeline did at Z0.
**P is not met.** The tier asks for two families at 0.67. Poseidon2 at KoalaBear is 1.45 of the
baseline on its held-out seed, the dense control is 0.99–1.01 of Z0 where the baseline is
Zeebra's own, and 2.21 behind grobx at GF(31).
**Three packages stopped one clause short of a default.** W's routing rule, O's memory bound and
T's team for the pair loop are on `main` behind switches, so Katsura-13 and -14, and bilinear
at 32 workers, read at F as they did at Z0. One conversion row is slower than at Z0: the sparse
row converts at 1.10 of Z0's time at every count (#1864).

### 13.0 Header

- **F:** `origin/main` at `73c40399` (tag `measured/1807-f`), the merge of package T's pull
  request. The scored arms are package A's command lines: `point_pipeline.py run --arm zeebra`
  (`m34_matrix --task point --stages --engine adaptive` with the discovery tier's flags) for
  `T-PT1`, and the tier's explicit limits with the ceiling stated for `T-GB` and `T-GB-conv`.
  Built as plan §8 has it: a `git archive` of F, an empty target directory,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (SHA-256 `c3d3977b…`).
- **Z0:** `610eb940` (tag `measured/1804-z0`), rebuilt from the tag the same way; its SHA-256
  is package A's, `772262ed…`. Read in the same jobs as F with arm order rotated.
- **Between Z0 and F, three merges changed what a default caller runs:** R's three rules
  (#1846), S's team of sixteen for the Wiedemann route (#1865), and the certificate's products
  on that team (#1838, merged with the team at 1). Two more changed the command line only
  (#1820, #1861). Everything else in `src/` is behind a switch that is off in every preset:
  W's rule, O's border ceiling, S's dependence team, T's pair-loop team, the interreduction
  lane's small-prime case (#1852), two dispatcher rules for bilinear shapes (#1857, #1866), a
  coprime stop (#1831) and an accumulator pass (#1862).
- **After F:** #1879 (#1874, a follow-up to T's team) and #1876 merged while this read ran.
  #1879 leaves `pairs_team` off, so it changes no default; neither is in any figure here.
- **Comparands.** P's baseline, grobx's exact lex pipeline at 8 workers, was run again in the
  same jobs as the Zeebra arms, so every P ratio is paired. W's comparands were **not** re-run:
  §13.4 divides this session's Zeebra medians by M41 package A's grobx and msolve medians of
  2026-12-08, as package A's W table did.
- **Host and mode:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-11
  00:07–03:57 UTC, through `tools/bench-job` on reserved CCDs 1–4 (CPUs 8–39), whole CCDs, SMT
  siblings idle. At most 32 workers; no whole-box session. **Dev mode** for every job above 8
  workers, **publication mode** for the guards (§13.9 says why). 661 attempts, none flagged;
  no other session was building or measuring, and all 661 also met publication mode's two
  extra rules.
- **Repetitions:** nine on the held-out P rows; three elsewhere; one on Katsura-13 and at
  D = 16,807. Eleven panel cells have two pairs (§13.9). An interval over three pairs
  understates the spread.
- **Measured at:** `73c40399` beside `610eb940` (§13.3–§13.6). Every other figure is quoted
  from the note named beside it and keeps that note's commit and mode.
- **Evidence:** [`research/1807-integration/`](../research/1807-integration/README.md); every
  figure of §13.3–§13.6 is in its generated `tables.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | 0, A and I complete; P has a frozen baseline (`m42-a-z0.md` §3.1); every package has an adopt or a defer (§13.2); the frontier table has its selected-tier column (§13.7) |
| **Rules** (R adopted; MinRank d=3 q=8 and Poseidon2 R_P = 3 meet the regret rule at 32 workers) | **met**, on R's read | 1.019 and 1.009 of the fastest forced route at 32 workers, three pairs each, at `8d7c24db` (`m42-r-adoption.md` §2). At F MinRank reads 18.8 s at 32 workers, 1.003 of Z0 (§13.4); the Poseidon2 panel row was not read at F |
| **Frontier moved** (three families a rung up; no first uncompleted rung *held* or *selected*) | **missed** | Two families complete a rung: bilinear 8×8 and MinRank q = 9. Eleven ladders still end on a rung nobody attempted (§13.7) |
| **Conversion fits** (Katsura-14 converts inside the discovery tier) | **missed at the default; met behind either switch** | At Z0's and F's default the classical walk is stopped at 64 GiB. With `--border-ceiling` it completes in 1,570.9 s (O); under W's rule in 121.3 s at a 5.2 GiB peak. One attempt each, neither at F |
| **A point at 16,807** (Poseidon2 R_P = 3 at Goldilocks, verified, discovery tier, default route) | **met, on the development seed, single reads** | 326.5 s at 32 workers and 388.1 s at 16, 7.6 GiB (§13.3). The confirmation seed has no base-field point |
| **P met** (0.67 of the frozen baseline on held-out rows of two families, one R7 or R8) | **missed: one family of two** | Poseidon2 at Goldilocks 0.146 [0.145, 0.146], nine pairs. Poseidon2 at KoalaBear 1.451; the dense control 0.99–1.01 of Z0 and 2.21 at GF(31) (§13.3). R8 has no row in reach |
| **Workers pay at 32** (0.60 of the 8-worker time on every workstation row) | **missed** | 0.30–0.50 on five of six rows; bilinear 4×12 is 0.79, as at Z0 (§13.4). T's build is off |
| **W held** (W31 and W64 at the fastest counts no worse than at Z0; one worker and 8 beside them) | **met at the fastest counts on the six rows read** | F is 0.989–1.003 of Z0 at 32 workers, paired (§13.4). The 8-worker reading is beside it; the one-worker reading is R's, at `8d7c24db`, not F's |
| **Katsura-15 converts** (stretch) | **not attempted** | – |
| **Guards** (§6), F against Z0 | **hold on 25 of 26 cells read; half the rows not read** | BabyBear: 0.978–1.022 of Z0. One cell is over 1.02: MQ-11 at 8 workers, 1.022 [1.015, 1.024] on three pairs of a 0.24 s call. The eleven rows at 2⁶⁴ − 59 were not read at F (§13.5) |
| **Memory gate** (1.10× of Z0's peak) | **holds where read** | F's peak is within 3% of Z0's in every panel, conversion and guard cell (§13.4–§13.6) |

**M42 is scored _rules_.** *Research delivered*, *rules* and *a point at 16,807* are met, the
last on single reads of a development seed. *P met* is missed with one family far inside its
bar and the other outside it, package A proposed recording it as out of reach, on arithmetic that counted the
conversion and not R's rule on the basis. *Frontier moved*, *conversion fits* and *workers pay at 32* are missed.

### 13.2 Package dispositions

| Package | Disposition | Gate figures, and what changed along the way | PR |
|---|---|---|---|
| 0 #1803; #1799, #1680 | **done** | Drivers that run msolve's and grobx's whole pipeline to a verified point on one clock; stage clocks in the point task's reply; forced-route arms and 32-worker presets. msolve runs no prime of 2³¹ or more and its parametrization none above 1,515,531,529, so only the GF(31) control has three pipelines. #1803 is still open | #1819, #1821, #1823 |
| A #1804 | **done**: Z0 frozen at `610eb940` | The P baseline on seven development rows (§13.3); the three bars proposed unchanged, with P recorded as out of W's, O's and S's reach. Four selected-tier attempts of the six allowed: two complete, two run to the 4-hour wall, dense MQ-16 not reached (§13.7). 13.1 hours of 14 | #1834, #1863 |
| R #1805 | **adopt**: `sparse_high_degree`, `narrow_by_terms` and `resident_live_share` on by default | Regret rule: the dispatcher is within 1.076 of the fastest forced route on all seven panel rows at 1 to 32 workers (bound 1.10; three pairs a cell at most). Guards: no M40 row over 1.02 of Z0 (largest cell median 1.017 on 248 pairs, 1.015 on 187 after a rebase). Ceiling only: 7 of 7 panel rows complete. The fourth rule, a team sized by the work done, was rejected on its count. Measured at `8d7c24db` and `91b9929f` | #1815, #1868, #1846 (`d97b87a6`) |
| W #1233 | **defer**: `DenseOperatorRule::OperationCount` stays off; #1835 stays open | Regret clause met where read: the rule's default is 1.00 of the faster forced route on Katsura-13 and -14 and on the sparse row. The Z0 clause is **not met**: Feistel-MiMC 9 rounds converts at 1.076 [0.998, 1.090] of Z0 at 8 workers (nine pairs) against 1.02. The miss is the certificate's one-thread path since #1828 (#1864), with and without the rule. Read on a team of 8, before S set 16; one worker and 32 workers not read. Measured at `49757a2a` | #1816, #1869; #1835 open |
| O #1778 | **defer**: `--border-ceiling` stays opt-in | Go rule met (the closure's monomial-keyed rows hold the peak). Adoption: Katsura-13 peak 5.91× its operators (Z0 19.90×) with construction at 0.954; Katsura-14 completes in the discovery tier in 1,570.9 s where the default is stopped at 64 GiB, at **6.24×** against the gate's 6×, one attempt. Both arms are the Z0 binary. The read at a ceiling near 6× the operators was not taken | #1813, #1869 |
| S #1779 | **adopt**: `wiedemann_workers = 16` in the recommended preset. **Defer**: `dependence_workers` stays 1 (#1845) | Gate: the scalar sequence at 8 members is 0.141 of one thread and at 16 is 0.093, on the held-out row at D = 16,807 (bound 0.50; one pair each). Sixteen is 0.68–0.70 of eight. The dependence build's go rule passed (77–82% of the stage can be split) and it reads 0.515 and 0.365 of Z0's conversion on Katsura-13 at 8 and 16 workers, the only row read. Measured at `49757a2a`. The 32-member cell was never read | #1802, #1837, #1838, #1865 (`02383882`) |
| T #1806; #1798 | **defer**: `SignatureTuning::pairs_team` merged off by default; next build #1874 | Go rule **met on a six-row reading**: bookkeeping holds 31%, 29% and 46% of the 32-worker call on bilinear 4×12 and the two planted MQ-20 rows. On the issue's four rows it holds on bilinear alone and the rule fails, as at M41; the two rows were added before any read. Adoption (1.10× at 32 workers on those rows, nine pairs): 1.33×, 1.15× and **1.09×**; guards not read; one rejection count kept only in sum. Measured at `9b409cbc` and `d3a2bfdb`. The idle-time instrument is retired | #1814, #1873 (`73c40399`) |
| I #1807 | **done**: this report | §13.3–§13.6 | this PR |

T used its one experiment and its one corrective iteration (plan §8). W's and O's misses are
one clause each: 1.076 against 1.02, and 6.24 against 6.

### 13.3 P: time to one verified point against the frozen baseline

One clock for every arm, `point_pipeline.py`'s `total_ns`, from the frozen record to the first
point the row's independent verifier accepts. The Zeebra arm is F's default route at its fastest
count of those read; the baseline is the pipeline package A froze, run again in the same job, so
each ratio is paired by repetition. Seconds are medians; the interval is the paired bootstrap's
95%; `n` is the number of clean pairs. Dev mode on the reserved CCDs, no attempt flagged.

**Held-out rows** (package A's confirmation split, not timed before this read; nine pairs):

| Row | Family | Frozen baseline | s | F at | s | P at F | Paired (n) | F ÷ Z0 at 32 (n) |
|---|---|---|--:|--:|--:|--:|---|---|
| `pt-poseidon2-rf2-rp2-s1@goldilocks` (D = 2,401) | R7 | grobx at 8 | 28.96 | 8 | 4.22 | **0.15** | 0.146 [0.145, 0.146] (9) | 0.140 [0.140, 0.141] (9) |
| `pt-poseidon2-rf2-rp3-s3@koalabear` (D = 2,187) | R7 | grobx at 8 | 13.87 | 8 | 20.11 | **1.45** | 1.451 [1.444, 1.455] (9) | 0.899 [0.899, 0.900] (9) |
| `mq-dense-16-s16@babybear` | planted MQ | Zeebra at Z0, 32 (gain) | 0.33 | 32 | 0.33 | 1.01 | 1.014 [0.995, 1.023] (9) | the same figure |
| `mq-dense-18-s18@goldilocks` | planted MQ | Zeebra at Z0, 32 (gain) | 2.66 | 32 | 2.64 | 0.99 | 0.992 [0.980, 1.017] (9) | the same figure |
| `mq-dense-20-s1020@gf31` | planted MQ | grobx at 8 | 8.76 | 32 | 19.33 | **2.21** | 2.210 [2.196, 2.220] (9) | 1.001 [0.996, 1.004] (9) |

**Development rows** (three pairs, a confirmation of package A's table and not a speed claim):

| Row | Frozen baseline | s | F at | s | P at F | Paired (n) | P at Z0 (A) | F ÷ Z0 at 32 (n) |
|---|---|--:|--:|--:|--:|---|--:|---|
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | grobx at 8 | 28.96 | 8 | 4.22 | 0.15 | 0.146 [0.146, 0.146] (3) | 1.06 | 0.141 [0.140, 0.141] (3) |
| `pt-poseidon2-rf2-rp2-s2@goldilocks` | grobx at 8 | 28.97 | 8 | 4.22 | 0.15 | 0.146 [0.145, 0.146] (3) | 1.03 | 0.140 [0.140, 0.141] (3) |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | grobx at 8 | 13.88 | 8 | 20.15 | 1.45 | 1.452 [1.442, 1.455] (3) | 1.73 | 0.898 [0.897, 0.900] (3) |
| `pt-poseidon2-rf2-rp3-s2@koalabear` | grobx at 8 | 13.87 | 8 | 20.15 | 1.45 | 1.453 [1.439, 1.459] (3) | 1.77 | 0.900 [0.899, 0.901] (3) |
| `mq-dense-18-s18@m31` | Zeebra at Z0, 32 (gain) | 1.57 | 32 | 1.58 | 1.00 | 0.997 [0.985, 1.012] (3) | 1.00 | the same figure |
| `mq-dense-18-s18@w59` | Zeebra at Z0, 32 (gain) | 2.73 | 32 | 2.70 | 0.99 | 0.987 [0.986, 1.017] (3) | 1.00 | the same figure |
| `mq-dense-18-s18@gf31` | grobx at 8 | 1.21 | 32 | 2.16 | 1.79 | 1.792 [1.791, 1.822] (3) | 1.63 | 1.002 [0.990, 1.005] (3) |

- **Poseidon2 at Goldilocks is 0.15 of grobx's pipeline, from 1.03–1.06 at Z0.** The basis is
  1.7 s where Z0's was 25.3 s: R's `sparse_high_degree` rule no longer starts the signature
  attempt the dispatcher abandoned. The conversion is 2.2 s against 6.4 s: S's team takes the
  scalar sequence from 4.6 s to 1.4 s. grobx's pipeline is 4.3 s of basis and 24.5 s of
  conversion. The held-out seed reads as the two development seeds do, to three places.
- **Poseidon2 at KoalaBear is 1.45, from 1.73–1.77 at Z0, and still behind.** The gain is S's
  alone (conversion 5.9 s to 2.2 s). The basis is 17.5 s against grobx's 7.1 s and did not
  move from Z0's 17.3 s: `sparse_high_degree` asks for generators of degree 5 or more, and
  KoalaBear's S-box has degree 3 (#1878). Eight workers are the
  fastest count; one worker reads 24.3–24.5 s and 16 and 32 read 22.9 s.
- **The dense control did not move**, as package A predicted: it is a basis alone, and no
  package that changes a basis kernel was adopted (T is deferred). F is 0.99–1.01 of Z0 on all
  five control rows. At GF(31) grobx's pipeline leads by 1.79 and 2.21.
- **P at GF(31) reads 1.79 here and 1.63 in package A's table on the same row.** F is 1.002 of
  Z0 in this job, so Zeebra's side did not change; grobx's pipeline reads 1.21 s here and
  1.38 s in A's session beside other agents. The paired figure of this session is the one to
  keep.
- **Which pipeline is frozen on a held-out control row** is read off the development row of
  the same width: Zeebra's own route at Z0 at 31 and 64 bits (a gain, not a standing), grobx
  at GF(31). At Goldilocks grobx's pipeline takes 15.9 s on the held-out control, 6.0× F's.

**D = 16,807** (single reads, F's default route, discovery tier, dev mode):

| Row | Workers | Outcome | Total (s) | Basis (s) | Conversion (s) | of which sequence (s) | Peak |
|---|--:|---|--:|--:|--:|--:|--:|
| `pt-poseidon2-rf2-rp3-s0@goldilocks` | 16 | verified point | 388.1 | 171.6 | 212.9 | 136.3 | 7.6 GiB |
| | 32 | verified point | 326.5 | 112.3 | 210.7 | 135.5 | 7.6 GiB |

- **A verified point at D = 16,807 inside the discovery tier**, in 5.4 minutes at 32 workers
  against the tier's 30. There is no P ratio: the frozen grobx pipeline ran to its 1,740 s
  deadline on this row at 16 workers (`m42-a-z0.md` §3.2) and was not run again, and the Zeebra
  arm was not read at Z0. At `8548a407` it stopped in the scalar sequence at 25,024 of about
  33,600 products (M41 §13.6).
- **It is the development seed.** The declared confirmation seed, s1, has no base-field point:
  package S's read of it converted in full and returned `point: none`
  (`m42-s-adoption.md` §1). By plan §5 the next seed with a point that no development row uses
  would take its place; none was looked for, since each existence read at this size is five
  minutes of 32 workers.
- **The conversion does not gain from 16 to 32 workers** (212.9 s and 210.7 s): the sequence's
  team is 16 at both. The 32-member cell that package S left open was not read.

### 13.4 The panel at F, and W

Median library call in seconds at F, dev mode; the pairs of F ÷ Z0 are in the last columns.
Eleven of the eighteen cells have two pairs (§13.9).

| Row | 8 | 16 | 32 | 32 ÷ 8 | Peak at 32 (GiB) | F ÷ Z0 at 8 / 16 / 32 |
|---|--:|--:|--:|--:|--:|---|
| bilinear 4×12, BabyBear | 36.0 | 30.5 | 28.6 | 0.79 | 1.3 | 0.997 / 0.997 / 0.989 |
| MQ-14, BabyBear | 46.8 | 27.1 | 18.8 | 0.40 | 10.1 | 1.003 / 1.004 / 0.998 |
| planted MQ-20, 2³¹ − 1 | 24.5 | 16.2 | 12.4 | 0.50 | 1.5 | 1.002 / 1.002 / 0.990 |
| MQ-13, Goldilocks | 17.9 | 9.6 | 5.8 | 0.32 | 2.8 | 0.999 / 1.004 / 0.995 |
| planted MQ-20, GF(31) | 56.2 | 31.3 | 19.3 | 0.34 | 0.9 | 1.000 / 1.002 / 1.001 |
| MinRank d=3 q=8, GF(32003) | 62.7 | 32.8 | 18.8 | 0.30 | 4.7 | 0.998 / 0.999 / 1.003 |

- **On these six rows F is Z0**: 0.989–1.004 in every cell, one basis digest a cell from both
  trees, the signature route on the caller's team at every count, and the same peak. R's rules
  change the route of none of them, and the team cap's condition (#1796) was already in Z0.
- **The seventh panel row, Poseidon2 R_P = 3 at Goldilocks, was not read at F.** It is the row
  R's rule moves: 119.7 s at 32 workers at `8d7c24db` against 538.3 s at Z0, three pairs and a
  single read, dev mode (`m42-r-adoption.md` §2). The point task on the same system at F
  spends 112.3 s in its basis at 32 workers (§13.3), which agrees with it.
- **One worker was not read at F.** R's single reads of the dispatcher at one worker, at
  `8d7c24db`, are 77.8, 277.4, 131.3, 134.4, 414.5 and 488.6 s in the table's order.

**W**, this session's Zeebra median over M41 package A's comparand median of 2026-12-08
(cross-session; below 1 Zeebra is faster), F with Z0 beside it where it differs:

| Row | grobx: 8 workers | grobx: fastest ÷ fastest | msolve: 8 | msolve: fastest ÷ fastest |
|---|--:|--:|--:|--:|
| bilinear 4×12, BabyBear | 0.18 | 0.14 | 1.36 | 1.56 (Z0 1.58) |
| MQ-14, BabyBear | 1.64 (Z0 1.63) | 0.66 (Z0 0.65) | 0.04 | 0.04 |
| planted MQ-20, 2³¹ − 1 | 1.67 | 1.01 (Z0 1.02) | 0.82 | 0.60 |
| MQ-13, Goldilocks | 0.41 | 0.17 | unsupported | unsupported |
| planted MQ-20, GF(31) | 6.56 | 2.25 | 2.62 | 1.69 (Z0 1.68) |
| MinRank d=3 q=8, GF(32003) | 4.17 (Z0 4.18) | 1.25 | 0.27 | 0.17 |

Zeebra's fastest count is 32 on every row; grobx's is 8 or 16 and msolve's 16 or 32. W31 on
M41's three rows (bilinear, MQ-14, planted MQ-20) is a geometric mean of 0.45 fastest against
fastest, M41's figure, and 1.64 and 1.67 on two of the three at 8 workers. Package A's own Z0
table (`m42-a-z0.md` §5) reads the same cells 1–18% slower (bilinear at 32 workers: 34.1 s there, 29.0 s here); it
was taken beside three other packages' builds.

### 13.5 Guards on M40's rows

F beside Z0, three pairs a cell, **publication mode**, 156 of 156 attempts clean, one digest a
row. F ÷ Z0 on the library call, so above 1 F is slower:

| Guard | Rows | 1 worker | 8 workers |
|---|--:|---|---|
| BabyBear (E31, X31 rows) | 13 | 0.987–1.017, median 0.996 | 0.978–1.022, median 1.004 |
| 2⁶⁴ − 59 (E64 rows) | 11 | not read | not read |

- **One cell is over the 1.02 bound:** MQ-11 at BabyBear and 8 workers, 1.022 [1.015, 1.024],
  a 0.24 s call; the same row reads 1.017 at one worker. Package R met this pattern on short
  rows: cells that read 1.027–1.044 on one or three pairs read 1.003–1.009 on six to twelve
  (`m42-r-adoption.md` §5). This cell was not read again, so the guard is **not shown to hold
  on it**, and three pairs do not show that it fails.
- **The eleven 2⁶⁴ − 59 rows were not read at F.** R's read of all 48 cells on `91b9929f`, 187
  pairs, has no cell median over 1.02 (largest 1.015). Nothing that reaches a `T-GB` call at
  its defaults merged between that tree and F.

### 13.6 C: order conversion at F

Conversion clock in seconds, F's default beside Z0, dev mode.

| Row | D | Workers | Z0 | F | F ÷ Z0 (pairs) | Route at F | Peak at F (GiB) |
|---|--:|--:|--:|--:|---|---|--:|
| Katsura-13, 2⁶⁴ − 353 | 4,096 | 8 | 150.1 | 147.4 | 0.982 (1) | classical walk | 21.0 |
| | | 16 | 128.0 | 125.2 | 0.978 (1) | classical walk | 36.6 |
| | | 32 | 127.0 | 124.8 | 0.983 (1) | classical walk | 36.7 |
| Feistel-MiMC 9 rounds, 2⁶⁴ − 59 | 19,683 | 1 | 6.92 | 7.64 | **1.102** [1.102, 1.105] (3) | Wiedemann | under 0.1 |
| | | 8 | 6.92 | 7.64 | **1.105** [1.095, 1.106] (3) | Wiedemann | under 0.1 |
| | | 16 | 6.91 | 7.63 | **1.103** [1.101, 1.106] (3) | Wiedemann | under 0.1 |
| | | 32 | 6.93 | 7.64 | **1.102** [1.102, 1.107] (3) | Wiedemann | under 0.1 |

- **Dense conversion at the default is where Z0 left it.** Katsura-13 still takes the
  classical walk, declined by the Wiedemann route as `DenseOperator`, with a dependence stage
  of 99 s on one thread and a peak of 21–37 GiB. W's rule converts it in 18.1 s at 8 workers
  and S's dependence team takes the walk to 79.7 s (`m42-s-adoption.md` §2); both are off.
- **The sparse row is 1.10 of Z0 at every count**, with the same lex digest. This is a
  regression on `main` that no gate admitted. Package W read it as 1.076 on its candidate and
  traced it to the certificate's one-thread path since #1838 (#1864); F's figure is added
  there. The team of sixteen does not reach the row: its operator is under the team's gate.
- **Where S's team is reached, conversion fell by 2.7–2.9×** between Z0 and F inside the point
  task: 6.4 s to 2.2 s at D = 2,401, 5.9 s to 2.2 s at D = 2,187 (§13.3's stage clocks).
- **Not read:** Katsura-14 and -15 at F, any comparand's conversion, and a 32-member team for
  the sequence. grobx's conversion on the Poseidon2 point rows is in §13.3's pipeline: 24.5 s
  at Goldilocks and 6.5 s at KoalaBear against Zeebra's 2.2 s on both.

### 13.7 The frontier, with the selected tier

M41's table (M41 §13.6: package A's discovery ladders at `8acc419b`, one dev-mode attempt a rung,
8 workers) with the column plan §12 asks for. The selected-tier column is package A's, at Z0
`610eb940`: single attempts under 4 hours and 256 GiB with explicit limits
(`m42-a-z0.md` §9). **Nothing in this table was read at F.** A family package A did not enter
keeps its M41 class.

| Family, field | Largest rung in the discovery tier (M41) | First rung not completed, class | Selected tier at Z0 (single attempts) |
|---|---|---|---|
| R3 dense MQ, 2³¹ − 1 | 15 variables | 16, held | 16: not reached |
| R3 dense MQ, BabyBear | 15 | 16, held | not entered |
| R3 dense MQ, Goldilocks | 15 | 16, held | 16: not reached |
| R3 dense MQ, 2⁶⁴ − 59 | 15 | 16, held | not entered |
| R3 planted MQ, 2³¹ − 1 | 20 | 22, selected | not entered |
| R3 planted MQ, 64-bit | 18 | 20, selected | not entered |
| R3 planted MQ, GF(31) | 22 | 24, held | not entered |
| R3 MQ, GF(2) | 16 | ends | – |
| R6 bilinear, 31-bit | 7×7, 4×12 | 8×8, timeout | **8×8 completes** at BabyBear: 2,856 s at 32 workers, 27.8 GiB (publication mode) |
| R6 bilinear, 64-bit | 7×7, 4×12 | 8×8, timeout | not entered |
| R5 MinRank d=3, GF(32003) | q = 8 | q = 9, held | **q = 9 completes**: 640 s at 32 workers, 52.2 GiB |
| R5 MinRank d=2, GF(32003) | q = 10 | q = 11, selected | not entered |
| R5 MinRank d=2, 2³¹ − 1 | q = 10 | q = 11, selected | not entered |
| R7 Poseidon2 R_F=2, Goldilocks | R_P = 3 | R_P = 4, selected | R_P = 4: **timeout** at 4 hours, 32 workers, 78.0 GiB |
| R7 Poseidon2 R_F=2, KoalaBear | R_P = 3 | R_P = 4, selected | not entered |
| R7 Poseidon2 R_F=2, 2³¹ − 1 | R_P = 0 | R_P = 2, timeout | not entered |
| R7 Feistel-MiMC, 2⁶⁴ − 59 | 9 rounds | 10 rounds, selected | not entered |
| R8 Poseidon2 AIR chain, BabyBear | height 1 | height 2, held | height 2: **timeout** at 4 hours, 16 workers, 135.1 GiB |

- **Two families complete a rung above M41's**: bilinear 8×8 at BabyBear and MinRank d = 3 at
  q = 9. The tier *frontier moved* asks for three.
- **Two attempts are real stops, both on the wall.** Poseidon2 R_P = 4 at Goldilocks held
  76–78 GiB on one thread from the 33rd minute to the cap, so the stop is a serial stage and
  not memory. The AIR chain at height 2 reached 135.1 GiB, four times height 1's peak. Neither
  record has a stage split: both processes were killed at the cap and returned no reply.
- **Eleven of seventeen ladders still end on a rung classed held or selected that nobody
  has attempted**: dense MQ-16 at four fields, two of them on A's list and not reached
  inside its 10 hours (two attempts took 8.0 of them), and seven families that were not on
  plan §11.9's list. The two families that moved have a next rung (9×9, q = 10) with no
  class yet.
- **Both Z0 attempts on Poseidon2 predate R's rule.** At Z0 the dispatcher started and
  abandoned a signature attempt on this family; R_P = 4 was not run again with the rule on,
  so the timeout is Z0's and may not be F's.
- The comparand column exists on no selected-tier rung: no comparand was run under that tier.
  No permutation rung at or past a published attack was run (R_P = 4 at Goldilocks is 6 rounds
  against the 16 of the best attack carried out).

### 13.8 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| Poseidon2 at KoalaBear, to a point | 1.45 of grobx's pipeline; the basis is 17.5 s against 7.1 s and no rule reaches a degree-3 S-box | §13.3; #1878 |
| Small fields | the GF(31) control is 1.79 and 2.21 of grobx's pipeline; planted MQ-20 at GF(31) is 2.25 fastest against fastest and 6.56 at 8 workers; MinRank 1.25 and 4.17 | §13.3, §13.4; #1793 |
| Dense and planted MQ at equal counts, 31 bits | 1.64 and 1.67 of grobx at 8 workers | §13.4 |
| Bilinear at 32 workers | 32 ÷ 8 is 0.79; a serial pass is 42% and bookkeeping 31% of the call; msolve leads by 1.56 | §13.4; `m42-t-team-idle-count.md` §2; #1874, #1224 |
| Dense conversion at the default | Katsura-13 125–147 s and 21–37 GiB on the classical walk; Katsura-14 stopped at 64 GiB. W's rule: 18 s and 121 s | §13.6; #1835, #1864 |
| The sparse conversion row | 1.10 of Z0 | §13.6; #1864 |
| The point task at D = 16,807 | 210 s of a 326 s call is conversion, flat from 16 to 32 workers; the sequence is 135 s on a team of 16 | §13.3; #1845 |
| The frontier | Poseidon2 R_P = 4 and the AIR chain at height 2 run to 4 hours; eleven ladders not attempted | §13.7; #1764 |
| R8 | no pipeline returns a point at height 1 in the discovery tier; grobx's driver refuses the row | `m42-a-z0.md` §3.2; #1855 |
| Above 32 workers | no clean arm | #1795, #1762 |

### 13.9 Deviations, caveats, negative results and follow-ups

**Deviations from the plan.**

- **A default changed before its adoption read.** #1838 (#1828) put the Wiedemann certificate's
  products on the sequence's team and merged after Z0 with the team at 1 in every preset. Its
  one-thread path reads 1.26× of Z0 on an operator under the team gate (#1864), which is what
  holds W's Z0 clause at 1.076. No gate of §6 was read for it. It is on `main` and in F.
- **The interreduction lane is still off (§11.6); #1852 does not conflict with it.** #1852
  (#1840) widened `SignatureTuning::interreduction_lane` to primes up to 46,337 and left the
  switch `false` in every preset (`src/grobner/sigf4/mod.rs`; a test asserts it). Package R's
  note described it as "on by default", which it is not; the sentence is corrected in this
  pull request. R read the three rows it could reach on the rebased candidate at 0.979–1.004
  of the forced route, and F is 1.00 of Z0 on both GF(31) rows here, so no M42 ratio moves
  with it. Building on the lane is outside the milestone (§4) and was done as a laptop read.
- **The confirmation seed at D = 16,807 has no base-field point**, so the tier *a point at
  16,807* is read on the development seed (§13.3).
- **T's go rule is met on six rows and not on the issue's four** (§13.2). The plan's wording,
  *two workstation rows*, admits the six; a reader who holds T to the issue's row set reads a
  reject on the go rule, with the same code on `main` either way since the switch is off.
- **Package A read no confirmation row and I read no comparand on the panel.** W's ratios
  divide this session's Zeebra medians by M41 package A's comparand medians of 2026-12-08, as
  A's did. P's ratios are paired in one job.
- **56 workers were not read.** #1795 is open with no pull request, so no clean arm qualified;
  no read above 32 workers and no whole-box session was taken anywhere in M42.
- **Cut from this read**, to stay inside the bench cap: M40's eleven guard rows at 2⁶⁴ − 59,
  the Poseidon2 panel row, every one-worker panel cell, the 22 panel attempts the budget rule
  cut, and the 32-member team for the scalar sequence. Issue #1807 asks for the first three.
- **Not read at F:** the regret table (quoted from R at `8d7c24db` and `91b9929f`; no default
  that reaches a `T-GB` route merged after them), the stage table, the frontier, Katsura-14
  and the equality corpus (R's read, and PR CI on each merge since).

**Caveats on the figures.**

- **Dev mode.** Every job of this read above 8 workers ran in dev mode on reserved CCDs 1–4.
  Publication mode's start rule reads the machine-wide one-minute load, which a 16- or
  32-worker attempt of the job itself holds above 4, so the first job waited on its own
  attempts and was cancelled after three (`c620ca9cd45a`; #1856 item 2). No other session was
  measuring or building, and all 661 attempts also met publication mode's two
  extra rules; the figures are still labelled dev mode.
- **Pair counts.** Nine pairs on the five held-out P rows; three on the development rows, the
  sparse conversion row and the guards; one on Katsura-13 and both D = 16,807 cells. The
  panel job was stopped by the journal's budget rule at 86 of 108 attempts (#1856 item 1), so
  seven of its cells have three pairs and eleven have two. Only the held-out P rows meet the
  speed-claim rule.
- **The adoption reads of R, S, W and O are dev mode beside other sessions**, three pairs a
  cell at most (nine on W's sparse row and on T's three rows). S's gate is one pair, cleared
  by 3.5×. O's Katsura-14 figure is one attempt.
- **P's baseline is one comparand on one configuration**: grobx's exact lex pipeline at 8
  workers with FLINT's roots. msolve's pipeline runs GF(31) alone.
- **W, O and T leave their gains behind switches.** Katsura-13 converts in 18 s and Katsura-14
  in 121 s under W's rule, bilinear 4×12 gains 1.33× under T's team; none is what a default
  caller gets at F.

**Negative results.**

- **P is not met on two families.** KoalaBear's Poseidon2 basis is 2.5× grobx's and no rule
  reaches it; the dense control is a basis alone.
- **Workers pay at 32 is missed again**, on bilinear, where T's deferred build is the gain.
- **Poseidon2 R_P = 4 and the AIR chain at height 2 do not complete in 4 hours** at Z0.
- **The dependence stage, O's bound and T's team each stopped one clause short of a default.**

**Complements** (plan §4, `laptop-dev`, counted toward no score; none was started here):

| Issue | State | What exists |
|---|---|---|
| #1787 small-field attribution | open | the attribution note merged (#1842); the reuse rule for the small-prime lane is opt-in (#1844) |
| #1789 MinRank modelling generator | open | planted pencils in three modellings merged (#1830, #1836) |
| #1791 GF(16) and GF(256) readiness | closed | #1851, #1859 |
| #1224, #1034 multidegree F4 on bilinear | open | nothing merged in M42; T's count hands bilinear's serial pass to #1224 |
| #1795 56-worker arm | open | not started; the 56-worker read was not taken |
| #1800 the command line's time outside the engine | closed | #1820, #1861 |
| #1801 reductions per product at BN254 | closed | #1825; an off-by-default forward pass followed (#1862) |
| #1747 references for Anemoi and the BabyBear and BN254 models | open | an owner decision, not taken |

**Follow-ups.**

| Follow-up | Where |
|---|---|
| The certificate's one-thread path, 1.26× of Z0; then W's rule read again on a team of 16, and #1835 | #1864, #1835 |
| `dependence_workers`: the pinned read on every conversion row, a team that outlives a reduction | #1845 |
| O: Katsura-14 at a ceiling near 6× its operators | #1778 |
| T: the guards on the team, then the default. #1879 merged the marks and the exact rejection split after F | #1874 |
| Poseidon2 at KoalaBear: a basis 2.5× grobx's at degree 3, which `sparse_high_degree` does not reach | #1878 |
| Poseidon2 R_P = 4 at Goldilocks with R's rule on; dense MQ-16; the eleven ladders not entered | #1764 |
| Feistel-MiMC has no point row above 3 rounds | #1854 |
| grobx-driver refuses the 314-variable AIR row | #1855 |
| bench-job's budget rule, publication mode beside 16- and 32-worker attempts, the index's count line | #1856 |
| Forced conventional F4 runs past `--wall-s` | #1870 |
| A Singular test fails under `ZEEBRA_REQUIRE_MSOLVE=1` | #1871 |
| A clean arm above 32 workers | #1795, #1762 |
| Small fields: 1.79–2.21 behind grobx's pipeline at GF(31) | #1793 |

**Release.** Prepared as 0.8.0 from this report's commit in its own `chore(release)` pull
request, left open: the fragments in `changelog.d/` include route changes and struct fields
(#1805, #1779), so the version is a new `y`. Publishing is the owner's decision.

### 13.10 Budget

Bench hours against §8 (40, none whole-box). A's, T's and I's figures are session hours from
their notes; R's, S's, W's and O's notes state none, so theirs are the child wall summed over
their committed records, which is a lower bound on a session. R, S, W, O and T ran on CCDs
beside package A's reservation, so the rows overlap in time.

| Package | Spent | Budget | What |
|---|--:|--:|---|
| 0 | 0 | 1 | smoke only, unpinned |
| A | 13.1 | 14 | 4.0 for the baseline, the panel and the guards; 9.07 of 10 on four selected attempts |
| R | 6.5 | 4 | 993 attempts: the panel beside two forced routes, the guards on two candidates and their re-reads |
| W | 0.3 | 2 | 55 attempts; its Katsura-13 cells are in S's records |
| O | 0.7 | 3 | 8 attempts, two of them Katsura-14 |
| S | 2.3 | 4 | 47 attempts, one of them the 40-minute one-thread sequence |
| T | 1.8 | 4 | 192 attempts |
| I | 3.8 | 6 | 00:07–03:57 UTC under one reservation; 661 attempts, 3.5 hours of child wall |
| **Total** | **about 28.5** | **40** | |

R's records hold 2.5 hours more than its allotment; its guards were read on two candidates and
re-read on the cells near the bound. The integration
read was cut at 3.8 of its 6 hours, with the cells of §13.9 not read. No
reservation was left standing: this session's was released at 03:57 with no job queued.

### 13.11 What the next plan stands on

- **A rule and a team moved one family from behind to 6.9× ahead on a point task, with no
  kernel change.** Bet B1 holds on Poseidon2 at Goldilocks. It does not transfer by itself:
  the same family at KoalaBear has a degree-3 S-box, the rule does not fire, and the basis
  there is 2.5× grobx's.
- **Three gains are built and off.** W's rule (Katsura-13 at 0.12 of Z0, Katsura-14 inside the
  tier) waits on a 10% regression in the certificate (#1864); O's bound on one more read; T's
  team on #1874 and the guards. Each is a default flip with a pinned read, not a new build.
- **P needs a basis gain, not a conversion gain, on every row where it is still missed.** At
  KoalaBear the conversion is already a third of grobx's; on the dense control there is no
  conversion.
- **Conversion at D = 16,807 is now the larger half of the call** and does not gain past 16
  workers. The sequence's team and the dependence team (#1845) are where that row moves next.
- **The frontier's first real stops are named**: a one-thread stage at 76 GiB on Poseidon2
  R_P = 4, and memory growth of 4× a rung on the AIR chain. The first was read before R's rule
  and should be read again before anything is built on it.
- **Bookkeeping holds 29–46% of the 32-worker call on three rows**, and the team for it gains
  1.09–1.33×. *Workers pay at 32* turns on bilinear alone, whose serial pass (#1224) is larger
  than its bookkeeping.
- **The small fields are still the weakest standing** and still have no package (#1793).
- **Measurement.** Publication mode cannot run a 16- or 32-worker job as written (#1856), and
  the journal's budget rule cut one job here and two of package A's. Both cost hours in M42.
