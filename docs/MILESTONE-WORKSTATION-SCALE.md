# M41 — Workstation Scale: Cryptographic Rows, 64 Cores, and the Limits That Stop Them

**Status:** accepted 2026-12-07 with the default in each of §11's decisions; amended the same day
(§11a): solving is reported on a defined clock, and the tiers are the campaign manifest's.
**Reported 2026-12-09 (§13): scored *research delivered*; no engine change adopted.** §13's own
figures are measured at `ec045bdb` beside `8acc419b`.
**Tracking issue:** #1738.
**Predecessor:** M40 — The Serial Stages
([`MILESTONE-SERIAL-STAGES.md`](MILESTONE-SERIAL-STAGES.md); tracker #1650, report §13): scored
*X31 narrowed*.
**Planning base:** `main` at `dd33ad90` (2026-12-07), release 0.6.0 prepared. Z0 is frozen by
package A.
**Competitor:** grobx v0.202.1 (`0ac297af76c594162e0de80578be9a84e0d3d795`), M38's pin, unchanged.
msolve 0.11.0 is a scored comparand where grobx does not run a field (§5).
**Measured at:** `420b39ee` (M40 §13: BabyBear, publication mode), `c2f02439` (grobx's thread
scaling, [`grobx-0202-read.md`](research/grobx-0202-read.md)), `3176a60e` (the CPU review,
development mode), `85930476` (point solving, development mode) and `4ab1027c` (#1386's limit
rows, development mode), all built with `--release`. This plan measures nothing: every figure is
quoted from the note, issue or report named beside it and keeps that source's commit and mode.
**Project:** [Zeebra #7](https://github.com/users/mfaulk/projects/7); label `M41`.

**Focus.** M40's scored rows finish in 1 to 10 seconds, under a 3 GB budget, on 16 of the bench
host's 64 cores. The owner's goal is practical performance on cryptographically relevant fields
and systems on a large workstation. Nothing measured so far says how Zeebra, grobx or msolve
behaves there: the current default engine has no read above 16 workers, the challenge-size
campaign (#1441) is filed and unrun, and several of its rungs stop on a constant, not on the
machine. M41
moves the scoreboard to rows that need the machine, makes the limits follow the machine, and then
builds against whatever the first stage table at 32 and 64 workers shows.

## 1. Objective

Lead grobx, exact against exact, on cryptographic rows large enough to need a workstation; and
publish how far each family completes on this host.

| Score | Zeebra arm | Comparand arm |
|---|---|---|
| W31: exact, workstation rows, BabyBear and 2³¹ − 1 | dispatcher at the fastest of 1, 8, 16, 32 and 64 workers | grobx `exact_reduction` at the fastest of the same counts |
| W64: the same at Goldilocks and 2⁶⁴ − 59 | as W31 | as W31 |
| WS: small fields, GF(31) and GF(2) | as W31 | msolve `-l 2`, and grobx where it runs the field (§10) |
| Frontier (reported) | largest rung completed inside the tier of §5 | the same rung, each comparand |
| P (reported): one verified base-field point (`T-PT1`) | the fastest eligible route, at its fastest count | the best eligible baseline (below) |
| E31, X31, E64 (guards) | M40's definitions, M40's rows | M40's |

A **workstation row** takes at least 60 s at one worker at Z0, or peaks at 8 GiB or more.
M37's definitions carry over: guarantee matched to guarantee, medians with a paired bootstrap,
publication mode, `--release` on both sides of every ratio (#1459).

**Two outputs and two clocks.**

- **A complete basis (`T-GB`)**, for the W scores: the field, generators, variable order and
  monomial order are fixed, and the output is the reduced basis. The clock is the library call.
  The answer is accepted on a digest equal to an independent engine's on the same ideal. Where
  no comparand completes, the basis is published as provisional.
- **One verified point (`T-PT1`)**, for P: the original statement and field are fixed, and any
  assignment satisfying the whole original relation qualifies. The clock starts at the frozen
  problem description and stops on the first point an independent implementation of the original
  permutation, circuit or equations accepts. It includes building the system, solving,
  conversion or other extraction, reconstructing eliminated coordinates and the check. A
  conversion from a supplied basis is a separate record and is not a P figure.

**The best eligible baseline.** P's denominator is the fastest route that already returns a
verified point on that statement at Z0: a comparand's whole pipeline (msolve, grobx where it
returns a point) or a route Zeebra already has, a specialized one included. It is chosen on
development rows and frozen. A faster basis is no gain in P on a row where a route that
needs no basis is faster still.

## 2. Where it stands

| Fact | Figure | Source |
|---|---|---|
| The scored rows | 0.66–6.51 s at 8 workers on the five kernel rows; the default live budget is 3 GB | M40 §13.5; `src/grobner/f4/options/limits.rs` |
| Standing on those rows | Each engine at its fastest count: 1.01–1.57× behind grobx's exact arm on ten BabyBear rows, ahead on ten of eleven at 2⁶⁴ − 59 (0.19–0.78) | M40 §13.4 |
| grobx's threads at this size | 16 threads are slower than 1 on 9 of 11 rows at 2³¹ − 1 (1.04–4.43); at 64 bits they pay on the larger rows (Katsura-13 26.2 s to 8.8 s) | `grobx-0202-read.md` §2 |
| Zeebra above 16 workers | Not read on any current engine. Parallel forward and interning are capped at 16; a 64-worker run last gave 10–13% over 16 at 1.29–1.36× the memory and failed its gate | `cpu-performance-review.md` §3, §8; `parallel-forward.md` |
| What is on one thread | 20–66% of the 8-worker call. Bookkeeping is 56% of Chandrasekhar-H 13's and 32% of Eco-13's; elimination's setup is 13–18% on Katsura-13 and dense MQ-12 | M40 §13.5 |
| Dense MQ | Scales past grobx (deficit 0.63–0.80) and is 1.49–1.60× behind at one worker | M40 §13.10 |
| Memory above one worker | 1.10–1.22× Z0 at 8 workers on Eco and Katsura, with no gate | M40 §13.8; #1692 |
| Rows that stop on a constant | Noon-11 completes in 106–109 s once the 2,000,000-row cap is lifted; `sd-fee-2` in 20.2 s past the 200,000-row cap | #1386 |
| The challenge campaign | Ten family issues, a manifest issue with eight harness gaps and a synthesis issue, all open; no bench-host rung has run | #1441–#1453 |
| Point solving | Conversion is 78–79% of the exact point pipeline on Chandrasekhar-H 11 and dense MQ 11; under default limits it stops near quotient dimension 2,000–4,000 | `m36-point-solving.md`; #1452 |
| Krylov steps above 16 workers | The sparse matrix-vector kernel is synchronization-bound above 16–32 workers; 64 are slower than 16 on every field but BN254 | `sparse-matvec-throughput.md` |
| Wide fields | Zeebra completes every grevlex basis of the panel at BN254 and BLS12-381 and grobx cannot run them. Forward elimination is 95% of Katsura-9 at BN254 | `ao-field-panel.md` §3; `cpu-performance-review.md` O4 |
| The cryptographic-field read | KoalaBear, Mersenne31 and Goldilocks in publication mode: claimed and in flight | #1705 |

**The machine** (read 2026-12-07 with `lscpu` and `free`): Threadripper PRO 5995WX, 64 cores and
128 threads, one socket, one NUMA node, eight CCDs of eight cores each with its own 32 MiB L3, and
502 GB of memory. `/tmp` is a 252 G tmpfs whose pages are that same memory. The plan is designed
for this host and claims nothing about a larger one.

## 3. Central bets

- **B1, the standing changes with size.** grobx's threads cost it on small 31-bit rows and pay on
  large 64-bit ones; Zeebra's serial share is bookkeeping that grows with the basis. Neither
  direction is known at 60 s and above. Package A reads it before anything is built.
- **B2, some frontiers are constants.** The bet is that limits derived from the machine's memory
  move at least two families up a rung with no engine change.
- **B3, 32 workers pay on workstation rows and 64 pay on some.** The team's own passes ran at
  3.5–6.3× on 8 workers at 88–97% occupancy (M39 T §4). The bet is that the serial stages, not
  the team, bound 32 and 64, and that bookkeeping is the first of them.
- **B4, memory per worker decides the frontier.** A rung that fits at 8 workers and not at 64 is
  run at 8. The bet is that per-worker state can be bounded so the fastest count is also one
  that fits.
- **B5, conversion is the wall for solving.** A basis is not a solution. The bet is that order
  conversion at quotient dimension 8,192–32,768 is where a point task stops, before the basis.
- **B6, dense MQ's one-worker gap is closable.** It is the cryptographic family, it already
  scales, and nothing built so far targets it.

**Not a bet:** NUMA placement (one node); huge pages and prefetch at today's row sizes (the CPU
review's counters did not support them; package C re-asks once at 100 GB); a probabilistic route;
AVX-512 (the host has none).

## 4. Work packages

Each row names its issue and the existing issues it extends.

| WP | Issue | Work | Depends on | Bench host |
|---|---|---|---|---|
| 0 | #1729; #1442, #1665 | Prerequisites. Close #1442's remaining harness gaps (generators and runner arms above 13 variables, outcome classes, capacity checks). The worker arms read 32 and 64. `bench-reserve` refuses a reservation that leaves no CPU for anything else, so a whole-box session is a new, explicit mode. Platform qualification on the bench host: a 64-worker launch confined to two CCDs must fail placement validation, and each attempt runs in one cgroup whose memory cap covers the solver, every child and the verifier | — | qualification, 2 hours |
| L | #1730; #1386 | Limits from the machine. One resource policy sets the live budget, the matrix row and column caps and the quotient-dimension and operator-storage caps from a stated memory ceiling; the constants stay as the default for callers who state none. A typed stop names the resource | — | no |
| K | #1731; #1451, #1449, #1450, #1202 | The cryptographic corpus, public. Catalog families with lineage records: dense and planted MQ at GF(2), GF(31) and the 31-bit fields; MinRank; bilinear; reduced-round permutation models (Poseidon2, Anemoi, Feistel-MiMC) at BabyBear, KoalaBear, Goldilocks and BN254, behind §6's frontier rule; and a circuit relation, a coupled Plonky3 AIR fixture with its public values bound. Every `T-PT1` row carries an independent verifier that accepts a valid point and rejects a mutated one | — | no |
| A | #1732; #1441, #1443–#1450 | Freeze Z0. Discovery ladders one rung at a time under §5's tier, then the confirmation read of every workstation row at 1, 8, 16, 32 and 64 workers beside grobx and msolve, with peak RSS | 0, L, K | yes, whole box for 64 |
| C | #1733; M39 T | The stage table at 1, 8, 32 and 64 workers on four workstation rows, with each stage's one-thread seconds, team occupancy, and counters for cache and TLB misses. One arm with workers pinned a CCD at a time, one on 128 threads. On `T-PT1` rows the table starts at the problem description: construction, the basis, conversion, extraction and verification are stages | A's rows | yes |
| B | #1734; #1638 | Bookkeeping on the team. A laptop count of independent units already bounds it at 1.34–1.41× on Chandrasekhar-H 13's call. Entered only if C shows it as the first or second one-thread stage on two workstation rows | C's go rule | the pinned read |
| M | #1735; #1692 | Memory per worker. Count what each worker holds at 8, 32 and 64 (accumulators, lane buffers, kept rows), bound it, and charge it to the live budget | C | the pinned read |
| Q | #1736; #1643, #1639 | Dense MQ at one worker. Count where its products go against grobx's at 14 variables and above, then one build on the count's largest term | A's rows | the pinned read |
| F | #1452, #1233 | P's package, reported. Conversion and point extraction at quotient dimension 8,192–32,768, and the whole `T-PT1` pipeline on the permutation and circuit rows, against the best eligible baseline: the stage that stops it and its cost, with the Krylov step's worker count chosen by measurement, not fixed | L, A's bases | yes |
| I | #1737 | Integrate, confirm on the untouched rows, write §13, append the frontier table | all | yes, whole box for 64 |

**Counts first.** B, M and Q each begin with a count that decides whether a build is entered.

**Laptop track (`laptop-dev`).**

| Package | On the laptop | On the bench host |
|---|---|---|
| 0 | Generators, runner arms, outcome classes, tier presets, capacity checks, their tests | Platform qualification |
| L | All of it: the policy, typed stops, tests at small ceilings, the guide page | Nothing |
| K | Generators, importers, digests, lineage records, small-rung smokes against a comparand | Nothing |
| B | The count; the build behind its switch; digest and counter equality | The pinned read |
| M | The count from the tracking allocator; the bound; the charge | The pinned read |
| Q | The product census at 12–13 variables; the build behind its switch | The census at 14 and above; the pinned read |
| F | The caps lifted, a stable-staircase operator build (#1233), equality tests at small D | Every row at D ≥ 8,192 |
| A, C, I | Nothing | All of it |

**Complements**, labelled `laptop-dev`, counted toward no score:

| Issue | What | Why it is here |
|---|---|---|
| #1715, #1716, #1717 | One options surface, one elimination dispatcher, shared monomial tables | B, M and L each add options and touch the tables; the refactors land first or wait for I |
| #1249, #1151 | The `DegreeSpread` route | Cyclic is 6.2–14.4× behind msolve at one worker (M40 §13.6); permutation models have mixed degrees |
| O4 of the CPU review | Lazy reduction for 256-bit fields: a count of reductions per product at BN254 | BN254 is where no comparand runs, so the frontier there is Zeebra's alone |
| #1410 | Monomial table probes | The main thread's top symbol at 16 workers |
| M40 §13.6 | The command line's time outside the engine (5.5 s wall on a 2.3 s engine clock) | A user of the CLI pays it on every solve |

**Writers are sequential** where they share a function: bookkeeping and the pair queue, B only;
`options/` and `limits.rs`, L first, then M; the cascade and `lane.rs`, M then Q. K and F share no
file with the engine packages. Each package comments its files on the tracker before it starts.

**Outside the milestone:** the probabilistic quadrants; Noon-9; Cyclic beyond the dispatch
complement; another parallel-symbolic change (M40's is 3.3–5.1× on the stage); a second kernel
variant at 31 bits; lex route selection (#1188); the Cargo workspace split (#1302).

## 5. Panel

- **Families, scored:** R3 dense and planted MQ, R5 MinRank, R6 bilinear, R7 permutation models,
  R8 a circuit relation. R8 is rejected as a benchmark if leaving out its public bindings makes
  it trivial, or if a larger rung only concatenates disjoint instances.
- **Families, guard only:** R1 Chandrasekhar-H, R2 Katsura and Eco, R4 Noon, on M40's rows.
- **Fields.** W31: 2³¹ − 1 (development) and BabyBear (confirmation). W64: 2⁶⁴ − 59
  (development) and Goldilocks (confirmation). WS: GF(31) and GF(2). Reported: KoalaBear, BN254.
- **Worker counts:** 1, 8, 16, 32 and 64, each on whole CCDs with SMT siblings idle. One arm of C
  reads 128 threads.
- **Tier.** The campaign manifest's (`research/1442-campaign/manifest.json`), unchanged.
  Discovery: one attempt, 30 minutes, 64 GiB. Selected attempt: 4 hours, 256 GiB. A rung is
  promoted while the one below completed with at least 4× headroom in wall and memory, as #1452
  states it. A rung that stops on the 256 GiB ceiling alone may be re-attempted once at 384 GiB,
  labelled as a separate tier.
- **Development and confirmation rows are separate rungs of a family**, declared in the manifest
  before A runs. Nothing is tuned on a confirmation row. A new prime or seed is a confirmation,
  not a holdout (#1453's rule).
- **A row is a workstation row by Z0's read**, not by its name: a family whose largest completed
  rung is under 60 s and 8 GiB contributes to the frontier table and to no W score.

## 6. Gates (pre-declared)

M40 §6 carries over: the family rule, the build rule, the off-arm rule against Z0, and "a failed
go rule is a reject". New here:

- **The guards.** No change is adopted if it leaves an M40 kernel row slower than 1.02× of Z0 at
  1 or 8 workers, or an E64 row slower than 1.02× at one worker.
- **The memory gate (new).** No change is adopted if peak RSS at its fastest count exceeds 1.10×
  Z0's on any workstation row, or if a rung that completed at Z0 stops.
- **The frontier rule (new).** A permutation-model rung is published only below the best
  published attack on that primitive at that field. A rung at or past it is not run from this
  repository; it is recorded as "not attempted here" and handed to the private repository.
- **The speed-claim rule (new).** An adoption read is at least nine clean pairs on a held-out
  row declared before the build, arm order rotated: the median of the paired ratios meets the
  package's bar and the lower end of the paired 95% interval is above 1.00. It is corroborated
  on a second seed or rung. If either arm times out, completion counts are published and no
  ratio is derived.
- **L's adoption.** With no ceiling stated, every digest and every typed stop in the equality
  corpus is unchanged. With a ceiling stated, Noon-11 and `sd-fee-2` complete, and peak RSS stays
  under the ceiling on every A row or the stop is typed and names the resource.
- **B's go rule.** In C's table bookkeeping is the first or second one-thread stage at 32 workers
  on two workstation rows, and the count's bound is at least 1.15× on those calls.
  **Adoption:** at least 1.10× on the 32-worker call on two families.
- **M's go rule.** Per-worker state is at least 15% of peak RSS at 64 workers on two workstation
  rows. **Adoption:** peak RSS at 64 workers within 1.25× of the 8-worker peak on those rows, and
  no workstation row slower than 1.02× at its fastest count.
- **Q's go rule.** One term of the census holds at least 20% of the one-worker gap to grobx on
  two dense MQ rungs. **Adoption:** at least 1.15× at one worker on dense MQ at 2³¹ − 1 and
  BabyBear, and no slower at the fastest count.
- **F's read** is reported, not gated: P on each `T-PT1` row against the best eligible baseline,
  completion, and the stage that stops it. A ratio it publishes still follows the speed-claim
  rule's pairing; with fewer pairs it is labelled a single read.

## 7. Success tiers

- **Research delivered:** A, C and I complete; the frontier table is published for every scored
  family; every package has an adopt, defer or reject.
- **Limits:** L adopted, and at least two families complete a rung they stopped on at defaults.
- **Workers pay at 32:** on every workstation row the dispatcher at 32 workers takes at most
  0.60 of its 8-worker time.
- **The machine pays:** on at least half the workstation rows 64 workers are the fastest count
  and inside the memory gate.
- **W64 held:** W64 is met on the workstation rows, as X64 is on M40's.
- **W31 narrowed:** every scored family mean at or under 1.25, no row above 1.50.
- **W31 met:** stretch.
- **Solving read:** F returns a verified point on a held-out row of two families, one of them
  R7 or R8, with P against the best eligible baseline; or it names the stage that stops it.

The 0.60 and one-half bars have no measurement behind them at this size. They are set from M39 T's
team occupancy and are accepted provisionally (§11.5).

## 8. Budget and stopping

48 bench-session hours, of which at most 14 are whole-box: 0 2, A 14 (6 whole-box), C 5 (2),
B 3, M 3 (1), Q 3, F 6, I 10 (5), reserve 2. Rows are minutes long and are read at five counts,
so an hour buys about a tenth of what it bought in M40. Three repetitions a confirmation cell;
discovery rungs are single attempts and labelled so. An adoption read's nine pairs run on a
held-out row of 2 to 10 minutes, so that they fit their package's hours; a longer one draws on
the reserve.

**A whole-box session takes every CCD.** No agent can build, test or push through the pre-push
hook while it runs. They are scheduled in declared windows, announced on the tracker, and never
started from a queue without one.

A go rule that fails returns its hours. One initial experiment and one corrective iteration per
package. Insufficient evidence at the cap is *defer*. Every build is `--release` and finishes
inside ten minutes (#1462).

## 9. Order

```
0, L, K (laptop) ─► A ─┬─► C ─┬─► B (count ─► build? ─► pinned) ─┐
                       │      └─► M (count ─► build? ─► pinned) ─┤
                       ├─► Q (census ─► build? ─► pinned) ───────┼─► I
                       └─► F (caps ─► rows at D ≥ 8,192) ────────┘
```

0, L and K start now and need no bench hour. B's count exists (#1638). #1705's read
lands before A and fixes which 31-bit and 64-bit fields are development and which confirmation.

## 10. Risks

- **A family may have no workstation row inside the tier.** Dense MQ grows by a large factor a
  variable; the rung under an hour may be under 60 s. That family then has a frontier and no W
  score, and §5 says so in advance.
- **grobx's field coverage is unverified here.** It has been read at GF(65521) and above. Whether
  it runs GF(31) and GF(2) is package 0's first check; WS falls back to msolve alone.
- **A comparand may stop first.** A row grobx or msolve cannot finish is a frontier row, not a
  win at a ratio. It is reported as a completion against a stop.
- **Whole-box sessions stall every other session.** §8's windows are the mitigation, and the
  64-worker arms are the first thing cut if the budget runs short.
- **Boost and power.** The all-core clock is lower than the one-core clock, so 64 workers are not
  64 times one worker on any workload. C records frequency per arm; scores compare engines at the
  same counts on the same box.
- **Memory is shared with a 252 G tmpfs and other sessions.** A selected attempt checks free
  memory before it starts, and an out-of-memory kill is an infrastructure failure, not an outcome.
- **The frontier rule needs a reference per primitive.** K records the published best attack and
  its source beside each model. A model with no agreed reference is not admitted.
- **Permutation models were moved out in #668.** K writes public generators in this repository;
  it does not import findings, cost projections or registry rows from the private one.
- **The refactors (#1715–#1717) collide with B, L and M.** They land before those packages
  start (§11.7).
- **BabyBear is read a fifth time**, on new rungs. Goldilocks has been a development field for
  the CPU review's rows.

## 11. Owner decisions (2026-12-07)

The owner set the first three and accepted the plan with the default in each of the other seven.
Each alternative named is the one not taken.

1. **Design for the bench host as it is**: 64 cores, one NUMA node, 502 GB. No claim about a
   larger machine.
2. **A laptop track** for every stage that needs no bench-host figure (§4).
3. **Cryptanalysis work is public unless it achieves a frontier result** (§6's frontier rule).

4. **Scored families:** dense and planted MQ, MinRank, bilinear and permutation models, with the
   classical families as guards. The alternative keeps Katsura, Eco and Chandrasekhar-H scored.
5. **The tiers of §7**, in particular 0.60 for *workers pay at 32* and 1.25 for *W31 narrowed*,
   accepted provisionally: package A proposes final values from Z0 once, for the owner, before
   any build is entered. The alternative fixes them now.
6. **The budget:** 48 hours with 14 whole-box, and whole-box sessions only in declared windows.
   The alternative caps every read at 32 workers and reports 64 once, at integration.
7. **The refactors land first**, before B, L and M start. The alternative holds them until I.
8. **F is reported, not scored.** The alternative makes point solving a score. §11a gives the
   reported figure its clock and its baseline.
9. **The tier's ceilings.** Replaced the same day; see §11a.
10. **msolve is a scored comparand on WS.** The alternative reports it, as M40 did.

## 11a. Amendment 1 (2026-12-07)

After acceptance the owner had a second plan for this milestone written independently and took
six points from it. The plan above already carries them.

1. **Time to a verified point is P's clock** (§1): from the frozen problem description to an
   independently checked point. P stays reported, as decision 8 has it; the owner considered
   scoring it and kept it reported.
2. **P's denominator is the best eligible baseline** (§1), not F4 and not a basis engine alone.
3. **Problem construction is a stage** of C's table on `T-PT1` rows (§4).
4. **Adoption reads follow the speed-claim rule** (§6): nine clean pairs on a held-out row.
5. **Platform qualification** is part of package 0 (§4).
6. **A circuit relation** is a scored family, R8 (§4, §5).

The same amendment corrects the tiers. The plan as accepted declared 1 hour and 128 GiB for
discovery and 4 hours and 384 GiB for a selected attempt, without reading the campaign manifest
that #1442 had already merged. The manifest's tiers stand (§5), which replaces decision 9.

Not taken from that plan: a single intervention chosen after the baseline (B, M and Q are each
already gated by a count), records kept in the private repository (decision 3), and a protocol
for a larger machine (decision 1).

## 12. Report

Written by I as §13 of this file, in M40 §13's form, with two additions: the frontier table (one
row per family and field, with the outcome class of the first rung that did not complete) and the
stage table at 32 and 64 workers.

## 13. Integration report (#1737)

**No package adopted an engine change, so the tree M41 ends on is Z0 with limits, a corpus and
a harness added.** Read beside Z0's own binary on the seven-row panel and on M40's 24 guard rows,
the final tree returns the same basis in every cell and its call is 0.985–1.041 of Z0's at 1 and
8 workers on the guards and 0.988–1.016 on the panel at 1 to 64 workers. Package A's scores
therefore stand: with each engine at its fastest count up to 32 workers, Zeebra takes 0.45 of
grobx's `exact_reduction` time on three 31-bit workstation rows and 0.25 on two at Goldilocks,
and is 2.2× and 4.2× slower on the two small-field rows. What M41 delivers is the read itself:
29 workstation rows, the first stage table at 32 and 64 workers, a frontier per family, and
three counts that each stopped a build before it was written.
**One finding is new in this read.** The dispatcher holds MinRank d=3, q=8 to a team of eight
at every count, on a rule written for rows of milliseconds: 63 s at 32 workers where the forced
signature route takes 18.9 s (#1784).

### 13.0 Header

- **F:** `origin/main` at `ec045bdb` (tag `measured/1737-f`), the merge of package F's note.
  The scored arm is `m34_matrix --engine adaptive` with package A's command line: the tier's
  memory ceiling and no other flag. Built as plan §6 has it: a `git archive` of F, an empty
  target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked`
  (sha256 `ff76ef67…`).
- **Z0:** `8acc419b` (tag `measured/1732-z0`), package A's binary (sha256 `b7ec817c…`), read in
  the same jobs with arm order rotated.
- **Between Z0 and F**, `src/` gained the resident-size check in interreduction and conversion
  (#1758), three refactors (#1761, #1763, #1767), the shared options surface (#1715), a portable
  band-kernel test hook (#1760) and shared reducer coefficients in the 31-bit interreduction
  lane (#1595), which is off by default. The runner gained F's conversion limits (#1774). No
  default changed.
- **Comparands were not re-run.** Every grobx and msolve figure below is package A's, from its
  session of 2026-12-08 at Z0 (grobx 0.202.1 `0ac297af`, msolve 0.11.0), and keeps that note's
  commit and mode. A score in §13.3 divides this session's Zeebra median by that session's
  comparand median.
- **Host:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-09 UTC, through
  `tools/bench-job`. 1, 8 and 16 workers: **publication mode**, CPUs 8–23 reserved, 384 attempts,
  none flagged. 32 and 64 workers: a whole-box session in a declared window (22:00–22:56Z), in
  **dev mode** because the reservation's park thread flags every 64-worker attempt (#1762): 76
  attempts, the 38 at 64 workers flagged, the 38 at 32 clean.
- **Repetitions:** 3 a cell; 1 on the long rows at one worker and on the Poseidon2 row. An
  interval over three pairs understates the spread.
- **Measured at:** `ec045bdb` and `8acc419b` (§13.3–§13.4). Every other figure is quoted from
  the note named beside it and keeps that note's commit and mode.
- **Evidence:** [`research/1737-integration/`](../research/1737-integration/README.md); every
  figure of §13.3 and §13.4 is in its generated `tables.md`.

### 13.1 Status

| Tier (§7) | Status | Evidence |
|---|---|---|
| **Research delivered** | **met** | A, C and I complete; the frontier table covers every scored family (§13.6); every package has a disposition (§13.2) |
| **Limits** (L adopted; two families complete a rung they stopped on at defaults) | **met, on development reads** | `sd-fee-2` and Noon-11 complete with a ceiling stated where the default caps stop them (#1741, one dev-mode run each). The derived live share also stops MQ-15, which the tier's explicit limits complete (#1759) |
| **Workers pay at 32** (32 workers at most 0.60 of the 8-worker time on every row) | **missed** | 0.33–0.50 on four of six rows; bilinear 4×12 is 0.79 and MinRank 1.00 (§13.3). Unchanged from Z0: nothing was built |
| **The machine pays** (64 workers fastest on half the rows, inside the memory gate) | **not scored** | Every 64-worker attempt is flagged (#1762). On the flagged medians 64 is the fastest count on five of seven rows, at 0.73–0.86 of the 32-worker time, with peak RSS within 4% of the 32-worker peak (§13.3) |
| **W64 held** | **met, on two rows of one field** | MQ-13 0.18 and Poseidon2 R_P = 3 0.34 at Goldilocks, mean 0.25. No row at 2⁶⁴ − 59 was confirmed |
| **W31 narrowed** (every family mean at or under 1.25, no row above 1.50) | **met as written, on three rows** | bilinear 0.14, MQ-14 0.64, planted MQ-20 1.00, each engine at its fastest count. At one worker MQ-14 is 1.58 and planted MQ-20 1.32 (§13.3) |
| **W31 met** (stretch) | **met as written, on three rows** | The same three rows, none above 1.00. It is met because grobx is slower at 32 threads than at 8 or 16 on all three, not because Zeebra gained: see §13.8 |
| **Solving read** | **met by its second clause** | F names the stages: operator construction's memory at D = 8,192 and the one-thread scalar sequence at D = 16,807. Its points are verified on Feistel-MiMC and Poseidon2, with no P ratio, because no baseline was frozen (#1764) |
| **Guards** (§6), F against Z0 | **hold** | No M40 row is slower than 1.02× of Z0: the lowest Z0 ÷ F is 0.985 at BabyBear and 0.987 at 2⁶⁴ − 59 (§13.4) |

**M41 is scored _research delivered_.** The W tiers read as met on package A's panel, but the
panel is seven rows of 29 and the result is Z0's, not a gain of this milestone. Both worker
tiers stand where Z0 left them.

### 13.2 Package dispositions

| Package | Disposition | Gate figures, and what changed along the way | PR |
|---|---|---|---|
| 0 #1729 | **done** | Whole-box sessions behind a declared window, 32- and 64-worker arms, tier presets, one memory-capped cgroup an attempt, placement validation. A real whole-box reservation was qualified in a 20-minute window: 75 groups confined to CPU 127. grobx runs GF(31) and GF(2). Left open: #1743 items 3–4 | #1740, #1756 |
| L #1730 | **adopt**: `with_memory_ceiling`, `--memory-ceiling`; no default changed | Clause one: every digest and stop of the equality corpus unchanged with no ceiling. Clause two: `sd-fee-2` and Noon-11 complete under a ceiling, on **one dev-mode run each**. The resident check was extended to interreduction and conversion (#1744). Package A then found the one-eighth live share stops MQ-15 at four fields (#1759), so A, C and F ran on the tier's explicit limits, not L's derived ones | #1741, #1758 |
| K #1731 | **done** | Public generators and lineage records for dense and planted MQ, MinRank, bilinear, Poseidon2 and Feistel-MiMC, each `T-PT1` row with an independent verifier and a mutation check; the coupled Plonky3 AIR chain as R8 (#1746). Anemoi, and Poseidon2 or Feistel-MiMC at BabyBear and BN254, are not admitted: no agreed reference (#1747) | #1745, #1751 |
| A #1732 | **done**: Z0 frozen at `8acc419b` | 29 workstation rows; seven confirmed; W31 0.45, W64 0.25, WS 0.98 against msolve and 3.06 against grobx. **18.1 hours against 14 and the 2-hour reserve.** No selected-tier attempt, no P baseline (#1764) | #1757 |
| C #1733 | **done** | The call is 17–34× faster at 64 workers than at one on three rows and 2.6× on bilinear. The parts outside the elimination's team are 19–39% of the call at 32 workers; the team parts gain only 1.06–1.56× from 32 to 64. Miss rates do not move with the count; 128 threads are no faster than 64 | #1765 |
| B #1734 | **reject**: go rule not met, nothing built | Bookkeeping is the second one-thread part on bilinear 4×12 only (31% of the 32-worker call) and 1–3% on the other three rows; the rule asks for two | – |
| M #1735 | **reject**: go rule not met, nothing built | C's proxy passed the rule; the count did not. Per-worker live heap is under 1 MiB a worker, 0.6–3.9% of peak RSS at 64 workers against 15%. The 0.4–1.1 GiB that peak RSS grows by is allocator retention. Peak at 64 is already 1.07–1.12× the peak at 8 | #1771 |
| Q #1736 | **reject**: go rule met, adoption bar missed, no build written | Interreduction holds 35–39% of the one-worker gap to grobx at MQ-14. The existing lane (#1571) reads 1.148× on MQ-14 at BabyBear (held out), 1.137× and 1.108× on MQ-13, against a bar of 1.15×. **Seven clean pairs a cell, not the rule's nine**: the job stopped on its wall cap. The 64-worker guard was not read. The switch stays off | #1773 |
| F #1452 | **reported** | Katsura-13 (D = 4,096) converts inside the discovery tier; Katsura-14 (D = 8,192) only under the selected tier at 8 workers, 1,286 s and a 117 GiB peak for 4.5 GiB of operators. The point task stops at D = 16,807 in the Wiedemann scalar sequence, on one thread. A runner limit was corrected mid-read (the border batch's fixed 20M cap) | #1774 |
| I #1737 | **done**: this report | §13.3–§13.4 | this PR |

B's, M's and Q's hours came back under §8: a failed go rule or bar is a reject. Q's result is
within 0.2% of its bar on the held-out row; adopting the lane below the bar is the owner's call.

### 13.3 The panel at F

Median library call in seconds at F. `¹` a single read; `²` dev mode with flagged attempts.

| Row | 1 | 8 | 16 | 32 | 64² | 32 ÷ 8 | 64 ÷ 32² | Call peak at 32 (GiB) |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear 4×12, BabyBear | 75.3 | 36.0 | 30.6 | 28.3 | 28.8 | 0.79 | 1.02 | 1.3 |
| MQ-14, BabyBear | 267.8¹ | 46.5 | 27.8 | 18.4 | 15.9 | 0.39 | 0.86 | 7.9 |
| planted MQ-20, 2³¹ − 1 | 123.8 | 24.7 | 16.6 | 12.3 | 10.4 | 0.50 | 0.84 | 1.5 |
| MQ-13, Goldilocks | 125.1 | 18.0 | 9.7 | 5.9 | 4.3 | 0.33 | 0.73 | 2.3 |
| Poseidon2 R_P = 3, Goldilocks | – | – | – | 125.3¹ | 105.9¹ | – | 0.84 | 7.9 |
| planted MQ-20, GF(31) | 378.6¹ | 56.6 | 32.1 | 19.2 | 14.4 | 0.34 | 0.75 | 0.8 |
| MinRank d=3 q=8, GF(32003) | 443.3¹ | 62.8 | 62.9 | 63.0 | 63.5 | 1.00 | 1.01 | 3.7 |

**F against Z0, paired** (Z0 ÷ F, above 1.00 F is faster): 0.990–1.015 at one worker,
0.996–1.012 at 8, 0.988–1.016 at 16, 0.989–1.016 at 32 and 0.989–1.016 at 64 (flagged). Every
cell returns one basis digest from both trees, and F's peak RSS is at most 1% above Z0's in
every cell. The widest interval is MQ-14 at 64 workers, 0.911–1.038.

**Scores**, Zeebra at F over package A's comparand medians, each at its fastest clean count of
1, 8, 16 and 32:

| Score | Rows | Geometric mean | Rows | At Z0 (A) |
|---|--:|--:|---|--:|
| W31, against grobx | 3 | 0.45 | bilinear 0.14, MQ-14 0.64, planted MQ-20 1.00 | 0.45 |
| W64, against grobx | 2 | 0.25 | MQ-13 0.18, Poseidon2 0.34 | 0.25 |
| WS, against msolve | 2 | 0.98 | planted MQ-20 at GF(31) 1.68, MinRank 0.57 | 0.98 |
| WS, against grobx | 2 | 3.06 | planted MQ-20 at GF(31) 2.23, MinRank 4.19 | 3.06 |

At one worker against grobx: bilinear 0.16, MQ-13 at Goldilocks 0.52, planted MQ-20 at 2³¹ − 1
1.32, MQ-14 1.58, MinRank 5.98 and planted MQ-20 at GF(31) 7.20. On bilinear msolve leads at
its fastest count (28.3 s against 18.4 s, 1.54).

**MinRank and the team cap.** The reply of every MinRank attempt above 8 workers reports a team
of 8. The dispatcher caps a signature input in fewer than ten variables at eight workers
(`SIGNATURE_SMALL_TEAM`), a rule set on Katsura-9's warm calls. Package C forced the signature
route on the same row and read 18.9 s at 32 workers and 13.0 s at 64 (flagged). Package A's
"MinRank does not scale past 8 workers" is this cap. At C's 32-worker time the row's ratio to
grobx would be about 1.26, not 4.19, and 32 ÷ 8 about 0.30. Filed as #1784; nothing was built
here.

### 13.4 Guards on M40's rows

F beside Z0, 3 pairs a cell, publication mode, 288 of 288 attempts clean, one digest a row.

| Guard | Rows | Z0 ÷ F at 1 worker | Z0 ÷ F at 8 workers |
|---|--:|---|---|
| BabyBear (E31, X31 rows) | 13 | 0.985–1.041 | 0.990–1.013 |
| 2⁶⁴ − 59 (E64 rows) | 11 | 0.991–1.012 | 0.987–1.003 |

No row is under 0.980, so §6's guard holds for the tree as a whole. The lowest cell is MQ-11
at BabyBear and one worker, 0.985 with an interval of 0.969–1.010 that reaches below the line
on three pairs. Noon-9 at BabyBear and one worker reads 1.041 (1.020–1.065); nothing between
Z0 and F targets it and it would need more pairs before it is called a gain.

E31, X31 and E64 are ratios to grobx. grobx was not re-run, so their values are package A's at
Z0 (`m41-a-z0.md` §4: E31 0.94–1.59 with Noon-10 0.31; E64 0.49–0.78 on nine rows), and this
table shows that F's side of them moved by under 2%, Noon-9 aside.

### 13.5 The stage table at 32 and 64 workers

The plan asks for Z0 beside F. **F's column was not read**: no package changed a stage, F's
calls on these rows are within 1.6% of Z0's at every count (§13.3), and a second stage read
needs another whole-box session. The table is package C's, at Z0
([`m41-c-stage-table.md`](research/m41-c-stage-table.md) §3–§4), signature route forced, seconds
at 32 / 64 workers:

| Part | bilinear 4×12 | MQ-14 | MinRank | MQ-13, Goldilocks |
|---|---|---|---|---|
| The call | 28.5 / 29.0 | 18.3 / 15.3 | 18.9 / 13.0 | 5.9 / 4.3 |
| Team parts (phase A, cascade, redo) | 4.85 / 4.59 | 11.15 / 9.22 | 15.32 / 9.84 | 4.55 / 3.00 |
| serial pass | 12.51 / 13.56 | 0 | 0 | 0 |
| bookkeeping | 8.77 / 8.76 | 0.50 / 0.51 | 0.23 / 0.23 | 0.13 / 0.13 |
| symbolic | 0.99 / 1.08 | 1.89 / 1.91 | 1.69 / 1.68 | 0.57 / 0.59 |
| setup | 0.69 / 0.42 | 2.16 / 1.78 | 0.13 / 0.13 | 0.11 / 0.11 |
| interreduction | 0.26 / 0.17 | 2.06 / 1.40 | 1.21 / 0.84 | 0.44 / 0.34 |
| Outside the team, share of the call | 83% / 84% | 39% / 40% | 19% / 24% | 23% / 30% |
| Occupancy | 0.19 / 0.15 | 0.70 / 0.63 | 0.84 / 0.74 | 0.79 / 0.68 |

Bet B3 said the serial stages bound 32 and 64 workers and that bookkeeping is the first of
them. On three rows of four the team's own parts are the larger term and gain 1.21–1.56× for
twice the workers; the symbolic stage, not bookkeeping, is the first one-thread part at 64, at
12–14% of the call. Bilinear 4×12 is the exception: a serial pass and bookkeeping are 75–77% of
its call.

### 13.6 The frontier

Package A's discovery ladders at Z0, one dev-mode attempt a rung under the discovery tier (30
minutes, 64 GiB), 8 workers. Nothing was re-read at F. The outcome classes of the first rung
that did not complete are: **timeout** (ran to the tier's wall), **held** (not attempted: the
rung below lacks 4× headroom), **selected** (not attempted: needs the 4-hour, 256 GiB tier,
which no package ran), and **ends** (the ladder has no further rung).

| Family, field | Largest rung completed | 8 workers | Peak | First rung not completed | Class |
|---|---|--:|--:|---|---|
| R3 dense MQ, 2³¹ − 1 | 15 variables | 644 s | 43.0 GiB | 16 | held |
| R3 dense MQ, BabyBear | 15 | 677 s | 39.5 GiB | 16 | held |
| R3 dense MQ, Goldilocks | 15 | 1,274 s | 45.3 GiB | 16 | held |
| R3 dense MQ, 2⁶⁴ − 59 | 15 | 1,275 s | 45.3 GiB | 16 | held |
| R3 planted MQ, 2³¹ − 1 | 20 | 26.4 s | 1.2 GiB | 22 | selected |
| R3 planted MQ, 64-bit | 18 | 8.2–8.3 s | 0.3 GiB | 20 | selected |
| R3 planted MQ, GF(31) | 22 | 512.6 s | 3.4 GiB | 24 | held |
| R3 MQ, GF(2) | 16 | 0.8 s | 0.1 GiB | – | ends |
| R6 bilinear, 31-bit | 7×7, 4×12 | 40–69 s | 2.3 GiB | 8×8 | timeout |
| R6 bilinear, 64-bit | 7×7, 4×12 | 88–155 s | 2.1 GiB | 8×8 | timeout |
| R5 MinRank d=3, GF(32003) | q = 8 | 85.0 s | 4.7 GiB | q = 9 | held |
| R5 MinRank d=2, GF(32003) | q = 10 | 10.3 s | 0.8 GiB | q = 11 | selected |
| R5 MinRank d=2, 2³¹ − 1 | q = 10 | 7.2 s | 1.0 GiB | q = 11 | selected |
| R7 Poseidon2 R_F=2, Goldilocks | R_P = 3 | 354.9 s | 7.6 GiB | R_P = 4 | selected |
| R7 Poseidon2 R_F=2, KoalaBear | R_P = 3 | 19.0 s | 1.2 GiB | R_P = 4 | selected |
| R7 Poseidon2 R_F=2, 2³¹ − 1 | R_P = 0 | 12.4 s | 2.4 GiB | R_P = 2 | timeout |
| R7 Feistel-MiMC, 2⁶⁴ − 59 | 9 rounds | 7.8 s | 0.04 GiB | 10 rounds | selected |
| R8 Poseidon2 AIR chain, BabyBear | height 1 | 718.3 s | 34.2 GiB | height 2 | held |

Source: `m41-a-z0.md` §1. Dense MQ-15 completes on the tier's explicit limits and stops on L's
derived ones (#1759). **No family's frontier is a memory stop or an engine failure**: three are
timeouts and the other fourteen with a next rung were never attempted. The comparand column the
plan asks for exists only on the seven panel rows (§13.3). No permutation rung at or past a
published attack was run; Anemoi and the BabyBear and BN254 models are not admitted (#1747).

**Solving (F, reported).** [`m41-f-conversion-ladder.md`](research/m41-f-conversion-ladder.md),
at `8548a407`, publication mode, one attempt a cell:

| Row | Quotient dimension | Outcome | Stage that stops or dominates |
|---|--:|---|---|
| Katsura-13, 2⁶⁴ − 353, lex conversion | 4,096 | complete at 1, 4 and 16 workers: 319.5, 162.6, 129.6 s | dependence, 100.6 s on one thread |
| Katsura-14, lex conversion | 8,192 | discovery tier: stops at every count. Selected tier, 8 workers: 1,286 s, 117 GiB; 16 workers: memory stop at 208 GiB | operator construction's memory, about 26× its output (#1778) |
| Feistel-MiMC 9 rounds, lex conversion | 19,683 | complete in 7.7 s | sparse rows: a different regime |
| Feistel-MiMC 3 rounds; Poseidon2 R_P = 2 at Goldilocks and KoalaBear, point | – | verified point returned | – |
| Poseidon2 R_P = 3, Goldilocks, point | 16,807 | stops at 25,024 of about 33,600 sequence products | the Wiedemann scalar sequence, one thread at every count (#1779) |

Bet B5 holds for dense systems: conversion stops a point task at D = 8,192, before the basis
does. Katsura-15, Katsura-16 and Cyclic-10 were not run, and no comparand pipeline was run, so
there is no P figure.

### 13.7 Remaining gap

| Gap | Size | Where the evidence is |
|---|---|---|
| The dispatcher's team cap on a long narrow row | MinRank: 63 s at 8 to 64 workers; 18.9 s at 32 with the route forced | §13.3; #1784 |
| Small fields against grobx | planted MQ-20 at GF(31) 2.23 fastest against fastest, 7.2 at one worker; MinRank 4.19 and 6.0 | §13.3 |
| Dense and planted MQ at one worker, 31 bits | 1.58 and 1.32 against grobx; interreduction is 35–39% of the gap and the lane takes 1.11–1.15× of the call | §13.3; `1736-dense-mq-census.md` |
| Bilinear | 32 ÷ 8 is 0.79; a serial pass and bookkeeping are 75–77% of the call at 32 and 64; msolve leads by 1.54 | §13.3, §13.5 |
| The team's own parts from 32 to 64 workers | 1.06–1.56× for twice the workers; occupancy 0.63–0.74 at 64 on the rows that scale | §13.5; C §4 |
| The symbolic stage above 8 workers | flat from 8 to 64; 12–14% of the 64-worker call | §13.5 |
| Poseidon2 R_P = 3 under the dispatcher | 65–83% of the call is a signature attempt it abandons | C's note; #1769 |
| L's derived live share | stops MQ-15 at four fields where explicit limits complete it | #1759 |
| Dense conversion | stops at D = 8,192 inside 64 GiB; 117 GiB at 8 workers | §13.6; #1778 |
| The point task's sequence and dependence stages | one thread at every count | §13.6; #1779 |

### 13.8 Negative results, caveats and follow-ups

- **M41 changed no figure.** Three counts (B, M, Q) each ended in a reject, and the milestone's
  objective, to lead grobx on workstation rows, was already met at Z0 on the 31-bit and 64-bit
  panel rows and is missed on both small-field rows.
- **W31 and W64 are met by grobx's scaling, not by Zeebra's speed.** grobx is slower at 32
  threads than at 8 or 16 on every panel row. At equal counts of 1 and 8 workers MQ-14 is 1.58
  and 1.63. Package A proposed restating the bars at one and 8 workers and adding a small-field
  score (`m41-a-z0.md` §6); that proposal is still with the owner.
- **The scores divide across sessions.** Zeebra's medians are this session's and the
  comparands' are package A's, a day earlier. F is within 1.6% of Z0 on every panel cell, so
  the scores equal A's to two places, but they are not paired reads.
- **Seven of 29 workstation rows are confirmed**, one seed each; both W64 rows are Goldilocks
  and no 2⁶⁴ − 59 or GF(2) row is scored. Nothing was run under the selected tier outside F.
- **No 64-worker figure is clean** (#1762), in A, C or here, so *the machine pays* is unscored.
- **The stage table was not re-read at F** (§13.5), and the frontier was not re-read at F.
- **Q's adoption read has seven pairs a cell**, under the speed-claim rule's nine, and did not
  read its 64-worker guard. Its verdict is a miss either way; a later adoption below the bar
  would need the full read.
- **L's adoption rests on one dev-mode run a row**, and its derived shares were then found to
  stop a rung the ceiling admits (#1759). Every later package used explicit limits.
- **Package A overran**: 18.1 hours against 14 and the reserve. Package Q's first paired job
  sat queued for about ten hours with CCDs 1–2 reserved, because it was submitted and never
  run; no figure came from it, and other sessions lost those cores for that time.
- **The 0.60 and one-half bars** were to be set from Z0 before any build (§11.5). No build was
  entered, and the bars are as provisional as they were.
- **Not done:** the competitive board (`research/competitive/`) was not appended. It is
  generated by its own harness from its own runs, and this panel ran through `bench-job`; M38,
  M39 and M40 did not append it either. KoalaBear and BN254 have frontier rows only.

**Follow-ups.**

| Follow-up | Where |
|---|---|
| The small-input team cap on MinRank | #1784 |
| The P baseline, the selected-tier rungs, the 22 unconfirmed workstation rows | #1764 |
| The park thread that flags every 64-worker attempt | #1762 |
| L's derived live share | #1759 |
| The abandoned signature attempt on Poseidon2 R_P = 3 | #1769 |
| Operator construction's memory; the one-thread dependence and sequence stages | #1778, #1779 |
| Package B's issue, rejected on its go rule and still open | #1734 |
| The interreduction lane below its bar: adopt or leave off | owner; `1736-dense-mq-census.md` |
| References for Anemoi and for the BabyBear and BN254 models | #1747 |
| The whole-box qualification's remaining items | #1743 |

**Release.** To be prepared as 0.7.0 from this report's commit, in its own `chore(release)`
pull request: the fragments in `changelog.d/` include a removal
(`1719-remove-prime-field-128`), so the version is a new `y`. Publishing is the owner's
decision.

### 13.9 Budget

Bench-session hours against §8 (48, of which 14 whole-box).

| Package | Spent | Budget | Whole-box | Sessions |
|---|--:|--:|--:|---|
| 0 | under 0.1 | 2 | 2 s | the reservation's qualification window |
| A | 18.1 | 14 + 2 reserve | 3.1 of 6 | discovery in three stages, the panel, the guards |
| C | 2.9 | 5 | 1.2 of 2 | lane read at 1 and 8, one whole-box job |
| B | 0 | 3 | – | go rule not met |
| M | 0 | 3 | 0 of 1 | byte counts, read outside a session with no reservation |
| Q | about 1.7 | 3 | – | census, 7-pair read, team and guard jobs |
| F | about 1.6 | 6 | – | six jobs, one attempt a cell |
| I | 4.7 | 10 | 0.9 of 5 | guards 33.0 and 19.8, short 63.2, long 71.2 and 39.6, whole-box 46.4 and 8.9 minutes |
| **Total** | **about 29** | **48** | **5.2 of 14** | |

Q's ten idle hours under a reservation (§13.8) are not in its 1.7. I's minutes are each job's
span from submission to its last attempt.

### 13.10 What the next plan stands on

- **Zeebra already leads grobx on 31-bit and 64-bit workstation rows at the counts a
  workstation has**, 0.14–1.00, because grobx stops scaling at 8 to 16 threads. The lead is
  absent at one worker on dense and planted MQ (1.3–1.6) and on the small fields (2.2–4.2).
- **One cheap change is on the table**: the team cap on MinRank (#1784), a dispatcher rule, not
  an engine build, on a row where the forced route is 3.3× faster at 32 workers.
- **The serial stages are no longer the bound above 32 workers.** The team's own parts gain
  1.06–1.56× from 32 to 64, with a quarter to a third of the thread-seconds idle. Bookkeeping
  matters on bilinear alone.
- **Per-worker memory is not a constraint** at these sizes, and miss rates do not grow with
  the count: neither bounding worker state nor placement work has evidence behind it.
- **The small fields are the weakest standing** and have had no package: GF(31) and GF(32003)
  rows are 6–7× behind grobx at one worker.
- **Every frontier but three is an attempt not made.** The selected tier has not been run on
  any basis ladder, and 64 workers cannot be scored until #1762 is settled.
- **For solving, conversion is the wall on dense systems**: memory in operator construction at
  D = 8,192, then two one-thread stages.
