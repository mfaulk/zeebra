# M41 — Workstation Scale: Cryptographic Rows, 64 Cores, and the Limits That Stop Them

**Status:** accepted 2026-12-07 with the default in each of §11's decisions; amended the same day
(§11a): solving is reported on a defined clock, and the tiers are the campaign manifest's.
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
