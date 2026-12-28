# M47 — Resultant Routes: Elimination Beyond Gröbner Bases, to a Verified Point

**Status:** integrated 2026-12-27; scored **below Minimum**, three of its four clauses met and #2430's verdict note missing (§6). The two unread papers (#2429, #2430), the multivariate step (#2483), the development read (#2484) and the route on the slice rows (#2496) are re-homed to a later session; the bench-host reads are #2519. Planned 2026-12-26. Tracker [#2486](https://github.com/mfaulk/zeebra/issues/2486).

A **laptop milestone** that ran beside [M46](MILESTONE-WORKING-CORES.md): it took no P620 hours,
reserved no CCDs, and edited none of M46's files.

**Measured at:** `75501094` (tag `measured/2480-resultant-recost`) for the
[re-cost](research/2480-resultant-recost.md); `e39c94c8` (`measured/2431-solving-degree-bounds`)
for the [solving-degree panel](research/2431-solving-degree-bounds.md); `377e2028`
(`measured/2425-f4-matrix-growth`) for the [matrix-growth read](research/2425-f4-matrix-growth.md);
`7cb620db` for the [certificate campaign](research/2426-specialization-certificates.md). Every
figure in §§1–5 is from the note it links to and the M47 figures there are targets and budgets.
**Counts are the result.** Every timing taken in M47 is a **development figure** from an unpinned,
shared macOS laptop and is labelled so; the pinned read belongs to the bench milestone that follows
(#2519).

## 1. Objective

Give Zeebra a resultant route that is a solver and not a spike, and read the recent literature
against what the engines already do: **a resultant route that reaches a verified point, not only
an eliminant; the Dixon and bivariate constructions of 2026 lined up step by step against
Zeebra's own; and the complexity and specialization bounds of 2026 checked against the engines'
counters.**

Zeebra solves these systems today by Gröbner bases: F4, the signature engine, FGLM and the point
routes. The bounty instances that fix the corpus's frontier rule were not solved that way. Every
reference attack in `crypto-corpus-families.md` (moved out in #2534) §1 is a
resultant or a univariate root-finding: Poseidon2 at KoalaBear and 2³¹ − 1 by a resultant-based
attack (ePrint 2026/150), Poseidon2 at Goldilocks by univariate root finding with Graeffe
transforms, Feistel-MiMC by a root of a degree-3¹⁷ polynomial. Zeebra has the pieces (a bivariate
resultant with three determinant kernels, Graeffe, half-GCD, root finding, affine elimination,
slices) and no route that puts them together, and its resultant module says so of itself:
*"Nothing in this module decides that a candidate is a solution."*

| What is known | Decision for M47 |
|---|---|
| The resultant route costs 578× F4 at the two-round frontier both routes share, and §3 of [`resultant-elimination-findings.md`](research/resultant-elimination-findings.md) names two loose constants: a degree bound 2× the observed degree, and a dense determinant since replaced by the Euclidean kernel (1 692× at order 1 458, [`structured-sylvester.md`](research/structured-sylvester.md) §5.5). The interpolation that dominated has been made quadratic. | Re-cost the route on today's kernels before building anything (package R, first step). |
| The CICO slice formulation and the cipher models left the crate in #668; the admitted Poseidon2 and Feistel-MiMC models are regenerated from `tools/permutation_corpus.py` strictly below a published attack. | Slices are re-derived from the admitted models under the frontier rule (package C). No cipher code and no attack code enters `src/`. |
| Four 2026 papers replace Gröbner elimination on Poseidon with a resultant (2026/3174, 2026/1905) or bound what F4 must do (2026/3150, 2026/3007); a fifth gives a checkable specialization criterion (2026/3151); a sixth reports 104 practical results on split-and-lookup hashes (2026/3327). Three are retrievable today; three need a PDF from the owner. | Package P: one `**Verdict:**` note each. An `owner-action` issue asks for the three PDFs and blocks nothing else. |
| #689 (polynomial-matrix determinants) is deferred "until a target is named", behind the owner gate #1811. | If the Dixon evaluation names a matrix-order to entry-degree ratio the Euclidean route does not serve, that is the named target: M47 records it on #689 and asks; it does not build it. |

## 2. Work and budget

Laptop budgets are per instance: **16 GB and one hour** unless an issue narrows them. Nothing is
pinned, nothing is reserved. A session that needs the bench host files an issue for the next
bench milestone and stops.

| Package | Priority | Laptop work | Owner input |
|---|---|---|---|
| P · Papers | P0 | [#2430](https://github.com/mfaulk/zeebra/issues/2430), [#2431](https://github.com/mfaulk/zeebra/issues/2431), [#2426](https://github.com/mfaulk/zeebra/issues/2426) (available now); [#2429](https://github.com/mfaulk/zeebra/issues/2429), [#2432](https://github.com/mfaulk/zeebra/issues/2432), [#2425](https://github.com/mfaulk/zeebra/issues/2425) (after the PDFs) | [#2477](https://github.com/mfaulk/zeebra/issues/2477): PDFs of 2026/3174, 2026/3327, 2026/3150 |
| C · Corpus | P0 | [#2478](https://github.com/mfaulk/zeebra/issues/2478) CICO slices of the admitted models as route inputs; [#2479](https://github.com/mfaulk/zeebra/issues/2479) the homogeneous MQ generator | — |
| R · The resultant route to a point | P0 | [#2480](https://github.com/mfaulk/zeebra/issues/2480) re-cost; [#2481](https://github.com/mfaulk/zeebra/issues/2481) early-terminating interpolation; [#2482](https://github.com/mfaulk/zeebra/issues/2482) roots, lift and verification; [#2483](https://github.com/mfaulk/zeebra/issues/2483) the multivariate step (successive bivariate, or Dixon if P says so) | — |
| B · Bounds and certificates | P1 | #2425's per-degree counts; #2431's counters; #2426's certificate and checker | — |
| D · Development read | P1 | [#2484](https://github.com/mfaulk/zeebra/issues/2484) the route against the default route, grobx and msolve on the admitted rungs: counts first, laptop timings beside them | — |
| I · Integration | P0 | [#2485](https://github.com/mfaulk/zeebra/issues/2485) note, guide page, index, the follow-up issues for the bench host | — |

P's three available papers and C start at once. #2480 needs nothing; #2481 and #2482 follow it
and need #2478's rows. #2483 waits on #2429 and #2430. B's three issues share one counter set and
one panel and are written by one agent at a time. #2484 runs on R's final tree. #2485 closes.

## 3. Experiments and decisions

### P · Papers

Each issue is already specified (#2429, #2430, #2431, #2426, #2432, #2425) and ends in a note with
a claims table, an ingredient map against Zeebra, one reproduced instance where the authors' code
runs, and a decision: a build issue with a go rule fixed before measurement, or a stop record.
Scope follows #668: the computational algebra is evaluated; attack code is not carried.
Provenance of any third-party implementation is recorded under
[`external-provenance-policy.md`](research/external-provenance-policy.md) and no code from it
enters the crate.

Read 2026/1905 and 2026/3174 together, since both replace Gröbner elimination on Poseidon with a
resultant, and read the ToSC version of 2026/1905 against the ePrint revision. Read 2026/3007,
2026/3150 and 2026/3151 together: the second rests on Moreno-Socías-type assumptions the third
gives a criterion for, and the first is the companion the second names.

### C · Corpus

**Slices.** A CICO rung of an admitted Poseidon2 or Feistel-MiMC model, reduced to the two-variable
form the bivariate route takes, is regenerated from `tools/permutation_corpus.py` with its seed,
rung and frontier check, and recorded with lineage like every other corpus row. The formulation
that left in #668 is at commit `9532a9a2` for reading; the new one is written from the admitted
models and the published specifications, and the manifest's frontier check refuses any rung at or
past the reference attack. A slice carries an independent verifier: a point of the slice, lifted,
satisfies the full CICO system.

**Homogeneous MQ.** The seeded generator #2425 asks for (m = n, every degree-2 monomial present),
n = 6..12, three primes, 20 seeds a cell, after a search for an existing one.

### R · The resultant route to a point

1. **Re-cost first.** Run the existing bivariate route on the admitted two-round slices with the
   Euclidean and half-GCD kernels and the quadratic interpolation, and refit the cost model of
   `resultant-elimination-findings.md` §3 on today's tree. Record the field operations per stage. This
   decides whether the two loose constants still matter and which stage dominates now.
2. **Early-terminating interpolation.** The bound `n·deg_x f + m·deg_x g` is 2× the observed
   degree on the row that finished. Interpolate to the observed degree with a stopping test
   (two consecutive agreeing reconstructions, then an off-domain check against the dense kernel,
   as `agrees_off_domain` already does). Equal eliminant, half the determinants, or a stop record.
3. **From the eliminant to a point.** Roots of the eliminant in the base field (the root finder
   exists), back-substitution into the second polynomial for the eliminated variable, lift
   through the slice to the full system, and verification. Every candidate is checked against the
   system it came from; a candidate that fails is counted, not dropped. Typed outcomes, as
   `SliceOutcome` has them: a verified point, no base-field point, or a budget stop.
4. **The multivariate step.** Only after #2429 and #2430: successive bivariate resultants against
   a Dixon matrix on three- and four-variable slices, as a prototype in new files with a go rule
   fixed before measurement. If the paper's construction needs a polynomial-matrix determinant
   the Euclidean route does not serve, that is recorded on #689 as the named target and the
   decision is the owner's (#1811). Nothing is built past the go rule in M47.

The route is **opt-in** and has its own entry point. It is not wired into dispatch or the solve
entry points in M47; a dispatch rule is a bench-host adoption read, filed for the next bench
milestone.

### B · Bounds and certificates

One counter set serves all three: per degree, matrix rows, columns and nonzeros; pivots and zero
reductions; pairs formed, rejected by each criterion, and selected; the maximum degree reached;
the Hilbert function of the result. Where a counter exists it is named; where one is missing the
issue says what would be counted and the counting is added outside M46's files or deferred.

- #2425: the counts against the dense Macaulay bound on the homogeneous MQ corpus now, and against
  the 2026/3150 column bounds once the paper is read; conventional F4 and the signature engine as
  separate arms; whether any count moves with the characteristic.
- #2431: the same panel plus Poseidon2 and Katsura rows, against the solving-degree and pair-count
  bounds; every row where the engine exceeds the bound's algorithm is a filed issue.
- #2426: the certificate (system, field, reduced grevlex basis, initial ideal, Hilbert series) and
  a checker that trusts no engine; the paper's examples reproduced; new (n, degrees) combinations
  if the laptop reaches them, and an `owner-action` issue if they exist.

### D · Development read

On every admitted Poseidon2 and Feistel-MiMC rung the default route completes inside the laptop
budget: the resultant route and the default route, each to a verified point, with the field
operations counted by stage and the laptop wall time beside the count. grobx and msolve run the
same rungs at the same worker count where they can (`tools/external/grobx-driver` and msolve
build on the Mac). Points are compared, not only digests. **Counts are the result; the timings
are a development read** and are reported as such, with the pinned read left to the bench host.

### Scope decisions

- **No attack code, no cipher implementation, no rung at or past a published attack** (#668 and
  the frontier rule). A slice is a corpus row with lineage like any other.
- **No edit under** `src/grobner/f4/`, `src/grobner/sigf4/`, `src/grobner/fglm/`,
  `src/linalg/lane*`, `src/linalg/dispatch.rs`, `src/linalg/echelon.rs`, `src/grobner/solve.rs`,
  `src/grobner/first_point*` or the dispatch rules: those are M46's. New work goes in new files
  under `src/grobner/resultant/` and `src/grobner/transform/`; an existing `mod.rs` gains a `mod`
  and a `pub use` line. Counters B needs inside an engine are deferred, not added.
- **No default changes.** The route is opt-in; no rule in dispatch; no kernel default
  re-decided without a bench read.
- **No P620 time.** A measurement that needs it is an issue for the next bench milestone.
- **No build past a go rule.** Dixon, polynomial-matrix determinants and a wider multivariate
  elimination each stop at the prototype and its projection.
- Deferred: Anemoi admission (#1747, owner), planted MinRank frontier rungs (#1789, bench host),
  seeded Feistel-MiMC points past 9 rounds (#1854), the remaining importers (#1368), GF(2) routes.
- Not scheduled: the wider algebra API's factorization follow-ups (#2371, #2409, #2454) stay on
  the laptop track outside this milestone.

## 4. Adoption and scoring

Laptop acceptance is **correctness, capability and counts**, not speed. Every point is verified
against the full system; every eliminant is checked off-domain against the dense kernel; every
count is reproducible from a committed record; every paper note carries a `**Verdict:**` header.
A development timing scores nothing on its own.

| Tier | Required evidence |
|---|---|
| Minimum | Verdict notes for the three retrievable papers (#2430, #2431, #2426). The slices are admitted with lineage and verifiers. The route is re-costed on today's kernels. The homogeneous MQ counts are published against the Macaulay bound. |
| Successful | The resultant route returns a verified point on every admitted two-round Poseidon2 slice the default route completes, the same points, opt-in, with typed outcomes and budgets. Early termination halves the determinants or is recorded as not applying. All six paper notes are written, or the missing PDFs are recorded as the reason. The three B tables are published and every exceedance is a filed issue. |
| Strong | The route reaches a verified point on an admitted rung where the default route stops on the laptop budget (refusal, memory or the hour), and D's count by stage says why. A prototype of the multivariate step exists with its projection and go decision. The specialization certificate checks the paper's examples. |
| Exceptional | A rung neither grobx nor msolve completes on the laptop budget that the route completes with a verified point, counted, and the bench-host read is filed with its prediction. Or a new (n, degrees) certificate the literature does not cover, with its `owner-action` issue. |

## 5. Integration

The closing issue appends the frozen revisions, the paper verdicts in one table, the re-cost and
the route's stage counts, the B tables, D's counts with the development timings labelled, the
deviations, and the list of bench-host follow-ups filed. It adds the route to
[`solving-systems.md`](guide/solving-systems.md) as an opt-in route with its contract, regenerates
the research index, and leaves the status page alone: standing is written at a bench milestone's
integration. No release of its own; the API additions carry `changelog.d/` fragments and ship with
the next release.

## 6. Integration report (#2485)

**M47 scores below Minimum.** Three of the tier's four clauses are met: the slices are admitted
with lineage and verifiers (#2478), the route is re-costed on today's kernels (#2480), and the
homogeneous MQ counts are published against the Macaulay count (#2425). The fourth is not: of the
three retrievable papers, #2431 and #2426 have verdict notes and #2430 does not. Its agent, and
#2429's, stopped before writing anything, twice each, refused by the model's safeguards (the
papers are resultant attacks on round-reduced Poseidon); the owner labelled both `cyber` and chose
a session on another model over a retry on this one, so both are re-homed and score nothing here.
Above Minimum, the clauses met are the ones a package finished: early termination is recorded, the
three B tables are published with every exceedance filed, the certificate checker passes the
paper's nine examples, and 17 certified types outside the literature the paper cites carry their
`owner-action` issue (#2510). The route reached no admitted slice: #2478's rows landed last
(`878d36c6`), after R's three packages had been built and read on synthetic pairs, and no session
has run the route on them (#2496). D was not run. No P620 hour, no CCD, no edit in M46's files.

| Tier | Status | Evidence |
|---|---|---|
| Minimum | **missed on one clause** | Met: 24 slice rows with lineage, a lift-and-verify check and a mutation test (`crypto-corpus-families.md` (moved out in #2534) §8, PR #2516); the route re-costed per stage, both kernels, early termination off and on ([`2480-resultant-recost.md`](research/2480-resultant-recost.md)); 420 homogeneous MQ cells counted by degree against `N(m, d)` and the 2026/3150 bounds ([`2425-f4-matrix-growth.md`](research/2425-f4-matrix-growth.md)). Missed: a verdict note for #2430 (`cyber`, not read). #2431 and #2426 have theirs |
| Successful | missed | Met: early termination recorded (2480 §2.1: the determinants halve, 13 123 → 6 576 samples at `d = 81`, and with the Euclidean kernel the saving goes to the Newton tail); the three B tables published, every exceedance filed (#2497; 2425 found none, its one finding is #2511); four of six paper notes, the two missing recorded above (not for want of PDFs: #2477 is closed). Not met: a verified point from the route on an admitted two-round Poseidon2 slice, same points as the default route (#2496) |
| Strong | missed | Met: the certificate checks the paper's nine examples ([`2426-specialization-certificates.md`](research/2426-specialization-certificates.md) §3). Not met: no admitted rung where the default route stops was attempted (D not run); no multivariate prototype (#2483, blocked by #2429 and #2430) |
| Exceptional | missed | Its second clause is met as written: 17 `(n; degrees)` types certified outside Proposition 3.9 and the results the paper cites, with #2510 for the owner; the note says it did not survey the wider literature. Its first clause was not attempted |

- **Frozen revisions.** The merged packages, in merge order: #2479 → `aa2c4ec4` (PR #2490, the
  generator and the 420-cell corpus); #2431 → `d23ee83e` (PR #2494; records at `e39c94c8`, tag
  `measured/2431-solving-degree-bounds`); #2481 → `9bd6a20e` (PR #2495); #2482 → `316b71e2`
  (PR #2503); #2480 → `6257c517` (PR #2504; records at `75501094`, tag
  `measured/2480-resultant-recost`); #2425 → `da5258b4` (PR #2507; records at `377e2028`, tag
  `measured/2425-f4-matrix-growth`); #2478 → `878d36c6` (PR #2516); #2426 → `6e0c4fe4` (PR
  #2506; campaign at `7cb620db`). #2432's note was merged before this session opened; #2477 is closed with the three PDFs
  in the ePrint cache. The report's tree is this PR's merge commit.
- **Paper verdicts.** One row per issue of package P; the `**Verdict:**` header of each note is
  the authority.

  | Issue | Paper | Verdict |
  |---|---|---|
  | [#2430](https://github.com/mfaulk/zeebra/issues/2430) | 2026/1905, *A Better Bivariate Resultant Attack on Round-Reduced Poseidon* (ToSC 2026(4) copy cached) | **not read.** `cyber`: two claims lapsed with nothing written. Re-homed to a session on another model |
  | [#2429](https://github.com/mfaulk/zeebra/issues/2429) | 2026/3174, *Improved Dixon Resultants: Applications to Poseidon* | **not read**, as #2430. The target #689 waits for is therefore still unnamed, and #2483's go rule is unwritten |
  | [#2431](https://github.com/mfaulk/zeebra/issues/2431) | 2026/3007, Di Muzio–Semaev, the solving degree and pair criteria | **reference.** `d_solv ≤ d_reg` holds for an algorithm that first pays a full Macaulay elimination of the leading forms at `d_reg`; on a 49-row panel conventional F4 never processed a polynomial above `d_reg` either, one lcm degree of bookkeeping aside; the pair bound is 11 to 1.6 million times the pairs F4 reduced, the slack in the bound; the exact `d_reg` is not a planning feature, and the semiregular prediction the planner has equalled it on all 44 rows where it exists ([note](research/2431-solving-degree-bounds.md)) |
  | [#2426](https://github.com/mfaulk/zeebra/issues/2426) | 2026/3151, Kudo–Yokoyama, a simultaneous criterion for Fröberg and Moreno-Socías | **adopted.** `grobner::specialization_certificate::check` trusts nothing beyond field arithmetic, a Hilbert-series recursion and three theorems; all nine of the paper's examples certify with the authors' Hilbert functions and basis sizes; 28 types certified, 17 new relative to the paper and the results it cites; the producer stopped at `(11; 2^11)` by the hour, the 16 GB budget never approached ([note](research/2426-specialization-certificates.md)) |
  | [#2432](https://github.com/mfaulk/zeebra/issues/2432) | 2026/3327, practical results on split-and-lookup hashes (preliminary version) | **reference.** 104 results and their wall times, every method deferred to a full version, so none of its three mechanisms can be compared with Zeebra yet; nothing is built, and #2488 re-reads it when the methods are published ([note](research/2432-split-and-lookup-results.md)) |
  | [#2425](https://github.com/mfaulk/zeebra/issues/2425) | 2026/3150, Suo–Liu–Chen–Wang, the complexity of F4 for MQ | **reference.** Conventional F4 is the paper's model, measured: on all 420 cells no round of either engine, or of msolve's two F4s, is above any bound whose hypothesis holds in its cell; Theorem 3.5's pair bound is exact on every generic cell; F4's columns are the almost-revlex closure itself at `n ≤ 7` and 94–100 % of it above, peak width 1.27–1.36 × 2^n; the signature engine's matrices are 0.45–0.9× as wide, which the model does not describe; only the nonzeros move with the characteristic on a generic cell ([note](research/2425-f4-matrix-growth.md)) |

- **The re-cost and the route's stage counts** ([`2480-resultant-recost.md`](research/2480-resultant-recost.md),
  `75501094`; synthetic total-degree pairs with a planted point, `d = 3, 9, 27, 81` and `243`,
  over `m31`, Goldilocks and `p32003`, one worker). *Which stage dominates:* with the kernels as
  shipped (dense default, early termination off) the sampling stage is the route, `(16/3) · d^5`
  products and 99 % of the eliminant's laptop wall at `d = 81`; with the Euclidean kernel it is
  still the largest stage of the eliminant (74 %, `≈ 2 d^4`) and the route to a point has a new
  largest stage, root finding, which at `d = 81` on `m31` and Goldilocks costs more wall than the
  whole eliminant (§3, §5). *The refit:* §3 of `resultant-elimination-findings.md` had the exponent right
  and the constant 3× high (`16` for `16/3`); the structural model handed to package R is
  eliminant products `≈ 2 d^4` (Euclidean, proven bound), `d^4` plus `d^4/2` tail subtractions
  (Euclidean, early termination), `(16/3) d^5` (dense), within 5 % at `d = 243` on both arms
  (§2.2). The dense-to-Euclidean ratio is 59× at `d = 27` and 201× at `d = 81`; the kernel default
  is the first thing to fix and is a bench read (#2519), not re-decided here. *Early termination:*
  the bound is exactly 2× loose on every row and the determinants halve, but with the Euclidean
  kernel the Newton tail's `S²/2` subtractions equal the determinant work and the terminated run
  is slower at `d = 243` (12.1 → 12.7 s, development figures); 2480 §5 names the `O(S)` stop that
  would replace it. *The ratio to the default route* (§4, counted products): the resultant's are
  2 088× fewer than direct-lex F4 at `d = 9`, which does not finish `d = 27` in 300 s; against
  grevlex-then-FGLM, 18× fewer at `d = 9`, 23× at `d = 27`, 101× at `d = 81` and 364× at
  `d = 243`, a ratio that grows linearly in `d` because the FGLM operator's entries do
  (`≈ 1.7 d^5` against `≈ 1.1 d^4`). Root finding, back-substitution and verification have no
  field-operation counter (deferred, §6); the F4 count at `d ≥ 81` is unobserved because the
  signature route's elimination is not instrumented.
- **Package B's three tables.** (1) [`2425-f4-matrix-growth.md`](research/2425-f4-matrix-growth.md)
  §3–§5: both engines' and msolve 0.12.0's matrices by degree on all 420 cells of #2479's corpus
  against `N(m, d)` and the paper's six column bounds; 0 of 3 725 F4 rounds and 0 of 3 549
  signature rounds above any bound whose hypothesis holds; the largest matrix of the corpus
  7 229 × 5 249 at `n = 12` where the degree-`(m + 1)` Macaulay width is 2 496 144; 30 % of the
  GF(31) cells leave the generic staircase and #2479's five odd seeds are one vanished pivot each
  (§8). Filed: #2511. (2) [`2431-solving-degree-bounds.md`](research/2431-solving-degree-bounds.md)
  §3: 49 rows (homogeneous MQ at four fields, `m = 2n` MQ, Katsura 6–12, three Poseidon2 CICO
  rungs) against the solving-degree and pair bounds; F4's largest polynomial degree is `d_reg + 1`
  on the homogeneous and Katsura rows and `d_reg` on the `m = 2n` rows, never more; on the
  Poseidon2 rows `d_reg` does not exist and the theorem is true and empty. Filed: #2497 (the one
  excess, worth nothing at these sizes), #2498 (deferred counters, after M46), #2499 (the
  signature engine's live-entry refusal on `poseidon2-rf2-rp2`), #2500 (field equations paired at
  degree `q`). (3) [`2426-specialization-certificates.md`](research/2426-specialization-certificates.md)
  §3–§4: the paper's nine systems through the checker, then 19 further types over `F_31`,
  `F_32003`, `F_65537` and `F_{2^31−1}` (39 cells), one cell not certifying (four cubics over
  `F_31`, seed 0) and kept as the negative. Filed: #2509 (certificates without cofactor rows),
  #2510 (`owner-action`, the new types).
- **Package D.** Not run. #2484 runs on R's final tree over the admitted slice rungs, and those
  rungs did not exist until `878d36c6`, after the re-cost and R's two builds; no session then ran
  the route on them. There is no development timing to label: the only route-against-default
  figures are 2480's, on synthetic pairs. The read waits on #2496 (the route on the slice rows,
  laptop) and the pinned version is #2519.
- **Deviations from §2–§3.** (1) The order inverted: §2 has #2481 and #2482 following #2478's
  rows, and the rows landed last, so #2480, #2481 and #2482 ran on synthetic pairs and random
  systems with planted points, differentially against `solve_zero_dimensional`; each note and PR
  says so, and `EarlyTermination::DEFAULT_STABLE_SAMPLES = 2` is the plan's figure, not a measured
  one (#2496). (2) No slice went through the route, so the Successful tier's first clause was not
  attempted. (3) No multivariate prototype and no go rule: #2483 is blocked by the two unread
  papers. (4) #2478's generator refuses a rung whose dense pair would pass 65 536 terms, so the
  manifest carries KoalaBear `rp0–3`, `m31` `rp0–1`, Goldilocks `rp0–3` and Feistel-MiMC `r2–10`
  where the issue's ladder allowed `rp ≤ 5`; #2512 asks how the higher rungs are carried. (5) Two
  papers unread for a reason §1 did not foresee: not missing PDFs but the model's safeguards; the
  owner's decision is recorded on both issues. (6) D not run. The scope decisions held: no cipher
  or attack code in `src/`, no rung at or past a published attack, no edit under M46's paths (each
  R PR says which `mod.rs` gained a line), no default changed, no P620 time, nothing built past a
  go rule.
- **Instruments.** No `research-*` feature was added, so none is retired: #2480's example is
  behind the standing `research-work` feature, #2431's and #2425's behind the standing
  `research-sigf4`, #2426's needs none, and `python3 tools/check-research-features.py --online` is
  clean at this report. 2431 §6 says why its instrument stays (#2498 reruns the panel through it).
- **Follow-ups filed.** Laptop: #2496 (R's differential tests and 2480's per-stage table on the
  slice rows), #2497, #2499, #2500, #2509, #2511, #2512; after M46 integrates: #2498; waiting on
  the authors: #2488 (from #2432). Owner: #2510. **Bench host**, filed here: #2519, the
  determinant kernel default and the route's dispatch rule, with 2480's per-stage table pinned on
  the slice rows. Re-homed with a comment on each: #2429 and #2430 stay open under `cyber` for a
  session on another model; #2483, #2484 and #2496 wait on them and on the slice runs; #2512
  waits on an owner decision.
- **Release.** None of its own. The fragments `changelog.d/2479.md`, `2480.md`, `2481.md`,
  `2482.md` and `2426.md` ship with the next release.
- **Next milestone's inputs.** Bench host: #2519. Laptop, carried: #2429, #2430 (another
  model), #2483, #2484, #2496, #2512. Named target for #689: none; the Dixon read that would name
  it is #2429.
