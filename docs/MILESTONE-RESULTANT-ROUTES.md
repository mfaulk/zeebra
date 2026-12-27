# M47 — Resultant Routes: Elimination Beyond Gröbner Bases, to a Verified Point

**Status:** planned 2026-12-26. A **laptop milestone** that runs beside
[M46](MILESTONE-WORKING-CORES.md): it takes no P620 hours, reserves no CCDs, and edits none of
M46's files. Tracker [#2486](https://github.com/mfaulk/zeebra/issues/2486).

**Measured at:** nothing yet. Every figure quoted below is from the note it links to; the M47
figures are targets and budgets. Any timing taken in M47 is a **development figure** on an
unpinned laptop and is labelled so; the pinned read belongs to the bench milestone that follows.

## 1. Objective

Give Zeebra a resultant route that is a solver and not a spike, and read the recent literature
against what the engines already do: **a resultant route that reaches a verified point, not only
an eliminant; the Dixon and bivariate constructions of 2026 lined up step by step against
Zeebra's own; and the complexity and specialization bounds of 2026 checked against the engines'
counters.**

Zeebra solves these systems today by Gröbner bases: F4, the signature engine, FGLM and the point
routes. The bounty instances that fix the corpus's frontier rule were not solved that way. Every
reference attack in [`crypto-corpus-families.md`](research/crypto-corpus-families.md) §1 is a
resultant or a univariate root-finding: Poseidon2 at KoalaBear and 2³¹ − 1 by a resultant-based
attack (ePrint 2026/150), Poseidon2 at Goldilocks by univariate root finding with Graeffe
transforms, Feistel-MiMC by a root of a degree-3¹⁷ polynomial. Zeebra has the pieces (a bivariate
resultant with three determinant kernels, Graeffe, half-GCD, root finding, affine elimination,
slices) and no route that puts them together, and its resultant module says so of itself:
*"Nothing in this module decides that a candidate is a solution."*

| What is known | Decision for M47 |
|---|---|
| The resultant route costs 578× F4 at the two-round frontier both routes share, and §3 of [`resultant-elimination.md`](research/resultant-elimination.md) names two loose constants: a degree bound 2× the observed degree, and a dense determinant since replaced by the Euclidean kernel (1 692× at order 1 458, [`structured-sylvester.md`](research/structured-sylvester.md) §5.5). The interpolation that dominated has been made quadratic. | Re-cost the route on today's kernels before building anything (package R, first step). |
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
   `resultant-elimination.md` §3 on today's tree. Record the field operations per stage. This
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
