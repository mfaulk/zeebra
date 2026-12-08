# Probabilistic mechanisms in Gröbner engines beyond block combinations: survey and M36 dispositions (#1288)

**Verdict:** superseded by [run-test-census.md](run-test-census.md) for the signature run-test recommendation

**Status:** reading, 2026-11-29. No Zeebra code changes and no new measurement. Figures are quoted
from the note named beside them and keep that note's provenance.
**Sources read at:** Zeebra `44e869d7`; grobx v0.155.1 `8005a2a1`; msolve 0.11.0
(`src/neogb/`, `src/fglm/`, `src/msolve/`); Groebner.jl 0.10.11 (`src/`). Paths below are relative
to those trees.
**Related:** #1287 ([`signature-zero-tests.md`](signature-zero-tests.md)), #1184, #1190, #1289,
#1290, [`monte-carlo-zero-skipping.md`](monte-carlo-zero-skipping.md),
[`grobx-randomization.md`](grobx-randomization.md), [`f4-tracing.md`](f4-tracing.md),
[`groebner-jl-implementation.md`](groebner-jl-implementation.md).

How each claim is known: **S** source code at the cited place, **T** paper full text, **A**
abstract only. The msolve and Groebner.jl stop rule, block size, sampler and tracer gate were
re-checked against the source after the survey; the rest is as surveyed.

## 1. Dispositions

Ranked by expected bearing on M36 (probabilistic competitiveness with grobx at one worker and in
parallel).

| # | Mechanism | Who ships it | M36 disposition |
|---|---|---|---|
| 1 | Run tests in the signature engine (§2.1) | grobx only | **Adopt** as the central work package, after #1287's count |
| 2 | Block combinations in conventional F4: stop rule, block size, threading (§2.2) | grobx, msolve (opt-in), Groebner.jl (default), Magma and Maple by attribution | **Adopt**: qualify #1184's mode on the bench host and settle three parameters the comparands disagree on (#1289) |
| 3 | A randomized check of the output basis (§2.5) | Groebner.jl | **Evaluate**: count its cost; it is the only cheap general detector found |
| 4 | GF(2) sketches (§2.3) | grobx only | **Conditional**: a prototype if GF(2) rows are in M36's panel |
| 5 | Tracing, learn then apply (§2.4) | msolve, Groebner.jl, giac | **Defer** for single solves; stays with #1190 for repeated shapes |
| 6 | Exact check and retry, "Las Vegas" (§2.5) | Groebner.jl (`certify=true`) | **Reject** as a route; keep `certify` opt-in |
| 7 | Randomized conversion and solving steps (§2.6) | msolve | **To #1290**; nothing for the basis score |
| 8 | Hilbert-function prediction (§2.7) | none inside F4 | **No action**: exact, structure-specific, already tried (#1080) |

Not found anywhere: a stated numerical failure bound in grobx's, msolve's or Groebner.jl's code or
documentation. Groebner.jl's says "no precise bound on the probability is known"
(`interface.jl:107`, S). A Zeebra mode with a whole-call bound would be alone in having one.

## 2. Mechanisms

### 2.1 Run tests in the signature engine

Covered in [`signature-zero-tests.md`](signature-zero-tests.md). In short: grobx tests the rest of
a stretch of signature-ordered rows that share one pivot set, with 1 combination at 64-bit primes
and 2 at 31-bit primes, and rules the whole stretch into the syzygies on a pass. msolve's signature
path (`sba_echelon_form_ff_32`, `neogb/la_ff_32.c:2512`) has no randomization (S), and Groebner.jl has no
signature engine. No paper describes such a test.

### 2.2 Block combinations: what the comparands actually run

All four engines reduce random combinations of a block of candidate rows and discard the block when
combinations come out zero. They differ in every parameter:

| | Block size | Stop rule | Multipliers | Default? |
|---|---|---|---|---|
| grobx | 64 rows, doubling after a block that makes no pivot | 2 zeros in total | nonzero, full field | on at p ≥ 46341 (`MANUAL.md`) |
| msolve | about √(3N) rows (`neogb/la_ff_32.c:2354`, S) | **first** zero (`:2429`, S) | `-l 44`: nonzero **15-bit** values whatever the prime (`:2358`, `:2386`, S). `-l 42`: `rand() % p` (`:3741`, S), which at 2³¹ − 1 under a Park–Miller `rand()` is a geometric progression ([`msolve-l42-mersenne31.md`](msolve-l42-mersenne31.md), #1593) | off; `-l 42/44`, and forced exact below 2^15. Used unconditionally in its saturation code (`neogb/f4sat.c`) |
| Groebner.jl | about √(3N) rows (`f4/linalg/backend_randomized.jl:32`, S) | **first** zero (`:119`, S) | full field, Xoshiro, default seed 42 | on; exact below characteristic 500 |
| Zeebra #1184 | ⌈√N⌉ rows by default | `zero_tests`, configurable | uniform, seeded | opt-in |

- **Guarantee.** The msolve paper puts the error at "roughly 1/p" and names more than one zero per
  block as a possible improvement (arXiv:2104.03572 §4.2, T); its code stops at one. With 15-bit
  multipliers the per-block error is nearer 2^−15 than 1/p. That is an inference from the sampler,
  not a stated figure.
- **Threading.** msolve and Groebner.jl both run blocks in parallel, each thread publishing pivots
  by compare-and-swap (`la_ff_32.c:2367`, `:2441`; `backend_randomized_threaded.jl`, S). A zero is
  then judged against whichever pivots happen to be published. Groebner.jl gives each task
  `copy(rng)`, so every task draws the same stream (`backend_randomized_threaded.jl:164`, S), which
  is the kind of defect a stated bound has to exclude.
- **Batch shaping.** One engine doubles its pair limit within a degree "to … make good use of
  probabilistic elimination" (Pearce, *Parallelizing the F4 Algorithm*, ICMS 2026 §2.1, T as
  surveyed and not re-checked). A heuristic with no guarantee.

**For M36.** #1184's mode exists but its screening cost (rank × block) keeps MQ10 flat
(`monte-carlo-zero-skipping.md` §7). The comparands suggest three things to measure in #1289: the
stop rule (1 against 2 zeros), the block size (√N, √(3N), or grobx's fixed 64 with doubling), and
block-parallel screening with atomically published pivots. The last is the only published route to
a *parallel* probabilistic reducer, and it is what the parallel quadrant needs.

### 2.3 GF(2) sketches

grobx only (`src/sketch.rs`, `MANUAL.md` *Rows ruled zero by sketches over GF(2)*, S). Random
combinations are useless over GF(2), where one test errs half the time. Instead:

- Once 2 rows of a plain round have reduced to zero in a row, draw a random 128-bit word for each
  column without a pivot. For each pivot column, set its word so that the pivot row's words XOR to
  zero. A row's sketch is the XOR of its columns' words: 0 for any row in the span of the pivots,
  uniform otherwise.
- Keep the sketches of rows made since the draw in a small echelon. A candidate row whose sketch
  reduces to 0 against that echelon is ruled zero without being reduced.
- A nonzero row passes with probability 2^(e − 128) for `e` sketches in the echelon, so the sketch
  is redrawn at 97, keeping each test under 2^−31.

msolve and Groebner.jl do nothing probabilistic over GF(2): both disable their randomized reducer
at small characteristic. No paper was found for the sketch.

**For M36.** It is cheap to state and has a clean bound, and M35's baseline has GF(2) MQ n = 14
stopping on a limit where grobx completes (#1186). It only matters if GF(2) is in the panel.

### 2.4 Tracing

- **What a trace holds** (msolve, `neogb/data.h:283`, `neogb/tools.c:63`, S): per round, the rows
  kept, the reducers they used, and the new leading monomials. Rounds that made nothing are
  dropped.
- **What apply skips:** pair generation, symbolic preprocessing and every zero row.
- **How a bad apply shows:** a zero reduction, a wrong count of new elements, or a wrong leading
  monomial, each reported as a bad prime (`neogb/f4.c:436`, `:457`, S). Groebner.jl documents that
  success "may be a false positive".
- **Single solve over one prime field: neither engine uses it.** msolve enters learn mode only for
  a modular image of a rational input (`neogb/f4.c:363`, S); Groebner.jl's GF(p) path calls F4
  directly. Both learn exactly: msolve's paper says the probabilistic reducer cannot tell which rows
  vanish and so cannot produce a trace (arXiv:2104.03572, Remark 4, T).
- **The one published single-solve use** is Joux–Vitse (ePrint 2010/158 §3.2, T): reduce the
  system to a small prime, run F4 there recording the trace, replay over the target prime. Success
  is heuristic, the only explicit failure test is a missing polynomial, and the authors rule it
  out for small fields.

**For M36.** A single probabilistic solve already skips its zero rows by testing, so a small-prime
precompute would have to pay for itself in pair handling and symbolic preprocessing alone. Those
are the serial stages that bound Zeebra's parallel scaling (#1187), which is the one reason to
revisit it later. For repeated solves of one shape the case is different and already measured:
660 of 660 same-shaped instances replay exactly at 2^31 − 1 (`f4-tracing.md`). That stays in #1190.

### 2.5 Checking the output

- **Exact check and retry.** Groebner.jl's `certify=true` runs the randomized F4, then a
  deterministic Buchberger check of all pairs in one matrix, and reruns on failure
  (`groebner/groebner.jl:106`, `f4/f4.jl:455`, S). In Zeebra the same check costs 1.23–1.78× the
  whole exact run ([`randomized-zero-acceptance.md`](randomized-zero-acceptance.md)), so a
  checked probabilistic run is slower than the exact one.
- **A randomized check.** Groebner.jl's `isgroebner` and its rational-reconstruction check reduce
  **one** random combination of all S-pair rows and accept if it is zero
  (`backend_randomized.jl:138–208`, S). A wrong basis passes with probability about 1/p.

**For M36.** The randomized check is the one cheap, general detector this survey found. It applies
to the signature mode as well, because it tests the output and not the run's decisions. Its cost is
building the S-pair matrix of the final basis, which the exact-check study above did not separate
from the reductions. That count is worth having before the plan fixes its error accounting.

### 2.6 Randomized conversion and solving

msolve's sparse FGLM draws a random start vector, takes a Krylov sequence of length 2D and runs
Berlekamp–Massey (`fglm/fglm_core.c`, S; arXiv:2104.03572 §4.4, T; Faugère–Mou arXiv:1304.1238, A).
A short or non-squarefree minimal polynomial sends it down a different path. It also offers a random
linear form to reach generic position, with coefficients from a very small range, and restarts the
pipeline when a later run reports a larger degree or positive dimension, naming the probabilistic
F4 as the cause (`msolve/msolve.c:2349`, S). Zeebra's conversion already has a certified Wiedemann
route (#1143, #1274). XL with block Wiedemann (Cheng–Chou–Niederhagen–Yang, CHES 2012, A) is a
point-solving method, not a basis engine. All of this belongs to #1290.

### 2.7 Hilbert-function prediction

Exact, and only with structure known in advance: regular sequences have no zero rows
(Bardet–Faugère–Salvy arXiv:1312.1655, Thm 9, T), and some determinantal and critical-point
families have a known rank per degree (arXiv:2302.05375, T). Neither msolve nor Groebner.jl has a
Hilbert step inside F4. Zeebra's version is #1080, which M35 measured at 1.042× and rejected.

## 3. Not read, and not found

- **Not read:** Traverso's Gröbner-trace paper (seen only as a citation), Arnold 2003,
  Noro–Yokoyama, Eder–Hofmann. Monagan–Pearce 2017 and Demin 2026 were not re-read; the repo's
  earlier notes are relied on for them.
- **Looked for and not found:** a multi-zero stop rule in msolve or Groebner.jl; tracing or a
  second-prime check applied to a single GF(p) solve; any GF(2)-specific probabilistic technique
  outside grobx; a published description of grobx's signature test or sketches.
- **Not surveyed:** Magma and Maple, which the papers credit with block combinations but whose
  source cannot be read.
