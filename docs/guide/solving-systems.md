# Solving polynomial systems

Zero-dimensional solving end to end: the lex route, FGLM conversion, resultants, solution
verification, and how the solver chooses a route.

`grobner::solve` finds every point of F^N at which a system of multivariate polynomials
vanishes, over a finite field F:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::solve, MultivariatePolynomial};

let vars = ["x", "y"];
let system = vec![
    MultivariatePolynomial::<2, Zp13>::parse("x + y", vars).unwrap(),
    MultivariatePolynomial::<2, Zp13>::parse("x*y - 1", vars).unwrap(),
];

let mut rng = StdRng::seed_from_u64(0);
for point in solve(&system, &mut rng) {
    println!("x = {}, y = {}", point[0], point[1]);
}
```

It computes a lexicographic Grobner basis, which is triangular, then assigns variables from the
last backwards. At each step the basis polynomials that have become univariate in the current
variable are solved with `roots`, so only their common roots are tried. An inconsistent system is
detected from its basis being `{1}` and yields no points. The order of the returned points is
unspecified.

A system with finitely many solutions therefore needs no enumeration, and works over fields far
too large to list — the tests cover GF(2^31 - 1) and the largest 64-bit prime.

A system that leaves a variable unconstrained is the exception. Its solution set grows with the
field, so covering a free variable means enumerating, and `solve` refuses above an order of 2^20.
That is a limit on the size of the answer rather than on the method.


## Solving zero-dimensional systems

`grobner::solve_one` finds one solution and stops; `grobner::solve_zero_dimensional` finds every
distinct one. Both refuse a system that is not zero-dimensional rather than enumerating the field,
and both report every failure as a `Result`:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::fields::Zp2147483647;
use zeebra::grobner::{solve_one, SolveError};
use zeebra::{MultivariatePolynomial, Zero};

type F = Zp2147483647;
let mut rng = StdRng::seed_from_u64(1);

// Two equations, two unknowns, finitely many solutions.
let system: Vec<MultivariatePolynomial<2, F>> = ["x^2 - 4", "y - x"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
    .collect();
let point = solve_one(&system, &mut rng).unwrap().expect("a solution exists");
assert!(system.iter().all(|p| p.eval(&point).is_zero()));

// A curve has infinitely many solutions, so it is refused rather than enumerated.
let curve: Vec<MultivariatePolynomial<2, F>> =
    vec![MultivariatePolynomial::parse("x*y - 1", ["x", "y"]).unwrap()];
assert_eq!(solve_one(&curve, &mut rng), Err(SolveError::PositiveDimensional));
```

`Ok(None)` means the system is zero-dimensional and has **no solution over the base field** — which
is an answer, not a failure. `x^2 + 1` over GF(3) has quotient dimension two and no point in GF(3).
Only `Err` means the computation could not be completed, and `SolveOptions` bounds it: search
branches, returned solutions, and the F4 and FGLM limits underneath. An exceeded budget is an error
rather than a truncated list. `SolveOptions::default().with_memory_ceiling(bytes)` derives both
stages' memory limits from the resident size the process may reach, in place of the fixed
defaults ([f4.md](f4.md#limits-from-a-memory-ceiling)).

### Which answer, and what it cost

`Ok(None)` collapses two different answers: the equations may contradict each other, or they may
simply have no base-field solution while the variety is nonempty over an extension.
`solve_one_with_outcome` separates them and returns the diagnostics alongside:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::{solve_one_with_outcome, SolveOptions, SolveOutcome},
             MultivariatePolynomial};

type F = Zp2147483647;
let parse = |s| MultivariatePolynomial::<2, F>::parse(s, ["x", "y"]).unwrap();
let options = SolveOptions::default();

// 1 is in the ideal: the equations contradict each other.
let contradiction = vec![parse("x - 1"), parse("x - 2")];
let (outcome, _) =
    solve_one_with_outcome(&contradiction, &mut StdRng::seed_from_u64(1), &options).unwrap();
assert_eq!(outcome, SolveOutcome::Inconsistent);

// 2^31 - 1 is 3 mod 4, so -1 is not a square: zero-dimensional, and no point in the field.
let no_point = vec![parse("x^2 + 1"), parse("y")];
let (outcome, statistics) =
    solve_one_with_outcome(&no_point, &mut StdRng::seed_from_u64(1), &options).unwrap();
assert_eq!(outcome, SolveOutcome::NoBaseFieldPoint);

// And what the route cost, which `solve_one` discards.
assert!(statistics.f4.is_some());
```

### What a first-point search can establish

A route that can miss a solution returns `grobner::first_point::Incomplete<N, F>`.
Call `Incomplete::verify` with the original generators after lifting a candidate back to
the original coordinates. Only a point that satisfies every generator reaches `Found`.
A bad candidate gives `Unknown(Stop::Rejected)`. Exhausting a budget or search bound
and finding that a route does not apply also give distinct reasons for `Unknown`.

Only a `Complete<N, F>` route can return `NoneCertified`. Its certificate distinguishes
an inconsistent ideal from absence of a base-field point. A transformed search can
carry that conclusion back only if every original solution projects to a solution
of the transformed system and the search there was complete. Pinning a variable
can discard solutions. Even an inconsistent slice therefore gives `Unknown` through
`Incomplete::from_slice`.

A `Report` records the final outcome and each attempt in order, including the route,
outcome, elapsed time and peak resident bytes when measured. Recording an incomplete
attempt preserves its stop reason. The existing `solve_one_with_outcome` API is unchanged.

### Propagating assignments before computing a basis

Use `grobner::transform::propagate` when one equation can determine a variable
and substituting that value can expose the next equation. The one-point entry
points run it without forks before they compute a basis, under a work limit (see
[*The probe before the complete route*](#the-probe-before-the-complete-route));
call it directly for forks, or for the partial assignment of a stalled branch.

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::{first_point::Complete, transform::propagate},
    FiniteField, MultivariatePolynomial};

let system = ["x*y - 6", "x - 2"].map(|p|
    MultivariatePolynomial::<2, Zp13>::parse(p, ["x", "y"]).unwrap());
let result = propagate(&system, 0, &mut StdRng::seed_from_u64(1));
let Complete::Found(witness) = result.outcome else { panic!("expected a point") };
assert_eq!(witness.point(), &[Zp13::new(2), Zp13::new(3)]);
```

The second argument limits extra branches across the search. Zero permits
unique roots. A choice among three distinct roots costs two forks. Extraction
skips univariate degrees above 4096 to bound dense storage. A fork or degree
limit can give `Unknown(Stop::BoundReached)`. A stall with no usable equation
gives `Unknown(Stop::Inapplicable)`.

On either stop, `result.slice` holds one partial assignment. Inspect its
`fixed()` coordinates or call `apply(&system)` to substitute them and append
pinning equations. A solution of that slice can establish a witness after
verification. A negative answer on one branch cannot rule out other branches.
Propagation reports certified absence only when every branch ends in a
contradiction. It verifies a full assignment against the original generators.

### The probe before the complete route

Since M45 every one-point entry point (`solve_one`, its `_with_options`, `_with_outcome`,
`_reported` and `_controlled` forms, `solve_one_planned` and `first_point::solve`) opens with
the propagation above, without forks, and runs the complete route (a basis, a conversion if the
strategy asks for one, the search) only when the probe returns no point. A point the probe
finds is substituted into every generator before it is returned. Anything else it finds proves
nothing: absence is reported by the complete route alone, even where propagation itself ran
into the contradiction. `solve_zero_dimensional`, which needs every point, never probes.

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::{solve_one_reported, SolveOptions, SolveOutcome},
    FiniteField, MultivariatePolynomial};

// Each generator has one unknown once the ones before it are solved.
let chain = ["y - x^3", "x - 2", "z - x*y"].map(|row|
    MultivariatePolynomial::<3, Zp13>::parse(row, ["x", "y", "z"]).unwrap());
let (outcome, statistics) =
    solve_one_reported(&chain, &mut StdRng::seed_from_u64(1), &SolveOptions::default());
assert_eq!(outcome, Ok(SolveOutcome::Point([2, 8, 3].map(Zp13::new))));
let probe = statistics.probe.expect("the probe ran");
assert!(probe.found() && probe.work <= probe.work_limit);
assert!(statistics.f4.is_none()); // no basis was computed

// The complete route alone, as before M45.
let (complete, statistics) = solve_one_reported(
    &chain, &mut StdRng::seed_from_u64(1), &SolveOptions::default().complete_only());
assert_eq!(complete, outcome);
assert!(statistics.probe.is_none() && statistics.f4.is_some());
```

- **The limit is work, not time.** `SolveOptions::probe` is a `PointProbe`: the probe may spend
  `max_passes` (64) times the input's term count in term evaluations, where building the
  incidence lists costs each generator's terms once, each reduction of a generator costs them
  again, and extracting the roots of a generator of degree `d > 1` costs `d²`. No clock is
  read, so a system stops at the same place on every machine. An input with no generator in a
  single variable costs one scan and no work. `max_passes = 0` (`PointProbe::off()`,
  `SolveOptions::complete_only()`) skips the probe.
- **Which point.** With `max_forks = 0`, the default, every value the probe assigns is forced,
  so a point it returns is the system's only point over the base field. The probe draws from a
  generator of its own, never the caller's, so after a probe that found nothing the complete
  route returns the point it returns with the probe off.
- **What it records.** `SolveStatistics::probe` is a `ProbeRecord` (`stop`, `work`,
  `work_limit`); when `found()` is true no basis was computed, so `f4` and `fglm` are `None`.
  `SolveStages::probe` is its time under `measure_stages`. `solve_one_planned` records it as
  `SolvePlan::opening`, charges its time to `PlanBudget::max_elapsed` and `total_elapsed()`,
  and a plan whose probe found the point has no attempts. `first_point::Report` carries it as
  the `propagation` attempt and in `Report::statistics`.
- **Two answers change.** A system that is *not* zero-dimensional and has exactly one base-field
  point the probe reaches returns that point, where the complete route returns
  `Err(SolveError::PositiveDimensional)`: `x³ − 2x` and `(x² − 2)(y − 3)` over GF(13) have the
  one point (0, 3) and a line over the closure. And a system the complete route's budgets would
  refuse returns its point instead of their error. A caller that relies on either error asks
  for the complete route with `complete_only()`.

A chain the probe solves costs about two passes: one to index, one reduction a generator. The
read behind the default is [`m45-s-point.md`](../research/m45-s-point.md); the probe's work and
time on the AIR chain are in [`2329-point-probe-cost.md`](../research/2329-point-probe-cost.md).

`solve_one_controlled` is `solve_one_reported` under a caller's `FglmControl`
(see [*Bounding one conversion*](#bounding-one-conversion-fglmcontrol)): the deadline and the
cancellation stop the probe, the basis computation and the conversion, the deadline stops the
search, and the control's certificate and product-team settings are the conversion's. A stop is
an error (the stage's own, or `SolveError::StoppedByControl` for the search) and never an answer.

### A Monte Carlo basis for one point

`SolveOptions::monte_carlo` computes the Gröbner basis with `f4_monte_carlo` for the one-point
entry points. The answer is as certain as the exact pipeline's: a point is substituted into the
original equations before it is returned, and any other result of that attempt is discarded and
recomputed exactly. `SolveStatistics::randomized_point` says which happened.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647,
             grobner::{solve_one_with_outcome, MonteCarloZeros, SolveOptions, SolveOutcome},
             FiniteField,
             MultivariatePolynomial};

type F = Zp2147483647;
let parse = |s| MultivariatePolynomial::<2, F>::parse(s, ["x", "y"]).unwrap();
let system = vec![parse("x^2 - y"), parse("y - 4")];
let options = SolveOptions {
    monte_carlo: Some(MonteCarloZeros::from_entropy()),
    ..SolveOptions::default()
};
let (outcome, statistics) =
    solve_one_with_outcome(&system, &mut StdRng::seed_from_u64(1), &options).unwrap();
let SolveOutcome::Point(point) = outcome else { panic!("(2, 4) is a solution") };
assert!(system.iter().all(|f| f.eval(&point) == F::new(0)));
assert!(statistics.randomized_point);
```

It is off by default. On systems the dispatcher sends to the signature engine the exact basis is
the faster one, and a system with no base-field point pays for both attempts
([`m36-point-solving.md`](../research/m36-point-solving.md)).

Every `SolveOutcome` variant is an answer; a crossed budget is still an `Err` and can never appear
as one. `SolveStatistics` carries the Gröbner stage's `F4Statistics` and, on the converting route,
the `FglmStatistics`, with `estimated_peak_bytes` the larger of the two stage estimates. That
figure is an estimate of the *representation* — on katsura-7 under lex it is 320 MB against a
measured 1,303 MB of process RSS, so use `util::peak_resident_bytes` when the question is about the
process.

Order conversion reads the caller's graded basis in place and keeps no copy of it (#2182). On
Poseidon2 R_P = 3 (D = 16,807) that took conversion's heap peak from 3.52 to 0.66 GB
([`last-operator-memory.md`](../research/last-operator-memory.md)). An algebra from
`QuotientAlgebra::new` still owns its source, so `source_basis` and `coordinates` are unchanged.

**Stage clocks (#1803).** `SolveOptions::measure_stages` fills `SolveStatistics::stages` with a
`SolveStages`: `basis`, `operators` (the quotient basis and multiplication operators), `sequence`
(Wiedemann's scalar sequence, zero on the classical walk), `dependence` (the rest of the
conversion: the classical walk, or reconstruction and certificate), `extraction` (the search) and
`check` (substituting each point into the generators). It is `None` unless asked for. It sets
`FglmOptions::measure_stages`, whose operator loop reads a clock per column; the basis's own split
is `F4Diagnostics::measure_stages`, set separately. A solve that stops keeps the stages it ran. The
`zeebra` adapter's point tasks always measure and report them as `solve: basis` … `solve: check`
inside `solve`; `m34_matrix --task point --stages` prints them as `point_stages`.

### Extracting candidate roots lazily (opt-in)

Each level of the search tries the base-field roots of the constraints univariate in its variable.
By default (`RootExtraction::Eager`) it computes all of them before trying the first one. When the
first one extends to a point, the splitting spent on the rest was wasted. `RootExtraction::Lazy`
draws them from a `RootStream` instead. The stream computes `gcd(f, x^q - x)` once, splits only
as far as the next root needs, and keeps the unsplit factors. A branch that dies resumes the
stream. `RootExtraction::GcdFirst` takes the gcd of all the level's constraints before streaming.
Every route tries the same values, so the solution set is the same. Only the work done before the
first point differs, and `SolveStatistics::roots` counts it.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::{solve_one_with_options, RootExtraction, SolveOptions},
             MultivariatePolynomial};

type F = Zp2147483647;
let parse = |s| MultivariatePolynomial::<2, F>::parse(s, ["x", "y"]).unwrap();
// 9 divides 2^31 - 2, so y has nine roots here, and each extends to x = y + 1.
let system = vec![parse("x - y - 1"), parse("y^9 - 1")];
let options = SolveOptions { root_extraction: RootExtraction::Lazy, ..SolveOptions::default() };
let (point, statistics) =
    solve_one_with_options(&system, &mut StdRng::seed_from_u64(1), &options).unwrap();
assert!(point.is_some());
assert_eq!(statistics.roots.roots_available, 9 + 1); // nine for y, one for x
// One root of y was split out, so fewer than the eight splits that separating all nine takes.
assert!(statistics.roots.splits < 8);
```

A stream that stops early is an error, not an answer. A split that runs out of attempts
(`SolveOptions::max_split_attempts`, 1000 by default) returns
`SolveError::RootExtraction(RootStreamError::RetryExhausted { .. })`, and the roots it had not
reached are still candidates. `RootStream` can be used on its own, too. It also reports
`Interrupted` when its caller's check between splits says stop, and `EveryElementIsARoot` for the
zero polynomial, where `roots` panics.

Measured on a laptop (`examples/lazy_roots_ablation.rs`, #1166), lazy extraction cut
back-substitution time by 1.7x to 3x when the eliminant had 16 to 256 base-field roots. It did so
even when 37 dead branches came before the one that extended. It was no faster, and on katsura-5
slower, when each level has only one or two roots. It stays opt-in until a whole-`solve_one`
measurement says otherwise.

### Structural analysis, which decides nothing

`grobner::analyze` reads a system's shape off its terms without computing anything:

```rust
use zeebra::{fields::Zp2147483647, grobner::analyze, MultivariatePolynomial};

type F = Zp2147483647;
let system: Vec<MultivariatePolynomial<3, F>> = ["x*y - 1", "x^2 - z"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap())
    .collect();

let shape = analyze(&system);
assert_eq!(shape.quadratic_generators, 2);
assert_eq!(shape.occurrences, vec![2, 1, 1]);      // per variable, generators it appears in
assert!(!shape.constant_contradiction);
// Least-constrained variable first. A ranking, not a recommendation.
assert_eq!(shape.specialization_candidates(), vec![1, 2, 0]);
```

`constant_contradiction` is the only sound conclusion in `SystemShape` — a nonzero constant
generator puts 1 in the ideal by itself. **Nothing else there bounds the quotient dimension or the
solving degree.** In particular `generators == variables` proves nothing: cyclic-4 is four
equations in four variables and positive-dimensional, katsura-4 is four in four and
zero-dimensional, and the two agree on every column `analyze` reports.

### Letting the solver choose

`solve_one_planned` picks a route on stated grounds and, if permitted, tries the other one — with
a decision log beside the answer. It is opt-in: the explicit entry points above are untouched.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::katsura, solve_one_planned,
             PlannedSolveOptions, SolveOutcome, SolvePolicy}};

let options = PlannedSolveOptions::with_policy(SolvePolicy::AutoWithFallback);
let (outcome, plan) = solve_one_planned(
    &katsura::<7, Zp2147483647>(),
    &mut StdRng::seed_from_u64(1),
    &options,
);

assert!(matches!(outcome, Ok(SolveOutcome::Point(_))));
assert_eq!(plan.attempts.len(), 1);              // the opening route worked
println!("{}", plan);                            // every decision, with its reason and its cost
```

**The conservative opening is grevlex-then-FGLM**, while the explicit solver's default strategy
is `DirectLexF4`. Conversion loses on the measured planted family, but **its refusals are cheap
next to F4's**: the classical walk's binding budget is the span's `D² + D(D+1)` cells, computed
from `D` and checked before its dense blocks are allocated, while F4's is discovered during
elimination and so costs the whole elimination up to the crossing. Measured: katsura-7's direct
attempt burns 28.3 s and 1.3 GB before refusing; planted-12's conversion refuses after 36 ms. The
conservative question is not which route usually wins but **which route's failure is affordable**.

The one decision made on a measured quantity is the classical walk's feasibility: after a source
basis exists, `D` is *counted* and the span requirement is a function of `D` alone, so
`SolveError::ConversionInfeasible` means the classical walk was never started — distinct from
`Fglm(SpanStorageExceeded)`, which means it ran and crossed the limit.

**The gate admits what the conversion admits** (#1114). The dimension cap and the dense blocks bound
the classical walk only. Under the default `ConversionStrategy::Adaptive`, a quotient outside them
goes to the conversion anyway, which offers it to Wiedemann in `O(D)` workspace (#1111). That
converts sparse quotients the classical walk cannot hold. When Wiedemann declines, the planner
reports the counted `ConversionInfeasible` as before, but only after the conversion has built the
multiplication operators, which the 36 ms figure above predates. A classical-only strategy is
still refused from `D` alone.

`PlanBudget` is shared across attempts, and holds only quantities that are *spent* —
`max_elapsed` and `max_total_batches`. A peak is not consumed by an attempt, so the entry and byte
budgets stay per-attempt in `SolveOptions`. `SolvePlan` keeps the same split: `total_batches()`
sums, `peak_estimated_bytes()` maxes. `max_elapsed` is checked *between* attempts, so it bounds
whether a retry or fallback starts rather than how long an attempt runs. The first attempt always
starts, even with `max_elapsed: Some(Duration::ZERO)`. The planner does not pass the remaining
allowance into `SolveOptions::f4.max_wall_time`: that separate cooperative limit keeps the caller's
value for each basis computation. The planner passes no deadline to FGLM either, so bounding the
complete solve still requires an external supervisor; wiring the remaining allowance into FGLM's
control (below) is a separate decision, not a reinterpretation of `max_elapsed`.

### Bounding one conversion: `FglmControl`

A direct caller can bound or cancel a single conversion in-process with
`fglm_to_lex_with_control(source, order, &options, &control)`, where
`FglmControl::unlimited().with_time_limit(d)`, `.with_deadline(t)` and `.with_cancellation(&flag)`
set a wall deadline and an `AtomicBool` cancellation. It returns the result **and** the statistics
either way. A stop is `FglmError::DeadlineExceeded { stage }` or `FglmError::Cancelled { stage }`
(`FglmError::is_stop()`), never a partial basis and never a verdict about the ideal; the
statistics record `stopped_at` and the figures of the stages that ran. Storage refusals keep their
own variants. An unlimited control gives the same basis and statistics as
`fglm_to_lex_with_options`.

With `FglmOptions::memory_ceiling` set, which `with_memory_ceiling` does, the same safe points
read the process's resident size, at most once every 100 ms, and every entry point stops with
`FglmError::MemoryCeilingExceeded { stage, resident_bytes, limit, ceiling }` above three quarters
of the ceiling (#1744; [f4.md](f4.md#limits-from-a-memory-ceiling)). It is a refusal that names
`ExhaustedResource::ResidentMemory`, not an `is_stop()`, and `stopped_at` records its stage.

One control governs the whole conversion. A Wiedemann attempt that declines or fails does not give
the classical fallback a fresh allowance: the fallback polls the same deadline, and a stop observed
before it starts keeps it from allocating at all.

**The granularity is cooperative.** Safe points are polled per stage (`FglmStage`); nothing between
two is interrupted, so the overrun past a deadline is bounded by the running stage's largest
indivisible unit:

| stage | polled | indivisible unit |
|---|---|---|
| quotient enumeration | every 64 frontier pops | 64 divisibility tests, then the final sort of `D` monomials |
| border classification | on entry | the whole classification, `N * D` monomial products and lookups |
| operator construction | per border normal form (scalar), per batch claim on every worker (batched), every 64 columns | one normal form, or one batch's closure and reduction |
| Wiedemann | per attempt, every 64 Krylov steps, before reconstruction and certification, every 64 forward certificate powers or per moment relation | Berlekamp–Massey on `2D` terms and the numerator inversion and reductions, `O(N D^2)` |
| classical walk | on entry, every 64 candidates | 64 operator applications and dependence tests, `O(64 D^2)` |

Batch workers poll before each claim and are joined before the conversion returns. The
`src/linalg/` kernels have no internal safe points.

An `Err` from the planner means **inconclusive**, never "no solution".
`cargo run --release --example solve_auto` compares all four policies against an offline
best-of-two the planner was not allowed to see.

`PlannedSolveOptions::objective` says what to optimize, because least time and least memory are
different optima:

| `PlanObjective` | what changes |
|---|---|
| `Time` (default) | nothing: the policy's routes under the caller's `F4Options` |
| `PeakMemory` | every F4 batch capped at `PlanObjective::MEMORY_PAIR_CAP` (16) pairs, or the caller's tighter cap |
| `CompletionWithinBudget` | as `Time`, but a route refused by a matrix limit (rows, columns, live entries or bytes) is attempted once more with capped batches, from the shared budget, before any fallback |

`Explicit` ignores the objective. Each `Attempt` records the cap it ran under in `pair_cap`, and the
plan's log prints the objective and the cap. The cap shrinks F4's matrices; it cannot shrink FGLM's
dense blocks, so on an instance whose peak is the conversion it changes nothing. The measured table
is in [strategy selection](../research/strategy-selection.md); `cargo run --release --example
strategy_selection` reproduces it.

To classify before paying for lex elimination, select `SolvePolicy::ClassifyThenDirectLex`:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::cyclic,
    solve_one_planned, PlannedSolveOptions, SolveError, SolvePolicy}};

let options = PlannedSolveOptions::with_policy(SolvePolicy::ClassifyThenDirectLex);
let (outcome, plan) = solve_one_planned(
    &cyclic::<4, Zp2147483647>(), &mut StdRng::seed_from_u64(417), &options,
);
assert_eq!(outcome, Err(SolveError::PositiveDimensional));
assert!(plan.attempts[0].statistics.f4.is_none()); // no lex elimination
assert!(plan.attempts[0].statistics.diagnosis.is_some()); // grevlex work retained
```

A complete grevlex basis licenses the dimension decision. If that computation crosses a budget,
the resource error remains inconclusive and lex does not start. Otherwise a finite ideal proceeds
to direct lex F4 without FGLM. The grevlex basis is dropped before lex runs; `diagnosis` keeps its
statistics even on failure. `total_batches()` adds both stages, `peak_estimated_bytes()` takes their
maximum, and the shared and per-attempt batch allowances cover their sum. The F4 matrix limits and
`max_wall_time` apply to each basis computation separately; `PlanBudget::max_elapsed` still gates
attempts rather than interrupting stages within one attempt.

This policy is opt-in: finite systems pay for an extra basis, and no automatic speedup is assumed.
The [comparison runner and measurements](../research/classify-before-lex.md) show both sides.

### Underdetermined systems, and what a slice establishes

The zero-dimensional solvers refuse a positive-dimensional system, which is the right answer — but
many systems that arise in practice are underdetermined, so `grobner::transform` fixes some
variables and solves the slice:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::{transform::{solve_slice, Specialization},
             PlannedSolveOptions}, FiniteField, MultivariatePolynomial};

type F = Zp2147483647;
// A curve: one equation, two unknowns, so positive-dimensional.
let curve: Vec<MultivariatePolynomial<2, F>> =
    vec![MultivariatePolynomial::parse("x*y - 6", ["x", "y"]).unwrap()];

let slice = Specialization::new(&[(0, F::new(2))]).unwrap();
let (outcome, _plan) = solve_slice(
    &curve, &slice, &PlannedSolveOptions::default(), &mut StdRng::seed_from_u64(1),
);
assert_eq!(outcome.unwrap().witness(), Some([F::new(2), F::new(3)]));
```

The slice ideal is `I + <x_i - a_i>`, **not** the substituted generators alone. Because `const N`
is not replaced, a fixed variable does not leave the ring — substitution only removes it from every
monomial, and a variable in no generator is *unconstrained*. `x*y - 6` at `x = 2` substitutes to
`2y - 6`, whose zero set in `F[x, y]` is the line `{(x, 3)}`. So `Specialization::apply` appends
the pinning equations, which generate the same ideal and make the fixed coordinates part of the
answer.

`SliceOutcome` has three variants where a solver has `Option`, and only one of them says anything
about the system you started with:

| outcome | about |
|---|---|
| `Witness(p)` | the **original** system — verified against every original generator |
| `EmptySlice` | this slice: zero-dimensional, no base-field point |
| `SliceInconsistent` | this slice: `1` is in `I_a` |

**A run of dead slices proves nothing.** A section of a nonempty variety can be empty over `F_q`,
and only exhausting all `q^|S|` slices would settle it.
`SliceOutcome::is_evidence_about_the_original_system` returns true for exactly one variant so that
a caller has to pass through it rather than reason about the variants.
`cargo run --release --example specialize_slices` runs ten slices at each of two sizes on one
system — seven witnesses at three fixed, ten dead at six fixed — which closes the argument with
evidence on both sides rather than asserting it. Each slice comes from its own seed, and
`Specialization::seeded` builds the RNG from it, so `seed()` is a promise that the slice
reconstructs; `Specialization::new` takes chosen values and records no seed.

### Transforming a system before solving it

`grobner::transform` also holds the two transformations that change a system's shape without
changing its solutions. Both carry the solution back explicitly, because a transformed answer that
is mapped back the wrong way satisfies nothing — and on a system whose answer is not known in
advance that is indistinguishable from a solver that found nothing.

#### Relabelling the variables, and getting the answer back

Which variable is `x_0` changes the Gröbner basis, the matrices and the cost, while changing nothing
about the problem — so variable order is a free parameter of any solving experiment.
`transform::VariableOrder` makes exploring it safe:

```rust
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::planted,
             transform::{satisfies, VariableOrder}}, FiniteField};

let point = [Zp2147483647::new(7), Zp2147483647::new(11), Zp2147483647::new(13)];
let system = planted::<3, Zp2147483647>(&point);

// sources[new] = old, checked to be a bijection of 0..N.
let order = VariableOrder::<3>::new("reversed", &[2, 1, 0]).unwrap();
let relabelled = order.apply(&system);

// The plant, moved into the new coordinates, solves the relabelled system — and comes back.
let moved = order.forward(&point);
assert!(satisfies(&relabelled, &moved));
assert_eq!(order.recover(&moved), point);
```

The constructor is the only way in and it rejects anything that is not a bijection, because a
non-bijective "permutation" silently identifies two variables and changes the problem. `recover` is
the only way back, and using `forward` in its place produces a point that satisfies nothing.
`VariableOrder::prefixed` moves a chosen set of variables to the front, and `reversed` and
`identity` cover the two orders every experiment starts from.

#### Eliminating the variables an affine generator determines

Systems often carry a few affine constraints among many nonlinear ones — a linear output condition,
a fixed sum. `transform::eliminate_affine` solves each affine generator for its highest-indexed
variable and substitutes, recording an affine expression in the **surviving** variables for each
one eliminated.

**Substituting is not enough, and the reason is worth stating.** F4 already reduces by an affine
basis element; what it cannot do is make the variable stop existing, so it keeps a column in every
Macaulay matrix and a place in the monomial order. Worse, after substitution the variable appears in
no generator — so it is *unconstrained*, and the ideal becomes positive-dimensional. That is the
same trap `Specialization::apply` documents. `AffineElimination::project` removes the variables from
the ring at a smaller compile-time dimension, and `lift` puts a solution back; the dimension is
checked to be exactly the number of survivors, since a spare position is another unconstrained
variable.

The sweep is deliberately bounded: it is Gaussian elimination on the affine part of a generating
set, not a general preprocessor and not nonlinear elimination. An affine relation that appears only
after some nonlinear cancellation is not found, and nothing looks for one. A generator that
substitutes to a nonzero constant is **kept**, so an inconsistent system still reports `{1}`.

### The resultant route (opt-in)

`grobner::resultant` is elimination that is not a Gröbner basis: for two polynomials in two
variables it computes the eliminant `Res_y(f, g)` by sampled Sylvester determinants, and
`resultant_points` / `resultant_points_on_slice` (#2482) carry it on to a point under one contract,
**necessary, then verified**. A root of the eliminant is a candidate first coordinate and nothing
more; every candidate point is lifted to the system it came from and evaluated in every original
generator before it is returned, and the outcome is typed so that only `Verified` says anything
about the variety. The route is **opt-in with its own entry point**: nothing in dispatch or the
solve entry points (`solve_zero_dimensional`, `solve_slice`, the first-point search) hands a system
to it, and that stays so until a bench-host read decides a rule (#2519). The eliminant first, then
the point.

#### The eliminant

`grobner::resultant::bivariate_resultant` computes `Res_y(f, g)` for two bivariate polynomials, as
the determinant of their Sylvester matrix recovered by interpolating scalar determinants;
`bivariate_resultant_ntt` computes the same resultant with the samples taken on a power-of-two
subgroup, so the recovery is an inverse NTT rather than a cubic solve. The
determinant construction needs no case analysis: evaluating a matrix and taking its determinant
commutes with evaluation *always*, where specializing `f` at a point that kills its leading
coefficient in `y` drops its degree, and the specialized resultant is then not the specialization of
the resultant.

```rust
use zeebra::{fields::Zp2147483647, grobner::resultant::bivariate_resultant,
             FiniteField, MultivariatePolynomial, Polynomial, Zero};

type F = Zp2147483647;
let f = MultivariatePolynomial::<2, F>::parse("y - x", ["x", "y"]).unwrap();
let g = MultivariatePolynomial::<2, F>::parse("y^2 - 4", ["x", "y"]).unwrap();

// Eliminate y (variable 1): the resultant vanishes exactly at the x of a common root, x = ±2.
let resultant = bivariate_resultant(&f, &g, 1).unwrap();
assert!(resultant.eval(&F::new(2)).is_zero());
assert!(resultant.eval(&-F::new(2)).is_zero());
assert!(!resultant.eval(&F::new(3)).is_zero());
```

A root of the resultant is a **candidate**, not a solution: `Res_y(f, g)(a) = 0` is necessary for a
common root with `x = a` and not sufficient, since the specialized pair may share a root only in an
extension, or both leading coefficients may vanish. Every candidate must be checked against the
system it came from.

**Which per-sample kernel evaluates that scalar is a choice**, `ResultantOptions::kernel`:

- `DeterminantKernel::Dense` — dense LU on the `(m + n)`-square matrix, `O(n³)`. The **default**, so
  a figure taken before the alternative existed reproduces unchanged.
- `DeterminantKernel::Euclidean` — `resultant_from_coefficients`, driving `f mod g` down the
  polynomial remainder sequence in `O(n²)`.

Both return the same scalar, including at the specialization points, where the fixed Sylvester order
and the fallen true degrees differ by a correcting power of a leading coefficient — the case analysis
the dense route avoids, closed in `O(1)` per sample by `resultant_at_formal_degrees` and asserted
against an explicitly built determinant over all 15 625 degree-drop combinations. Measured
same-binary on one pinned core, the Euclidean kernel is **137× faster at order 162 and 2 094× at
order 1 458**, with fitted exponents of **2.94** and **1.85** — the ratio grows with the order
because the kernels differ by a power of it. See `docs/research/structured-sylvester.md` §5.6.

`bivariate_resultant_ntt` moves where the samples are taken: the *same* Sylvester determinants on a
power-of-two multiplicative subgroup, recovered with one `interpolate`, with `interpolation_route`
falling back to `bivariate_resultant_reference` on a field whose two-adicity admits no domain —
Mersenne-31's is 1. **Single-threaded it is measured slower than the reference, by 1.23x–1.40x**:
the sample count goes as `2d²` and each sample is an order-`2d` determinant, so determinant work
grows as `d^5` against a quadratic interpolation's `d^4`, and padding 13 123 samples up to 16 384
costs 10.4 s of determinants to remove 1.5 s of interpolation.

**That sign flips under concurrency, and retaining both routes is why it could be seen.**
`ResultantOptions::concurrency` spreads the independent determinants over worker threads and
defaults to 1, so every figure above reproduces unchanged. The samples are written into their own
index rather than collected as they finish, so the recovered polynomial does not depend on the
worker count — asserted byte-identical at 1, 8 and 32. Measured on a 32-core pinned set under the
benchmark lock, the determinant stage of an order-162 resultant runs at **92–95% parallel
efficiency out to 32 of this box's 128 cores**. The subgroup route then *wins* by 1.7–1.8x, because
its extra determinants parallelize and the reference route's Lagrange solve does not.

`bivariate_resultant_predicted` takes a caller's **predicted** degree — structured inputs often have
a resultant far below the Bézout bound — and samples one point more than that rather than the
Bézout-sized `2d²`. A prediction is not a bound, so the route validates rather than trusts it: the
recovered polynomial is checked against a direct Sylvester determinant at points the interpolation
never sampled; the check is part of the route rather than a flag —
`ResultantOptions::with_off_domain_checks(0)` panics rather than disabling it — and on disagreement
the proven `2d²` path produces the answer, with `DegreeSource::PredictionFalsified` recording that
the prediction did not hold. It remains a **probabilistic consistency check and not a proof of a
polynomial identity** — `k` agreements bound the failure probability by `(bound/p)^k`.

**Early termination (opt-in, #2481)** needs no prediction. `ResultantOptions::early_termination`
makes the consecutive-abscissae route (`bivariate_resultant_reference_with`, and whatever falls
back to it) watch the interpolant as the samples arrive: the samples are at `0, 1, 2, …`, so each
new one adds one Newton coefficient, and that coefficient is zero exactly when the sample changed
nothing. Once `EarlyTermination::stable_samples` consecutive samples have changed nothing, the
candidate is checked off the domain exactly as a prediction is — against a *dense* determinant,
whatever the route's kernel — and returned as `DegreeSource::EarlyStopHeld` with the observed
degree, or refused as `EarlyStopFalsified` and the proven bound answers, keeping the samples
already taken. The default is `None`, so every figure on record reproduces; the subgroup route and
the checkpointed route ignore the option. It pays on an input whose resultant has degree below the
bound: two polynomials of total degree `d` have bound `2d²` and a resultant of degree `d²`, so the
stop halves the determinants less the checks; a dense bidegree pair attains the bound and the
proven count is reached before any stop is tried, at no extra cost.

```rust
use zeebra::{fields::Zp2147483647, grobner::resultant::{bivariate_resultant_reference_with,
             DegreeSource, EarlyTermination, ResultantOptions}, FiniteField,
             MultivariatePolynomial, Polynomial};

type F = Zp2147483647;
// Total degree 2 in both: the bound is 2·2·2 = 8, the resultant has degree 4.
let f = MultivariatePolynomial::<2, F>::parse("x^2 + x*y + y^2 - 1", ["x", "y"]).unwrap();
let g = MultivariatePolynomial::<2, F>::parse("x^2 - 2*x*y + y^2 + x - 3", ["x", "y"]).unwrap();

let options = ResultantOptions::default()
    .with_early_termination(EarlyTermination::after(2).with_batch(1));
let (resultant, stages) = bivariate_resultant_reference_with(&f, &g, 1, options).unwrap();
assert_eq!(stages.degree_bound, 8);
assert_eq!(resultant.degree(), 4);
assert_eq!(stages.degree_source, DegreeSource::EarlyStopHeld { degree: 4 });
// Degree 4 needs 5 samples; two more confirm it; the bound would have taken 9.
assert_eq!(stages.samples, 7);
assert_eq!(stages.off_domain_checks, ResultantOptions::DEFAULT_OFF_DOMAIN_CHECKS);
```

The sample count is the observed degree plus one plus the stable samples, rounded up to the batch
(`EarlyTermination::batch`, 16 unless set, one call of the parallel sample loop). A held stop is
evidence with the same `(bound/p)^k` bound as a held prediction, and a false stop — `k` Newton
coefficients vanishing by chance on a polynomial whose later ones do not — is caught by the same
check at a rate near `p^-k`: at `k = 1` over GF(101) they are seen and corrected, at `k = 2` over a
31-bit field none were. The stable count was set from the M47 plan's "two consecutive agreeing
reconstructions", not from corpus rows, which were not available when the option was written.

The cost of the determinant kernel is **measured rather than assumed**.
`cargo run --release --example determinant_sweep` times it at orders 18, 162, 486, 1 458 and 4 374
on random bivariate pairs and fits a power law with per-point residuals, and the answer is
piecewise: above the L2 footprint the exponent is **2.9953 ± 0.0285** with a worst residual of 3.7%
— cubic to within the measurement, including at order 4 374 whose 153 MB matrix exceeds a CCX's L3,
so there is no cache cliff to model — and below it 2.79, which is fixed per-determinant overhead the
small orders cannot amortize. `fit_power_law` and `time_sylvester_determinants` are the public
instruments. See [`docs/research/resultant-elimination-findings.md`](../research/resultant-elimination-findings.md)
§6.9.

#### From the eliminant to a verified point

The resultant above is an eliminant, and a root of it is a candidate. `resultant_points` and
`resultant_points_on_slice` in `grobner::resultant` are the rest of the route (#2482), under the
contract above: **necessary, then verified**. Every base-field root of the eliminant is a candidate first
coordinate; at each, the pair is specialized and the common roots in the eliminated variable are the
roots of the gcd (a leading coefficient that vanishes there drops the degree, and the gcd does not
care); every candidate point is lifted to the system it came from and evaluated in **every original
generator** before it is returned, and one that fails is counted in `counts.rejected`, never
dropped. The outcome is typed as `SliceOutcome` is — `ResultantPoints::Verified(points)`,
`NoBaseFieldPoint`, `Inconsistent`, or `Stopped(ResultantStop)` for a crossed budget — and only
`Verified` says anything about the variety. A refusal is a `ResultantError`: a common factor makes
the eliminant vanish identically (`IdenticallyZero`); both polynomials vanishing on a whole line
`x = a` is a positive-dimensional fibre (`PositiveDimensionalFibre`); anything but two polynomials
in two variables is `NotAPair` or, after the slice, `NotBivariate`.

On a slice, `slice.apply(system)` pins the fixed variables,
`eliminate_affine` removes them (and anything else an affine generator determines), the two
survivors are projected to a pair, and `AffineElimination::lift` puts a point back before the
check. The report carries the eliminant's `ResultantStages` and the later stages' counts and
times, so a development read has one call per row.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp2147483647, grobner::resultant::{resultant_points, resultant_points_on_slice,
             ResultantBudget, ResultantPointOptions, ResultantPoints, ResultantStop},
             grobner::transform::Specialization, FiniteField, MultivariatePolynomial, Zero};

type F = Zp2147483647;
let pair: Vec<MultivariatePolynomial<2, F>> = ["y - x", "y^2 - 4"]
    .iter().map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap()).collect();

// Two verified points, (2, 2) and (-2, -2); the eliminant x^2 - 4 had two simple roots.
let report = resultant_points(&pair, &ResultantPointOptions::default(),
                              &mut StdRng::seed_from_u64(1)).unwrap();
assert_eq!(report.outcome.points().unwrap().len(), 2);
assert_eq!(report.counts.rejected, 0);
assert_eq!(report.eliminant_roots.iter().map(|(_, m)| *m).sum::<usize>(), 2);

// A budget stop is an outcome, not an answer: the bound needs three determinants, allow one.
let budget = ResultantBudget::UNLIMITED.with_max_samples(1);
let stopped = resultant_points(&pair, &ResultantPointOptions::default().with_budget(budget),
                               &mut StdRng::seed_from_u64(1)).unwrap();
assert!(matches!(stopped.outcome, ResultantPoints::Stopped(ResultantStop::Samples { .. })));
assert!(!stopped.outcome.is_evidence_about_the_original_system());

// A three-variable system whose affine generator determines z: reduced to a pair, lifted back.
let system: Vec<MultivariatePolynomial<3, F>> =
    ["z - x - 2*y - 1", "x*y + z - 15", "x^2 + y^2 - z - 4"]
        .iter().map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap()).collect();
let report = resultant_points_on_slice(&system, &Specialization::none(),
                                       &ResultantPointOptions::default(),
                                       &mut StdRng::seed_from_u64(2)).unwrap();
let points = report.outcome.points().unwrap();
assert!(points.contains(&[F::new(2), F::new(3), F::new(9)]));
assert!(points.iter().all(|p| system.iter().all(|g| g.eval(p).is_zero())));
```

`ResultantBudget` has a wall-clock `deadline` and a `max_samples`, both checked between batches of
determinants, and a `max_bytes` checked against `forecast_bytes` before the first determinant.
Unlimited unless set. `ResultantPointOptions::resultant` is the eliminant's `ResultantOptions`
(kernel, concurrency, off-domain checks, early termination), and `eliminate` names which of the
pair's two variables the resultant removes. The route was built and tested on random pairs with
planted points and on random systems reduced or sliced to two variables, differentially against
`solve_zero_dimensional`; the admitted two-variable slices of the permutation corpus (#2478, the
frozen records of `research/1442-campaign/catalog/`) landed after it was written and have not yet been run through
it (#2496). What the route costs per stage on synthetic rows of that shape, beside the default
route's counters, is [`docs/research/2480-resultant-recost.md`](../research/2480-resultant-recost.md):
the sampling stage dominates the eliminant, root finding dominates the route to a point at the
corpus degrees, and the counts are development figures until the bench host reads them (#2519).

### Checkpointing a conversion or a resultant

Two long stages after the basis can keep a checkpoint file, in the manner of
[`f4_checkpointed`](grobner-bases.md#surviving-a-crash). `StepCheckpointSchedule::new(path)`
rewrites the file atomically every five minutes; `every_steps` writes by step count instead, or as
well. Run the same call again after a crash and it continues from the file.

- `grobner::resultant::bivariate_resultant_checkpointed` saves the completed sample determinants,
  one per step. It serves the reference route and, given a predicted degree, the predicted one.
- `grobner::fglm_to_lex_checkpointed` saves the Wiedemann conversion's Krylov sequence, one operator
  product per step. `grobner::fglm_to_lex_resumable` is the in-memory form: an `FglmControl` stop
  returns `FglmResumableError::Stopped` with a `WiedemannCheckpoint` to pass back.

```rust
use zeebra::{fields::Zp2147483647, grobner::{
    f4, fglm_to_lex, fglm_to_lex_checkpointed, ConversionStrategy, FglmControl, FglmOptions,
    StepCheckpointSchedule, resultant::{bivariate_resultant, bivariate_resultant_checkpointed,
    ResultantOptions}}, MonomialOrder, MultivariatePolynomial};

type F = Zp2147483647;
let parse = |s| MultivariatePolynomial::<2, F>::parse(s, ["x", "y"]).unwrap();
let path = std::env::temp_dir().join(format!("zeebra-guide-step-{}.zbck", std::process::id()));
let schedule = StepCheckpointSchedule { every_steps: Some(2), ..StepCheckpointSchedule::new(&path) };

let (f, g) = (parse("y^2 - x^3 - 1"), parse("x*y^2 + y - 4"));
let (resultant, _) = bivariate_resultant_checkpointed(
    &f, &g, 1, None, ResultantOptions::default(), &schedule).unwrap();
assert_eq!(resultant, bivariate_resultant(&f, &g, 1).unwrap());
assert!(!path.exists()); // a finished run removes its checkpoint

let order = MonomialOrder::GradedReverseLexicographic;
let source = f4(&[f, g], order).unwrap();
let options =
    FglmOptions { conversion_strategy: ConversionStrategy::Wiedemann, ..FglmOptions::default() };
let (basis, _) =
    fglm_to_lex_checkpointed(&source, order, &options, &FglmControl::unlimited(), &schedule);
assert_eq!(basis.unwrap(), fglm_to_lex(&source, order).unwrap());
```

The result is the uninterrupted run's. A resumed conversion also reports its statistics, timings
apart. A file from another crate version, field, input or configuration, or a torn one, is refused
with a `CheckpointError` and left in place. A failed write stops the run with the `Write` error.

| | May change between calls | May not |
|---|---|---|
| resultant | concurrency, off-domain checks, predicted degree | inputs, eliminated variable, kernel |
| conversion | budgets, control, operator construction | source basis, order, strategy, operator storage |

**What is not covered:**

- **The classical FGLM walk.** Its state is `O(D^2)` elements, and by default it runs only up to
  `D` = 4 096. `ConversionStrategy::Classical` is refused. Under `Adaptive`, a conversion that goes
  straight to the walk runs without a checkpoint.
- **Building the quotient algebra.** A resumed conversion rebuilds it, and repeats the
  reconstruction and certificate it was stopped in. A deadline shorter than those makes no progress.
- **`bivariate_resultant_ntt`**, whose samples are at other points.

The format and its tests are in [`f4-checkpoint-resume.md`](../research/f4-checkpoint-resume.md) §6.

### Points over GF(2) by enumeration

`grobner::gf2_solve_one` and `grobner::gf2_all_points` find the `GF(2)` points of a quadratic system
in at most 64 variables without a Gröbner basis (#1156). They return the same points as adjoining
the field equations and calling `solve_one` or `solve_zero_dimensional`, because every exponent
above one is read as `x_i² = x_i`, which is exact on `GF(2)` points. Every returned point has been
substituted into the original generators. The route is opt-in: no planner chooses it.

```rust
use zeebra::{
    fields::Zp2,
    grobner::{gf2_all_points, Gf2PointOptions},
    MultivariatePolynomial,
};

let vars = ["x", "y", "z"];
let system: Vec<MultivariatePolynomial<3, Zp2>> = ["x*y + z", "x + y + 1"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, vars).unwrap())
    .collect();
let (points, _report) = gf2_all_points(&system, &Gf2PointOptions::default()).unwrap();
// x + y = 1 forces xy = 0, so z = 0: (1, 0, 0) and (0, 1, 0).
assert_eq!(points.len(), 2);
```

`Gf2PointOptions::method` picks one of two methods, and both are complete:

- `Gf2Method::Exhaustive`, the default: a bitsliced Gray-code walk over all `2^n` points, two word
  operations per point for 64 equations at once.
- `Gf2Method::Crossbred(CrossbredParameters { kept: k, degree: D })`: Joux–Vitse at `d = 1`. One
  Macaulay elimination at degree `D`, then `2^(n−k)` guesses, each a linear system in `k` unknowns.
  The parameters are the caller's; `research/1041-point-solving/model.py` predicts good ones.

`workers` splits the walk over threads without changing which point `gf2_solve_one` returns.
`BooleanQuadraticSystem` takes equations as monomial bitmasks directly, for callers that have no
field polynomials. The design and the measurements are in
[`docs/research/gf2-point-solving.md`](../research/gf2-point-solving.md).

## Seeking one point under a wall budget

Use `grobner::first_point` when an inconclusive answer is acceptable. It runs the
pipeline `solve_one` runs, the probe and then the complete route, under a wall,
and reports each as an attempt. A witness is checked against every original
generator.

```rust
use std::time::Duration;
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{fields::Zp13, grobner::first_point::{solve, Complete, Options},
             MultivariatePolynomial};

let system = ["x + y - 3", "x*y - 2"].map(|row|
    MultivariatePolynomial::<2, Zp13>::parse(row, ["x", "y"]).unwrap());
let options = Options::new(Duration::from_secs(5));
let report = solve(&system, &options, &mut StdRng::seed_from_u64(7));
for attempt in &report.attempts {
    println!("{} {:?} {:?}", attempt.route, attempt.wall, attempt.outcome);
}
match report.outcome {
    Complete::Found(point) => println!("{:?}", point.point()),
    Complete::NoneCertified(reason) => println!("No point ({reason:?})"),
    Complete::Unknown(stop) => println!("Inconclusive ({stop:?})"),
}
```

By default propagation runs first, without forks, under the work limit of
`options.solve.probe` and with at most 2% of the requested time as its target.
Set `probe_limit` to zero to go straight to the exact solve.
The fill-gated affine projection that ran second until M45 was removed: on the
pinned read it was slower than the exact solve on the rows it was written for
([`m45-s-point.md`](../research/m45-s-point.md) §3).
Only the exact solve on the original system can certify absence. `options.solve`
is its `SolveOptions`: direct lex F4 by default, `SolveStrategy::GrevlexF4ThenFglm`
for conversion, and the caller's F4, conversion and search limits. When it stops,
`Report::error` is the `SolveError` it stopped with, and `Report::statistics` is
what the pipeline did. `solve_with_control` takes a caller's `FglmControl` as well.
A positive-dimensional system can still return `Unknown`.

The clock is cooperative, and each route's share binds inside the route:
propagation polls it per step, F4 receives it as a
cancel that it reads while normalising the input, seeding pairs and before
each elimination, FGLM reads it at safe points and the root search per step.
One unit of work can still finish late: the signature dispatch scan, a matrix
elimination, an FGLM step or a root extraction. On the development read the
worst overrun was 126 ms on a 1 ms wall and 387 ms mid-solve, both on the
612-variable AIR chain, and under 30 ms off it
([`1981-first-point.md`](../research/1981-first-point.md)). The solver discards
late answers and charges the full elapsed time against the remaining budget.
Use process supervision for a hard deadline.
Peak memory is unmeasured. For a slice of vectors of generators, `solve_batch`
returns reports in order with a fresh budget for each system.
