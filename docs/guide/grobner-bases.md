# Gröbner bases

Buchberger's algorithm, monomial orders including weighted and block families, reduction against
a basis you supply, zero-dimensional classification, and FGLM order conversion.

`grobner::buchberger` computes a reduced Gröbner basis under a chosen monomial order. The three
standard orders, weighted orders and two-block product orders are available, and `MonomialOrder`
is exported from the crate root:

```rust
use zeebra::{fields::Zp13, grobner::buchberger, MonomialOrder, MultivariatePolynomial};

let vars = ["x", "y", "z"];
let system = vec![
    MultivariatePolynomial::<3, Zp13>::parse("x*z - y^2", vars).unwrap(),
    MultivariatePolynomial::<3, Zp13>::parse("x^3 - z^2", vars).unwrap(),
];

let basis = buchberger(&system, MonomialOrder::GradedReverseLexicographic);
```

The returned basis is reduced and in a deterministic order, so it is reproducible across runs.
Which order you pick matters: graded reverse lexicographic is usually cheapest, while lexicographic
is what makes a system easy to solve by back-substitution and can be dramatically more expensive.

## What a default call runs

`f4`, `f4_with_options` and `f4_reported` with `F4Options::default()`, the solvers built on them and
the `zeebra` command choose an engine from the order and the input before they solve (#1354). There
are two engines, conventional F4 and the signature engine, and **every choice returns the same
reduced basis**, coefficient for coefficient: 1,089 of 1,188 corpus rows compare equal and none
differs ([`adaptive-equality-corpus.md`](../research/adaptive-equality-corpus.md)).
`F4Statistics::graded_route` says which ran and why.

| Order | Input | Engine | Reported as |
|---|---|---|---|
| lex, weighted, block | any | conventional F4 | no route |
| graded-lex | any | conventional F4 | `Order`, or `Small`, `Linear`, `DegreeSpread` |
| grevlex | no nonlinear generator | conventional F4 | `Linear` |
| grevlex | fewer than 6 variables appear | conventional F4 | `Small` |
| grevlex | nonlinear generator degrees more than one apart, as in Cyclic-n | conventional F4 | `DegreeSpread` |
| grevlex | characteristic two and every coefficient one | conventional F4, which eliminates bit-packed | `Packed` |
| grevlex | quadratic in exactly 10 variables with a solution at infinity, from 4 workers under 114 terms and from 16 otherwise | conventional F4 | `WorkerCrossover` |
| grevlex | anything else | the signature engine | `Signature` |

The rules read the order, the generators' terms, the worker cap and the field. None names an
instance. Each one but the last sends an input to conventional F4, so a rule that is wrong costs a
saving and nothing else; `DegreeSpread` and `WorkerCrossover` are known to be conservative (#1249,
#1141).

**By field size**, on the signature route:

| Field | Reduction |
|---|---|
| p ≤ 46,337 | a `u32` delayed-reduction lane on the batches that repay it (`F4Lanes::small_prime_lane`, on since #1843) |
| 46,337 < p < 2³¹ | a 31-bit delayed-reduction lane on the batches that repay it (`signature_prime31_lane`), four targets to a sweep at one worker (`signature_band`) |
| 2³¹ < p < 2⁶⁴ | field arithmetic (`signature_prime64_lane` was read and rejected, #1408) |
| 4-limb Montgomery primes from 2¹⁹² with a top limb below 2⁶³ − 2³⁰ (BN254 Fr, BLS12-381 Fr) | field arithmetic; a 9-limb delayed-reduction lane behind `signature.wide_lane`, off by default and unread (#1817) |
| other wide fields, and extension fields | field arithmetic |

On conventional F4 a GF(2) batch is eliminated bit-packed where it is dense enough
(`Gf2Elimination::Auto`), and every other field reduces sparse rows through a dense accumulator.

**Calls that stay on conventional F4** whatever the input: `f4_observed` and
`f4_observed_reported`, whose observer sees its batches; `f4_monte_carlo`; `f4_resumable`; and a
call that sets `max_batches`, `max_pairs_per_batch` or a Hilbert-driven
pair mode, each of which acts on conventional F4's batches.

**To select conventional F4 everywhere**, use `F4Options::conventional()`, or `--engine f4` on the
command line. It is the recommended configuration with `GradedEngine::Conventional`, and was the
default through 0.5.

```rust
use zeebra::{
    fields::Zp32003,
    grobner::{benchmark_systems::katsura, f4_with_options, F4Options, SignatureRoute},
    MonomialOrder,
};

let order = MonomialOrder::GradedReverseLexicographic;
let system = katsura::<7, Zp32003>();
let (basis, statistics) = f4_with_options(&system, order, &F4Options::default()).unwrap();
assert_eq!(statistics.graded_route.unwrap().route, SignatureRoute::Signature);
let (same, statistics) = f4_with_options(&system, order, &F4Options::conventional()).unwrap();
assert_eq!(basis, same);
assert!(statistics.graded_route.is_none());
```

### Limits under the default

A limit never changes the answer, and the default stops only where conventional F4 stops: when
the signature engine crosses a size limit the call starts again on conventional F4 under the
caller's limits as written, with what is left of the wall budget (`ShippingReason::Fallback`).
It can complete where conventional F4 would stop.

| Limit | On the signature route |
|---|---|
| `max_matrix_rows`, `max_matrix_columns` | Held to ten times the caller's value, the ratio of the two engines' defaults: the limits are stated in conventional F4's matrices and the signature engine builds its own. Noon-9 and Noon-10 complete at the defaults for that reason, where conventional F4 stops on 200,000 columns |
| `max_live_bytes`, `max_live_nonzeros` | Charged unscaled, as one byte budget, the same at every worker count. This is the limit to bound memory with |
| `max_basis_elements` | Counts the signature basis, which is not the basis conventional F4 counts and can be several times the reduced one. A cap it crosses falls back, so the call stops only if conventional F4's own count crosses the cap too |
| `max_wall_time` | One budget across the signature attempt and any fallback |
| `certify`, `max_certify_time` | Unchanged |

**Statistics.** On the signature route `F4Statistics` carries the batches, the largest matrix,
the elements added, `max_live_nonzeros` (the peak charge against the live budget in entries), the
reducer and zero rows, the working basis's peak, and under `F4Diagnostics::measure_stages` the
signature engine's symbolic, elimination and interreduction clocks and `total` (#1680), with the
rest of the call by stage in `signature_stages` (#1907). Fields with
no counterpart stay zero; [`f4.md`](f4.md) lists each. A measurement of conventional F4's stages
should still name `F4Options::conventional()`.

**Cancellation.** `f4_decomposed` checks the cancel flag at batch boundaries on both engines,
including fallback runs, and between components. A set flag stops the solve with
`F4Error::StoppedByObserver`.

## Two-block elimination orders

Use `MonomialOrder::Block(BlockOrder::checked(arity, split, prefix, suffix)?)` to
eliminate the variable prefix `[0, split)` while retaining lex, grlex or grevlex in
the suffix. `BlockOrderKind` selects the order within each block. Both blocks must
be nonempty, `split < arity`, and `arity <= u32::MAX`; construction returns
`BlockOrderError` otherwise. This inline value remains `Copy` and allocates no
process-lifetime storage.

The prefix comparison dominates the suffix comparison. Each block order is total,
multiplicative and a well-order; their lexicographic product preserves those
properties. Every nonconstant prefix exceeds the constant prefix, even against
arbitrarily large suffix exponents. Thus suffix-only basis elements generate the
elimination ideal. Structural equality includes arity, split and both suborders.

```rust
use zeebra::{fields::Zp32003, grobner::f4, BlockOrder, BlockOrderKind,
             MonomialOrder, MultivariatePolynomial};
let variables = ["x", "y", "z"];
let system = ["x-y^2", "x*z-1"].map(|text|
    MultivariatePolynomial::<3, Zp32003>::parse(text, variables).unwrap());
let blocks = BlockOrder::checked(3, 1, BlockOrderKind::Lexicographic,
    BlockOrderKind::GradedReverseLexicographic).unwrap();
let basis = f4(&system, MonomialOrder::Block(blocks)).unwrap();
let retained: Vec<_> = basis.iter().filter(|p|
    p.terms().iter().all(|(m, _)| m.exponents()[0] == 0)).collect();
let expected = MultivariatePolynomial::<3, Zp32003>::parse("y^2*z-1", variables).unwrap();
assert_eq!(retained, vec![&expected]);
```

Here substitution of `x=y²` into `xz-1` independently gives `y²z-1` in the
retained ring. Run the same example with `cargo run --example block_elimination`.
F4 rejects an order/ring arity mismatch with `F4Error::InvalidOptions` before any
comparison, including for empty or unit input; direct `MonomialOrder::cmp` panics
on a mismatch. Block degree comparisons sum in `u64` before comparing. The default
`InterreductionRoute::ByOrder` uses division for block orders; the explicit `Matrix`
override remains available, with its existing budgets.

Canonical instance identities use `block:<arity>:<split>:<prefix>:<suffix>`, for
example `block:3:1:lex:grevlex`. Every subprocess comparand adapter currently
returns `Unsupported::Order` for block orders. The independent live Singular
check uses the identical product order `(lp(1),dp(2))`, rather than coercing it to
full lex or grevlex. Run `cargo test --test block_order live_singular -- --ignored`
with Singular and GNU `timeout` installed; the test covers both block boundaries,
all nine suborder pairs, both dimensions, and zero/unit ideals. It was verified
with Singular 4.4.1 (44105), `/usr/bin/Singular` SHA-256
`08a5400c9d29834271bd29e02a76d27dff5eff835d99063357a0afb73c29bbb4`.
CI replays the independent reference bases without requiring Singular.

FGLM's target remains lex only (`fglm_to_lex` / `fglm_to_lex_checked`); this API
adds direct F4 elimination, without adding target-order conversion. Shape-position
hypothesis certificates reject block orders as ungraded. General partitions,
nested or weighted blocks remain outside this API. No performance gain is claimed;
comparator timing would require a separate pinned measurement.

## Operations on ideals

An ideal is the slice of its generators. Every operation here takes that slice and an `F4Options`,
computes the bases it needs, and returns either the reduced Gröbner basis of its answer under the
order asked for, or a `bool`.

| Call | Answer |
|---|---|
| `saturate(I, g)`, `saturate_by_variable(I, i)` | `I : g^∞` |
| `ideal_quotient(I, g)` | `I : g` |
| `intersect(I, J)` | `I ∩ J` |
| `eliminate(I, variables)` | `I ∩ k[the other variables]`, in the ring of those variables |
| `ideal_sum(I, J)`, `ideal_product(I, J)`, `ideal_power(I, k)` | `I + J`, `I·J`, `I^k` |
| `ideal_contains(I, f)` | whether `f ∈ I` |
| `is_subideal(I, J)`, `ideals_equal(I, J)` | whether `I ⊆ J`, whether `I = J` |
| `radical_contains(I, f)` | whether `f ∈ √I`, that is, whether some power of `f` is in `I` |
| `is_proper(I)` | whether `I` is not the whole ring |
| `syzygies(I)`, `lift(I, f)` | the relations between the generators as vectors, and cofactors of `f` on them ([below](#syzygies-and-cofactors)) |

### Saturation, quotients and intersections

`grobner::{saturate, ideal_quotient, intersect}` (#1356) are the standard elimination
constructions on the two-block order above. Each adds one variable `t` and keeps the basis
elements free of it:

| Operation | Construction |
|---|---|
| `saturate(I, g)`: `I : g^∞ = {f : g^k f ∈ I for some k}` | `(I + ⟨1 − t·g⟩) ∩ k[x]` |
| `intersect(I, J)`: `I ∩ J` | `(t·I + (1 − t)·J) ∩ k[x]` |
| `ideal_quotient(I, g)`: `I : g = {f : g·f ∈ I}` | `(1/g)·(I ∩ ⟨g⟩)` |

Saturation is how a degenerate component is removed before solving: `V(I : g^∞)` is the closure of
`V(I)` minus the zeros of `g`.

```rust
use zeebra::{fields::Zp32003, grobner::{ideal_quotient, saturate, F4Options},
             MonomialOrder, MultivariatePolynomial};
let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
let order = MonomialOrder::GradedReverseLexicographic;
// The line x = 0 and the point (1, 0). Saturating by x keeps only the point.
let ideal = [parse("x*y"), parse("x^2-x")];
let point = saturate::<2, 3, _>(&ideal, &parse("x"), order, &F4Options::default()).unwrap();
assert_eq!(point, vec![parse("x-1"), parse("y")]);
// One quotient by x is already enough here.
let once = ideal_quotient::<2, 3, _>(&ideal, &parse("x"), order, &F4Options::default()).unwrap();
assert_eq!(once, point);
```

**The second width.** Stable Rust cannot write `N + 1` in a type, so the caller names the extended
width: `saturate::<N, M, _>` with `M = N + 1`, checked at compile time. `AffineElimination::project`
takes its second width the same way.

**Results and limits.** Each answer is the reduced Gröbner basis under the `order` passed. Saturating
or dividing by zero gives the unit ideal. Every F4 run is under the caller's `F4Options`, so a budget
returns `IdealOperationError::F4` with the typed stop, as `f4_with_options` does.

**Saturation by a variable** has a cheaper route when the ideal is homogeneous.
`saturate_by_variable(I, i, ..)` takes a grevlex basis with `x_i` last and divides each element by
the largest power of `x_i` that divides it (Bayer). That needs no extra variable, but it is only
correct for homogeneous ideals, so any other input returns `IdealOperationError::NotHomogeneous`.
Use `saturate` with `g = x_i` there.

### Elimination

`eliminate::<N, K, _>(I, variables, ..)` (#2353) is `I ∩ k[the K variables not named]`, the ideal
of the closure of the projection of `V(I)` onto those coordinates. The answer is in the ring of
`K` variables, which keep their relative order, and `K` must be `N` less the number eliminated:
that is checked when the call runs and reported as `IdealOperationError::RemainingArity`. The
variables may be named in any order. A variable out of range or named twice is a typed error too.

```rust
use zeebra::{fields::Zp32003, grobner::{eliminate, F4Options},
             MonomialOrder, MultivariatePolynomial};
let parse = |text| MultivariatePolynomial::<3, Zp32003>::parse(text, ["t", "x", "y"]).unwrap();
let order = MonomialOrder::GradedReverseLexicographic;
// The image of t -> (t^2, t^3) is the cuspidal cubic.
let curve = [parse("x-t^2"), parse("y-t^3")];
let image = eliminate::<3, 2, _>(&curve, &[0], order, &F4Options::default()).unwrap();
let cusp = MultivariatePolynomial::<2, Zp32003>::parse("x^3-y^2", ["x", "y"]).unwrap();
assert_eq!(image, vec![cusp]);
```

The basis is computed under the two-block order with the eliminated variables first, grevlex in
each block, and converted to `order` afterwards if that is another one. Eliminating nothing gives
the basis of `I`. Eliminating every variable gives `{1}` for the unit ideal and nothing otherwise.

### Membership, inclusion and equality

`ideal_contains(I, f, ..)` computes the reduced grevlex basis of `I` and reduces `f` by it: the
normal form is zero exactly on members. Each call computes the basis again, so to test many
polynomials against one ideal use `is_subideal(polynomials, I, ..)`, which computes it once and
says whether all of them are members. `ideals_equal` compares the two reduced grevlex bases, and
`is_proper` asks whether the basis is `{1}`.

`radical_contains::<N, M, _>(I, f, ..)` answers whether `f` vanishes on `V(I)` over the algebraic
closure without computing a radical: by the Rabinowitsch trick, `f ∈ √I` exactly when
`I + ⟨1 − t·f⟩` is the unit ideal. It runs in `M = N + 1` variables, as `saturate` does.

```rust
use zeebra::{fields::Zp32003, grobner::{ideal_contains, ideals_equal, is_subideal,
             radical_contains, F4Options}, MultivariatePolynomial};
let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
let options = F4Options::default();
let ideal = [parse("x^2"), parse("y^3")];
// x + y is nilpotent modulo the ideal and not in it.
assert!(!ideal_contains(&ideal, &parse("x+y"), &options).unwrap());
assert!(radical_contains::<2, 3, _>(&ideal, &parse("x+y"), &options).unwrap());
// The ideal sits inside <x, y>, and another generating set of <x, y> is the same ideal.
let point = [parse("x"), parse("y")];
assert!(is_subideal(&ideal, &point, &options).unwrap());
assert!(ideals_equal(&point, &[parse("x+y"), parse("x-y")], &options).unwrap());
```

These are plain questions with a `bool` for an answer. `verify_ideal_membership` is the certifying
form: it also says what the certificate rests on.

### Sums, products and powers

`ideal_sum(I, J, ..)` is the basis of the two generating sets together, and `V(I + J)` is
`V(I) ∩ V(J)`. `ideal_product(I, J, ..)` is the basis of the products of one generator of each. It
is contained in `I ∩ J` and has the same radical, and the two differ whenever the ideals share a
component:

```rust
use zeebra::{fields::Zp32003, grobner::{ideal_power, ideal_product, intersect, F4Options},
             MonomialOrder, MultivariatePolynomial};
let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
let (order, options) = (MonomialOrder::GradedReverseLexicographic, F4Options::default());
let (point, line) = ([parse("x"), parse("y")], [parse("x")]);
let product = ideal_product(&point, &line, order, &options).unwrap();
assert_eq!(product, vec![parse("x^2"), parse("x*y")]);
assert_eq!(intersect::<2, 3, _>(&point, &line, order, &options).unwrap(), vec![parse("x")]);
let square = ideal_power(&point, 2, order, &options).unwrap();
assert_eq!(square, vec![parse("x^2"), parse("x*y"), parse("y^2")]);
```

`ideal_power(I, k, ..)` multiplies by the generators `k − 1` times and takes a reduced basis after
each, so the generating set does not grow as the `k`-th power of the number of generators. `I^0` is
the unit ideal. The limits in `F4Options` apply to each of those runs and not to their total.

### Syzygies and cofactors

A **syzygy** of generators `g_1, …, g_m` is a vector `(s_1, …, s_m)` of polynomials with
`Σ s_i·g_i = 0`. `syzygies(generators, ..)` returns vectors that generate all of them, which is
Singular's `syz`. `lift(generators, f, ..)` returns cofactors `c` with `Σ c_i·g_i = f`, or `None`
when `f` is not in the ideal, which is Singular's `lift`. The cofactors are against the generators
you gave and not against a Gröbner basis of them, which is what `multi_div_rem` gives.

```rust
use zeebra::{fields::Zp32003, grobner::{lift, submodule_contains, syzygies, F4Options},
             MultivariatePolynomial};
let parse = |text| MultivariatePolynomial::<3, Zp32003>::parse(text, ["x", "y", "z"]).unwrap();
let options = F4Options::default();
// The twisted cubic: the 2x2 minors of the matrix with rows (x, y, z) and (1, x, y).
let minors = [parse("x^2-y"), parse("x*y-z"), parse("y^2-x*z")];
// Three generators in three variables need a working ring of 3 + 3 + 1 variables.
let relations = syzygies::<3, 7, _>(&minors, &options).unwrap();
for s in &relations {
    let sum = &(&(&s[0] * &minors[0]) + &(&s[1] * &minors[1])) + &(&s[2] * &minors[2]);
    assert!(sum.is_zero());
}
// The two rows of the matrix are relations, and so they are in the module returned.
let row = [parse("y"), parse("-x"), parse("1")];
assert!(submodule_contains::<3, 7, _>(&relations, &row, &options).unwrap());

// y^3 - z^2 vanishes on the curve (t, t^2, t^3) and has cofactors on the minors; y does not.
let f = parse("y^3-z^2");
let c = lift::<3, 7, _>(&minors, &f, &options).unwrap().unwrap();
let sum = &(&(&c[0] * &minors[0]) + &(&c[1] * &minors[1])) + &(&c[2] * &minors[2]);
assert_eq!(sum, f);
assert_eq!(lift::<3, 7, _>(&minors, &parse("y"), &options).unwrap(), None);
```

What to know before relying on them:

- **The working ring.** The crate has no free-module type, so a vector is computed with as a
  polynomial that carries one extra variable per position, and `M` is the number of variables of
  that ring. `syzygies` and `lift` need `M ≥ N + m + 1` for `m` generators, and
  `submodule_contains` needs `M ≥ N + r` for vectors of `r` components. A larger `M` is accepted
  and only makes monomials wider; a smaller one is `SyzygyError::TooFewTagVariables`, which says
  the least that serves. The encoding suits tens of generators, not hundreds
  ([design note](../research/syzygy-module-encoding.md)).
- **The generating set is not minimal.** `syzygies` returns the reduced Gröbner basis of the
  syzygy module under the position-over-term order: first position highest, grevlex within a
  position. Singular returns another generating set of the same module, so compare two answers
  with `submodule_contains` in both directions and not with `==`.
- **Cofactors are not unique.** Two lifts of one polynomial differ by a syzygy.
- **Cost.** Each call computes a basis, in the working ring, under the limits of the `F4Options`
  given, and a limit reached is `SyzygyError::F4`. To lift many polynomials against one generating
  set today is to pay that once per call.
- **In debug builds** both functions check their identity before returning.

The syzygy modules agree with Singular 4.4.1's `syz`, each reducing the other to zero, and the
cofactors differ from its `lift` by a syzygy, on 50 recorded cases over GF(2), GF(7), GF(32003),
the 64-bit prime 2⁶⁴ − 2³² + 1, BN254's scalar field, GF(2⁸) and GF(13⁴)
(`tools/reference/2357-syzygy.sage`, replayed by `tests/syzygy.rs`).

### Agreement with Singular and Sage

Every operation above agrees with Singular on 2,400 generated systems over six primes and both
GF(2⁸) moduli. Singular answers saturation, quotients and intersections with syzygies and iterated
quotients, and radical membership with the same iterated quotient, so those are two constructions
and not one. 48 recorded cases are replayed in CI, and 8 more over a 64-bit prime and BN254's
scalar field, which Singular's own front end cannot name and Sage 10.10 answered; see
[External engines](external-engines.md#ideal-operations).

## Weighted monomial orders

`MonomialOrder::Weighted` grades by a weighted degree `Σ wᵢeᵢ` instead of the total degree, with a
tie-break you choose. The weights must be strictly positive — that is what makes the order a
well-order, so reduction terminates — and a weight vector that is empty or holds a zero is refused
at construction rather than producing a quietly wrong basis:

```rust
use zeebra::{Monomial, MonomialOrder, WeightedOrderError, WeightedTieBreak};
use std::cmp::Ordering;

// Weights (1, 7, 49), ties to the larger exponent at the highest differing index.
let order = MonomialOrder::weighted(&[1, 7, 49], WeightedTieBreak::LastVariableFirst).unwrap();

// x_2 outranks x_0^48 despite 48 times the total degree, which no unweighted order does.
let x2 = Monomial::<3>::new(&[0, 0, 1]);
let x0_48 = Monomial::<3>::new(&[48, 0, 0]);
assert_eq!(order.cmp(&x2, &x0_48), Ordering::Greater);
assert_eq!(
    MonomialOrder::GradedReverseLexicographic.cmp(&x2, &x0_48),
    Ordering::Less
);

// A zero weight is not a usable grading.
assert_eq!(
    MonomialOrder::weighted(&[1, 0], WeightedTieBreak::Lexicographic),
    Err(WeightedOrderError::NonPositiveWeight { index: 1 })
);
```

`WeightedTieBreak::Lexicographic` with every weight 1 reproduces `GradedLexicographic` exactly, and
`WeightedTieBreak::ReverseLexicographic` reproduces `GradedReverseLexicographic`; both agreements
are asserted against the existing implementations. `LastVariableFirst` is Definition 2 of the
Algebraic FreeLunch paper and is **not** the grevlex tie-break — it favours the larger exponent at
the highest differing index where grevlex favours the smaller, so the two disagree on every tie.

A weight vector known at compile time can skip the interning `MonomialOrder::weighted` does, and an
invalid one then fails to compile:

```rust
use zeebra::{MonomialOrder, WeightedOrder, WeightedTieBreak};

static POWERS_OF_SEVEN: WeightedOrder =
    WeightedOrder::new(&[1, 7, 49], WeightedTieBreak::LastVariableFirst);
let order = MonomialOrder::Weighted(&POWERS_OF_SEVEN);
assert_eq!(order.arity(), Some(3));
```

The weight vector's arity must equal the number of variables. Direct comparison panics rather than
comparing a prefix; F4 instead returns `F4Error::InvalidOptions` before comparison. A truncated
weight vector is a consistent order on a *different* ring;
`normal_form_modulo` below reports it as an error instead, so a caller that assembled the order and
the system separately learns which is wrong.

Weighted orders are refused by every subprocess comparand adapter. Singular spellings are
verified by the weighted reference tests, but its adapter does not yet emit them; the other
adapters have no verified weighted contract. Zeebra's own adapter accepts weighted orders.
Substituting degrevlex would compare a correct basis against a different question.

### What accepts a weighted order

| Entry point | A weighted order |
|---|---|
| `buchberger`, `normal_form`, `normal_form_modulo` | accepted |
| Conventional F4 (`F4Options::conventional()`) | accepted; pairs are still selected by total degree |
| `f4_signature` | refused with `SigF4Error::Unsupported` |
| F4 under `GradedEngine::Adaptive` | runs conventional F4; `graded_route` is `None` |
| `fglm_to_lex` as the source order | accepted |
| `HilbertSeries` | grades by total degree, whatever the order; use `WeightedHilbertSeries` |
| `PolynomialRing` (the run-time ring) | accepted when the weight count equals the variable count |
| `zeebra` command line | no option names one |
| Python, Julia and Sage bindings | no spelling; an unknown order name is an error |
| Subprocess comparand adapters | refused before a script is written |

The Buchberger, F4, signature, adaptive and FGLM rows are exercised on 60 weighted complete
intersections, with Singular under `wp(w)` as the second engine, in
[`docs/research/2427-weighted-hilbert.md`](../research/2427-weighted-hilbert.md).

For an ideal homogeneous under `deg x_j = w_j`, `WeightedHilbertSeries` is the series
`numerator(z) / Π (1 − z^{w_j})` of its leading-term ideal. A regular sequence of weighted
degrees `d_i` has numerator `Π (1 − z^{d_i})` and, when zero-dimensional, quotient dimension
`Π d_i / Π w_j`:

```rust
use zeebra::{grobner::WeightedHilbertSeries, Monomial};

// x^6, y^3 and z^2 each have weighted degree 6 under (1, 2, 3).
let weights = [1, 2, 3];
let ideal: Vec<Monomial<3>> = [[6, 0, 0], [0, 3, 0], [0, 0, 2]]
    .iter()
    .map(|exponents| Monomial::new(exponents))
    .collect();
let series = WeightedHilbertSeries::of_monomial_ideal(&ideal, &weights).unwrap();
assert_eq!(series, WeightedHilbertSeries::of_regular_sequence(&weights, &[6, 6, 6]).unwrap());
assert_eq!(series.quotient_dimension(&ideal).unwrap(), Some(36));
```

## Reducing against a basis you already have

`MultivariatePolynomial::normal_form_modulo` reduces by a basis the caller supplies rather than one
Zeebra computed. `normal_form` has always accepted an arbitrary divisor set; what this adds is the
contract that makes the answer canonical, plus the preconditions that can be checked cheaply:

```rust
use zeebra::fields::Zp13;
use zeebra::grobner::leading_monomials_are_pairwise_coprime;
use zeebra::{MonomialOrder, MultivariatePolynomial, WeightedTieBreak};

let vars = ["x0", "x1", "x2"];
let parse = |s: &str| MultivariatePolynomial::<3, Zp13>::parse(s, vars).unwrap();
let order = MonomialOrder::weighted(&[1, 2, 4], WeightedTieBreak::LastVariableFirst).unwrap();
let basis = [parse("x1^3 - x0^6"), parse("x2^3 - x0^12"), parse("x0^12 - x1*x2")];

// Pure powers of distinct variables: pairwise coprime leading monomials, so Buchberger's first
// criterion certifies this is already a Gröbner basis with no reduction performed.
assert!(leading_monomials_are_pairwise_coprime(&basis, order));

let reduced = parse("x0^15").normal_form_modulo(&basis, order).unwrap();
// Canonical, so independent of the order the basis is given in.
let mut rotated = basis.to_vec();
rotated.rotate_left(1);
assert_eq!(parse("x0^15").normal_form_modulo(&rotated, order).unwrap(), reduced);
```

If the supplied basis really is a Gröbner basis under the order, the result is *the* normal form:
independent of the basis permutation, zero exactly on members of the ideal, and linear in the
dividend. `grobner::leading_monomials_are_pairwise_coprime` is a sufficient certificate that costs
no reduction — Buchberger's first criterion disposes of every S-pair when the leading monomials
share no variable — so an input whose leading monomials are coprime under a suitable weighted
order is certified as a Gröbner basis without running one. `false` means *not certified by this criterion*, never *not a Gröbner basis*.

`normal_form_with` and `multi_div_rem_with` take a `DivisionRoute`. The default, `Merge`, is what
`normal_form` and every caller in the crate use; `Heap` is Monagan and Pearce's heap division and
returns the same remainder and quotients bit for bit. It is there for A/B work: measured, it is
slower than the merge on FGLM border reduction and lex interreduction and faster only when the
working polynomial is far longer than the divisor tails
([`interreduction-cost.md` §3j](../research/interreduction-cost.md#3j-562-monaganpearce-heap-division-measured--slower-on-every-surviving-consumer)).

`buchberger_with_statistics` returns the same basis alongside counters describing the computation,
which is useful for understanding cost on a hard system. `buchberger_with_criteria` additionally
takes a `PairCriteria`, so the classical engine can be run under the same pair-elimination
criteria as F4 — and compared against `PairCriteria::NONE`, which reduces every pair. `grobner::benchmark_systems` provides the
standard `cyclic` and `katsura` families plus `planted`, which builds a zero-dimensional system
around a solution you choose. `grobner::reference` holds a deliberately naive textbook
implementation kept as a correctness oracle — use `buchberger` or `f4` for real work.

## Stopping on a limit and resuming

`grobner::f4_resumable` is conventional F4 that can be continued after a limit stops it. When a
batch limit (`max_batches`), the wall clock (`max_wall_time`), a matrix budget or
`max_basis_elements` ends the run, the error is `ResumableError::Stopped` and it carries an
`F4Checkpoint`. Passing that checkpoint back, under limits the run can finish within, returns
exactly the basis an uninterrupted run returns:

```rust
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::katsura, f4, f4_resumable,
    F4Checkpoint, F4Limits, F4Options, ResumableError}, MonomialOrder};

let system = katsura::<5, Zp2147483647>();
let order = MonomialOrder::GradedReverseLexicographic;
let short = F4Options::default().configured(|options| {
    options.limits = F4Limits { max_batches: Some(2), ..F4Limits::default() };
});
let Err(ResumableError::Stopped { checkpoint, .. }) = f4_resumable(&system, order, &short, None).0
else { panic!("two batches do not finish Katsura-5") };

// Through a file, as a later process would see it. `write_atomic` writes a temporary file,
// fsyncs it and renames it over the old one, so a crash mid-write leaves the old file intact.
let path = std::env::temp_dir().join(format!("zeebra-guide-{}.zbck", std::process::id()));
checkpoint.write_atomic(&path).unwrap();
let read = F4Checkpoint::read(&path).unwrap();
std::fs::remove_file(&path).unwrap();

let (resumed, statistics) = f4_resumable(&system, order, &F4Options::default(), Some(&read));
assert_eq!(resumed.unwrap(), f4(&system, order).unwrap());
assert!(statistics.batches > 2); // counted from the start of the whole computation
```

A stop between batches resumes on the same trajectory, batch for batch, and the batch counters
continue from the checkpoint, so `max_batches` bounds the whole computation rather than one call.
A `max_basis_elements` stop interrupts a batch partway, and the resumed run redoes that batch. A
stop in interreduction resumes with no pairs left. The file is versioned and checksummed, and
`F4Checkpoint::read` refuses a torn or corrupted one. Resuming refuses a checkpoint from another
crate version, field, variable count, monomial order, input or pair configuration with a typed
`CheckpointError`. Limits and instrumentation may change between calls.

Hilbert-driven selection and Monte Carlo zero skipping keep state the checkpoint does not record, so
`f4_resumable` refuses them. The format, sizes and costs are in
[`f4-checkpoint-resume.md`](../research/f4-checkpoint-resume.md).

### Surviving a crash

`grobner::f4_checkpointed` keeps the checkpoint in a file, so a process killed at any moment can be
restarted with the same call. `CheckpointSchedule::new(path)` rewrites the file atomically every
five minutes (`CheckpointSchedule::DEFAULT_INTERVAL`). Set `every_batches` to write by batch count
instead, or as well. A write is taken between batches, where a `max_batches` stop is, so it does
not change the trajectory.

```rust
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::katsura, f4, f4_checkpointed,
    CheckpointSchedule, F4Options}, MonomialOrder};

let system = katsura::<5, Zp2147483647>();
let order = MonomialOrder::GradedReverseLexicographic;
let path = std::env::temp_dir().join(format!("zeebra-guide-crash-{}.zbck", std::process::id()));
let schedule = CheckpointSchedule { every_batches: Some(1), ..CheckpointSchedule::new(&path) };

// If `path` holds a checkpoint of this computation, the call continues from it.
let (basis, _) = f4_checkpointed(&system, order, &F4Options::default(), &schedule);
assert_eq!(basis.unwrap(), f4(&system, order).unwrap());
assert!(!path.exists()); // a finished run removes its checkpoint
```

On each call:

- **Resume.** If the file exists, the run resumes from it. A file that belongs to another
  computation, or is not a checkpoint, is refused with `ResumableError::Resume` and left in place.
- **Stop on a limit.** The checkpoint is written before `ResumableError::Stopped` is returned, so
  the next call resumes under whatever limits it is given.
- **Kill.** A kill loses at most the work since the last write.
- **Failed write.** The run stops with `ResumableError::Write`, which carries the checkpoint it
  could not write. It does not continue unprotected.

Give each active computation its own checkpoint path. F4, Wiedemann and resultant
writes use separate temporary files even when threads share a process. The last
rename wins if writers target the same path, and a finished run can remove it.
On Unix the writer also syncs the containing directory after the rename.

The test suite kills a child process with SIGKILL at three points and checks that the resumed
basis and counters equal the uninterrupted run's.

The Wiedemann conversion and the resultant route have their own checkpoints
([solving systems](solving-systems.md#checkpointing-a-conversion-or-a-resultant)). The overhead of
the default interval on a long run is not measured yet
([#1228](https://github.com/mfaulk/zeebra/issues/1228)).

### Checkpointing the signature engine

`grobner::sig_f4_resumable` and `grobner::sig_f4_checkpointed` do the same for the signature engine
(`SigF4Options`), with `SigF4Checkpoint` and `SigF4ResumableError`. The batch limit is an argument
of `sig_f4_resumable`, counted from the start of the computation; the other stops are the options'
budgets. The checkpointed entry point takes the same `CheckpointSchedule` and behaves as
`f4_checkpointed` does on resume, stop, kill and failed write.

```rust
use zeebra::{fields::Zp2147483647, grobner::{benchmark_systems::katsura, f4, sig_f4_resumable,
    SigF4Options, SigF4ResumableError}, MonomialOrder};

let system = katsura::<5, Zp2147483647>();
let order = MonomialOrder::GradedReverseLexicographic;
let options = SigF4Options::default();
let Err(SigF4ResumableError::Stopped { checkpoint, .. }) =
    sig_f4_resumable(&system, order, &options, Some(2), None).0
else { panic!("two batches do not finish Katsura-5") };
let (resumed, statistics) = sig_f4_resumable(&system, order, &options, None, Some(&checkpoint));
assert_eq!(resumed.unwrap(), f4(&system, order).unwrap());
assert!(statistics.batches > 2); // counted from the start of the whole computation
```

A checkpoint is the state at the start of a selection round: the signed basis, the queued
signatures, the syzygy signatures, the stop rules' state and the counters. A resumed run reduces
the uninterrupted run's batches row for row, and its counters continue from the checkpoint's. A
stop inside a round, such as the basis limit or the wall clock between a batch's elements, resumes
from that round's start. A stop in the final interreduction resumes with an empty queue when a wall
budget or memory ceiling is set. Otherwise it is `SigF4ResumableError::Failed`, and
`sig_f4_checkpointed` keeps its last write. Resuming refuses another crate version, commit, field,
variable count, order, input or engine option with a typed `CheckpointError`. Limits, the worker
count, certification and stage measurement may change between calls. The Monte Carlo zero test is
refused. With no checkpoint the engine is unchanged.

## Probabilistic bases

Every entry point above is exact. `grobner::f4_monte_carlo` is the opt-in exception: conventional
F4 that tests blocks of pair rows with random combinations and skips the ones that reduce to zero.
It returns a `ProbabilisticBasis`, a separate type from an exact basis, and the exact entry points
refuse options that carry the mode.

```rust
use zeebra::{
    fields::Zp2147483647,
    grobner::{f4_monte_carlo, F4Options, F4Verification, MonteCarloZeros},
    MonomialOrder, MultivariatePolynomial,
};

let names = ["x", "y", "z"];
let system: Vec<MultivariatePolynomial<3, Zp2147483647>> =
    ["x^2 + y*z - 1", "y^2 + x*z - 2", "z^2 + x*y - 3"]
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect();
let options = F4Options::default().configured(|options| {
    options.verification = F4Verification {
        monte_carlo: Some(MonteCarloZeros::from_entropy()),
        ..F4Verification::default()
    };
});
let result =
    f4_monte_carlo(&system, MonomialOrder::GradedReverseLexicographic, &options).unwrap();
assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(32));
```

**What is guaranteed.** Every returned element is in the input ideal, always. With probability at
least `1 - wrong_output_bound()` the result is the reduced Gröbner basis. Otherwise it is missing
relations: its leading ideal is strictly inside the true one.

**The bound is fixed before the run.** `ZeroTestPolicy::FailureIndexed { bound_bits }` (the
default, 32 bits) holds `2^-bound_bits` for every input, with no cap on the input's size. A block
is closed after one zero residual at a 64-bit prime and two at a 31-bit prime, and one more once
about 65,000 blocks have yielded a pivot. `ZeroTestPolicy::Fixed` tests every block alike and
states no bound; it exists for experiments and fault injection. `MonteCarloZeros::blocks` chooses
how rows are grouped for testing (`BlockPolicy::Doubling` by default); it changes the cost and
never the bound.

**Tightening it.** Two options, both off by default:

| Option | Effect | Cost |
|---|---|---|
| `MonteCarloZeros::output_check = n` | `n` repetitions of a randomized check of the result. A rejection proves the result wrong, and the call then recomputes it exactly. The bound becomes `min(2^-bound_bits, 1/q^n)` | 1–22% of the elimination's coefficient products on the rows counted so far |
| `F4Verification::certify` | The exact certificate. The result is exact, or the call fails with `CertificationFailed` | 1.2–1.8× the run |

`randomized_output_check` is also a function of its own, for a basis from any engine. It combines
the generators as well as the S-pairs, because a check of S-pairs alone accepts a Gröbner basis of
a smaller ideal.

**Seeds and whom the bound holds against.** The probability is over the seed.

- `MonteCarloZeros::from_entropy()` draws the seed from the operating system. The bound then holds
  for every input, including one chosen by an adversary who has not seen the seed.
- `MonteCarloZeros::new(seed)` fixes it, and the call is then reproducible. The bound holds for
  inputs chosen independently of the seed. It does not hold for an input built against a known
  seed.

Either way `guarantee.seed` and `guarantee.seed_source` record what was used, and the same input,
options and seed reproduce the call. The bound covers the zero tests only, and assumes the field
arithmetic and the generator behind the draws are sound.

`ProbabilisticGuarantee` is the same record for every probabilistic route; `guarantee.route` says
which engine ran. The theorems are in [`false-zero-bound.md`](../research/false-zero-bound.md), and
the mechanism and its counts in
[`monte-carlo-zero-skipping.md`](../research/monte-carlo-zero-skipping.md).

### In the signature engine

`grobner::sig_f4_monte_carlo` is the same contract for the signature engine, as a prototype
(#1184, #1496). It takes a `SigF4Options` whose `sketch_zeros` is set, and returns a
`ProbabilisticBasis` with `guarantee.route == ProbabilisticRoute::Signature`. The exact signature
entry points refuse the option.

```rust
use zeebra::{
    fields::Zp2147483647,
    grobner::{sig_f4_monte_carlo, SigF4Options, SketchZeros},
    MonomialOrder, MultivariatePolynomial,
};

let names = ["x", "y", "z"];
let system: Vec<MultivariatePolynomial<3, Zp2147483647>> =
    ["x^2 + y*z - 1", "y^2 + x*z - 2", "z^2 + x*y - 3"]
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect();
let options = SigF4Options::default().configured(|options| {
    options.sketch_zeros = Some(SketchZeros::from_entropy());
});
let result =
    sig_f4_monte_carlo(&system, MonomialOrder::GradedReverseLexicographic, &options).unwrap();
assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(41));
```

**One worker only.** The test runs in the serial cascade. With `workers` above 1, or with
`parallel_cascade`, the call fails with `SigF4Error::Unsupported` and runs nothing. It does not
fall back to the exact engine. Under the parallel schedule most of a zero row's work is done
before the test could run, so the mode would lose there
([`m37-sketch-lane-kernel.md`](../research/m37-sketch-lane-kernel.md) §5).

**The test.** Before a row of a batch is reduced, the engine takes its inner product with `s`
random vectors kept orthogonal to every pivot that row may be reduced by. A row that would reduce
to zero always gives zero and is skipped. A row that would not gives zero with probability at most
`1/q` for each vector. `SketchZeros::sketches` sets `s`; left at `None` it is 2 at a 31-bit prime
and 1 at a 64-bit one. The vectors are kept in the field's lane form (#1496), so a field without a
lane reduces every row exactly.

**What a false zero does.** It is worse than a missing row. The signature engine records the
signature of every zero row as a syzygy signature and uses it to discard later pairs. A row ruled
zero falsely therefore removes work that depended on it, silently. The output can then be short
of a Gröbner basis: every element is still in the ideal, and the leading ideal is strictly inside
the true one. Nothing in the run reports it. `SketchZeros::output_check` and
`SigF4Options::certify` are the two checks that catch it, as in the table above.

**The bound is the cap times one test.** Each nonzero row tested is one chance of a false zero.
`SketchZeros::max_failures` caps how many the call tests (2^20 by default); past it every row is
reduced exactly. The bound, fixed before the run, is `max_failures / q^s`: about 2^-42 at a 31-bit
prime and 2^-44 at a 64-bit one. One test's `1/q` a vector holds because each vector is uniform on
the annihilator of the admissible pivots
([`false-zero-bound.md`](../research/false-zero-bound.md) §8). `guarantee.failures` reports the
nonzero rows tested, as a diagnostic.

**The gate.** A batch with little work on zero rows costs more to sketch than it saves. A batch is
sketched when its zero rows are predicted to cost at least `SketchZeros::min_reuse` (2 by default)
times the sketch's products, at the rates of the batches before it; `0` sketches every batch.
`SketchZeros::sample` reduces every 32nd ruled row anyway to price the others. Seeds work as
above. The count behind the mode is
[`m37-row-zero-test-count.md`](../research/m37-row-zero-test-count.md), and the kernel and gate
are in [`m37-sketch-lane-kernel.md`](../research/m37-sketch-lane-kernel.md) and
[`m38-sketch-one-worker.md`](../research/m38-sketch-one-worker.md).

## Replaying a trace

For many systems of one shape, such as one system with new constants or over several primes,
`grobner::ReplayTrace` learns one conventional-F4 run and replays it on the others. It is
experimental, and no other entry point uses it.

```rust
use zeebra::{
    fields::Zp2147483647,
    grobner::{f4, F4Options, ReplayCheck, ReplayOutcome, ReplayTrace},
    MonomialOrder, MultivariatePolynomial,
};

let parse = |system: [&str; 2]| -> Vec<MultivariatePolynomial<2, Zp2147483647>> {
    system.iter().map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap()).collect()
};
let (order, options) = (MonomialOrder::GradedReverseLexicographic, F4Options::default());
let learned = parse(["x^2 + 5*x*y - 1", "y^2 + 7*x - 2"]);
let (_, trace) = ReplayTrace::learn(&learned, order, &options).unwrap();

let system = parse(["x^2 + 5*x*y - 11", "y^2 + 7*x - 12"]);
let basis = match trace.apply(&system, order, &options, ReplayCheck::from_entropy()).unwrap() {
    // Passed the randomized check: wrong with probability at most 2^-32.
    ReplayOutcome::Replayed(result) => {
        assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(32));
        result.basis
    }
    // Full F4 ran: exact.
    ReplayOutcome::FellBack { basis, .. } => basis,
};
assert_eq!(basis, f4(&system, order).unwrap());
```

**What a replay skips.** The rows the learned run reduced to zero, the reducers only they used, the
rounds that added nothing, and pair selection and symbolic preprocessing.

**What it detects.** It stops and runs full F4 if the order, options, generator leads, a row's terms
or any kept row's pivot differ from the learned ones. `ReplayFallback` says which.

**What it cannot detect by itself.** A skipped row may be nonzero on the new instance. So a finished
replay proves only that its elements lie in the ideal. Each result is therefore checked before it
is returned:

| Check | A `Replayed` basis is |
|---|---|
| Randomized, the default | the reduced Gröbner basis, except with probability at most `2^-bound_bits` over the check's seed. This is `randomized_output_check`, repeated as often as the field needs |
| `F4Verification::certify` | exact |

A result that fails its check is discarded and full F4 runs. There is no unchecked mode. The seed
means what it does above: `from_entropy` covers every input, and `ReplayCheck::new(seed)` covers
inputs not built against that seed.

Counts are in [`f4-tracing.md`](../research/f4-tracing.md). They are work counts; whether a replay is
faster than full F4 is not established, and on a laptop it was slower on some families.

## Krull dimension

Call `grobner::krull_dimension(&basis, order)` with a Gröbner basis and the order used to compute it.
It returns `Some(0)` for a zero-dimensional ideal, `None` for the unit ideal, and the number of
variables for the zero ideal. `QuotientBasis::dimension` gives the vector-space dimension of a
finite quotient. The Krull dimension search works from the supports of the leading monomials and
can take exponential time in the number of variables.

## Zero-dimensional ideals

A Gröbner basis says whether the quotient `R/I` is finite-dimensional, and if it is, what its
monomial basis is. `grobner::classify_ideal` separates the unit ideal, a proper zero-dimensional
ideal, and a positive-dimensional one; `grobner::QuotientBasis` enumerates the standard monomials —
those divisible by no leading monomial — whose count is the quotient dimension `D`:

```rust
use zeebra::fields::Zp2147483647;
use zeebra::grobner::{classify_ideal, f4, IdealClass, QuotientBasis};
use zeebra::{MonomialOrder, MultivariatePolynomial};

type F = Zp2147483647;
let order = MonomialOrder::GradedReverseLexicographic;

// <x^2, y^2>: one point over the algebraic closure, but a quotient of dimension four.
let system: Vec<MultivariatePolynomial<2, F>> = ["x^2", "y^2"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
    .collect();
let basis = f4(&system, order).unwrap();

assert_eq!(classify_ideal(&basis, order), IdealClass::ZeroDimensional);
let quotient = QuotientBasis::new(&basis, order, 1 << 20).unwrap();
assert_eq!(quotient.dimension(), 4);      // 1, x, y, xy
```

`D` is the dimension of `R/I` as a vector space, **not** the Krull dimension: it counts the zeros
over the algebraic closure with multiplicity, so it is an upper bound on the number of distinct
points rather than a count of them. `<x^2, y^2>` above has one distinct zero and `D = 4`. A
positive-dimensional ideal is rejected with `FglmError::PositiveDimensional` before any
enumeration, since the enumeration would not terminate, and the `max_dimension` argument bounds it
otherwise.

`grobner::QuotientAlgebra` adds the arithmetic: coordinate vectors over those monomials, and the
`N` linear operators that multiply by a variable.

```rust
use zeebra::fields::Zp2147483647;
use zeebra::grobner::{f4, FglmOptions, QuotientAlgebra};
use zeebra::{MonomialOrder, MultivariatePolynomial, Zero};

type F = Zp2147483647;
let order = MonomialOrder::GradedReverseLexicographic;

let system: Vec<MultivariatePolynomial<2, F>> = ["x^2", "y^2"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
    .collect();
let basis = f4(&system, order).unwrap();
let algebra = QuotientAlgebra::new(&basis, order, &FglmOptions::default()).unwrap();

// Multiplication by x is nilpotent here: x is nonzero in R/I but x^2 is not.
let x = algebra.multiply_by_variable(0, &algebra.one());
let x_squared = algebra.multiply_by_variable(0, &x);
assert!(x.iter().any(|c| !c.is_zero()));
assert!(x_squared.iter().all(|c| c.is_zero()));
```

That nilpotence is the point of keeping multiplicities: `<x^2, y^2>` has a single geometric zero,
and an operator with no eigenbasis. `cargo run --release --example fglm_operators` reports how much
storage the operators need — 0.34% of a dense matrix on planted-8, but 57% on the katsura family,
where the sparse representation does not pay for itself.

### The radical, and whether an ideal is radical

`grobner::radical_zero_dimensional(generators, order, &RadicalOptions)` returns the radical `√I`,
the ideal of every polynomial that vanishes on `V(I)` over the algebraic closure, as a reduced
basis under `order`. `grobner::is_radical_zero_dimensional(generators, &RadicalOptions)` says
whether `I = √I`, which is whether every one of those points is simple. The quotient by the
radical has one dimension for each point, so its `D` is the count that the `D` of `I` only bounds.

```rust
use zeebra::fields::Zp2;
use zeebra::grobner::{
    is_radical_zero_dimensional, radical_zero_dimensional, QuotientBasis, RadicalOptions,
};
use zeebra::{MonomialOrder, MultivariatePolynomial};

let order = MonomialOrder::GradedReverseLexicographic;
let options = RadicalOptions::default();
let parse = |s| MultivariatePolynomial::<2, Zp2>::parse(s, ["x", "y"]).unwrap();

// Over GF(2): x^4 + x^2 + 1 = (x^2 + x + 1)^2, and (y + x)^2 = y^2 + x^2.
let ideal = [parse("x^4+x^2+1"), parse("y^2+x^2")];
assert!(!is_radical_zero_dimensional(&ideal, &options).unwrap());

let radical = radical_zero_dimensional(&ideal, order, &options).unwrap();
assert_eq!(radical, vec![parse("y^2+y+1"), parse("x+y")]);
assert!(is_radical_zero_dimensional(&radical, &options).unwrap());

// Two points over GF(4), where the ideal itself has a quotient of dimension eight.
let dimension = |basis: &[_]| QuotientBasis::new(basis, order, 1 << 20).unwrap().dimension();
assert_eq!(dimension(&radical), 2);
```

The method is Seidenberg's: for each variable, the generator of `I ∩ k[x_i]` is the minimal
polynomial of multiplication by `x_i` on `R/I`, and `√I` is `I` with the squarefree part of each
adjoined. `I` is radical exactly when all of them are squarefree already, which is how
`is_radical_zero_dimensional` answers without computing a second basis. Both are exact over a
finite field in every characteristic. Dividing by the gcd with the derivative is not: over GF(2)
that quotient is 1 on `x^2 + 1`, whose derivative is zero. The squarefree part used here takes the
`p`-th root of what the derivative cannot see, coefficients included, so `x^p − a` gives
`x − a^(q/p)` over GF(q).

`RadicalOptions` holds an `F4Options`, an `FglmOptions` and a `SpectralOptions`, one for each
stage, and `RadicalError` names the stage whose limit stopped the computation. The default
`SpectralOptions` admits a quotient dimension of 128; raise `spectral.max_dimension` for a larger
ideal. A positive-dimensional ideal, the zero ideal included, is `RadicalError::PositiveDimensional`:
the general radical is not computed. The unit ideal is its own radical.

The radicals agree with Singular 4.4's `radical` (`primdec.lib`, through Sage 10.10) on 34
recorded ideals over GF(2), GF(3), GF(7), GF(32003), GF(2⁸) and GF(13⁴). `primdec.lib` refuses a
prime above 2³¹, so the 6 recorded ideals over a 64-bit prime and BN254's scalar field are checked
against the same construction carried out in Sage, with Singular's elimination ideals and Sage's
univariate squarefree parts. `tools/reference/2354-radical.sage` writes the file, which CI replays.

### Primary decomposition and minimal primes

`grobner::primary_decomposition_zero_dimensional(generators, order, &mut rng, &PrimaryOptions)`
writes a zero-dimensional ideal as the intersection `I = Q_1 ∩ … ∩ Q_r` of its primary
components. Each `PrimaryComponent` holds the reduced basis of `Q_j` under `order`, that of its
prime `P_j = √Q_j`, the `multiplicity` `dim R/Q_j`, and the `residue_degree` `dim R/P_j`. The
multiplicities sum to the `D` of `I`. A component is one Galois orbit of points of `V(I)` over the
algebraic closure: `residue_degree` counts the points, and `multiplicity / residue_degree` is the
multiplicity of each. `grobner::minimal_primes_zero_dimensional` returns the `P_j` alone, from
the radical. A zero-dimensional ideal has no embedded prime, so the decomposition is unique and
the minimal primes are all the associated primes.

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::fields::{Zp2, Zp32003};
use zeebra::grobner::{
    ideals_equal, intersect, minimal_primes_zero_dimensional,
    primary_decomposition_zero_dimensional, F4Options, PrimaryOptions, PrimaryRoute,
};
use zeebra::{MonomialOrder, MultivariatePolynomial};

let order = MonomialOrder::GradedReverseLexicographic;
let options = PrimaryOptions::default();
let mut rng = StdRng::seed_from_u64(1);
let parse = |s| MultivariatePolynomial::<2, Zp32003>::parse(s, ["x", "y"]).unwrap();

// x = 0 doubled, or x = 1; and y^2 = x.
let ideal = [parse("x^3-x^2"), parse("y^2-x")];
let found = primary_decomposition_zero_dimensional(&ideal, order, &mut rng, &options).unwrap();
// One linear form told the three components apart, and was checked to.
assert!(matches!(found.route, PrimaryRoute::GeneralPosition { .. }));
let origin = found.components.iter().find(|c| c.multiplicity == 4).unwrap();
assert_eq!(origin.primary, vec![parse("x^2"), parse("y^2-x")]);
assert_eq!(origin.prime, vec![parse("x"), parse("y")]);

// The components intersect to the ideal, and their multiplicities sum to its D = 6.
let limits = F4Options::default();
let mut meet = vec![parse("1")];
for c in &found.components {
    meet = intersect::<2, 3, _>(&meet, &c.primary, order, &limits).unwrap();
}
assert!(ideals_equal(&meet, &ideal, &limits).unwrap());
assert_eq!(found.components.iter().map(|c| c.multiplicity).sum::<usize>(), 6);

// Over GF(2) a linear form takes two values and cannot tell four points apart.
let parse = |s| MultivariatePolynomial::<2, Zp2>::parse(s, ["x", "y"]).unwrap();
let square = [parse("x^2+x"), parse("y^2+y")];
let found = primary_decomposition_zero_dimensional(&square, order, &mut rng, &options).unwrap();
assert!(matches!(found.route, PrimaryRoute::Splitting { .. }));
assert_eq!(found.components.len(), 4);
// A prime need not be a point of the field: x^2 + x + 1 has its roots in GF(4).
let ideal = [parse("x^4+x^3+x+1"), parse("y+x")];
let primes = minimal_primes_zero_dimensional(&ideal, order, &mut rng, &options).unwrap();
assert_eq!(primes, vec![
    vec![parse("x+1"), parse("y+1")],
    vec![parse("y^2+y+1"), parse("x+y")],
]);
```

**Splitting.** If an element `u` of `R/I` has minimal polynomial `∏ g_j^(e_j)` with the `g_j`
distinct irreducibles, the Chinese remainder theorem gives `I = ∩ (I + ⟨g_j(u)^(e_j)⟩)`, the
pieces pairwise comaximal. The exponent belongs there: `I + ⟨g_j(u)⟩` is in general larger, and
is the right ideal only on the way to the prime.

**Certifying.** A piece `Q` is primary exactly when `√Q` is maximal. When each variable's
minimal polynomial on `R/Q` is a power of one irreducible `g_i`, `√Q = Q + ⟨g_i(x_i)⟩` by the
radical formula above, and `R/√Q` is a product of fields that are all the compositum of the
`GF(q^(deg g_i))`, of degree `L = lcm(deg g_i)`. So `√Q` is prime exactly when `dim R/√Q = L`.
That equality is the certificate. It is equivalent to finding an element of `R/√Q` whose minimal
polynomial is irreducible of full degree, which is how the tests check each prime, and it needs
no draw. Nothing is returned that has not passed it, so the draws from `rng` change the route and
the time and never the components, which come back in an order fixed by the primes.

**Routes.** A linear form is in general position when its minimal polynomial has one irreducible
factor for each prime. That is checked and not assumed: a form is drawn, the ideal split on it,
and every piece certified. If a piece fails, a fresh form is drawn, `max_form_draws` times (4).
`PrimaryRoute::GeneralPosition` reports the form and the number drawn. Over a small field there
may be no such form, as over GF(2) above. The field is not extended. The ideal is split
recursively instead, on each variable whose minimal polynomial has two factors and, where the
variables do not separate two components with the same residue field, on random elements of the
quotient algebra, which are not confined to linear forms. Each such draw splits the piece with
probability at least one half. `PrimaryRoute::Splitting` counts the splits and the draws, and a
piece that outlasts `max_element_draws` (64) is `PrimaryError::NotSeparated`, never a
decomposition that was not certified.

`PrimaryOptions` holds the same three stage limits as `RadicalOptions` beside the two draw
budgets, and `PrimaryError` names the stage that stopped. A positive-dimensional ideal is
`PrimaryError::PositiveDimensional`, and the unit ideal has no component.

The components agree, as sets of `(primary, prime, multiplicity)`, with Singular 4.4 through Sage
10.10 on 38 recorded ideals: `primdecGTZ` on 11 over GF(32003) and GF(13⁴), and `primdecSY` on 27
over GF(2), GF(3), GF(7) and GF(2⁸), where `primdecGTZ` warns that the characteristic may be too
small for it and did not return on the first GF(2) ideal. `primdec.lib` refuses a prime above
2³¹, so the 8 recorded ideals over a 64-bit prime and BN254's scalar field are checked against a
decomposition by a checked linear form carried out in Sage. That is this method in other code,
and a weaker check. `tools/reference/2355-primary.sage` writes the file, which CI replays.

## Monomial-order conversion (FGLM)

`grobner::fglm_to_lex` converts a zero-dimensional Gröbner basis under any order into the
lexicographic basis, by linear algebra over `R/I` rather than by another Gröbner computation. The
point is that grevlex is usually much cheaper to compute than lex:

```rust
use zeebra::fields::Zp2147483647;
use zeebra::grobner::{f4, fglm_to_lex};
use zeebra::{MonomialOrder, MultivariatePolynomial};

type F = Zp2147483647;
let system: Vec<MultivariatePolynomial<2, F>> = ["x^2 - y", "y^3 - 1"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
    .collect();

let grevlex = f4(&system, MonomialOrder::GradedReverseLexicographic).unwrap();
let lex = fglm_to_lex(&grevlex, MonomialOrder::GradedReverseLexicographic).unwrap();

// A reduced Gröbner basis is unique for an ideal and an order, so this is an equality of values.
assert_eq!(lex, f4(&system, MonomialOrder::Lexicographic).unwrap());
```

The conversion is checked against **29 lexicographic bases computed by Singular**, committed as
literals and regenerable with `Singular -q tools/reference_bases.sing`. Singular's `std` is
Buchberger/slimgb lineage, so those references are independent of Zeebra's F4 in algorithm and not
only in implementation. No external system is needed to run the tests. A further **240 recorded
cases** check every intermediate result rather than only the final basis — see "Differential
testing against Singular" below.

**`fglm_to_lex` trusts its input to be a Gröbner basis under the stated order, and returns a wrong
basis rather than an error if it is not.** Use `fglm_to_lex_checked` for input of unknown
provenance; it verifies Buchberger's criterion first, which costs 0.6x to 27x what computing the
basis cost, and that is why it is not the default. `grobner::is_grobner_basis` is the check on its
own.

### Building the multiplication operators

Column `j` of the operator `T_i` is the normal form of `x_i b_j`, and almost all of a conversion is
computing those: **95% of katsura-7's**, measured. But the products `x_i b_j` that leave the
standard monomials are not distinct — `x*y` is reached from both `x * y` and `y * x` — and between a
fifth and a third of them repeat a monomial some other column already reduced.
`FglmOptions::operator_construction` chooses whether to notice:

```rust
use zeebra::grobner::fglm::{FglmOptions, OperatorConstruction};

// One normal form per nonstandard column: M17's strategy, kept as the reference.
let per_column = FglmOptions::baseline();

// One normal form per *distinct* border monomial, reused by every column that reaches it.
let deduplicated = FglmOptions::default()
    .with_operator_construction(OperatorConstruction::DeduplicatedBorder);
```

A third strategy shares more than the reductions:

```rust
use zeebra::grobner::fglm::{FglmOptions, OperatorConstruction};

// Border monomials reduced in batches against a shared symbolic closure, with the arithmetic over
// integer column indices rather than through a polynomial's hash map. The default since M18-5.
let batched = FglmOptions::default();
assert_eq!(batched.operator_construction, OperatorConstruction::BatchedBorder);
```

All three build **identical operators**, which the tests assert by comparing whole
`QuotientAlgebra` values rather than the lex bases they lead to. Measured on the whole conversion:

| system | `D` | per-column | deduplicated | batched |
|---|---:|---:|---:|---:|
| katsura-6 | 32 | 3.56 ms | 2.70 ms | **0.52 ms** |
| katsura-7 | 64 | 42.92 ms | 31.58 ms | **2.69 ms** |
| cyclic-6 | 156 | 29.77 ms | 19.60 ms | **2.82 ms** |
| planted-8 | 256 | 3.40 ms | 3.28 ms | 2.86 ms |
| planted-10 | 1,024 | 42.71 ms | 40.47 ms | 36.33 ms |

**Katsura-7's operator construction goes from 34.4 ms to 1.69 ms** under Criterion, a 20x change in
the stage that was 96% of the conversion — and nothing in the corpus is slower.

The batch *size* is what makes that last clause true. A bigger batch shares more closure and wins on
katsura and cyclic; on the planted family a reduction is one step, so the closure is nearly all the
work and a bigger batch is pure overhead — one unbounded batch is 1.3x **slower** than the scalar
path on planted-10. `BorderBatch::recommended()` uses 64 targets, which is within 13% of the best
size on both families and faster than scalar on every system.

`BatchOverflow` decides what happens when a batch's closure crosses a limit, and neither option
drops a target: `Fail` returns `FglmError::BorderBatchExceeded` naming the limit, and `Scalar`
reduces that batch one target at a time and counts that it did.

`BorderBatch::workers` (16 in `recommended()`, 1 in `unbounded()`) shares whole batches across
scoped threads. Each batch builds its own closure from the same basis, so the closure and the
reduction both parallelize, and the operators, the counters and the error a `Fail` batch returns are
the serial path's exactly. A border of fewer than four batches stays on the calling thread, and so
does any field that does not prove `Send + Sync` through `FiniteField::run_concurrent` (the
extension fields). Up to `workers` closures are live at once, fewer when
`BorderBatch::max_live_bytes` (unbounded by default; `FglmOptions::with_border_ceiling` derives it)
has no room for another: a batch is priced at the largest closure finished so far, and the first
runs alone. The answers do not depend on it, and `BorderBatchStatistics::peak_live_closures`
reports how many ran together (#1778). `BorderBatch::closure` chooses how a closure holds its rows
while it is built: `ClosureRows::Terms`, the default, keeps each multiple's terms by monomial as
well as its row by column; `Multipliers` keeps the basis element and multiplier and regenerates the
row, a quarter of the bytes an entry. On MQ10 this took operator
construction from 38–40% of the whole route to about 20% (#826); see
[`docs/research/m28-current-baseline.md`](../research/m28-current-baseline.md).

**`BatchedBorder` at a batch of 64 is the default**, chosen from the integration ablation in
`docs/MILESTONE-FGLM-SCALABILITY.md` §9 rather than from katsura-7 alone: it is the one strategy
that is at least as fast as M17's on every system in the corpus. `FglmOptions::baseline()` names
the M17 configuration, so a measurement still has something fixed to be quoted against.

### Storing the multiplication operators

A column that leaves the staircase is not necessarily sparse. Measured, a reduced column holds **79%
of `D` on katsura-7 and 0.14% on planted-10** — and a sparse entry carries an index as well as a
coefficient, so it costs twice a dense cell and only saves below half fill.
`FglmOptions::operator_storage` chooses, **per column**:

```rust
use zeebra::grobner::fglm::{FglmOptions, OperatorStorage};

// `(index, coefficient)` pairs for every reduced column: M17's representation, the reference.
let sparse = FglmOptions::baseline();

// Whichever of the two allocates fewer bytes, decided column by column. The default since M18-5.
let adaptive = FglmOptions::default();
assert_eq!(adaptive.operator_storage, OperatorStorage::Adaptive);
```

On katsura-7 the operators go from 264.5 kB to **163.6 kB**, and `Adaptive` beats *both* extremes
there — 163.6 against sparse's 264.5 and an all-dense 172.0 — which only a per-column choice can do.
On the planted family it declines every column and is sparse exactly. All-dense is kept as a
strategy to show that it is ruinous rather than to be used: planted-10 would need 51 MB where it
needs 380 kB.

`max_operator_bytes` is a second budget beside `max_operator_entries`, not a redefinition of it:
entries are mathematical nonzeros and bytes are allocations, and the two diverge once a column is
held densely.


### Certified scalar Wiedemann

`FglmOptions::conversion_strategy` selects `Classical`, `Adaptive` (recommended default), or `Wiedemann` (force an
attempt). Adaptive selection tries quotients of dimension at least 128 when the last variable's
operator passes the dense-operator rule below (until #1233: when it scans at most one quarter of
the cells of a dense matrix). Three reproducibly seeded
projections bound the work before classical fallback. This heuristic does not assert shape position.

```rust
use zeebra::{fields::Zp13, grobner::{f4, fglm::{
    fglm_to_lex_with_options, ConversionStrategy, FglmOptions,
}}, MonomialOrder, MultivariatePolynomial};
let order = MonomialOrder::GradedReverseLexicographic;
let source: Vec<MultivariatePolynomial<2, Zp13>> = ["x-y^2", "y^7-1"].iter()
    .map(|p| MultivariatePolynomial::parse(p, ["x", "y"]).unwrap()).collect();
let source = f4(&source, order).unwrap();
let options = FglmOptions { conversion_strategy: ConversionStrategy::Wiedemann,
    ..FglmOptions::recommended() };
let (lex, stats) = fglm_to_lex_with_options(&source, order, &options).unwrap();
assert_eq!(lex.len(), 2);
assert!(stats.wiedemann_attempts > 0);
```

A full-degree scalar recurrence supplies candidates, including multiplicities for nonradical
ideals. By default every relation is evaluated independently in the quotient algebra before the fast route
returns it. Membership and the shape leading monomials prove that the result is the reduced lex
basis. Lower-degree recurrences, failed certification or insufficient workspace select the
classical walk; `conversion_route`, `wiedemann_attempts`, and `wiedemann_fallback` report the choice.
A projection failure does not prove that the variable is nonseparating.

For independent factors, try `fglm_to_lex_with_isolated_factors` with the same
arguments as `fglm_to_lex_with_control` (#1967). For example, adjoining
`y² − 1` or `y²` in a fresh first variable doubles the quotient dimension
without giving the last variable any way to generate y. The opt-in function
sets y to zero for one conversion and restores the original relation in
the reduced lex basis. It leaves the last variable in place and declines
a factor if its variable occurs even in another relation's tail. It assumes
a Gröbner basis in the source order.

The returned report counts detached `factors`. Its `core` field gives the
ordinary conversion statistics for the smaller quotient, including the
dimension to which the walk limit applies. The same deadline, cancellation
flag and resident memory check cover all steps. A failed core conversion
returns its error without retrying on the larger system. With no split,
the ordinary conversion runs once. Existing entry points are unchanged.

A conversion uses one team for all its scalar Wiedemann projections, closure
checks and forward certification, the default since M45 (#1969): 0.68–0.71 of the
per-product team's call at D = 2,401 on the pinned read
([`m45-s-point.md`](../research/m45-s-point.md) §4). A member needs
`PARKED_CELLS_PER_WORKER` (25,000) operator cells, counting each unit column once;
`FglmControl::unlimited().with_parked_products(cells)` sets another gate, and zero
means one cell. The caller takes one
block and the other members wait between products. The team stays within
`FglmOptions::wiedemann_workers` and available parallelism. Below two members
or without field concurrency support, products run on the caller. The team
copies one input vector per parallel product and joins before classical
fallback. `FglmControl::unlimited().without_parked_products()`, passed to
`fglm_to_lex_with_control`, spawns the team per product at 50,000 cells a member,
as before M45.

A fresh conversion certifies its basis from the transpose moments the sequence already
computed, the default since M45 (#1965): 0.77 of the forward certificate's call at
D = 16,807 at 32 workers ([`m45-s-point.md`](../research/m45-s-point.md) §4). It checks each
emitted relation against all D transpose moments after the full-degree recurrence test.
It polls the control between relations. Checkpoint sessions keep forward evaluation, and
`FglmControl::unlimited().without_moment_certificate()` restores it for every conversion.
See the [proof and comparison](../research/transpose-certificate.md).

`FglmOptions::wiedemann_workers` (16 in `recommended()`, 1 in the two classical presets) shares
each of the route's operator–vector products across a team, capped at the available parallelism. Each member takes a contiguous block of the operator's
columns: for the scalar sequence it computes those entries of the transpose product (#1779), and
for the certificate and the closure test it scatters those columns into its own buffer, which the
calling thread sums (#1828). The sequence, the verdict, the lex basis and every counter are the
serial path's at every count. A member needs 50,000 of the operator's cells, so an operator under
100,000 stays on the calling thread, as does a field that does not prove `Send + Sync` through
`FiniteField::run_concurrent`.

`FglmOptions::wiedemann_block_width` (0 in every preset, the scalar route alone) is an
experimental block Wiedemann route (#1964): `with_wiedemann_block_width(4)` runs four
independent projections of `2 ceil(D / 4) + 4` terms each on quarters of the Wiedemann team,
computes their matrix generator, recovers the shape basis from it and certifies it with the
forward certificate, before the scalar attempts. The lex basis is the scalar route's;
`ConversionRoute::BlockWiedemann` reports it, the `block_*` stage timings split it, and any
rejection, recorded as `block_wiedemann_fallback`, hands the conversion to the scalar attempts.
A checkpointed conversion stays scalar. It is off because it pays the forward certificate where
the scalar route pays the moment one: on a synthetic D = 2,401 system it was 0.75–0.79 of the
scalar route's speed on a laptop
([`1964-block-wiedemann.md`](../research/1964-block-wiedemann.md) §10).

`FglmOptions::dependence_workers` (1 in every preset) does the same for the classical walk's
dependence stage when a caller asks: `with_dependence_workers(16)`. On the pinned read a team of
16 took Katsura-13's forced walk to 0.36–0.41 of the serial walk's call
([`m45-s-point.md`](../research/m45-s-point.md) §5). A fixed team costs 9–17% of the
point call where the walk is short: the KoalaBear Poseidon2 R_P = 2 rows, a quarter-second walk
([`m46-r-rules.md`](../research/m46-r-rules.md)). So `recommended()` sizes the team by rule
(#2374, the default since M46's read): `FglmOptions::dependence_team` is
`DependenceTeam::Sized { workers: 16 }`, under which the team forms on a walk of quotient
dimension 1,024 or more
(`DEPENDENCE_TEAM_DIMENSION`), or 2,048 or more over a prime field whose modulus fits 32 bits,
such as BabyBear, KoalaBear and 2^31 − 1 (`DEPENDENCE_TEAM_NARROW_DIMENSION`), and a smaller walk
stays on the calling thread. The two classical presets keep `DependenceTeam::Fixed`.
`dependence_workers_at::<F>(D)` is the team the options ask for,
`with_sized_dependence_team(n)` asks for the rule at another count, and
`with_dependence_workers` puts a fixed count back: `with_dependence_workers(1)` is one thread
([`2374-dependence-team-rule.md`](../research/2374-dependence-team-rule.md)). A candidate's operator application takes the certificate's split above
(#1828), and the update of its residue and combination once the reduction's multiples are known
is split into contiguous blocks of their entries; the multiples are a forward substitution cut
into panels, each solved on the calling thread and then subtracted from the later ones on the
team. The lex basis
and every counter are the serial walk's at every count, and the 50,000-cell rule above applies to
each product. The team is spawned once for the conversion call and parked between products
(#1845); a quotient none of whose products can pass the rule spawns nothing. The count behind
the stage and its reads are in
[`m42-s-dependence-stage.md`](../research/m42-s-dependence-stage.md) (#1779), and the team's in
[`m43-v-dependence-crew.md`](../research/m43-v-dependence-crew.md).

`FglmOptions::dense_operator_rule` selects the test by which `Adaptive` declines a dense last
operator. `DenseOperatorRule::QuarterDense` is the quarter above, the rule until #1233.
`DenseOperatorRule::OperationCount`, the default, compares the two routes' counted operations.
With `c` the operator's stored cells plus unit columns, Wiedemann costs `c · (1 + 4 / team)` rows
of length `D` on a `wiedemann_workers` team of two or more and `3c` on one thread; the classical
walk costs `D² / 2`, plus `(N − 1) · c / 4` shared over the border batch's workers for the
operators only it builds. The route changes and the lex basis does not. The derivation and the
reads are in [`m42-w-dense-operator-rule.md`](../research/m42-w-dense-operator-rule.md).

Both routes enforce `max_span_entries` and `max_span_bytes` before allocating their dependence
workspace. Wiedemann checks a conservative linear allowance, recorded as
`memory.krylov_workspace_cells` and `memory.krylov_workspace_bytes`; classical fallback checks the
original quadratic blocks after the fast workspace is released. Operator budgets and the quotient
dimension cap apply to both. These are representation budgets, not process-RSS ceilings; output
polynomial maps and allocator overhead are excluded.

`cargo run --release --example wiedemann_conversion -- --variables 4 --degree 5` compares alternating
classical and adaptive runs on a deterministic shape-position family. It asserts equal bases and
reports operator construction separately, followed by the scalar sequence, reconstruction and certificate
stage times. `--route adaptive` runs only that policy in a fresh
process for attributable peak RSS. `--input FILE` reads a **precomputed grevlex basis**: variable
names on line one, characteristic `65537` on line two, then comma-separated polynomials. The input
precondition is the same as `fglm_to_lex_with_options`; the file path is not a claim of validation.

With the `external-runners` feature, `--msolve PATH` additionally checks exact eliminant equality
against msolve on those same generators. Zeebra computes the full certified lex basis before
projecting its eliminant; msolve's process wall includes its own basis pass. The example reports
raw durations and does not claim a startup-floor-qualified speedup. Set `ZEEBRA_MACHINE` and
`ZEEBRA_AFFINITY`, build first, then use `tools/benchlock.sh` and `taskset` for measurements.

The measurement example exposes explicit overrides through `--max-dimension`, `--span-cells`,
`--span-bytes`, `--operator-entries`, `--operator-bytes`, `--border-entries`, `--border-columns`,
and `--border-rows`. These change only that invocation; keep an external wall/RSS backstop when
raising them. A border-construction refusal precedes conversion and needs its own budget decision.

## Exact submitted-basis witnesses

`certify_submitted_basis` checks forward ideal inclusion, Buchberger's criterion and reducedness,
but its legacy report is always incomplete for a submitted basis. To establish reverse inclusion,
supply a cofactor row for each basis polynomial, using the **original ordered generator list**:

```rust
use zeebra::{fields::Zp32003, grobner::{certify_submitted_basis_with_witnesses,
    verify_ideal_membership, MembershipLimits, MembershipStatus},
    MonomialOrder, MultivariatePolynomial};
type P = MultivariatePolynomial<2, Zp32003>;
let p = |s| P::parse(s, ["x", "y"]).unwrap();
let generators = [p("x^2-y"), p("x*y-1")];
let basis = [p("x-y^2"), p("y^3-1")];
// x-y² = y*f₀-x*f₁; y³-1 = -y²*f₀+(x*y+1)*f₁.
let witnesses = [vec![p("y"), p("-x")], vec![p("-y^2"), p("x*y+1")]];
let limits = MembershipLimits::default();
let report = certify_submitted_basis_with_witnesses(&generators, &basis,
    Some(&witnesses), MonomialOrder::Lexicographic, &limits).unwrap();
assert!(report.is_complete());
assert_eq!(verify_ideal_membership(&generators, &basis[0], &witnesses[0], &limits),
    Ok(MembershipStatus::Verified));
```

The typed `N, F` arguments fix variable positions and the coefficient field; display names are
not ring metadata. Zero and duplicate generators retain their positions, so every row must have
exactly the original generator count. Empty generators certify only zero. An empty submitted
basis needs `Some(&[])`; `None` means missing evidence. A unit generator needs the same exact
identity as every other case. Changing coefficients or reordering unequal generators invalidates
the identity. Membership alone proves neither forward inclusion nor the Gröbner property.

`MembershipStatus` distinguishes `Verified`, false identities (`Invalid`), `Missing`, and
`ResourceLimited`. `WitnessError` distinguishes wrong row/cofactor counts, order arity mismatch,
and exponent addition overflow. `WitnessCertificationReport::is_complete` requires verified
identities **and** all existing checks. It never changes the old `Provenance` contract.

Defaults cap witness input terms at 100,000, coefficient products at 1,000,000, live residual
terms at 100,000, and cooperative wall time at 30 seconds. Product and time budgets are shared
across all rows. The verifier streams products into a sparse residual, checks exponent sums, and
never materializes a full polynomial product. Input terms count stored terms in generators,
targets and cofactors; the live-term cap counts residual monomials, not bytes or allocator
metadata. Caller-owned evidence and all existing basis checks are outside these bounds. In
particular, the combined route's normal forms and pair checks remain unbounded; enforce an
external process time/RSS limit for untrusted large bases. Witness limits are inconclusive,
not evidence of nonmembership.

Run `cargo run --release --example membership_witness` for separately timed existing checks and
witness verification on the small positive-dimensional ideal `(x²-y, xy-1)` extended with a free
variable, over GF(32003) and BN254 Fr. The example prints cofactor term counts and process peak
RSS (not incremental verifier allocation), and demonstrates an explicit budget refusal. It also
checks the unit ideal. The [retained release sample](../research/membership-witnesses.md) records
build context, timings and process RSS. These small fixtures establish feasibility only; no
speedup is claimed.

A tracked Buchberger producer could carry a vector of cofactors through each S-polynomial and
reduction, but polynomial-vector term growth would require separate generation budgets and an
actual caller workload. This increment verifies caller evidence and needs no producer. Production
F4 propagation, an independent trace verifier, and a bounded producer cost study remain separate
follow-ups; no code from external engines is used here.

## Staircase census for the last variable

`fglm::module_census(leading, standard)` takes the leading monomials of a Gröbner basis and the
standard monomials (`QuotientBasis::monomials`) and returns a `ModuleCensus`: how many standard
monomials are free of the last variable (`module_rank`), the length of each chain of standard
monomials in that variable (`column_degrees`, which sum to the quotient dimension), whether the
leading monomials are stable in the sense of Berthomieu, Neiger and Safey El Din (`stable`), and
whether every other variable is standard. It does no field arithmetic. On a stable staircase the
non-unit columns of the last multiplication operator are the tails of the basis elements whose
leading monomial the last variable divides. See
[`polymatrix-change-of-order.md`](../research/polymatrix-change-of-order.md).

## Quotient operator polynomials

An already constructed `QuotientAlgebra` exposes
`variable_minimal_polynomial(variable, &SpectralOptions)` and
`variable_characteristic_polynomial(variable, &SpectralOptions)`. Both return
`(UnivariatePolynomial<F>, SpectralStatistics)`; coefficients are in ascending
power order and the result is monic. Variable indices start at zero. Invalid
indices produce `SpectralError::InvalidVariable`, including on the unit ideal.
The unit ideal has dimension zero and both polynomials are 1. The zero ideal
in a ring with variables is positive-dimensional and `QuotientAlgebra::new`
rejects it before constructing operators with `FglmError::PositiveDimensional`.
As with the other quotient operations, construction assumes a source Gröbner
basis under the specified order.

The minimal polynomial uses the same first-dependence Krylov sweep as
`shape_report`, starting at 1. If `a` is the variable's residue class, then
`p(T_a)1 = p(a) = 0` implies `p(T_a)b = p(a)b = 0` for every class `b`.
Independence before the first relation proves minimality. This uses
multiplication in a unital algebra and makes no claim about a single Krylov
vector for an arbitrary matrix. No radicality or separating-variable assumption
is needed. For example, in `F[x,y]/(x²,y²)`, multiplication by x has minimal
polynomial t² and characteristic polynomial t⁴, even in characteristic two.

The characteristic operation independently materializes the variable operator
and uses division-free Berkowitz: O(D⁴) coefficient work and O(D²) workspace.
Its recurrence partitions the trailing matrix as `[a R; C M]`, uses the Toeplitz
column `1, -a, -RC, -RMC, ...`, and multiplies by the characteristic coefficient
vector for M. No division by integer indices occurs. See the mathematical
[Berkowitz description in FLINT](https://flintlib.org/doc/algorithms/linear-algebra/charpoly.html).
The implementation is independent; it imports no external source code.

`SpectralOptions` defaults to dimension 128, 256 MiB incremental workspace,
100,000,000 conservative coefficient-update work units and 30 seconds.
`DimensionExceeded`, `WorkspaceExceeded`, `WorkExceeded`, `DeadlineExceeded`
and checked-size `SizeOverflow` outcomes are typed resource refusals.
These are cooperative limits, not a hard process watchdog: time is checked
before each bounded block, and a field operation itself cannot be interrupted.
Construction has its separate `FglmOptions` budgets and is outside this timer.

The workspace allowance is `(4D² + 24D + 8) * size_of::<F>() + 256D` bytes,
checked before allocating. Four squares cover span coordinate and combination
capacities (including geometric vector growth), or the dense matrix plus
Berkowitz registers. Linear slack covers live power vectors, polynomial
coefficients including the returned polynomial and its construction copy, and
scratch buffers; 256D covers span row metadata with capacity growth. This is a
conservative representation allowance, not measured RSS; allocator bookkeeping
and the existing algebra are excluded. Statistics report this allowance, dense
materialization bytes (zero for minimal), and charged work units separately.
Work units conservatively charge coordinate/combination updates and operator
applications even where zero coefficients skip arithmetic; they are neither
field-operation counts nor CPU instructions.

Run the public example with
`cargo run --release --example quotient_spectra -- 4 dense`.
It separately prints construction, minimal and characteristic durations,
operator storage, workspace/work charges and Linux process peak RSS, then checks
that the minimal polynomial divides the characteristic polynomial and verifies both
against independent cyclic-algebra formulas. Arguments
are dimension 1..128 and `sparse|dense`; the latter selects x=y or
x=y+...+y^(D-1) in `F[x,y]/(x-h(y), y^D-1)` over GF(32003).
Dense fixtures exercise a dense x operator, while sparse fixtures use a cyclic
shift. The reported RSS comes from the kernel
and is process-wide, not incremental allocation by each phase; kernel-specific
limitations are recorded with the retained runs. These are feasibility checks, not evidence of an FGLM
speedup. For retained bounded runs, see
[quotient spectra](../research/quotient-spectra.md).
