# Polynomials

Multivariate arithmetic and its dense layouts, GCD and squarefree decomposition, composition,
univariate factorization, permutation polynomials, and multilinear polynomials with the
algebra of sumcheck.

`MultivariatePolynomial<N, F>` is sparse: a monomial-to-coefficient map over `N` variables, held
canonically. No coefficient is ever zero, so the zero polynomial is the empty set of terms and a
monomial whose coefficients cancel is dropped rather than kept at zero. Equality and `Hash` are
over that set, which is why the invariant is not cosmetic — a surviving zero term would make a
polynomial unequal to its own canonical form.

The map is keyed by `MonomialHasher`, not by the standard library's `SipHash-1-3`. A monomial is
`[u32; N]` of small exponents produced by the computation itself, so resistance to adversarially
chosen keys buys nothing and costs more per key than the arithmetic it guards; the replacement is a
multiplicative word hash with a `splitmix64` finalizer, and `MonomialMap<N, V>` / `MonomialSet<N>`
are the aliases that carry it. Two consequences worth stating. The finalizer is not optional —
without it the low bits of a multiplicative accumulator depend only on the low bits of the key,
which is exactly what `hashbrown` buckets on, and small exponent vectors collide in droves; the
tests in `src/poly/multivariate/monomial_hash.rs` compare bucket spread and worst-case bucket load
against the standard hasher on real Gröbner-basis supports so that cannot regress silently. And the
hash carries no per-process seed, so iteration order of these maps is now a function of their keys
alone. Nothing is supposed to depend on that order — the sites that must not sort instead — but a
latent order-dependence that `RandomState` would have surfaced intermittently will now be
reproducible rather than absent.

## Multiplication dispatches over four dense layouts and one hash route

Multiplication collects as the products are formed, so the live set is bounded by the output rather
than by the term-product count. *How* it collects is chosen per operand pair, because the choice is
worth 3x–5x and no single answer covers every arity:

| route | index | cells | selected when |
|---|---|---|---|
| `Accumulate` | one hash lookup per product | — | the general case |
| `DenseTriangle` | three integer operations | `(d+1)(d+2)/2` | `N == 2`, dense output |
| `DenseBox` | one add — the index is separable | `∏(d_i + 1)` | dense output, box within 24x the simplex |
| `DenseSimplex` | `2(N-1)` table lookups | `C(d + N, N)` | dense output, otherwise |

The dense routes do no hashing at all: `slots[index(a) + index(b)] += ca * cb` needs no monomial
key. What distinguishes them is that `DenseBox`'s mixed-radix index is **separable** —
`index(a·b) = index(a) + index(b)`, so the left operand's index hoists out of the inner loop and the
per-product cost is one add at any arity — while `DenseSimplex` ranks the monomials of total degree
at most `d` and so allocates the tightest dense array there is, at a non-separable index. The box
pays up to about `N!` in cells for that separability, which is why the crossover between them sits
near five variables rather than being an asymptotic argument.

Measured on one pinned core under `tools/benchlock.sh`, dense `p * p` against the hashing route:

| arity | terms | products | `Accumulate` | `DenseSimplex` | `DenseBox` |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 925 | 8.56e6 | 127.23 ms | 40.95 ms | **23.58 ms** |
| 4 | 715 | 5.11e5 | 7.37 ms | 3.56 ms | **2.35 ms** |
| 5 | 462 | 2.13e5 | 5.66 ms | **1.55 ms** | 1.76 ms |
| 3, degrees (40, 40, 1) | 3 362 | 1.13e7 | 278.83 ms / 17.0 MiB | 61.48 ms / 3.3 MiB | **33.28 ms / 620.9 KiB** |

So there is no arity in this range where the dense accumulator stops being worth it, and the lopsided
trivariate row is where it is worth most: its bounding box is 5 043 cells where its total-degree
simplex is 317 750, so the box is both 8.4x faster and 28x smaller than hashing.

The one shape where generalizing the layout **loses** is one term against many — the Gröbner
reduction inner step. There the products do not collide at all, so there is nothing for a dense
accumulator to merge, and at `N = 3` it costs 55.4 µs against the hash route's 48.6 µs. At `N = 2`
the same shape *wins* (29.1 µs against 44.1 µs) because the triangle's index is three operations, so
this is not a conclusion that transfers between arities. The predicate therefore requires the
product count to be at least twice an upper bound on the output's monomial count before taking a
dense route above `N = 2`, and that threshold is not applied at `N = 2`.

Three more routes are reachable by name and never selected, each a measured negative result:
`Materialize` (the pre-#243 reference), `Chunked` and `Heap`. `Heap` is Monagan and Pearce's
heap merge, and its `multiply_sorted` form returns the product in monomial order. It is 2.2x–10x
slower than `Accumulate` as a multiply. As a multiply-then-sort it is faster by up to 1.9x, but
only on collision-poor sparse pairs, and no caller in the crate sorts a product. See
[`heap-multiply.md`](../research/heap-multiply.md).

Re-measure any of this with

```sh
cargo run --release --example multivariate_mul                  # every route, per arity and size
cargo run --release --example multivariate_mul -- max_degree=90  # stop short of the six-round size
cargo run --release --example multivariate_mul -- heap           # heap vs accumulate, with the sort
```

### Dense bivariate products by Kronecker substitution

The dense routes above still form every term-product, so a product of two dense bivariate
polynomials of total degree `d` costs `Θ(d⁴)`. `multiply_bivariate` substitutes `y → x^K`, with `K`
one more than the product's degree in `x`, multiplies the two univariate images through the NTT, and
unpacks. That is `O(D² log D)` for a product of total degree `D`. It needs a power-of-two domain,
and so `KnownOrder` and a random source, which `Mul` cannot carry, so `a * b` does not reach it:

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{fields::KoalaBear, multiply_bivariate, MultivariatePolynomial};

let p = MultivariatePolynomial::<2, KoalaBear>::parse("x^2 + 3*x*y + y^2 + 1", ["x", "y"]).unwrap();
let mut rng = StdRng::seed_from_u64(1);
assert_eq!(multiply_bivariate(&p, &p, &mut rng), &p * &p);
```

It takes the transform when the product's total degree is at least `KRONECKER_CROSSOVER` (54), the
packing is within 4x of the term-product count (so the pair is dense), and the field's two-adicity
hosts the domain. Otherwise, as on Mersenne-31, it multiplies as `a * b` does. Measured over
KoalaBear on an Apple M4 Pro, one thread, at `0cabbad2` plus the change that added the route
(#944):

| `d` | step | dense triangle | Kronecker | ratio |
|---:|---|---:|---:|---:|
| 15 | `p²·p` | 0.119 ms | 0.141 ms | 0.85x |
| 27 | `p²` | 0.288 ms | 0.142 ms | 2.03x |
| 81 | `p²·p` | 79.7 ms | 3.0 ms | 26.3x |
| 243 | `p²·p` | 6 483.9 ms | 65.5 ms | 98.9x |
| 729 | `p²·p` | not run (forecast ~1 900 s) | 648 ms | — |

Re-measure with `cargo run --release --example bivariate_kronecker`.

## Add, Sub and scale collect into an operand's own map

`Add`, `Sub`, `Neg` and `scale` **collect into one of their operands' maps** rather than building a
`Vec` of `|a| + |b|` terms and rehashing it into a third map. Which operand is mutated follows the
ownership of the spelling you write, and that is the whole of the optimization:

| spelling | what it allocates |
|---|---|
| `&a + &b`, `&a - &b` | clones one side; for `+` the *larger*, since addition commutes |
| `a + &b`, `a - &b`, `a + b`, `a - b` | nothing — the owned operand's map is merged into |
| `a += &b`, `a -= &b`, `a += b`, `a -= b` | nothing |
| `a.scale(&c)`, `&a * &c`, `&a * c` | clones `a` |
| `a.scale_assign(&c)`, `a * &c`, `a * c` | nothing — the owned polynomial's map is scaled in place |

**`c * a` works too, and allocates what `a * c` does.** The mathematics writes `c·a`, and the
orphan rule is why it took a macro: `impl<F: FiniteField> Mul<MultivariatePolynomial<N, F>> for F`
is rejected, since `F` is a type parameter and so the impl's `Self` type is not local. The impls
are therefore generated per field **struct** — `PrimeFieldElement64<P>` is local for every `P`, so
six invocations in `src/left_scalar_mul.rs` cover every prime, binary modulus and extension the
crate names. Each left-hand spelling delegates to the right-hand one with the *same* ownership, so
`c * a` on an owned `a` reaches `scale_assign` rather than cloning. `scale` stays the route for
code that is generic over `F`, which none of this is reachable from.

It covers `UnivariatePolynomial`, `MultivariatePolynomial`, `Matrix` and `Vector`.

`Matrix` and `Vector` scale the same way: `Matrix::scale_assign` and `Vector::scale_assign` scale
the dense element buffer in place, and `m * &c`, `m * c`, `c * &m` and `c * m` on an owned `m` route
through them rather than collecting a second buffer. `&m * &c` and `&m * c` still allocate, which is
the borrowed contract. Unlike the polynomial's, these forms maintain no sparsity — a dense buffer
keeps its zeroed entries — and the saved allocation has not been benchmarked, since `Matrix`/`Vector`
scaling is on no recorded hot path (the dense F4 kernels work on `DenseRows`).

So an accumulator you own grows in place:

```rust
use zeebra::{fields::Zp13, FiniteField, MultivariatePolynomial, Zero};

let vars = ["x", "y"];
let words: Vec<MultivariatePolynomial<2, Zp13>> = ["x^2 + y", "x*y - 1", "y^2 + x"]
    .iter()
    .map(|s| MultivariatePolynomial::parse(s, vars).unwrap())
    .collect();
let row = [Zp13::new(3), Zp13::new(5), Zp13::new(7)];

// The linear layer of a symbolic permutation: no sum is ever built twice.
let folded = row
    .iter()
    .zip(&words)
    .fold(MultivariatePolynomial::zero(), |acc, (m, word)| acc + word.scale(m));

assert_eq!(
    folded,
    MultivariatePolynomial::parse("3*x^2 + 5*x*y + 7*y^2 + 7*x + 3*y + 8", vars).unwrap()
);

// Scaling by zero is the zero polynomial held as no terms, not as zero coefficients.
let mut vanishing = words[0].clone();
vanishing.scale_assign(&Zp13::zero());
assert!(vanishing.is_zero());
assert!(vanishing.terms().is_empty());
```

## Aliasing

The in-place forms mutate the left operand and never the right, and the borrow checker rules out
the one case that would be ambiguous: `a += &a` does not compile, because `&mut a` and `&a` cannot
coexist. Self-assignment is therefore spelled through a clone — `a += a.clone()` doubles, and
`a -= a.clone()` is the empty polynomial, not a map full of zeros.

What this buys is measured in `tests/multivariate_add_memory.rs` and
`tests/multivariate_mds_fold_memory.rs`, which assert it rather than quoting it. Summing two
11 476-term triangles that cancel to a single term allocates **0 bytes** against **594 944** for
the form that materialized every term, because every merge lands on a monomial already present and
the table never grows — the live set is the output. Folding eight scaled words into one accumulator
peaks at **43 312 bytes** against **84 448**; there the output has to be allocated, so the 2x is
all there is to win.

They are two binaries rather than two tests because the peak is read off a process-wide tracking
`#[global_allocator]`: any allocation anywhere in the process raises it, so a second test's operand
construction lands in the first test's measurement whatever lock guards the measured region. One
test per binary is the only arrangement that makes the counters mean what they say.

## GCD, content, and squarefree decomposition

`F[x_0, ..., x_{N-1}]` is not Euclidean, so `gcd` is recursive: read both polynomials as univariate
in their highest occurring variable, over the polynomial ring in the remaining ones. That
coefficient ring is a UFD and not a field, so the Euclidean step is *pseudo*-division — scale the
dividend by a power of the divisor's leading coefficient instead of dividing by it — and the
content comes out of every remainder, which is what keeps those powers from accumulating. The
classical primitive PRS. The recursion terminates because the coefficients of a polynomial read in
`x_v` do not involve `x_v`, so each content is a GCD in a strictly smaller ring.

A content is folded over the coefficients from the one with the fewest terms. A constant
coefficient, such as the leading one of a polynomial monic in `x_v`, makes the content one
before any GCD of two polynomials is taken
([`2437-content-smallest-first.md`](../research/2437-content-smallest-first.md)).

| method | what it gives |
|---|---|
| `gcd(&other)` | the GCD, normalized so the lexicographic leading coefficient is one |
| `gcd_by(&other, route)` | the same, by a named `GcdRoute`; panics for `Brown` |
| `try_gcd_by(&other, route)` | the same, returning `GcdError` where a route refuses (`KnownOrder`) |
| `content(i)` / `primitive_part(i)` | the GCD of the coefficients in `x_i`, and the quotient by it |
| `degree_in(i)` / `coefficients_in(i)` | the univariate-in-`x_i` view the recursion is built on |
| `exact_div(&divisor)` | the quotient, or `None` when the division leaves a remainder |
| `exact_div_with(&divisor, route)` | the same by a chosen `DivisionRoute`; `exact_div` takes the heap division where the dividend has at least 16 times the divisor's terms ([`2450-heap-exact-division.md`](../research/2450-heap-exact-division.md)) |
| `derivative(i)` | the formal partial derivative |
| `squarefree_part()` / `squarefree_decomposition()` | the radical, and the factors with multiplicities |
| `squarefree_decomposition_by_radicals()` | the reference route the above is tested against |
| `pth_root()` | the `p`-th root of a `p`-th power, or `None` |

```rust
use zeebra::{fields::Zp13, MultivariatePolynomial};

let vars = ["x", "y"];
let parse = |s| MultivariatePolynomial::<2, Zp13>::parse(s, vars).unwrap();

// Two products sharing one factor.
let shared = parse("x + y");
let f = &parse("x - y") * &shared;
let g = &parse("x*y + 1") * &shared;
assert_eq!(f.gcd(&g), shared);

// Coprime inputs have GCD one, and a nonzero constant is a unit.
assert!(parse("x + 1").gcd(&parse("y + 1")).is_one());

// Read in y, x*y^2 + x is x*(y^2 + 1): the content is x and the primitive part y^2 + 1.
let h = parse("x*y^2 + x");
assert_eq!(h.content(1), parse("x"));
assert_eq!(h.primitive_part(1), parse("y^2 + 1"));

// (x + 1) * (y + 1)^2, decomposed by multiplicity.
let repeated = &parse("x + 1") * &(&parse("y + 1") * &parse("y + 1"));
let mut decomposition = repeated.squarefree_decomposition().unwrap();
decomposition.sort_by_key(|(_, multiplicity)| *multiplicity);
assert_eq!(decomposition, vec![(parse("x + 1"), 1), (parse("y + 1"), 2)]);
```

### Characteristic `p`, where the derivative is blind

Differentiation multiplies a factor of multiplicity `e` by `e`, and in characteristic `p` that is
zero whenever `p` divides `e`. So `f / gcd(f, ∂f/∂x_0, ..., ∂f/∂x_{N-1})` is **not** the radical
in general: for `f = ∏ g_i^(e_i)` that GCD is
`∏_{p | e_i} g_i^(e_i) * ∏_{p ∤ e_i} g_i^(e_i - 1)`, so the quotient is the product of only the
factors whose multiplicity `p` does not divide. Over GF(2) every *even* multiplicity is invisible,
and over GF(2) and GF(2^8) is where this crate runs the whole solving pipeline.

Both are nonetheless computed, because the decomposition exists in characteristic `p` and only the
*method* was restricted. What the GCD leaves is `∏_{p | e_i} g_i^(e_i)`, in which every
multiplicity is a multiple of `p` — so it is a `p`-th power, `pth_root` takes the root exactly, and
recursing on the root finds those factors with their multiplicities divided by `p`. The only
refusal left is the zero polynomial, which is divisible by every square.

```rust
use zeebra::{fields::Zp2, MultivariatePolynomial, SquarefreeError};

let vars = ["x", "y"];
let parse = |s| MultivariatePolynomial::<2, Zp2>::parse(s, vars).unwrap();

// Over GF(2) the whole gradient of x^2 vanishes, and the factor is recovered anyway.
let x = parse("x");
let square = &x * &x;
assert!(square.derivative(0).is_zero() && square.derivative(1).is_zero());
assert_eq!(square.squarefree_decomposition().unwrap(), vec![(x.clone(), 2)]);

// A visible multiplicity and an invisible one in the same polynomial.
let shifted = parse("x + 1");
let f = &square * &(&shifted * &(&shifted * &shifted));
let mut decomposition = f.squarefree_decomposition().unwrap();
decomposition.sort_by_key(|(_, multiplicity)| *multiplicity);
assert_eq!(decomposition, vec![(x, 2), (shifted, 3)]);

// The zero polynomial is the only refusal.
assert_eq!(
    MultivariatePolynomial::<2, Zp2>::zero().squarefree_part(),
    Err(SquarefreeError::Zero)
);
```

The visible half costs **one GCD per multiplicity**: with `P_1` the visible part and
`Q_1 = f / P_1`, the ladder `P_{j+1} = gcd(P_j, Q_j)`, `Q_{j+1} = Q_j / P_{j+1}` has `P_j` the
product of the visible factors of multiplicity at least `j`, so `P_j / P_{j+1}` is the one of
multiplicity exactly `j`. `squarefree_decomposition_by_radicals` is #128's repeated-radical form,
kept as the reference the two are differentially tested against: it pays a whole radical — `N + 1`
GCDs over operands that do not shrink — for each multiplicity, and it still refuses in small
characteristic, which is a true statement about *that* method.

**Not Yun's algorithm, deliberately.** Yun's recurrence is univariate; generalized to `N` variables
honestly it carries a `d_i` per variable and needs `gcd(b_i, d_i^(0), ..., d_i^(N-1))` — `N` GCDs
per multiplicity, worse than the ladder and no better than the radicals it was meant to replace.
The ladder reaches the cost Yun's is wanted for with the gradient taken once rather than once per
level.

The GCD's correctness is pinned by an exhaustive check rather than by a reference implementation:
over a two-variable ring on a three-element field, `multivariate_gcd.rs` enumerates every candidate
divisor and asserts the defining property — the result divides both inputs, and *every* common
divisor divides the result. That is the property to test, because a GCD is only unique up to a unit
and several candidates share the maximal degree.

### Three routes: two remainder sequences and one modular

`GcdRoute` picks the route. All three return the same value — a reduced GCD is unique once
normalized — but only the first two are the same recursion, differing in what they do to a
pseudo-remainder before the next step. Brown's main path evaluates and interpolates; its
cleanup and fallback can still invoke PRS.

| route | per step | coefficient bound | can refuse |
|---|---|---|---|
| `PrimitivePrs` | divide out the content, which is a recursive GCD | removes content; support and coefficient degree can still grow | no |
| `SubresultantPrs` (default) | divide by `g * h^delta`, one exact division | by a theorem: the entries are subresultants | no |
| `Brown` | evaluate, solve image GCDs, interpolate; PRS cleanup/fallback | image/interpolant degrees depend on the input | **yes** |

**Before the subresultant PRS, a test by images (#2552).** With primitive parts of 32 terms or
more, `gcd` first evaluates them at three random points in every variable but the main one. If
the univariate images keep their degrees and are coprime, the primitive parts are coprime and the
GCD is the GCD of the contents: a common factor of positive degree would keep its degree at such
a point and divide both images. Images prove only coprimality, so on any other outcome the PRS
runs as before. On #2501's degree-32 shape, where the PRS grows its operands to hundreds of
thousands of terms on an answer of one, this is the difference between minutes and milliseconds
([note](../research/2552-gcd-coprime-images.md)). The squarefree decomposition, the squarefree
part and the factorization go one step further: where the field is too small to have a good point
(GF(3) has none on that shape), they also try points of an extension `GF(q^k)`, under the guard
#2501's certificate uses, so a large field is never extended. `PrimitivePrs` and `Brown` do not
take the test.

`Brown` is reached through `try_gcd_by`, not `gcd_by`. This implementation generates points by
repeated addition of one and therefore enumerates only a prime field, not all elements of an
extension. It also needs **more elements than the degree it interpolates over**, which GF(2)
and GF(3) do not have for most inputs. `FiniteField` carries no characteristic, so `gcd_by` cannot
check either condition and panics rather than guessing; `try_gcd_by` is bounded on `KnownOrder` and
returns `GcdError::ExtensionField`, `GcdError::TooFewPoints` or `GcdError::OrderNotEnumerable`
saying which condition failed. The two sequences never refuse, so `try_gcd_by` is just `gcd_by` for
them.

Collins' subresultant PRS carries `g = lc(a)` and `h = h^(1-delta) * g^delta` across steps, and the
fundamental theorem of subresultants is what makes the division by `g * h^delta` exact. The entries
of the sequence then *are* subresultants — determinants of submatrices of the inputs' Sylvester
matrix. Over finite fields their coefficient *degree* is bounded by determinant expansion;
Hadamard's integer magnitude bound does not measure fixed-width field elements. The primitive
PRS removes content but can still grow support and coefficient degree, paying a recursive GCD
in a smaller ring for each step. Raw pseudo-remainders precede exact scaling and have a separate
size profile.

It needs a pseudo-remainder with **exactly** `delta + 1` powers of the divisor's leading
coefficient, which is what the theorem is stated over. The primitive route's pseudo-remainder
multiplies once per division *step*, and a step that skips a degree leaves the power short —
`x^6 + 1` against `x^2 + 1` takes three steps where `delta + 1` is five — so the two
pseudo-remainders are not interchangeable and the subresultant route has its own.

**The subresultant route is the default on a measured tail, not on a measured median — and not on
the operation count.** #407 took the first timings for either route, and they do not follow the
count. On twenty shapes per field crossing arity, factor size and exponent, the **primitive** route
wins 14–16 of them and the subresultant route 2–3; the subresultant route's typical loss is 10% to
50%.

What decides the default is the other end of the distribution:

| | shape | primitive | subresultant | |
|---|---|---:|---:|---|
| the primitive route's worst | KoalaBear, 4 vars, 10 terms | **1.2561 s** | 0.0020 s | **628x** |
| the subresultant route's worst | KoalaBear, 4 vars, 16 terms | 0.0011 s | **0.0262 s** | 24x |

And on one four-variable shape the primitive route did not finish a single pass in the ~40 minutes
remaining of a 2 400 s run, which is how the first attempt at this sweep was killed mid-table. The
content recursion is a possible explanation, rather than an established causal profile. Both
PRS routes extract contents; subresultant scaling avoids extracting one after every step.
The [intermediate-size study](../research/multivariate-gcd.md#7-intermediate-size-profiles-652)
separates normalized entries, completed raw remainders and recursive call counts. Neither route
has a universal runtime bound established by these timings.

**So `PrimitivePrs` is not merely the reference implementation.** It is 10–50% faster on most
shapes, and `gcd_by(&other, GcdRoute::PrimitivePrs)` is a reasonable choice for a caller who knows
its inputs are ordinary.

**And the same shape repeats one level up with `Brown` (#434): it owns the tail both sequences
lose.** On every shape that defeats a sequence, on every field, Brown's is the fastest of the three
— by **4.3x to 67x** against the better of the other two:

| field | the sequences' worst shape | primitive | subresultant | **Brown** |
|---|---|---:|---:|---:|
| KoalaBear | 4 vars, shared 2, cofactor 6 | **1.3704 s** | 0.0020 s | **0.000459 s** |
| KoalaBear | 3 vars, shared 5, cofactor 5, exp 4 | 0.0025 s | **0.0348 s** | **0.000518 s** |
| BN254 `Fr` | 3 vars, shared 5, cofactor 5, exp 4 | **0.0510 s** | 0.0328 s | **0.003096 s** |

And it loses the median on two fields of three, by up to **5.2x** on the smallest shapes — its cost
is one univariate GCD per evaluation point per level of recursion plus one interpolation, which is
the whole cost on a shape the sequences finish in ten microseconds. So all three routes are fastest
somewhere, and the default is the best route that **always answers**.

The historical sweep at one-minute loads of 9.51 and 2 100.79 found the
`subresultant / brown` ratio agreed on all 40 paired shapes to within 0.06. This observation is
not a general contention guarantee. `gcd_routes` reports ambient load; matched controls and
repeat ranges are needed before interpreting new timing differences.

[`docs/research/multivariate-gcd.md`](../research/multivariate-gcd.md) has the full tables, the
single-repetition caveat on the 628x figure, §5.3's cross-load check, and what the measurement does
not establish — including that the input distribution F4 and FGLM actually hand `gcd` is still
unmeasured, which is why the default is **not** changed to dispatch on the field.

```text
cargo run --release --example gcd_routes
```

`benches/multivariate_gcd.rs` is the criterion regression surface for the same question — four
shapes, one per regime, with the Brown arm probed outside the timed region and not registered where
it refuses, since criterion cannot express "this arm does not apply":

```text
cargo bench --bench multivariate_gcd
```

## Composition

`compose_univariate` substitutes one univariate polynomial per variable, `x_i -> g_i(x_i)`, and
`compose` is the general form, replacing each `x_i` by a polynomial in all `N` variables at once.
Both are simultaneous rather than sequential: a substitution's own variables are not themselves
substituted. `from_univariate(i, &g)` is the lift the univariate form is built on — the same `g`
read as a polynomial in variable `i` alone.

A round of a sponge permutation is exactly this shape: an S-box `x -> x^d` per state word followed
by an affine layer.

```rust
use zeebra::{fields::Zp13, FiniteField, MultivariatePolynomial, Polynomial, UnivariatePolynomial};

let vars = ["x", "y"];
let p: MultivariatePolynomial<2, Zp13> =
    MultivariatePolynomial::parse("x^2*y + 3*x + 2", vars).unwrap();

// x -> x + 1, y -> y^2, written as coefficients in ascending order.
let shift = UnivariatePolynomial::new(&[Zp13::new(1), Zp13::new(1)]);
let square = UnivariatePolynomial::new(&[Zp13::new(0), Zp13::new(0), Zp13::new(1)]);
assert_eq!(
    p.compose_univariate(&[shift, square]),
    MultivariatePolynomial::parse("x^2*y^2 + 2*x*y^2 + y^2 + 3*x + 5", vars).unwrap()
);

// The general form can mix variables: x*y under x -> x + y, y -> x - y is x^2 - y^2.
let product: MultivariatePolynomial<2, Zp13> = MultivariatePolynomial::parse("x*y", vars).unwrap();
let sum = MultivariatePolynomial::parse("x + y", vars).unwrap();
let difference = MultivariatePolynomial::parse("x - y", vars).unwrap();
assert_eq!(
    product.compose(&[sum, difference]),
    MultivariatePolynomial::parse("x^2 - y^2", vars).unwrap()
);
```

Degree grows multiplicatively — `deg(p(g_0, ..., g_{N-1}))` is bounded by the largest
`sum_i e_i * deg(g_i)` over the monomials `x^e` of `p` — so forming the powers `g_i^(e_i)` is where
the work is. They are memoized per variable and built by repeated squaring, which makes a distinct
exponent `e` cost `O(log e)` multiplications and a repeated one cost none. Cancellation is handled
by the same canonical invariant as everything else: a composition that collapses returns the zero
polynomial as no terms at all.


## Factoring Univariate Polynomials
`factorize` returns the monic irreducible factors of a univariate polynomial over a finite field,
with multiplicities, and `is_irreducible` tests a single polynomial:

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{factorize, fields::Zp7, is_irreducible, FiniteField, UnivariatePolynomial};

// x^3 + 6x^2 + 11x + 6 = (x + 1)(x + 2)(x + 3) over GF(7)
let f = UnivariatePolynomial::<Zp7>::new(&[
    Zp7::new(6), Zp7::new(11), Zp7::new(6), Zp7::new(1),
]);

let mut rng = StdRng::seed_from_u64(0);
for (factor, multiplicity) in factorize(&f, &mut rng) {
    assert!(is_irreducible(&factor));
    println!("({})^{}", factor, multiplicity);
}
```

The distinct irreducible factors of each degree are collected with `gcd(f, x^(q^d) - x)`, then
each group of equal-degree factors is separated by Cantor–Zassenhaus splitting. Because
`x^(q^d) - x` is squarefree, that gcd gives the distinct factors whatever the multiplicities in
`f` are — so no squarefree decomposition is needed, and `x^p` in characteristic `p`, whose
derivative vanishes, needs no special handling. Multiplicities are recovered afterwards by
division.

Splitting is randomized, so this takes an rng and the order of the returned factors is
unspecified.

### Modular composition
`compose_mod(f, g, h)` computes `f(g) mod h` by Brent–Kung baby-step/giant-step: the powers
`g^0 … g^(m-1) mod h` for `m ≈ sqrt(deg h)` become the rows of a matrix, one dense matrix product
evaluates every length-`m` block of `f` at `g`, and Horner in `g^m` joins the blocks.
`compose_mod_horner` is the plain Horner reference. When the inner argument is fixed and many outer
polynomials are composed with it — the Frobenius map `p ↦ p^q = p(x^q) mod h` is the case —
`ModularComposer` builds the baby steps once:

```rust
use zeebra::{compose_mod, compose_mod_horner, fields::KoalaBear, FiniteField,
    ModularComposer, UnivariatePolynomial};

let p = |c: &[u64]| UnivariatePolynomial::<KoalaBear>::new(
    &c.iter().map(|&v| KoalaBear::new(v)).collect::<Vec<_>>());
let (f, g, h) = (p(&[1, 2, 3, 4, 5]), p(&[0, 7, 1]), p(&[3, 0, 0, 1]));

assert_eq!(compose_mod(&f, &g, &h), compose_mod_horner(&f, &g, &h));
let composer = ModularComposer::new(&g, &h);
assert_eq!(composer.compose(&f), compose_mod(&f, &g, &h));
```

`factorize` uses it for the Frobenius map `p ↦ p^q` in its distinct-degree loop and in the norm its
equal-degree splitter takes, switching from `pow_mod` once enough applications have accumulated to
repay a composer. On random polynomials of degree 81 and 729 that made whole factorizations 4.5x to
13.9x faster; [`modular-composition.md`](../research/modular-composition.md) has the measurements
and the regime (few applications, narrow field, high degree) where it stays on `pow_mod`.

The distinct-degree loop then switches to Shoup's baby-step/giant-step once the degree it has
reached passes `sqrt(deg r / 2)` of what remains, taking one gcd per interval of degrees instead of
one per degree: a further 1.05x–1.9x on random inputs, with nothing lost on inputs whose factors are
all of low degree. `is_irreducible` reaches the Frobenius powers Rabin's test needs by an addition
chain of compositions, 6x–51x faster than iterating `pow_mod` (§7 of the same document).

### The Frobenius power `x^q mod f`
`roots` spends its time in one `pow_mod_limbs(x, q, f)`. The shipped route is the classical
square-and-multiply loop. The doc-hidden `pow_mod_limbs_with_route_unstable` takes a `PowModRoute`
and returns `PowModStats` (products, inversions, shifts, transforms and transform points), so the
candidates of #1205 can be timed against it from one build. Every route gives the same polynomial:

| route | what it does |
|---|---|
| `Classical` | `%` per step, re-inverting `rev(f)` on every Newton reduction. The default. |
| `Prepared`, `Auto` | `rev(f)` inverted once. `Auto` does so only above the division crossover. |
| `Shift` | `Auto` with the exponent walked from the top bit, so multiplying by `x` is a shift. |
| `Transform` | `Shift` with squaring and both reduction products on one transform domain, the inverse and `f` cached in evaluation form. Past the transform crossover only, else `Shift`. |
| `Wrapped` | `Transform` with `q·f`'s low half from a half-size cyclic product. |

`roots_with_frobenius_route_unstable` runs `roots` on a chosen route, and
`examples/frobenius_power.rs` times two routes (`a=`, `b=`) interleaved. On the `roots` row
`Wrapped` measured 1.7x–2.7x over `Auto`. These are development figures; the default switch waits
for the bench host ([`frobenius-power-candidates.md`](../research/frobenius-power-candidates.md)).


## Constructing irreducible, primitive and cyclotomic polynomials
`is_irreducible` tests a polynomial; these produce one. Building `GF(q^n)` needs a monic
irreducible polynomial of degree `n` over `GF(q)`, and every function here is generic over the
coefficient field, extension fields included.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    conway_polynomial, count_irreducibles, cyclotomic_factor_pattern, cyclotomic_polynomial,
    fields::{Zp13, Zp2},
    first_irreducible,
    integers::{big_uint::BigUInt, EcmBudget},
    is_irreducible, is_primitive_polynomial, random_irreducible, random_primitive,
    CyclotomicFactorPattern, Polynomial, UnivariatePolynomial,
};

type P = UnivariatePolynomial<Zp13>;
let mut rng = StdRng::seed_from_u64(0);

// The least monic irreducible quintic over GF(13), and a uniformly random one.
assert_eq!(first_irreducible::<Zp13>(5).unwrap(), P::try_from("x^5 + 4*x + 2").unwrap());
let f = random_irreducible::<Zp13, _>(5, &mut rng).unwrap();
assert!(is_irreducible(&f) && f.degree() == 5);
// There are (13^5 - 13) / 5 of them.
let thirteen = BigUInt::new_from_u64(13);
assert_eq!(count_irreducibles(&thirteen, 5), BigUInt::new_from_u64(74256));

// A primitive polynomial: x generates the multiplicative group of GF(13)[x]/(g).
let budget = EcmBudget::for_digits(10);
let g = random_primitive::<Zp13, _>(3, &budget, &mut rng).unwrap();
assert_eq!(is_primitive_polynomial(&g, &budget, &mut rng), Ok(true));
// x^2 + 2 is irreducible, but x has order 24 and not 168.
let h = P::try_from("x^2 + 2").unwrap();
assert_eq!(is_primitive_polynomial(&h, &budget, &mut rng), Ok(false));

// Phi_7 over GF(13): 13 has order 2 modulo 7, so it is three quadratics.
let phi = cyclotomic_polynomial::<Zp13>(7).unwrap();
assert_eq!(phi, P::try_from("x^6 + x^5 + x^4 + x^3 + x^2 + x + 1").unwrap());
let pattern = cyclotomic_factor_pattern::<Zp13>(7).unwrap();
assert_eq!(pattern, CyclotomicFactorPattern { factors: 3, degree: 2, multiplicity: 1 });

// The Conway polynomial for GF(2^8), the modulus Sage, Magma and GAP use for it.
let conway = UnivariatePolynomial::<Zp2>::try_from("x^8 + x^4 + x^3 + x^2 + 1").unwrap();
assert_eq!(conway_polynomial::<Zp2>(8), Some(conway));
```

| Call | What it returns |
|---|---|
| `first_irreducible::<F>(n)` | The lexicographically least monic irreducible polynomial of degree `n`. Deterministic. Refuses with `CandidateBudgetExhausted` when it is not among the first `2^17` candidates, as at even degrees over the binary towers `GF(2^64)` and `GF(2^128)` (#2551). |
| `random_irreducible::<F, _>(n, &mut rng)` | A uniformly random monic irreducible polynomial of degree `n`. |
| `is_primitive_polynomial(&f, &budget, &mut rng)` | Whether `f` is irreducible and `x` has order `q^n - 1` modulo it. |
| `random_primitive::<F, _>(n, &budget, &mut rng)` | A uniformly random monic primitive polynomial of degree `n`. |
| `count_irreducibles(&q, n)` | How many monic irreducible polynomials of degree `n` there are over `GF(q)`, as a `BigUInt`. |
| `cyclotomic_polynomial::<F>(n)` | `Phi_n` with its coefficients in `F`. |
| `cyclotomic_factor_pattern::<F>(n)` | How `Phi_n` factors over `F`: the number, degree and multiplicity of its factors. |
| `conway_polynomial::<F>(n)`, `conway_polynomial_coefficients(p, n)` | The Conway polynomial `C_{p,n}` from the shipped table, or `None`. |

**The least irreducible polynomial.** Two polynomials are compared at the highest power of `x`
where they differ, and two coefficients by their `KnownOrder::element_at` index, so zero and one
come first and the search runs through the sparse candidates in order: `x^n + c`, then
`x^n + x + c`, and on. Over a prime field the answer is the polynomial Sage's
`irreducible_element(n, algorithm='first_lexicographic')` returns. One shortcut keeps the search
short over a large field. `x^n - a` is irreducible for some `a` only if every prime factor of `n`
divides `q - 1`, and 4 divides `q - 1` when it divides `n`; when that fails, all `q` binomials are
skipped without being tested. Over Goldilocks at degree 7 the plain enumeration would never leave
them, and the answer is `x^7 + x + 4`.

**Primitivity needs the factors of `q^n - 1`**, so both primitive calls take the `EcmBudget` that
[`is_primitive`](finite-fields.md) takes for an element. The number is factored one cyclotomic
piece `Phi_d(q)` at a time, for `d` dividing `n`, which keeps each piece far smaller than the
product. When the budget leaves a composite cofactor, `is_primitive_polynomial` can still answer
`false`, because a polynomial that fails at a prime that was found is not primitive whatever the
cofactor holds; it cannot answer `true`, and reports
`MultiplicativeOrderError::IncompleteFactorization` with the cofactors. `random_primitive` reports
`PolynomialSearchError::IncompleteFactorization` before drawing anything.

**The cyclotomic pattern needs no factoring.** Write `n = m * p^k` with `p` the characteristic not
dividing `m`. The roots of `Phi_m` have order `m`, so they lie in `GF(q^d)` for `d` the order of
`q` modulo `m` and in nothing smaller: `Phi_m` is `phi(m) / d` distinct irreducible factors of
degree `d`, and `Phi_n` is that product to the power `phi(p^k)`. `cyclotomic_factor_pattern`
computes this by integer arithmetic below `2^32`, so it answers for an index whose polynomial
would be too large to build. `Phi_n` is irreducible over `F` exactly when the pattern has one
factor of multiplicity one.

**The Conway table and where it came from.** `C_{p,n}` is the least polynomial, in a fixed order,
among the monic primitive polynomials of degree `n` over `GF(p)` that are compatible with
`C_{p,m}` for every `m` dividing `n`; it is the modulus other systems build `GF(p^n)` with. The
crate ships a table and computes no new entries: every prime `p <= 97`, to degree 12 for
`p <= 7`, degree 8 for `p <= 19` and degree 7 beyond, 199 polynomials. The table is not an extract
of a database. `tools/reference/2350-conway.sage` computes each entry from the definition and then
compares it with SageMath's database (Frank Lübeck's table), and all 199 agree. Lübeck's page
states no licence and Sage's package of it is GPL-3.0-or-later, so the numbers here are this
crate's own computation of a mathematical definition, under the crate's licence. The degrees stop
where that computation stopped being cheap.


## Arithmetic modulo a polynomial: inverse, Chinese remainder, reconstruction, discriminant
Five operations that a reader looks for by name. Each is a few lines over a kernel that was
already here, so it has that kernel's dispatch and cost, and none takes a budget:

| Call | What it returns | The kernel it calls |
|---|---|---|
| `inverse_mod(&a, &m)` | `b` with `a * b = 1` modulo `m`, `deg b < deg m` | `xgcd(a mod m, m)`: the cofactor of `a` |
| `crt(&[(r1, m1), (r2, m2), ..])` | the polynomial with every residue, reduced modulo the lcm of the moduli | `xgcd`, once at each node of a balanced product tree of the moduli |
| `rational_reconstruct(&g, &m, k)` | `(n, d)` with `g = n/d` modulo `m`, `deg n <= k`, `deg d <= deg m - 1 - k` | `partial_bezout(m, g mod m, k + 1)`, then `gcd(n, d)` |
| `discriminant(&f)` | `a^(2n-2) * prod_{i<j} (r_i - r_j)^2` over the roots of `f` | `resultant_at_formal_degrees(f, f', n, n - 1)` |
| `is_squarefree(&f)` | whether no square of a nonconstant polynomial divides `f` | `gcd(f, f')` |

`xgcd`, `partial_bezout` and `gcd` take half-GCD above their crossovers and classical Euclid below;
the resultant is the classical remainder sequence. What can fail is the input, and that is a
`PolynomialModularError`, not a panic.

```rust
use zeebra::{
    crt, discriminant, fields::Zp13, inverse_mod, is_squarefree, rational_reconstruct,
    FiniteField, Polynomial, PolynomialModularError, UnivariatePolynomial,
};

type P = UnivariatePolynomial<Zp13>;
let poly = |text: &str| P::try_from(text).unwrap();

// x + 1 is a unit modulo x^2 + 1, and a zero divisor modulo x^2 - 1.
let (a, m) = (poly("x + 1"), poly("x^2 + 1"));
let inverse = inverse_mod(&a, &m).unwrap();
assert_eq!(inverse, poly("6*x + 7"));
assert!((&(&a * &inverse) % &m).is_one());
assert_eq!(inverse_mod(&a, &poly("x^2 + 12")), Err(PolynomialModularError::NotInvertible));

// One polynomial from its residues. x^2 and x^3 share a factor: 1 and x disagree modulo it.
let system = [(poly("x"), poly("x^2 + x + 1")), (poly("1"), poly("x^3"))];
let solution = crt(&system).unwrap();
assert_eq!(solution, poly("x^4 + 12*x^3 + 1"));
assert!(system.iter().all(|(residue, modulus)| &(&solution % modulus) == residue));
let clash = [(poly("x"), poly("x^2")), (poly("1"), poly("x^3"))];
assert_eq!(crt(&clash), Err(PolynomialModularError::NoSolution));

// Padé: the series 1 + x + 2x^2 + 3x^3 + 5x^4 + O(x^5) is 1/(1 - x - x^2), which with a monic
// denominator is -1/(x^2 + x - 1).
let (g, x5) = (poly("5*x^4 + 3*x^3 + 2*x^2 + x + 1"), poly("x^5"));
assert_eq!(rational_reconstruct(&g, &x5, 2), Ok((poly("12"), poly("x^2 + x + 12"))));

// b^2 - 4ac, and zero exactly at a repeated root.
assert_eq!(discriminant(&poly("5*x^2 + 3*x + 2")), Zp13::new(9 + 13 * 4 - 40));
let repeated = poly("x^3 + x^2");
assert_eq!(discriminant(&repeated), Zp13::new(0));
assert!(!is_squarefree(&repeated) && is_squarefree(&poly("x^2 + 12")));
// x^13 + 1 = (x + 1)^13: the derivative vanishes, and the test still says no.
assert!(!is_squarefree(&poly("x^13 + 1")));
```

**`inverse_mod`** returns `Err(NotInvertible)` when `gcd(a, m)` is not 1, which includes `a = 0`,
and `Err(ZeroModulus)` for `m = 0`. `a` need not be reduced. Modulo a nonzero constant the
quotient is the zero ring and the answer is `Ok(0)`, as in Sage.

**`crt` does not need coprime moduli.** Where two moduli share a factor the system is solvable
exactly when their residues agree modulo it; then it is solved, and otherwise the answer is
`Err(NoSolution)`. Sage's `crt` behaves the same way. The solution is the one reduced modulo the
least common multiple, so one congruence returns its residue reduced, and no congruences return
`0`. The moduli are multiplied up a balanced tree and two halves `(r1, M1)`, `(r2, M2)` are joined
by one `xgcd`: with `g = u*M1 + v*M2`, the join is `r1 + M1 * (u * (r2 - r1)/g mod M2/g)`. The tree
is `crt`'s own, since the one under `multipoint_evaluate` and `lagrange_interpolate` has the
linear leaves `x - a` only. Over such moduli `crt` is interpolation, and `lagrange_interpolate`
is the faster way to it.

**`rational_reconstruct` returns a fraction in lowest terms or an error.** The two degree bounds
sum to `deg m - 1`, which makes the answer unique: it is the first row of the extended Euclidean
sequence of `(m, g)` whose remainder has degree at most `k`, scaled so that `d` is monic. That row
always satisfies `n = d * g` modulo `m`. It is the fraction `g = n/d`, with `d` invertible modulo
`m`, exactly when `gcd(n, d) = 1`, and when it is not, no such fraction exists (von zur Gathen and
Gerhard, *Modern Computer Algebra*, Theorem 5.16) and the answer is `Err(NoReconstruction)`. This
is where it differs from Sage: `g.rational_reconstruction(m, k, deg m - 1 - k)` returns the row
without the test, so `x^3 + x^2` modulo `x^4` with `k = 1` is `(0, x^2)` there and an error here.
`partial_bezout(&m, &g, k + 1)` gives that row, as `(d, n)` unscaled, to a caller who wants it.
With `m = x^k` the result is a Padé approximant; with `m = prod (x - a_i)` and `g` the interpolant
it is Cauchy interpolation. `k >= deg m` is `Err(NumeratorDegreeTooLarge)`.

**The discriminant follows Sage's `f.discriminant()`**, edges included: 1 for a linear polynomial
and 0 for a constant. It is `(-1)^(n(n-1)/2) * Res(f, f') / lc(f)`, and the resultant has to be the
Sylvester determinant at the formal degrees `n` and `n - 1`. When the characteristic divides `n`
the formal derivative has degree below `n - 1`, and the resultant at its true degree is off by a
power of the leading coefficient; `resultant_at_formal_degrees` supplies it. When `f'` is zero the
discriminant is 0.

**`is_squarefree` is exact in characteristic `p`.** A polynomial in `x^p` has derivative zero, and
over a finite field it is a `p`-th power, because the field is perfect. `gcd(f, 0) = f` then
reports it as not squarefree, which is right. A nonzero constant is squarefree. The zero
polynomial is not, where Sage answers `True`. The multivariate `squarefree_part` and
`squarefree_decomposition` are [above](#gcd-content-and-squarefree-decomposition).

Sage 10.10 computed the reference values in `tests/fixtures/poly/2351-modular.txt`
(`tools/reference/2351-modular.sage`) over GF(2), GF(13), Goldilocks, BN254's scalar field,
GF(2^8) and GF(13^4).

## Factoring Multivariate Polynomials
`MultivariatePolynomial::factorize` returns the irreducible factors of a polynomial in any number
of variables over a finite field, with multiplicities, as a `MultivariateFactorization`: a unit
and a list of factors, each scaled so its lexicographic leading coefficient is one.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp13, FactorizeBudget, FiniteField, MultivariatePolynomial};

let mut rng = StdRng::seed_from_u64(0);
let parse = |s| MultivariatePolynomial::<3, Zp13>::parse(s, ["x", "y", "z"]).unwrap();

// 3 * (x*y + z)^2 * (x^2 + y^2 + z^2) * (x + y + z)
let (repeated, quadric, plane) = (parse("x*y + z"), parse("x^2 + y^2 + z^2"), parse("x + y + z"));
let f = (&(&repeated * &repeated) * &(&quadric * &plane)).scale(&Zp13::new(3));

let factorization = f.factorize(&mut rng).unwrap();
assert_eq!(factorization.unit(), Zp13::new(3));
assert_eq!(factorization.expand(), f);

let mut factors = factorization.into_factors();
factors.sort_by_key(|(factor, multiplicity)| (*multiplicity, factor.degree()));
assert_eq!(factors, vec![(plane, 1), (quadric, 1), (repeated, 2)]);

// The two searches whose length depends on the input run under a budget.
let budget = FactorizeBudget::default().with_recombinations(1_000);
assert!(f.factorize_with_budget(&budget, &mut rng).is_ok());
```

There are two routes, which return the same factors. This is the one kept as the reference,
`FactorizeRoute::UnivariateImage`; the default is described
[below](#the-route-through-a-bivariate-image) by what it does differently. The squarefree
decomposition comes first, so every characteristic is handled, including the one that divides a
multiplicity. A squarefree part is then split by a main variable `x` into the
factors with a nonzero derivative in `x` and the rest, which go to another main variable: `x^3 + y`
over GF(3) is factored with `y` as the main variable. The first part is separable in `x`, so at a
good point `a` for the other variables (the leading coefficient survives and the image
`g(x, a)` is squarefree) the univariate image is factored with `factorize` and its factors are
lifted by Hensel's lemma to power series in the other variables around `a`, graded by total
degree. A true factor is the product of a subset of the lifted factors, cut off at the total
degree of `g`, so subsets are tried in order of size and a candidate is accepted only when it
divides exactly. A subset that divides and has no dividing proper subset is irreducible, and so is
what remains once every size up to half of it has been tried. Three good points are factored: the
one with the fewest factors is lifted, and the degrees at all three rule out subsets before they
are built.

The limits:

- **Small fields** have their own route, [below](#small-fields-and-absolute-irreducibility).
- **Recombination is exponential in the worst case.** A polynomial with few factors whose
  univariate images have many, such as `x^4 - 2*(2*y + 1)*x^2 + 1`, which is irreducible while
  every image of it splits, costs one candidate per subset. The search stops with
  `RecombinationBudgetExceeded` after `FactorizeBudget::DEFAULT_RECOMBINATIONS` (100 000)
  candidates. With three or more variables the default route,
  [below](#the-route-through-a-bivariate-image), runs that search on a bivariate image.
- **The lifting is dense.** With more than two variables the lift runs in all the other variables
  together, to the total degree of the polynomial in them, and a nonzero evaluation point fills a
  sparse polynomial in. There is no sparse lifting.
- **The squarefree decomposition can cost more than the factoring**, because it takes
  multivariate GCDs. The default route skips it where an image shows there is no repeated factor.
- The rng drives the univariate factorizations and the random evaluation points, and the factors
  come back in no specified order.

The results are checked against Singular 4.4.1's `factorize`, directly and through SageMath 10.10,
over GF(2), GF(3), GF(7), GF(32003), GF(13^4) and GF(2^8). Neither tool factors multivariate
polynomials over a prime field above 2^29, so over Goldilocks and BN254 `Fr` the reference cases
are products of factors that Sage certifies irreducible through a univariate image
(`tools/reference/2352-multivariate-factor.py`).

### The route through a bivariate image
`FactorizeBudget::with_route` chooses between two routes that return the same factors.
`FactorizeRoute::UnivariateImage` is the one described above, and is kept as the reference.
`FactorizeRoute::BivariateImage`, the default, differs in three places:

- **No squarefree decomposition where an image shows there is nothing to decompose.** If an image
  of the polynomial in a variable `x`, at one of a few points, keeps its degree and is squarefree,
  then the factors `x` occurs in are distinct, of multiplicity one and separable in `x`. They are
  the factors of the primitive part in `x`, and the content in `x` is factored the same way in
  fewer variables.
- **Multiplicities from a lift, where there are repeated factors.** A polynomial with a repeated
  factor in every variable has no such image. At a point that keeps its degree in `x`, the image
  is `c * ∏ u_k^(e_k)`. For each multiplicity `e` that occurs, the product of the `u_k^e` is
  lifted as it is, one factor per distinct multiplicity: coprime factors are all the lift needs.
  A lifted factor that divides the polynomial and is the `e`-th power of a polynomial `H` gives
  `H`, which has a squarefree image and is factored as above, and every factor of `H` has
  multiplicity `e`. The root is taken grade by grade, after `pth_root` has taken the powers of
  the characteristic out of `e`. That replaces the multivariate GCDs of the squarefree
  decomposition, which is still what a polynomial falls back to when a lifted factor fails
  either test in every variable: at a point where factors of different multiplicities share a
  root, which a small field may not avoid
  ([`2412-multiplicities-from-one-lift.md`](../research/2412-multiplicities-from-one-lift.md)).
- **The subset search runs on a bivariate image.** With three or more variables, the image in `x`
  and one other variable is factored first, by the lifting and subset search above. Each of its
  factors is the image of a product of true factors, so the univariate factors are multiplied
  together by bivariate factor before they are lifted, and the subsets of the lifted groups are
  searched. The bivariate image of an irreducible polynomial is irreducible at most points, so
  there is usually one group per true factor and nothing to search. Where an image has more
  factors than the polynomial, as that of `x^2 - y^4 - (z^3 - z)*y` over GF(3) does at every `z`,
  the search over the groups is what keeps the answer exact.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{fields::Zp32003, FactorizeBudget, FactorizeRoute, MultivariatePolynomial};

let mut rng = StdRng::seed_from_u64(0);
let parse = |s| MultivariatePolynomial::<3, Zp32003>::parse(s, ["x", "y", "z"]).unwrap();

// x^4 - 2*(2*h + 1)*x^2 + 1 at h = y + z and at h = y*z + 2. Each is irreducible, and every
// univariate image of each has two factors or four.
let first = parse("x^4 - 4*x^2*y - 4*x^2*z - 2*x^2 + 1");
let second = parse("x^4 - 4*x^2*y*z - 10*x^2 + 1");
let f = &first * &second;

let univariate = FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage);
let bivariate = FactorizeBudget::default().with_route(FactorizeRoute::BivariateImage);
let reference = f.factorize_with_budget(&univariate, &mut rng).unwrap();
let grouped = f.factorize_with_budget(&bivariate, &mut rng).unwrap();
assert_eq!(grouped.factors().len(), 2);
assert!(grouped.factors().iter().all(|factor| reference.factors().contains(factor)));
```

Both subset searches test a candidate before they divide by it: the truncated product of a
subset and what is left of the polynomial are evaluated at one random point, and the subset is
divided only if its image divides. A candidate that fails the test cannot divide, so the factors
are the same; `FactorizeBudget::with_trial_filter(false)` is the search that divides by every
candidate, kept as the reference. A filtered candidate still counts against
`FactorizeBudget::with_recombinations` (`docs/research/2411-trial-division-filter.md`).

Both routes lift at a sparse evaluation point where there is one. The polynomial is translated
so the point is the origin, which fills it in along every coordinate of the point that is not
zero, and the lift then carries every monomial up to the total degree in those coordinates. So
after the origin, points are tried that are nonzero only at the variables one term of the
leading coefficient and one term of the constant coefficient in the main variable need, then
with one more nonzero coordinate, and so on; the good point with the fewest is the one lifted
at; and the main variable is the one whose first good point is the sparsest. The factors are the
same. `FactorizeBudget::with_sparse_points(false)` is the origin and then points with every
coordinate random, kept as the reference
([`2409-sparse-evaluation-points.md`](../research/2409-sparse-evaluation-points.md)).

Where even the sparsest good point has a nonzero coordinate, the default route does not lift
densely at all: it lifts sparsely. At a point with every coordinate random, it factors the
image in `x` and one other variable, then adds the other variables one at a time. The factors so
far give each coefficient the monomials it may have, and the coefficients with one more variable
are solved for from factored bivariate images at the powers of a random point, a transposed
Vandermonde system each (Zippel's sparse interpolation). Each image is scaled to agree with the
factor it extends, so the leading coefficients need not be known. Every stage is multiplied back
before the next; a stage that fails at three random points hands the polynomial to the dense
lift, as before, so the factors are the same. It needs a field of at least 4,096 elements.
`FactorizeBudget::with_sparse_lifting(false)` is the dense lift alone, kept as the reference
([`2409-sparse-lifting.md`](../research/2409-sparse-lifting.md)).

Every answer is verified before it is returned: the unit times the factors, each to its
multiplicity, is the polynomial, or the call is `MultivariateFactorizeError::VerificationFailed`.
On a product of many factors the time was in the exact divisions of the factor search and not
in the lift ([`2410-lift-cost.md`](../research/2410-lift-cost.md)). With the trial filter on,
which is the default, the search does not divide: it takes a subset on its image at the filter
point, and multiplies the factors back at the end, dividing at every candidate only if that
product is not the polynomial
([`2445-division-free-search.md`](../research/2445-division-free-search.md)).

The search on a bivariate image, and on a polynomial in two variables, is by subsets only while
that is short: after as many candidates as there are subsets of one and of two lifted factors,
the lifted factors are grouped by linear algebra, the kernel of a matrix of coefficients of
their logarithmic derivatives, in time polynomial in their number. The grouping is used only
where it is verified, it takes nothing from `FactorizeBudget::with_recombinations`, and where it
gives no answer, which a small characteristic can cause, the subsets are searched to the end.
An irreducible polynomial of degree 32 whose image splits into 32 linear factors takes about
55 ms over GF(32003), where it was refused. `FactorizeBudget::with_linear_recombination(false)` is the subset search
alone, kept as the reference
([`2411-linear-recombination.md`](../research/2411-linear-recombination.md)).

What none of this changes: the dense lift, where it runs, is still linear, and the search over
the groups of the multivariate lift is still by subsets. The first measurements are in
[`docs/research/2371-bivariate-image-route.md`](../research/2371-bivariate-image-route.md).

The two routes are compared on every polynomial the unit tests factor, and on 104 polynomials in
three and four variables over GF(2), GF(3), GF(7), GF(32003), Goldilocks, BN254 `Fr`, GF(13^4) and
GF(2^8), where both agree with Singular 4.4.1's `factorize` through SageMath 10.10
(`tools/reference/2371-bivariate-image.py`; over the two large primes the factors are certified
as in #2352).

### Small fields and absolute irreducibility
The good points are the complement of a hypersurface, and a small field can lie inside it: over
GF(2), `(x + y)*(x + y + 1)*(x*y + 1)` loses its leading coefficient at zero and has a repeated
root at one, in either variable. When the coefficient field `GF(q)` has no good point for any main
variable, `factorize` factors the polynomial over `GF(q^k)` for `k = 2, 3, ...`, the first that has
one. The Frobenius map `c ↦ c^q` on coefficients permutes the factors found there, and the product
of each orbit is an irreducible factor over `GF(q)`. Of the 1023 nonzero polynomials in two
variables of total degree at most 3 over GF(2), 55 take this route.

```rust
use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{Zp13, Zp2},
    FactorizeBudget, MultivariateFactorizeError, MultivariatePolynomial,
};

let mut rng = StdRng::seed_from_u64(0);
let parse = |s| MultivariatePolynomial::<2, Zp2>::parse(s, ["x", "y"]).unwrap();

// GF(2) has no usable evaluation point for this product, and GF(4) has.
let small = &(&parse("x + y") * &parse("x + y + 1")) * &parse("x*y + 1");
let factorization = small.factorize(&mut rng).unwrap();
assert_eq!(factorization.factors().len(), 3);
assert_eq!(factorization.expand(), small);

// Kept inside GF(2), the factorization is refused, and the refusal says every point was tried.
let inside = FactorizeBudget::default().with_extension_degree(1);
assert!(matches!(
    small.factorize_with_budget(&inside, &mut rng),
    Err(MultivariateFactorizeError::FieldTooSmall { exhaustive: true, .. })
));

// x^2 + x*y + y^2 is irreducible over GF(2) and splits over GF(4), so it is not absolutely
// irreducible. x^2 + x*y + y^2 + x stays irreducible over every extension.
assert_eq!(parse("x^2 + x*y + y^2").is_absolutely_irreducible(&mut rng), Ok(false));
assert_eq!(parse("x^2 + x*y + y^2 + x").is_absolutely_irreducible(&mut rng), Ok(true));

// Over GF(13), 2 is not a square: x^2 - 2*y^2 is irreducible and splits over GF(13^2).
let parse = |s| MultivariatePolynomial::<2, Zp13>::parse(s, ["x", "y"]).unwrap();
assert_eq!(parse("x^2 - 2*y^2").is_absolutely_irreducible(&mut rng), Ok(false));
assert_eq!(parse("x^2 + y^2 + 1").is_absolutely_irreducible(&mut rng), Ok(true));
```

`is_absolutely_irreducible` says whether a polynomial is irreducible over the algebraic closure of
its coefficient field. Zero, a constant and a polynomial that is reducible over `GF(q)` are not. A
polynomial irreducible over `GF(q)` is the product of `r` conjugate polynomials that are
irreducible over the closure, so `r` divides its total degree and its degree in each variable, and
it has `gcd(r, k)` factors over `GF(q^k)`. `r` also divides the degree of every irreducible factor
over `GF(q)` of a squarefree univariate image at a point of `GF(q)`, because the Frobenius map
fixes the point and permutes the conjugates. Up to four such images per main variable are factored
first (#2400). When all those degrees have no common prime factor the answer is yes with no
further work: `x^17 + y^17 + 1` over GF(13) is answered this way, since `x^17 + c` has a root in
GF(13). Otherwise, for each prime `l` that divides them all, the polynomial is factored over
`GF(q^k)` for the least multiple `k` of `l` that has a good point, and it is absolutely
irreducible when each of those factorizations has one factor.

- **The extension is private to the factorization.** It is `GF(q)[t]/(m)` for the least monic
  irreducible `m` of degree `k` (`first_irreducible`), built at run time for any coefficient field,
  and no element of it is returned. A field type chosen at run time is not part of the public API.
- **The degree is at most `FactorizeBudget::MAX_EXTENSION_DEGREE` (32)**, and
  `FactorizeBudget::with_extension_degree` lowers it; 0 or 1 keeps the factorization inside the
  coefficient field. `factorize` reports `FieldTooSmall` when no extension up to the limit has a
  good point, which with the default budget takes a polynomial of high degree over a small field.
  `is_absolutely_irreducible` reports `ExtensionDegreeExceeded` when a prime that the images
  leave standing is above the limit: a norm from `GF(q^37)`, or `x^3 - 2*y^3` over GF(7) with the
  limit lowered to 2.
- **An element of the extension is 8 elements of the coefficient field for `k` up to 8, and 32
  above**, and its product is schoolbook. Two sizes and not one per degree, because each is
  another compiled copy of the lifting for every field and variable count a caller factors at.
- **Over a 256-bit field the images do the work.** On the 18 BN254 `Fr` reference cases an
  absolutely irreducible polynomial is answered in about 1 ms where the extension took 6 to
  20 ms, and a norm, which still needs the extension, in 12 to 67 ms as before
  ([`2400-factorize-extension.md`](../research/2400-factorize-extension.md)).

The 55 polynomials above are checked for irreducible factors by trial division, as is every
polynomial of total degree at most 4 in two variables over GF(2) in the optimized tests. Singular
4.4.1's `factorize`, through SageMath 10.10, agrees on 478 polynomials over GF(2), GF(3), GF(4),
GF(5), GF(7), GF(9), GF(32003), GF(2^8) and GF(13^4) with no refusal; 41 of them, over GF(2),
GF(3), GF(4) and GF(5), are refused when the factorization is kept inside the coefficient field
(45 before the lift of powers, which needs no squarefree image and answers four of them there).
`is_absolutely_irreducible` agrees with Sage on 258 polynomials, 96 of them absolutely
irreducible, over the same fields but GF(5) and over Goldilocks and BN254 `Fr`. Over those two
Sage does not factor, and the cases are norms from an extension of degree two or three and
polynomials `v^n - g` with `g` not an `n`-th power (`tools/reference/2370-small-fields.py`). The
literal cases of the unit tests are Singular's own output (`tools/reference/2370-small-fields.sing`).


## Multilinear polynomials and sumcheck

`DenseMultilinearExtension<F>` holds a polynomial of degree at most one in each of `n` variables
as its `2^n` values on the Boolean hypercube `{0, 1}^n`. That table is the representation the
multilinear proof systems (HyperPlonk, Spartan, Jolt, Binius) work in, and a sparse
`MultivariatePolynomial` of `2^20` terms is no substitute for it. Entry `b` is the value at the
point whose `x_i` is bit `i` of `b`, so `x_0` is the least significant bit: `ark-poly`'s
convention, and a table moves between the two crates unchanged.

| Operation | Cost |
|---|---|
| `evaluate(point)` | `2^n - 1` multiplications, folding one variable at a time |
| `fix_first_variable(r)`, `fix_variables(rs)` | `2^{n-1}` multiplications per variable, in place |
| `eq_table(r)` | one multiplication per entry; `f(r) = sum_b f(b) eq(r, b)` |
| `from_multivariate`, `to_multivariate` | zeta and Möbius transforms, `n 2^{n-1}` additions |

`from_multivariate` accepts any polynomial and returns the multilinear one that agrees with it on
the hypercube: `x_i^e` with `e >= 1` becomes `x_i`.

The sumcheck functions are the prover's algebra over a product `f_1 ... f_d`, with no transcript
and no proof object. `sumcheck_round` returns the round polynomial over `x_0` in coefficient form,
because the points `0, 1, ..., d` are not distinct in characteristic at most `d`;
`sumcheck_fold` fixes `x_0` to the verifier's challenge in every factor.

```rust
use zeebra::{
    fields::KoalaBear, hypercube_product_sum, sumcheck_fold, sumcheck_round,
    DenseMultilinearExtension, FiniteField, Polynomial,
};

let table = |values: [u64; 4]| {
    DenseMultilinearExtension::from_evaluations(values.map(KoalaBear::new).to_vec()).unwrap()
};
let mut factors = vec![table([1, 2, 3, 4]), table([5, 6, 7, 8])];
let original = factors.clone();

let mut claim = hypercube_product_sum(&factors);
let mut challenges = Vec::new();
for r in [KoalaBear::new(11), KoalaBear::new(13)] {
    let s = sumcheck_round(&factors);
    assert_eq!(s.eval(&KoalaBear::new(0)) + s.eval(&KoalaBear::new(1)), claim);
    claim = s.eval(&r);
    sumcheck_fold(&mut factors, r);
    challenges.push(r);
}
// The last claim is the product evaluated at the challenges.
assert_eq!(claim, original[0].evaluate(&challenges) * original[1].evaluate(&challenges));
```

### Comparing dense multilinear operations (#1370)

Run `cargo test --locked --example poly_vs_arkworks` for the differential checks.
For the pending pinned comparison, build with
`cargo build --locked --release --example poly_vs_arkworks` and run
`target/release/examples/poly_vs_arkworks mle min=10 max=20` under the
[benchmarking protocol](benchmarking.md). The default run without `mle` is unchanged.

Each size is a table of `2^k` entries, stepping by two variables. The fields are BN254 Fr
and BabyBear (both ark-ff Fp64 and SmallFp). Each row checks the same seeded input across
libraries before timing. The median round ratio divides Zeebra time by reference time.
A value at or below one meets the target for that row.

| Row | Work and reference |
|---|---|
| `mle_eval` | Evaluate at a full point with ark-poly's dense extension |
| `mle_fix` | Fix the first ⌈k/2⌉ variables with ark-poly's `fix_variables` |
| `mle_fold` | Fix the first variable of two factors with the same challenge using `fix_variables` |
| `mle_eq` | Build all equality weights by successive table doubling over ark-ff |
| `mle_product_sum` | Sum pairwise products of two evaluation tables over ark-ff |
| `mle_round` | Sum products of two affine lines per Boolean suffix in ark-ff, checking all three coefficients |

The last three rows use explicit reference arithmetic in the example. Both arms start with
immutable inputs, so fixing and folding include Zeebra's copy and ark-poly's internal copies.
Input generation and conversion between field representations are outside the timers.

## Permutation Polynomials
An arithmetization-friendly hash is built from a **power permutation**: Poseidon's S-box is
`x -> x^d`, and that map is a bijection of GF(q) exactly when `gcd(d, q - 1) = 1` — it fixes zero,
and on the multiplicative group, which is cyclic of order `q - 1`, raising to the `d`th power is
injective precisely when `d` is invertible modulo the group order. That inverse is the exponent of
the **compositional inverse**, since `(x^d)^e = x^{de} = x` when `de = 1 (mod q - 1)`. The test, the
enumeration of admissible exponents, and the inverse map are therefore all one piece of arithmetic
modulo `q - 1`.

```rust
use zeebra::{
    fields::{BabyBear, KoalaBear},
    inverse_exponent, is_permutation_exponent, permutation_exponents, FiniteField, KnownOrder,
    PowerPermutation,
};

// KoalaBear, the field the 2026 Poseidon challenges use: p - 1 = 2^24 * 127, which 3 does not
// divide, so the challenge's `alpha = 3` is admissible.
let q = KoalaBear::order_u128().unwrap();
assert!(is_permutation_exponent(3, q));
assert_eq!(inverse_exponent(3, q), Some(1420470955));

// The S-box, and the map an attacker inverts.
let sbox = PowerPermutation::<KoalaBear>::new(3).unwrap();
let x = KoalaBear::new(12345);
assert_eq!(sbox.invert(&sbox.apply(&x)), x);
assert_eq!(sbox.inverse().apply(&x), sbox.invert(&x));

// BabyBear factors differently -- p - 1 = 2^27 * 3 * 5 -- so the cube map is not a permutation
// there, and the smallest S-box exponent above the identity is 7.
let q = BabyBear::order_u128().unwrap();
assert!(!is_permutation_exponent(3, q));
assert_eq!(permutation_exponents(q).find(|&d| d > 1), Some(7));
```

`permutation_exponents` is lazy and yields one representative per distinct map — the admissible
residues in `1..=q-2` — which over a 31-bit field is around `2^31` items, so a caller after the
small exponents an S-box would use should stop early rather than collect.

Exponents are `u128` because `FiniteField::pow` takes a `u128` exponent, so a power map over a
field whose order exceeds that is not expressible in the first place. `PowerPermutation::new`
panics for such a field, and the 254- and 255-bit prime fields are out of reach here.

Deciding whether an *arbitrary* polynomial permutes GF(q) is a much larger subject — Hermite's
criterion, and families such as the Dickson polynomials — and none of it is implemented.
`is_permutation_polynomial` accordingly returns `Option<bool>` and answers only for the shapes whose
answer is immediate: a monomial `c x^d` with `c != 0`, which permutes iff `x^d` does, and an affine
`a x + b`, which permutes every field when `a != 0`. Anything else is `None`, and that is "not
decided here" rather than "not a permutation":

```rust
use zeebra::{fields::Zp7, is_permutation_polynomial, FiniteField, UnivariatePolynomial};

let monomial = |d: usize, c: u64| {
    let mut coefficients = vec![Zp7::new(0); d + 1];
    coefficients[d] = Zp7::new(c);
    UnivariatePolynomial::<Zp7>::new(&coefficients)
};

// gcd(5, 6) = 1, and the leading coefficient only composes a bijection with a bijection.
assert_eq!(is_permutation_polynomial(&monomial(5, 3)), Some(true));
// gcd(3, 6) = 3.
assert_eq!(is_permutation_polynomial(&monomial(3, 1)), Some(false));

// x^3 + x happens to permute GF(7), but establishing that is not in scope.
let f = UnivariatePolynomial::<Zp7>::new(&[Zp7::new(0), Zp7::new(1), Zp7::new(0), Zp7::new(1)]);
assert_eq!(is_permutation_polynomial(&f), None);
```

A cipher's S-box exponent is part of its specification: a different exponent is a different
cryptographic problem, not a variation on the same one. What these utilities are for is a sweep that varies `alpha` deliberately and measures what the
solving degree does.

### Intermediate-size diagnostics

The opt-in `research-work` feature exports `gcd_profile::measure(|| computation)`.
It returns the unchanged answer and a `GcdProfile` whose maxima cover all recursive
calls in that synchronous scope. Normal builds compile out its hooks. Nested
scopes panic, and unwinding resets the thread-local scope.

`prs_entries` observes the initial primitive operands and each subsequent normalized/scaled
entry. `raw_remainders` observes completed pseudo-remainders before content extraction or
exact scaling, including constant remainders where the solver returns immediately.
It does not observe every multiplication temporary inside pseudo-division.
Brown's `brown_images` records accepted scaled images, including images later
discarded when a lower GCD degree is discovered; `brown_interpolants` records
the complete interpolated candidate before primitive-part cleanup. Rejected image
attempts and interpolation construction temporaries are excluded. Brown's PRS
columns therefore describe cleanup/fallback, not image sizes.

Every phase reports its largest polynomial term count and coefficient total degree:
remove the current main variable's exponent from each monomial, sum remaining
exponents in `u64`, and take the maximum. This is neither coefficient bit length
nor simultaneous memory. The two maxima need not occur in the same entry;
`observations=0` distinguishes an unobserved phase from an observed zero polynomial
(whose reported degree is zero). `gcd_calls` and `max_recursion_depth` count recursive
`gcd_by`/Brown `try_gcd_by` entry points (including content recursion), excluding
Brown's private evaluation recursion and univariate Euclid internals.
`content_calls` includes both PRS and Brown content entry points. Fallbacks are
reported separately. The subresultant-derived degree envelope also applies to primitive entries,
which divide the corresponding subresultants. Local bound checks cover initial
inputs and every materialized scaled/primitive next entry of both PRS routes;
raw remainders have no such claim. The `subresultant_*` statistics are named for
the determinant theorem supplying the bound and include checks on primitive
entries as well; they are not counters exclusive to `GcdRoute::SubresultantPrs`.

With `--features research-work`, the ordinary `gcd_routes` sweep prints phase-size
tables from its pre-timing correctness passes. For expensive shapes, isolate a
single route instead:

```sh
cargo build --release --features research-work --example gcd_routes
timeout 10s target/release/examples/gcd_routes --case koalabear 4 4 primitive on
```

Use the actual `$CARGO_TARGET_DIR/release/examples/gcd_routes` path when configuring
an external target directory. `--case FIELD ARITY SHAPE ROUTE MODE` accepts fields
`koalabear|goldilocks|bn254`, arities `2|3|4`, shape indices `0..6`, routes
`primitive|subresultant|brown`, and modes `off|on`. `off` also works without the
feature. Each JSON response retains deterministic input text/digest, full normalized
GCD or typed refusal text, scoped function duration, process RSS and optional
profile. Its input SHA-256 binds characteristic limbs, arity and both canonical
Display polynomials. It is a study identity, not the external corpus digest.
The legacy full sweep still excludes the known over-budget four-variable
shape; per-child external limits protect the single-case campaign instead.
