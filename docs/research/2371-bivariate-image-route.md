# Multivariate factorization through a bivariate image, and without a squarefree decomposition where an image certifies it (#2371)

**Verdict:** adopted. `FactorizeRoute::BivariateImage` is the default of `MultivariatePolynomial::factorize`: on eleven shapes over three fields it is never slower than the route of #2352 beyond the noise, and on the sparse shapes and the four-variable shape whose images split it is 7 to 90,000 times faster; `FactorizeRoute::UnivariateImage` stays as the reference both are tested against.

**Status:** laptop stage, 2026-12-25. Two of the issue's five costs are addressed, the subset search over multivariate candidates and the squarefree decomposition of an input with no repeated factor. Sparse lifting, quadratic lifting, polynomial-time recombination and repeated factors are open, each with its own issue (§6).
**Measured at:** `5f009eed86cd9d1e44fce1eb0113e95cf2d34926` (tag `measured/2371-routes`; the branch
was rebased after the read), 2026-12-25 UTC, both routes from the one binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release`
(`[profile.release]`: thin LTO, 16 codegen units) on both sides of every ratio. Unpinned, with
another session's builds running on the machine: the load average was 3.8 to 9.4 when the run
began and 5.6 to 7.3 when it ended. **Development figures.** Each cell is the median of three
reads, or a single read where the first took more than two seconds; read no more from a ratio
than its order of magnitude, and nothing from a ratio between 0.8 and 1.25. The pinned read, if
one is wanted, belongs to the bench host.

## 1. What was there

`MultivariatePolynomial::factorize` (#2352, #2370) takes the squarefree decomposition, and for
each squarefree part picks a main variable `x`, evaluates the other variables at a good point,
factors the univariate image, Hensel-lifts every factor in all the other variables together to
the total degree, and searches the subsets of the lifted factors for the ones whose truncated
product divides. #2371 lists five costs of that. This note measures two of them and what replacing
them does.

## 2. What was built

`FactorizeRoute::BivariateImage`, chosen with `FactorizeBudget::with_route`. It differs from the
reference route in two places and shares everything else with it: the choice of main variable,
the evaluation points, the lift, the subset search, the route through an extension for small
fields, and the final exact division of every factor out of the input.

1. **No squarefree decomposition where an image shows there is nothing to decompose**
   (`factor_certified` in `src/poly/multivariate/factorize.rs`). For each variable `x`, up to four
   points are tried. If at one of them the image of `f` in `x` keeps its degree and is squarefree,
   then every factor of `f` that `x` occurs in has multiplicity one and a nonzero derivative in
   `x`: a repeated factor would repeat in the image, and a factor in `x^p` would have a `p`-th
   power for an image. Those factors are the factors of the primitive part of `f` in `x`, which
   is handed to the lifting as it is, and the content in `x` is treated the same way in fewer
   variables. A polynomial with a repeated factor in every variable has no such image, and it is
   decomposed as before. The test costs an evaluation and a univariate GCD per point.

2. **The subset search on a bivariate image** (`src/poly/multivariate/factorize/bivariate.rs`).
   With three or more variables, and the point translated to the origin, all but one of the
   other variables are set to zero. The factors of the univariate image are lifted in the one
   variable that is left and recombined there, on bivariate candidates. Each bivariate factor is
   the image of a product of true factors, so the univariate factors are multiplied together by
   bivariate factor, and one product per group is lifted in all the variables. The subset search
   over truncated multivariate products then runs over the groups. The bivariate image of an
   irreducible polynomial is irreducible at most points, so there is usually one group per true
   factor and the search has nothing to find. It is not so at every point:
   `x^2 - y^4 - (z^3 - z)*y` over GF(3) is irreducible and its image in `x` and `y` is
   `(x - y^2)*(x + y^2)` at every `z`. The search over the groups is what keeps the answer exact
   there, and a unit test holds that case.

The variable kept in the bivariate image is the one the image has the highest degree in.

What was not built is in §6.

## 3. The shapes

All are built by `route_timings` in `tests/multivariate_factorize_small_fields.rs`, from the
public API, over GF(32003), Goldilocks (`2^64 - 2^32 + 1`) and BN254 `Fr`.

| Shape | What it is |
|---|---|
| `quartic-2` | `x^4 - 2*(2*y + 1)*x^2 + 1`, the issue's shape: irreducible, every image splits. Two variables. |
| `quartic-pair-3` | that quartic at `y + z` times the same at `y + z^2 + 3` |
| `quartic-pair-4` | the quartic at `y + z*w`, times the quartic at `z + y*w + 2`, times `x^2 + y*z + w` |
| `roots-8-3`, `roots-8-4`, `roots-16-3` | the polynomial whose roots in `x` are `± sqrt(c_1) ± ... ± sqrt(c_k)` for three or four radicands `c_i` in the other variables: irreducible of degree 8 or 16, every univariate image a product of factors of degree at most two |
| `sparse-3`, `sparse-4` | three factors of four or five terms each, with constant terms, in three and in four variables |
| `sparse-3-no-constant`, `sparse-4-no-constant` | the same without constant terms, so that the origin is not a good point and the translation fills the polynomial in |
| `repeated-3` | `(x^2*y + z^3 + 1)^2 * (x*z + y^2 + 2)^3 * (x^3 + y + z)` |

## 4. The figures

Milliseconds. *Squarefree* is `squarefree_decomposition` alone, which the reference route begins
with. *Ratio* is the reference route's time over the bivariate-image route's.

| Shape | Field | Variables | Terms | Degree | Factors | Squarefree | Univariate image | Bivariate image | Ratio |
|---|---|---|---|---|---|---|---|---|---|
| `quartic-2` | GF(32003) | 2 | 4 | 4 | 1 | 0.03 | 0.16 | 0.14 | 1.0 |
| `quartic-pair-3` | GF(32003) | 3 | 18 | 8 | 2 | 0.29 | 5.99 | 0.45 | 13 |
| `quartic-pair-4` | GF(32003) | 4 | 58 | 10 | 3 | 3.51 | 48,498 (single read) | 0.54 | 90,000 |
| `roots-8-3` | GF(32003) | 3 | 35 | 8 | 1 | 0.24 | 0.32 | 0.07 | 4.6 |
| `roots-8-4` | GF(32003) | 4 | 103 | 8 | 1 | 2.01 | 4.03 | 2.06 | 2.0 |
| `roots-16-3` | GF(32003) | 3 | 136 | 16 | 1 | 45.57 | 45.49 | 0.47 | 97 |
| `sparse-3` | GF(32003) | 3 | 94 | 15 | 3 | 24,989 (single read) | 24,928 (single read) | 1.44 | 17,000 |
| `sparse-3-no-constant` | GF(32003) | 3 | 48 | 15 | 3 | 24,103 (single read) | 24,046 (single read) | 0.96 | 25,000 |
| `sparse-4` | GF(32003) | 4 | 47 | 10 | 3 | 49.29 | 50.08 | 1.29 | 39 |
| `sparse-4-no-constant` | GF(32003) | 4 | 27 | 10 | 3 | 12.56 | 13.74 | 1.13 | 12 |
| `repeated-3` | GF(32003) | 3 | 176 | 15 | 3 | 241 | 240 | 241 | 1.0 |
| `quartic-2` | Goldilocks | 2 | 4 | 4 | 1 | 0.02 | 0.36 | 0.38 | 0.9 |
| `quartic-pair-3` | Goldilocks | 3 | 18 | 8 | 2 | 0.19 | 4.27 | 0.90 | 4.7 |
| `quartic-pair-4` | Goldilocks | 4 | 58 | 10 | 3 | 2.83 | 26,213 (single read) | 1.34 | 20,000 |
| `roots-8-3` | Goldilocks | 3 | 35 | 8 | 1 | 0.36 | 0.76 | 0.17 | 4.5 |
| `roots-8-4` | Goldilocks | 4 | 103 | 8 | 1 | 2.51 | 10.79 | 2.69 | 4.0 |
| `roots-16-3` | Goldilocks | 3 | 136 | 16 | 1 | 51.46 | 53.70 | 1.56 | 34 |
| `sparse-3` | Goldilocks | 3 | 94 | 15 | 3 | 26,821 (single read) | 26,814 (single read) | 2.04 | 13,000 |
| `sparse-3-no-constant` | Goldilocks | 3 | 48 | 15 | 3 | 25,687 (single read) | 25,649 (single read) | 1.42 | 18,000 |
| `sparse-4` | Goldilocks | 4 | 47 | 10 | 3 | 53.61 | 56.00 | 1.92 | 29 |
| `sparse-4-no-constant` | Goldilocks | 4 | 27 | 10 | 3 | 14.10 | 15.84 | 1.81 | 8.8 |
| `repeated-3` | Goldilocks | 3 | 176 | 15 | 3 | 259 | 259 | 258 | 1.0 |
| `quartic-2` | BN254 Fr | 2 | 4 | 4 | 1 | 0.03 | 3.66 | 3.76 | 1.0 |
| `quartic-pair-3` | BN254 Fr | 3 | 18 | 8 | 2 | 0.34 | 15.17 | 9.65 | 1.6 |
| `quartic-pair-4` | BN254 Fr | 4 | 58 | 10 | 3 | 8.39 | 5,578 (single read) | 11.47 | 490 |
| `roots-8-3` | BN254 Fr | 3 | 35 | 8 | 1 | 0.66 | 2.06 | 1.52 | 1.4 |
| `roots-8-4` | BN254 Fr | 4 | 103 | 8 | 1 | 6.21 | 14.07 | 9.20 | 1.5 |
| `roots-16-3` | BN254 Fr | 3 | 136 | 16 | 1 | 133 | 192 | 7.17 | 27 |
| `sparse-3` | BN254 Fr | 3 | 94 | 15 | 3 | 82,944 (single read) | 93,280 (single read) | 10.43 | 8,900 |
| `sparse-3-no-constant` | BN254 Fr | 3 | 48 | 15 | 3 | 81,489 (single read) | 84,017 (single read) | 8.16 | 10,000 |
| `sparse-4` | BN254 Fr | 4 | 47 | 10 | 3 | 321 | 343 | 7.38 | 46 |
| `sparse-4-no-constant` | BN254 Fr | 4 | 27 | 10 | 3 | 57.84 | 67.53 | 8.87 | 7.6 |
| `repeated-3` | BN254 Fr | 3 | 176 | 15 | 3 | 663 | 666 | 668 | 1.0 |

To reproduce:

```text
cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
    --test-threads 1 route_timings
```

The harness asserts that every read of both routes returned the same factors.

## 5. Reading them

**The squarefree decomposition was the whole cost of the sparse shapes.** On `sparse-3`, 94
terms of total degree 15 with no repeated factor, the decomposition alone is 25 to 27 seconds
over the two smaller fields and 83 seconds over BN254 `Fr`, and the reference route's whole time
is the same figure. Factoring it once the decomposition is skipped takes 1 to 10 milliseconds.
The decomposition takes a GCD of the polynomial with its derivative, by the subresultant
sequence, and that GCD is at its worst when the answer is one. The issue reported this cost for
an input with repeated factors; it is larger, relative to the rest, on an input without them.

**A failed trial division is what the subset search costs.** On `quartic-pair-4` the reference
route took 48 seconds over GF(32003), 26 over Goldilocks and 5.6 over BN254 `Fr`, each a single
read, with six to eight lifted factors. An instrumented build earlier on the branch, not
committed, read 54.95 of 54.95 seconds inside the subset search in one such run: the lift was
under a millisecond. The candidates that do not divide are dense polynomials in three variables
and the exact division runs a long way before it fails. How many there are depends on which
evaluation point the rng draws, which is why the three fields differ by a factor of nine with no
pattern. On a bivariate image the same subsets cost microseconds each, and the groups that come
out of it all divide.

**Nothing changed where nothing was built.** `quartic-2` has two variables, so its subset search
is the same on either route. `repeated-3` has a repeated factor in every variable, so it is
decomposed on either route, and the decomposition is its whole time: 241, 259 and 663 ms of 241,
258 and 668.

**The dense lift did not show.** After the two changes no shape here spends its time in the lift:
`sparse-3-no-constant` and `sparse-4-no-constant`, whose translation fills them in, factor in 1 to
9 ms. That is a statement about these shapes, of total degree 10 to 15, and not about the lift.
The issue's second and third costs are unmeasured, and the first task of whoever takes them up is
a shape on which they dominate.

**No shape is slower.** The largest ratio the other way is `quartic-2` over Goldilocks, 0.36 ms
against 0.38, which is inside the noise. An earlier state of the branch factored the bivariate
image through three evaluation points of its own and was 1.2 to 1.8 times slower than the
reference on the small BN254 shapes, where a univariate factorization is milliseconds. The
bivariate image now reuses the factorization of the univariate image that the point search has
already paid for.

## 6. The default, and what is left

**The default is switched in the same pull request.** The grounds: the equality corpus passes
(below); the route is exact by construction, since both routes end by dividing every factor out
of the input and comparing the remainder with the unit; no shape is slower; and the gains are
three to four orders of magnitude on inputs as ordinary as a product of three sparse factors.
These are laptop figures, and nothing here rests on a difference smaller than a factor of seven.
`FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage)` is the route of #2352
unchanged, and it stays as the reference.

**The equality corpus.** Every polynomial the unit tests of `factorize.rs` factor is factored by
both routes, and the factors, the unit and the kind of refusal are compared: the literal cases,
the 269 reference cases of #2352 over eight fields, the random products over every field of
`for_each_field!`, and the exhaustive sets over GF(2) and GF(3) (every polynomial in two variables
of total degree at most 3 over GF(2), at most 2 over GF(3), and in three variables of degree at
most 2 over GF(2); degree 4 over GF(2) in the optimized tests). The 478 cases of #2370 are
factored by both. A new fixture, `tests/fixtures/poly/2371-bivariate-image.txt`, holds 104
polynomials in three and four variables over GF(2), GF(3), GF(7), GF(32003), Goldilocks, BN254
`Fr`, GF(13^4) and GF(2^8), and both routes agree with Singular 4.4.1's `factorize` through
SageMath 10.10 on all of them (over the two large primes, which neither tool factors over, with
factors certified as in #2352 and the quartics checked modulo 32003).

**What is left of the issue**, each with its own issue:

| Cost | State | Issue |
|---|---|---|
| Recombination over univariate images | done for three or more variables | — |
| Dense lifting | open; no shape here shows it | #2409 |
| Linear lifting | open; no shape here shows it | #2410 |
| Recombination by subsets | open on the bivariate image: `quartic-2` is unchanged, and `RecombinationBudgetExceeded` remains. A filter before each trial division is the small first step | #2411 |
| The squarefree decomposition | done for an input with no repeated factor; open for `repeated-3` | #2412 |
