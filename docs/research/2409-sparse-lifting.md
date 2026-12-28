# Sparse lifting from bivariate images, where the dense lift fills the polynomial in (#2409)

**Verdict:** adopted. Where the translation to the sparsest good point fills the polynomial in, `MultivariatePolynomial::factorize` now finds the factors by Zippel's sparse interpolation from factored bivariate images, and falls back to the dense lift if a guess fails. On six random sparse products in six to eight variables, where the dense lift was 73 to 96% of the time and up to 8 s, the whole factorization is 6 to 770 times faster in all 18 cells. Every shape below the gate takes the same path as before. `FactorizeBudget::with_sparse_lifting(false)` keeps the dense lift as the reference.

**Status:** laptop stage, 2026-12-28. Closes #2409: the cheaper first step was #2440
(`2409-sparse-evaluation-points.md`), and this is the sparse lifting it left open.
**Measured at:** `bdcc35d30a5121f5055a5337e52b28922a04e2cb` (tag `measured/2409-sparse-lifting`;
the branch may be rebased or squashed after the read), 2026-12-28 UTC, both arms from the one
binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release`
(`[profile.release]`: thin LTO, 16 codegen units) on both sides of every ratio. Unpinned, with
another session building on the machine: the load average was 3.0 when the run began and 2.4
when it ended. **Development figures.** Each cell is the median of three reads; read nothing
from a ratio between 0.8 and 1.25.

## 1. A shape on which the dense lift is still the cost

#2440 left every shape of `lift_timings` at 0.5 to 7 ms. #2409 asked for a larger shape on
which the lift at the sparsest good point is still the cost, and named `no-constant-5` as the
kind to grow: none of its main variables has a good point with a coordinate at zero. Growing
it by hand (more variables, higher degree) did not keep that property for long. A good point
can be sparse whenever one term of the constant coefficient and one of the leading coefficient
need few variables. Products of random sparse factors kept it: three factors of degree three or
four in `x`, each with four to five further terms that are products of one to four of the other
variables to the first or second power, and no constant. Six such products are the
`WIDE_SHAPES` of `sparse_lift_timings` in `tests/multivariate_factorize_small_fields.rs`.

A temporary instrument, not committed, timed the stages of `factor_separable` on the dense
route over GF(32003), in milliseconds: the stages of one read, and the lift's share of the median
whole factorization of the same run:

| shape | variables | terms | nonzero coordinates of the point | terms after translation | lifted terms | lift | subset search | lift, share |
|---|---|---|---|---|---|---|---|---|
| `random-6a` | 6 | 215 | 3 of 5 | 5,569 | 7,241 | 75 | 11 | 91% |
| `random-6b` | 6 | 210 | 3 of 5 | 8,060 | 15,710 | 227 | 24 | 90% |
| `random-7a` | 7 | 293 | 4 of 6 | 15,467 | 17,855 | 583 | 24 | 96% |
| `random-7b` | 7 | 216 | 4 of 6 | 18,801 | 153,451 | 2,691 | 984 | 73% |
| `random-8a` | 8 | 216 | 5 of 7 | 3,368 | 133,713 | 1,537 | 191 | 93% |
| `random-8b` | 8 | 216 | 4 of 7 | 1,543 | 1,571 | 25 | 4 | 80% |

The finding of the point, the translation and the bivariate grouping together took under 2.5 ms
on every row. The other two fields have the same shares, within a few points. Over BN254 `Fr`
the lift of `random-7b` took 8.7 s. On `random-8a` the polynomial that is lifted is the
36-term product of two of the factors, after the content in the main variable has been split
off. The lifted factors carry every monomial up to the total degree in the coordinates that are
not zero, which is the 1,600 to 150,000 terms of the sixth column; the subset search multiplies
those series, which is why it grows too.

A `sample` profile of the dense route on `random-7b` agrees. In a 3 s window, 1,341 samples
were under `Lift::to_grade` and 799 under `Lift::recombine`, almost all of them in sparse
multiplication (`multiply_by`, `merge_terms`) and in hash-map lookups and inserts.

On the eight `lift_timings` shapes the sparsest good point gives 99 to 576 terms after
translation, and the lift takes 0.1 to 3.2 ms.

## 2. What was built

`src/poly/multivariate/factorize/sparse.rs`, behind `FactorizeBudget::with_sparse_lifting`.

1. **A point with every coordinate random** `alpha`, at which the image of `g` in `x` keeps
   its degree and is squarefree. A sparse point would not do: a coordinate at zero drops the
   terms of the skeleton below that vary in it.
2. **The bivariate image** `g(x, y_1, alpha)` in `x` and the other variable of highest degree is
   factored by the existing route, the lift in `y_1` and `bivariate::grouped_images`. If it is
   irreducible, so is `g`.
3. **One variable at a time.** Let the factors `h_i(x, y_1, ..., y_k)` of
   `g(x, y_1, ..., y_k, alpha)` be known. The coefficient of `x^a * y_{k+1}^b` in a factor with
   `y_{k+1}` added is assumed to have its monomials in `y_1, ..., y_k` among those of the
   coefficient of `x^a` in `h_i`: a monomial is missing only if its coefficients cancel at
   `alpha_{k+1}`. With `T` the most monomials of any such coefficient, the images
   `g(x, theta^j, y_{k+1}, alpha)` for `j = 1, ..., T` at a random `theta` are factored in two
   variables, by lifting the images of the `h_i` in `y_{k+1}`. Each coefficient is then the
   solution of a transposed Vandermonde system in the values of its monomials at `theta`,
   solved in quadratic time.
4. **No leading coefficients are needed.** A bivariate factor is fixed only up to a constant.
   The factor with `y_{k+1}` added is the one whose value at `alpha_{k+1}` is `h_i`, so each
   image is scaled to agree with the known `h_i` at `theta^j`. That is what Wang's
   leading-coefficient correction does in a sparse Hensel lift (Monagan and Tuncer), and here a
   comparison does it.
5. **Verified at every stage.** The product of the new factors must be
   `g(x, y_1, ..., y_{k+1}, alpha)` over the leading coefficient of `g` at `alpha`. A stage that
   fails is tried at another `theta`, three times in all. A bad image (one that loses its degree
   or is not squarefree), a lost monomial, or two monomials with one value at `theta` all end
   there. If every try fails the route returns nothing and the dense lift runs as before.
6. **The answer is exact.** At the end the product is `g`, every factor has a positive degree
   in `x`, and there are as many factors as the bivariate image has irreducible factors. A
   factorization of one of them would factor that image further, since `g` is primitive in `x`
   and its leading coefficient does not vanish at `alpha`. So the factors are irreducible, and
   the guess can only cost time.

**When it is tried.** In `factor_separable`, after the sparsest good point is found and the
polynomial translated to it, the sparse route is tried if the translation has at least 1,024
terms and at least four times as many as the polynomial (`sparse::fills_in`). It needs a field
of at least 4,096 elements, so two monomials rarely take one value at a point and a skeleton is
rarely lost, and at least two variables besides `x`. It applies to `FactorizeRoute::BivariateImage`
alone. Over an extension that a small field is factored through, it applies when the extension
is large enough.

The gate exists because an earlier form of the change tried the sparse route wherever the point
had a nonzero coordinate. That made the small shapes slower: 1.2 to 3.5 times on 16 of the 24
`lift_timings` cells, because the sparse route's own point, univariate factorization and
bivariate image cost 1 to 5 ms where the dense lift at a sparse point cost 0.1 to 3 ms. The
gate puts every `lift_timings` shape on the dense lift (at most 576 terms after translation) and
every shape of §1 on the sparse route (at least 1,543). Where between those the crossover lies
was not measured, and that should be read on the bench host before the gate is tuned.

## 3. The figures

Milliseconds for the whole factorization on the default route, from `sparse_lift_timings`:

```text
cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
    --test-threads 1 sparse_lift_timings
```

| shape | field | variables | terms | degree | dense lift | sparse lifting | ratio |
|---|---|---|---|---|---|---|---|
| `random-6a` | GF(32003) | 6 | 215 | 19 | 81.77 | 2.17 | 0.027 |
| `random-6b` | GF(32003) | 6 | 210 | 20 | 247.91 | 3.26 | 0.013 |
| `random-7a` | GF(32003) | 7 | 293 | 22 | 596.51 | 4.33 | 0.007 |
| `random-7b` | GF(32003) | 7 | 216 | 23 | 3,608.96 | 4.70 | 0.001 |
| `random-8a` | GF(32003) | 8 | 216 | 22 | 1,591.76 | 3.46 | 0.002 |
| `random-8b` | GF(32003) | 8 | 216 | 24 | 30.77 | 3.53 | 0.115 |
| `random-6a` | Goldilocks | 6 | 215 | 19 | 92.63 | 3.23 | 0.035 |
| `random-6b` | Goldilocks | 6 | 210 | 20 | 266.50 | 4.34 | 0.016 |
| `random-7a` | Goldilocks | 7 | 293 | 22 | 712.33 | 5.35 | 0.008 |
| `random-7b` | Goldilocks | 7 | 216 | 23 | 3,130.51 | 5.53 | 0.002 |
| `random-8a` | Goldilocks | 8 | 216 | 22 | 1,763.16 | 4.31 | 0.002 |
| `random-8b` | Goldilocks | 8 | 216 | 24 | 34.99 | 4.56 | 0.130 |
| `random-6a` | BN254 Fr | 6 | 215 | 19 | 241.02 | 15.43 | 0.064 |
| `random-6b` | BN254 Fr | 6 | 210 | 20 | 794.88 | 15.79 | 0.020 |
| `random-7a` | BN254 Fr | 7 | 293 | 22 | 1,818.42 | 15.28 | 0.008 |
| `random-7b` | BN254 Fr | 7 | 216 | 23 | 8,112.48 | 18.55 | 0.002 |
| `random-8a` | BN254 Fr | 8 | 216 | 22 | 4,641.33 | 12.17 | 0.003 |
| `random-8b` | BN254 Fr | 8 | 216 | 24 | 75.38 | 13.00 | 0.172 |

- **All 18 cells are faster, 6 to 770 times.** The ratio follows the fill-in. It is largest on
  `random-7b` and `random-8a`, whose dense lifts carried 150,000 terms, and smallest on
  `random-8b`, whose dense lift carried 1,600.
- **The sparse route's time hardly depends on the shape.** It is 2 to 6 ms over the two smaller
  fields and 12 to 19 ms over BN254 `Fr`, where the univariate factorization at the extra point
  is most of it, as #2440's note found for the points.
- **The eight `lift_timings` shapes take the same path in both arms**, since none passes the
  gate. Their 24 cells read 0.80 to 1.11, all but one inside the band nothing is read from; that
  one, 0.796, is a GF(32003) cell, and the GF(32003) rows, the first in the process, all read
  below one.

## 4. Checks

- **Both settings on every corpus.** The differential helpers of `tests/multivariate_factorize.rs`
  (`factorize_by_both_routes`) and `tests/multivariate_factorize_small_fields.rs`
  (`check_routes`) now run the default route with and without sparse lifting against the
  reference: the Sage-checked corpora of #2352, #2370 and #2371, the fixed cases and the random
  products, with every count unchanged. Before the gate was added, the sparse route ran on 56 of
  those polynomials, in three and four variables over the fields of 4,096 elements or more, and
  answered on all 56.
- **Wide products.** `test_sparse_lifting_agrees_with_the_dense_lift_on_wide_products` in
  `tests/multivariate_factorize.rs`: products of three random factors `x^d + ...` whose other
  terms each involve two or three of the other variables, in four to six variables over
  GF(32003), Goldilocks and BN254 `Fr`. Both settings give the merged factorizations of the
  planted factors. The six-variable ones pass the gate.
- **Unit tests** in `sparse.rs`, over GF(32003) alone (#2167): the route answers on
  `no-constant-5` and on six random products in seven variables, in which every other factor
  has a variable for its leading coefficient in `x`; and the transposed Vandermonde solve
  recovers its coefficients.
- The timing harnesses of #2371, #2410 and #2412 were run with both settings (§5).

## 5. The other harnesses

`route_timings` (#2371), `power_timings` (#2412) and `lift_cost` (#2410) were run at the same
commit, each with its two columns temporarily set to the default route without and with sparse
lifting (the edit was not committed). No shape of theirs passes the gate, so both columns take
one path.

- `lift_cost`: 27 cells, ratios 0.86 to 1.02, products of 6 to 24 factors up to 13,963 terms
  and 112 ms.
- `route_timings` and `power_timings`: 51 cells, ratios 0.51 to 1.51. Every cell outside the
  band nothing is read from takes under 10 ms: the extremes are `roots-8-3` over Goldilocks at
  0.3 ms, BN254 `Fr` cells of 4 to 10 ms, and `quartic-2`, in two variables, where the route
  cannot apply. Both columns returned the same factors on every shape, which the harness
  asserts.

## 6. Not done

- **Small fields.** Below 4,096 elements the route is not tried. Monomials collide at a random
  point and skeletons are lost too often there. The answer would be to interpolate over an
  extension, as the dense route already moves to one for points.
- **The skeleton is probabilistic.** A lost monomial or a node collision costs a retry and,
  after three, the dense lift. That stays correct and the dense lift costs what it did. The
  failure probability grows with the square of the number of monomials of a coefficient over
  the field order, so over GF(32003) a factor with a few hundred monomials per coefficient will
  usually fall back. No such shape was measured.
- **The gate's crossover** between 576 and 1,543 translated terms was not located (§2), and the
  bench host may place it elsewhere.
- **The subset search after a dense lift** is unchanged. Where the sparse route answers it is
  not needed, since the factors of the bivariate image are the groups and are checked by the
  product.
