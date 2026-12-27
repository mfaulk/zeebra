# Lifting a multivariate factorization at a sparse evaluation point (#2409)

**Verdict:** adopted. `MultivariatePolynomial::factorize` tries evaluation points with few nonzero coordinates first, lifts at the sparsest good one, and takes for its main variable the one whose good point is the sparsest. On eight sparse shapes in four to six variables over three fields it is faster on all 24 cells, 1.2 to 8 times. Points with every coordinate random stay as the reference, `FactorizeBudget::with_sparse_points(false)`.

**Status:** laptop stage, 2026-12-26. This is the issue's cheaper first step, and the shapes it asked for. Sparse lifting itself, by interpolation or a sparse Hensel lift, is not built (§6).
**Measured at:** `25f3203538288b4fd9519ca1680da763900940f1` (tag `measured/2409-sparse-points`; the branch was rebased after the read),
2026-12-26 UTC, both arms from the one binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release`
(`[profile.release]`: thin LTO, 16 codegen units) on both sides of every ratio. Unpinned; the
load average was 3.4 when the run began and 1.9 when it ended. **Development figures.** Each cell
is the median of three reads; read nothing from a ratio between 0.8 and 1.25.

## 1. Where the dense lift is the cost

#2371's note found no shape on which the lift dominated. With the squarefree decomposition and
the failed trial divisions gone (#2371, #2411, #2412), it does. A temporary instrument, not
committed, split `factor_separable` into its stages on the shapes of §3 with every coordinate of
the point random, on the tree before the third choice of §2:

| | GF(32003) | Goldilocks | BN254 `Fr` |
|---|---|---|---|
| the lift (`Lift::new`), share of the stages | 59 to 80% | 45 to 75% | 26 to 76% |
| the subset search | 17 to 27% | 20 to 27% | 9 to 17% |

The rest is the points, the translation and the bivariate grouping; over BN254 `Fr` the
univariate factorizations at the points are a large part of it. The share of the lift rises with
the number of variables and the degree: 80% on `no-constant-6-high`.

**Why it is dense.** The point is translated to the origin. A polynomial of 27 to 120 terms
became one of 284 to 2,044 terms on every shape, because every one of them was lifted at a point
with all its coordinates nonzero: none has a good point at the origin in the main variable that
was chosen. The lift then carries every monomial up to the total degree in the other variables.

## 2. What was built

Three choices, all in `src/poly/multivariate/factorize.rs`, all behind
`FactorizeBudget::with_sparse_points`:

1. **The points** (`Points::keeping`). A point that is zero at a variable of every term of the
   leading coefficient in the main variable loses the degree, and one that also loses the
   constant coefficient usually has a repeated root at zero. So the sparse points are nonzero
   at the variables of one term of each, the terms with the fewest. After the origin come those
   variables alone, then with each one more variable, then two more, each set once and up to ten
   sets of a size, and then every coordinate.
2. **The point lifted at** is the good one with the fewest nonzero coordinates, and among those
   the one whose image has the fewest factors. It was the one with the fewest factors.
3. **The main variable** (`separable_variable`) is the one whose first good point is the
   sparsest, among up to twelve points each. It was the first variable with a good point among
   four.

The third is what makes the gain dependable. Two earlier forms had the first two only: with the
nonzero coordinates drawn at random the gain was 8 times on some cells and nothing on others,
by whether a draw found a good point; with the sets enumerated the ratios were between 0.64
and 1.12, because the main variable had been fixed before the sparse points were looked at.

A small field whose points are all tried is not affected, and neither is the choice of points
for a polynomial with repeated factors beyond the first of the three (#2412).

## 3. The shapes

`lift_timings` in `tests/multivariate_factorize_small_fields.rs`, each a product of three
factors:

| shape | factors |
|---|---|
| `constant-4` | `x^3 + y*z*w + 2*w^2 + 1`, `x^2*y + z^3 + w + 3`, `x^3*w + y^2*z + 5` |
| `no-constant-4` | `x^3 + y*z*w + 2*w^2`, `x^2*y + z^3 + w`, `x^3*w + y^2*z + z` |
| `constant-5` | `x^3 + y*z*w + 2*u^2 + 1`, `x^2*y + z^3 + w*u + 3`, `x^3*w + y^2*z + u + 5` |
| `no-constant-5` | `x^3 + y*z*w + 2*u^2`, `x^2*y + z^3 + w*u`, `x^3*w + y^2*z + u` |
| `constant-6` | `x^3 + y*z*w + 2*u^2*v + 1`, `x^2*y + z^3 + w*u + v + 3`, `x^3*w + y^2*z + u*v + 5` |
| `no-constant-6` | `x^3 + y*z*w + 2*u^2*v`, `x^2*y + z^3 + w*u + v`, `x^3*w + y^2*z + u*v` |
| `no-constant-6-high` | `x^4 + y^2*z*w + 2*u^3*v`, `x^3*y + z^4 + w*u + v^2`, `x^3*w + y^3*z + u*v^3` |
| `shifted-6` | `(x + 1)^3 + y*z*w + 2*u^2*v`, `x^2*(y + 2) + z^3 + w*u + v`, `x^3*w + y^2*z + u*v + x` |

## 4. The figures

Milliseconds for the whole factorization on the default route.

| shape | field | variables | terms | degree | every coordinate random | sparse points | ratio |
|---|---|---|---|---|---|---|---|
| `constant-4` | GF(32003) | 4 | 47 | 10 | 3.96 | 0.87 | 0.219 |
| `no-constant-4` | GF(32003) | 4 | 27 | 10 | 2.99 | 0.90 | 0.302 |
| `constant-5` | GF(32003) | 5 | 63 | 10 | 4.49 | 0.55 | 0.122 |
| `no-constant-5` | GF(32003) | 5 | 27 | 10 | 3.41 | 2.55 | 0.747 |
| `constant-6` | GF(32003) | 6 | 79 | 10 | 4.36 | 0.54 | 0.124 |
| `no-constant-6` | GF(32003) | 6 | 36 | 10 | 3.59 | 0.85 | 0.237 |
| `no-constant-6-high` | GF(32003) | 6 | 36 | 12 | 13.16 | 1.79 | 0.136 |
| `shifted-6` | GF(32003) | 6 | 120 | 10 | 3.88 | 0.95 | 0.245 |
| `constant-4` | Goldilocks | 4 | 47 | 10 | 2.04 | 0.62 | 0.306 |
| `no-constant-4` | Goldilocks | 4 | 27 | 10 | 1.83 | 0.77 | 0.418 |
| `constant-5` | Goldilocks | 5 | 63 | 10 | 2.92 | 0.75 | 0.258 |
| `no-constant-5` | Goldilocks | 5 | 27 | 10 | 2.89 | 2.46 | 0.852 |
| `constant-6` | Goldilocks | 6 | 79 | 10 | 4.60 | 0.89 | 0.194 |
| `no-constant-6` | Goldilocks | 6 | 36 | 10 | 4.37 | 1.41 | 0.324 |
| `no-constant-6-high` | Goldilocks | 6 | 36 | 12 | 14.46 | 2.29 | 0.158 |
| `shifted-6` | Goldilocks | 6 | 120 | 10 | 4.85 | 1.40 | 0.289 |
| `constant-4` | BN254 Fr | 4 | 47 | 10 | 6.68 | 3.90 | 0.585 |
| `no-constant-4` | BN254 Fr | 4 | 27 | 10 | 6.69 | 5.18 | 0.775 |
| `constant-5` | BN254 Fr | 5 | 63 | 10 | 10.68 | 4.99 | 0.467 |
| `no-constant-5` | BN254 Fr | 5 | 27 | 10 | 8.80 | 7.35 | 0.835 |
| `constant-6` | BN254 Fr | 6 | 79 | 10 | 12.02 | 4.67 | 0.389 |
| `no-constant-6` | BN254 Fr | 6 | 36 | 10 | 11.82 | 4.64 | 0.393 |
| `no-constant-6-high` | BN254 Fr | 6 | 36 | 12 | 36.42 | 6.83 | 0.188 |
| `shifted-6` | BN254 Fr | 6 | 120 | 10 | 13.34 | 5.55 | 0.416 |

- **Every cell is faster.** The two `no-constant-5` cells over the large fields, 0.84 and 0.85,
  are inside the band nothing is read from; the other 22 are between 0.12 and 0.78.
- **The gain is largest where the fill-in was**: 5 to 7 times on `no-constant-6-high`, which went
  from 36 terms to 2,044 at a dense point.
- **`no-constant-5` gains least.** Each of its main variables needs four of the other four
  coordinates off zero, so there is no sparse point to find.
- **Over BN254 `Fr` the ratios are nearer one**, since the univariate factorizations at the
  points, which this does not touch, are a larger part of the whole there.

**The earlier harness, as a regression read.** `power_timings` (#2412) was run at the same
commit. Against the default-route column of #2412's note, read on this machine a few hours
before, 14 of its 18 cells are lower and four are higher, by 1 to 21%: `repeated-3` and
`repeated-3-high` over BN254 `Fr`, 8.33 ms against 6.87 and 9.11 against 7.52, are the two
largest, both inside the band nothing is read from. `route_timings` (#2371) ran too, with both
routes agreeing on every shape; its columns are two routes of this tree and not a before and
after.

## 5. Checks

- Both settings are compared on every polynomial the unit tests factor: the tests' reference is
  now the reference route with `with_trial_filter(false)` and `with_sparse_points(false)`.
- The Sage-checked corpora of #2352, #2370 and #2371 pass, with the counts of small-field cases
  unchanged.
- A unit test holds the order of the sparse points and the choice of the main variable.

## 6. Not done

- **Sparse lifting.** The lift is still the dense one: at the point chosen it carries every
  monomial up to the total degree in the coordinates that are not zero. Zippel's interpolation
  from bivariate images, or a sparse Hensel lift, would remove that where no sparse point
  exists, as on `no-constant-5`. After this change the whole factorization of every shape here
  is 0.5 to 7 ms, so the case for it needs larger shapes than these.
- **The stage shares after the change** were not read; the instrument was removed before the
  final run.
