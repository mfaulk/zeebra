# The factors of a bivariate image by linear algebra (#2411)

**Verdict:** adopted. Where a short subset search does not end, the lifted factors of a bivariate polynomial are grouped into its irreducible factors by the kernel of a matrix of coefficients of their logarithmic derivatives, and the grouping is verified. An irreducible polynomial of degree 16 whose images split goes from 0.8 to 1.5 s to 5 to 43 ms, and one of degree 32 from a refusal after 10 to 22 s to 53 to 242 ms. No other harness moves. The subset search stays as the fallback, and as the reference with `FactorizeBudget::with_linear_recombination(false)`.

**Status:** laptop stage, 2026-12-26. Closes #2411; the filter before each trial division was #2424. A characteristic too small for the kernel to settle the grouping still falls back to subsets, and was not measured (§6).
**Measured at:** `bf27a4cd5c55d5e90f51022ac6f011c5a9d9b909` (tag `measured/2411-linear`; the branch may be rebased after the read),
2026-12-26 UTC, both arms of §4 from the one binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS
15.7.3 arm64, rustc 1.95.0, `--release` (`[profile.release]`: thin LTO, 16 codegen units) on both
sides of every ratio. Unpinned, with other work on the machine: the load average was 1.8 to 4.9
through the reads. **Development figures.** Each cell is the median of three reads; read nothing
from a ratio between 0.8 and 1.25.

## 1. The case

A polynomial can be irreducible with an image that splits at every point: the minimal
polynomial of `± sqrt(c_1) ± ... ± sqrt(c_k)` over `F(y, z)` has degree `2^k`, and at a point
where every `c_i` is a square its image is `2^k` linear factors. The subset search then tests
every subset up to half of them to learn that none divides, which is `2^(2^k - 1)` candidates.
The filter of #2424 made each candidate cheap and left their number.

The search meets this only when it has to factor in the variable that splits. #2409 chooses the
main variable by its sparsest good point, so the shapes here have radicands that are squares at
the origin, where the image in `x` is then squarefree and splits completely. With radicands
that vanish there, as in #2371's `roots-16-3`, another variable is chosen and the search is
short.

## 2. What was built

`src/poly/multivariate/factorize/linear.rs`, a new file. For `g` in `x` and `y`, squarefree at
`y = 0`, with lifted factors `F_1 .. F_r` that are monic in `x` and series in `y`:

- `G_i = g * (dF_i/dx) / F_i`, computed as the leading coefficient times the other factors times
  the derivative, modulo `y^(2*deg_y g + 1)`. For a set `S` that is an irreducible factor `h`,
  the sum of the `G_i` over `S` is `(g / h) * dh/dx`, of degree at most `deg_y g` in `y`.
- So the 0/1 vector of `S` is in the kernel of the matrix whose column `i` is the coefficients
  of `G_i` at the powers of `y` above `deg_y g`: `deg_x g * deg_y g` rows, `r` columns
  (`Matrix::right_kernel`).
- **The answer is taken from the kernel only where it proves itself.** The vectors of the
  irreducible factors are in the kernel over any field, so a kernel of dimension one says `g` is
  irreducible. A reduced basis of `k` vectors that is a partition of the `F_i` into `k` sets,
  whose products multiply back to `g`, is the irreducible factorization: the sets are unions of
  the true ones, which number at most `k`. Anything else is no answer.

Lecerf's theorem, that the kernel is exactly the span of those vectors at this precision when
the characteristic is zero or large against the degrees, is why the answer is usually there. The
code does not rely on it.

**Where it runs**, on `FactorizeRoute::BivariateImage`:

1. The subset search runs first with a budget of as many candidates as there are subsets of one
   and of two lifted factors. A product of factors that mostly do not split ends inside that.
2. If it does not end, `linear::groups` is asked. On the bivariate image of a polynomial in
   three or more variables its sets are the groups the multivariate lift starts from; for a
   polynomial in two variables the sets are lifted and the search over them ends at once.
3. If it has no answer, the subset search runs to the end with the budget it was given.

No candidate of step 2 counts against `FactorizeBudget::with_recombinations`.

**Why the short search is that long.** With four candidates per lifted factor, the first rule
tried, a product of 24 bivariate quadratics over Goldilocks (35 lifted factors, 11 of the 24
split in two) went from 18 to 169 ms: the search was cut off among its pairs, and the series to
twice the degree in `y` are costly at degree 72. With all subsets of one and two that cell is
back inside the noise.

## 3. The shapes

`recombination_timings` in `tests/multivariate_factorize_small_fields.rs`.
`sum_of_square_roots` over radicands that are squares at the origin with distinct signed sums of
roots (1, 2, 4, 8, 16):

| shape | radicands |
|---|---|
| `roots-4` to `roots-32` | the first 2 to 5 of `y + 1`, `y + z + 4`, `z + 16`, `y + 2*z + 64`, `2*y + z + 256` |
| `roots-16, two variables`, `roots-32, two variables` | the first 4 or 5 of `y + 1`, `2*y + 4`, `3*y + 16`, `5*y + 64`, `7*y + 256` |
| `roots-8 x roots-8`, `roots-16 x roots-8` | the product with the one of `z + 9`, `y + 3*z + 36`, `y + 144` |

## 4. The figures

Milliseconds for the whole factorization on the default route; "refused" is
`RecombinationBudgetExceeded` at the default budget of 100,000 candidates, after that many
milliseconds.

| shape | field | terms | degree | factors | subset search | linear recombination |
|---|---|---|---|---|---|---|
| `roots-4` | GF(32003) | 7 | 4 | 1 | 0.12 | 0.09 |
| `roots-8` | GF(32003) | 27 | 8 | 1 | 0.40 | 0.38 |
| `roots-16` | GF(32003) | 165 | 16 | 1 | 817.31 | 4.79 |
| `roots-32` | GF(32003) | 969 | 32 | 1 | refused after 9792 | 54.78 |
| `roots-16, two variables` | GF(32003) | 45 | 16 | 1 | 823.15 | 4.80 |
| `roots-32, two variables` | GF(32003) | 153 | 32 | 1 | refused after 12885 | 53.42 |
| `roots-8 x roots-8` | GF(32003) | 141 | 16 | 2 | 0.79 | 0.74 |
| `roots-16 x roots-8` | GF(32003) | 451 | 24 | 2 | 5.96 | 5.95 |
| `roots-4` | Goldilocks | 7 | 4 | 1 | 0.49 | 0.49 |
| `roots-8` | Goldilocks | 27 | 8 | 1 | 1.25 | 1.20 |
| `roots-16` | Goldilocks | 165 | 16 | 1 | 1012.45 | 6.68 |
| `roots-32` | Goldilocks | 969 | 32 | 1 | refused after 10048 | 62.59 |
| `roots-16, two variables` | Goldilocks | 45 | 16 | 1 | 856.33 | 6.64 |
| `roots-32, two variables` | Goldilocks | 153 | 32 | 1 | refused after 13263 | 60.73 |
| `roots-8 x roots-8` | Goldilocks | 141 | 16 | 2 | 2.10 | 2.02 |
| `roots-16 x roots-8` | Goldilocks | 451 | 24 | 2 | 7.23 | 7.08 |
| `roots-4` | BN254 Fr | 7 | 4 | 1 | 3.08 | 3.08 |
| `roots-8` | BN254 Fr | 27 | 8 | 1 | 12.91 | 12.93 |
| `roots-16` | BN254 Fr | 165 | 16 | 1 | 1483.34 | 39.52 |
| `roots-32` | BN254 Fr | 969 | 32 | 1 | refused after 16817 | 241.82 |
| `roots-16, two variables` | BN254 Fr | 45 | 16 | 1 | 1482.45 | 42.50 |
| `roots-32, two variables` | BN254 Fr | 153 | 32 | 1 | refused after 22417 | 230.77 |
| `roots-8 x roots-8` | BN254 Fr | 141 | 16 | 2 | 25.61 | 25.59 |
| `roots-16 x roots-8` | BN254 Fr | 451 | 24 | 2 | 31.15 | 30.88 |

- **Sixteen lifted factors**: 130 to 170 times faster over the small fields, 35 to 38 times over
  BN254 `Fr`.
- **Thirty-two**: an answer in 53 to 242 ms where there was none.
- **Up to eight, and the products of two**, are unchanged: the short search ends, and the
  second arm is the first.

**The other harnesses, as a regression read.** The same binary's source with the default set to
`false`, against the commit: `lift_cost` (#2410), 27 cells, ratios of 0.87 to 1.03; the
sparse-point column of `lift_timings` (#2409), 24 cells, 0.93 to 1.01; the default-route column
of `power_timings` (#2412), 18 cells, 0.99 to 1.11.

## 5. Checks

- Unit tests of `linear::groups`: five lifted factors into three, with and without a leading
  coefficient in `y`; the irreducible quartic `x^4 - 2*(2*y + 5)*x^2 + 9`, four roots at the
  origin, as one group; a polynomial in `x` alone.
- `test_linear_recombination_answers_inside_a_budget_the_subset_search_exceeds`: `roots-16` in
  three variables and in two answer with a budget of 100 candidates, and are refused with
  `with_linear_recombination(false)`; a product of two agrees with the subset search.
- `x^4 - 2*(2*y + 1)*x^2 + 1` over GF(13), refused at a budget of zero by the subset search,
  is answered.
- 134 factorization tests, the Sage-checked corpora included, with their counts unchanged.

## 6. Not done

- **Small characteristic.** Below Lecerf's bound the kernel can be larger than the span of the
  factors' vectors; the code then has no answer from it and searches subsets, so the refusal
  remains possible there. How often that happens over GF(2) to GF(13) was not measured: no
  shape of this family is good at the origin over a field that small. Lecerf's 2010 algorithm
  restricts the kernel to the prime field and adds conditions for it.
- **The multivariate search over the groups** is still by subsets. A polynomial whose bivariate
  image has many more factors than it has, as the example in `bivariate.rs`, would need the same
  idea one level up.
- **A filter before the truncated product**, #2411's optional item, was not looked at.
