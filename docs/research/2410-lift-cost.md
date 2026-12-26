# The linear lift is not the cost of a multivariate factorization with many factors (#2410)

**Verdict:** rejected: a quadratic lift and a product tree are not built, since no shape was found on which the linear lift is the cost. On products of 6 to 24 factors in three and four variables it is 1 to 19% of the lift and the factor search together, and the rest is exact division. What the measurement exposed in its place is adopted: the factorization is verified by multiplying the factors back, and `exact_div` by a constant scales. 26 of 27 cells are lower, 18 of them outside the noise band and up to 3 times; the search's own divisions are #2445.

**Status:** laptop stage, 2026-12-26. Closes #2410 with a negative result on its question and a change on what it found in its place.
**Measured at:** before `cedd808407559264b5b0ddb697446eda8c8e4738`, after `92fd6cbfdb18ec88301531e61bd1f067b80de256` (tag
`measured/2410-verify`; the branch may be rebased after the read), 2026-12-26 UTC. Apple M4 Pro
laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release` (`[profile.release]`:
thin LTO, 16 codegen units) on both sides of every ratio. Unpinned, with other work on the
machine: the load average was 3.4 to 5.2 through both reads. **Development figures.** Each cell
is the median of three reads; read nothing from a ratio between 0.8 and 1.25.

## 1. The question

#2410 asked for a quadratic lift, or a product tree for the lift's multi-factor step, and first
for a shape where the linear lift (`Lift::new` in `src/poly/multivariate/factorize.rs`) is the
cost: many factors or a high degree. #2409 found such shapes for the *dense* lift, and removed
most of that cost by choosing a sparse point. This note looks at the other axis, the number of
factors.

## 2. The shapes

`lift_cost` in `tests/multivariate_factorize_small_fields.rs`: a product of `count` polynomials,
each `x^d` plus a constant and four terms of a given total degree in the other variables, in
two to four variables. Every one has a good point at the origin, so the lift is at its
sparsest and nothing here is #2409's fill-in.

## 3. Where the time goes

A temporary instrument, not committed, timed the stages of one factorization of each shape over
GF(32003), on the tree before the change of §4 for the last two columns and after it for the
rest. Milliseconds, one read each.

| factors | variables | terms | lifted factors | the lift | the factor search | content, before | verification, before |
|---|---|---|---|---|---|---|---|
| 8 of degree 2 | 2 | 109 | 12 | 0.68 | 0.63 | | |
| 12 of degree 2 | 2 | 235 | 17 | 1.17 | 1.47 | | |
| 24 of degree 2 | 2 | 901 | 35 | 3.67 | 10.02 | | |
| 8 of degree 2 | 3 | 1,067 | 9 | 1.55 | 6.69 | | |
| 12 of degree 2 | 3 | 3,446 | 14 | 4.72 | 44.17 | | |
| 16 of degree 1 | 3 | 1,665 | 16 | 0.93 | 13.66 | | |
| 6 of degree 3 | 3 | 1,295 | 7 | 0.55 | 2.80 | 2.95 | 2.71 |
| 6 of degree 2 | 4 | 1,745 | 6 | 0.33 | 3.56 | 4.81 | 3.43 |
| 8 of degree 2 | 4 | 13,963 | 9 | 3.51 | 277.87 | 277.69 | 258.87 |

The empty cells were not read before the change.

- **The lift is the smaller part wherever the polynomial is large.** In three and four
  variables it is 1 to 19% of the two together. On the bivariate shapes it is 52, 44 and 27%,
  falling as the factors grow in number, and those factorizations take 2 to 20 ms in all.
- **The factor search is exact division.** Each of the eight factors of the last shape is
  divided out of what remains, about 35 ms a division. Multiplying the eight back takes 1 ms.
- **Two more passes of the same divisions sat outside the search.** The content of the
  polynomial in the main variable is a constant here, and dividing by it was a full division
  by a polynomial: 278 ms. And the closing verification divided every factor out again: 259 ms.

So a faster lift has nothing to win on these shapes. A product tree would act on the 3.5 ms of
an 800 ms factorization.

## 4. What was changed

- **Verification multiplies.** `factorize_with_budget` checks that the unit times the factors,
  each to its multiplicity, is the polynomial (`MultivariateFactorization::expand`), where it
  divided each factor out and compared what was left with the unit. The check says the same.
- **`exact_div` by a nonzero constant scales**, and by one copies. This is what the content
  step paid for.

## 5. The figures

Milliseconds for the whole factorization on the default route.

| factors | field | variables | terms | degree | before | after | ratio |
|---|---|---|---|---|---|---|---|
| 8 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 109 | 32 | 2.02 | 2.57 | 1.27 |
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 235 | 48 | 5.53 | 4.56 | 0.82 |
| 24 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 901 | 96 | 25.17 | 19.98 | 0.79 |
| 8 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 1067 | 32 | 9.51 | 4.92 | 0.52 |
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 3446 | 48 | 92.75 | 42.37 | 0.46 |
| 16 of degree 1 in x, 2 in the rest | GF(32003) | 3 | 1665 | 32 | 34.56 | 16.99 | 0.49 |
| 6 of degree 3 in x, 5 in the rest | GF(32003) | 3 | 1295 | 42 | 10.59 | 5.11 | 0.48 |
| 6 of degree 2 in x, 3 in the rest | GF(32003) | 4 | 1745 | 24 | 13.82 | 5.96 | 0.43 |
| 8 of degree 2 in x, 4 in the rest | GF(32003) | 4 | 13963 | 40 | 810.70 | 309.00 | 0.38 |
| 8 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 109 | 32 | 2.78 | 2.62 | 0.94 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 235 | 48 | 5.58 | 4.89 | 0.88 |
| 24 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 901 | 96 | 36.76 | 26.95 | 0.73 |
| 8 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 1067 | 32 | 12.58 | 7.66 | 0.61 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 3446 | 48 | 101.70 | 49.12 | 0.48 |
| 16 of degree 1 in x, 2 in the rest | Goldilocks | 3 | 1665 | 32 | 37.96 | 19.93 | 0.53 |
| 6 of degree 3 in x, 5 in the rest | Goldilocks | 3 | 1295 | 42 | 12.75 | 6.90 | 0.54 |
| 6 of degree 2 in x, 3 in the rest | Goldilocks | 4 | 1745 | 24 | 16.13 | 7.52 | 0.47 |
| 8 of degree 2 in x, 4 in the rest | Goldilocks | 4 | 13963 | 40 | 864.63 | 275.07 | 0.32 |
| 8 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 109 | 32 | 29.07 | 28.77 | 0.99 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 235 | 48 | 55.16 | 54.07 | 0.98 |
| 24 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 901 | 96 | 191.37 | 179.11 | 0.94 |
| 8 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 1067 | 32 | 41.86 | 35.87 | 0.86 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 3446 | 48 | 170.92 | 111.90 | 0.65 |
| 16 of degree 1 in x, 2 in the rest | BN254 Fr | 3 | 1665 | 32 | 85.11 | 64.25 | 0.75 |
| 6 of degree 3 in x, 5 in the rest | BN254 Fr | 3 | 1295 | 42 | 45.77 | 39.06 | 0.85 |
| 6 of degree 2 in x, 3 in the rest | BN254 Fr | 4 | 1745 | 24 | 38.55 | 29.67 | 0.77 |
| 8 of degree 2 in x, 4 in the rest | BN254 Fr | 4 | 13963 | 40 | 910.29 | 359.69 | 0.40 |

- **In three and four variables every cell is faster**: 0.32 to 0.61 over the two small
  fields, 0.40 to 0.86 over BN254 `Fr`.
- **The bivariate cells move little.** Over BN254 `Fr` they are 0.94 to 0.99: the univariate
  factorizations at the points are most of the time there. `8 of degree 2` over GF(32003), 2.02
  to 2.57 ms, is at the edge of the band on a 2 ms read with the machine loaded; nothing in the
  change adds work to it.
- **What remains is the search.** On the last shape 278 of the 309 ms.

## 6. Not done

- **The search's divisions**, #2445: an exact division that costs what the product does, or a
  search that does not divide when every lifted factor is a true one.
- **A quadratic lift or product tree.** The case for one needs a shape on which the lift leads
  after #2445; none here comes near.
- **A high degree in the other variables with few factors** was tried on three shapes (4 factors
  of degree 3 with 12 in the rest, and two like it): each factored in about 1 ms with the lift
  at 0.1 to 0.2 ms, so they are not in the harness.
