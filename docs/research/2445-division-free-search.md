# A factor search that multiplies back and does not divide (#2445)

**Verdict:** adopted. The factor search of a multivariate factorization takes a subset of lifted factors on its image at the filter point, follows what is left through its image, and multiplies the factors back at the end; it divides only if that product is not the polynomial. On products of 6 to 24 factors 17 of 27 cells are faster outside the noise band, up to 12 times, and no other harness moves. Sending `exact_div` through the heap division is ten times faster on its own and is not adopted: it breaks the debug link of the test harness on an arm64 Mac (#2450).

**Status:** laptop stage, 2026-12-26. Closes #2445.
**Measured at:** before `02cd733ed5a821c8da1003be2a4eabb208bd10e9`, after `35f450ce05b6416dbdb3823e828509b20601f683` (tag
`measured/2445-search`; the branch may be rebased after the read), 2026-12-26 UTC. Apple M4 Pro
laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release` (`[profile.release]`:
thin LTO, 16 codegen units) on both sides of every ratio. Unpinned, with other work on the
machine: the load average was 3.3 to 5.4 through the reads. **Development figures.** Each cell is
the median of three reads; read nothing from a ratio between 0.8 and 1.25.

## 1. The cost

#2410's note left one cost on products of many factors: each factor the search finds is divided
out of what remains, and `exact_div` is the term-at-a-time division by one polynomial. On eight
factors in four variables (13,963 terms, GF(32003)) that was 278 of 309 ms, where multiplying the
eight back takes 1 ms.

## 2. What was built

`Lift::recombine` in `src/poly/multivariate/factorize.rs` already filters each candidate (#2411):
the image of a subset's truncated product at a random point must divide the image of what is
left. With that filter on, the search now runs first without dividing:

1. A subset whose image divides is **taken as a factor**.
2. **What is left is followed through its image**: the image of what is left is divided by the
   image of the factor, both univariate. The leading coefficient is nonzero at the point, so a
   true factor's image keeps its degree; one that does not ends this pass.
3. At the end what was not taken is one more factor, and **the factors are multiplied back**.
   If the product is the polynomial, up to a constant the last factor absorbs, that is the
   answer.
4. If it is not, the filter let through a subset that does not divide. The search is **run
   again dividing at every candidate**, as before, and as it always is without a filter.

**Why the answer is the same.** While every subset taken is a true factor, the image followed
is the image of what the dividing search would hold, so both searches test and take the same
subsets in the same order. A subset taken wrongly makes the product differ from the polynomial,
since a product equal to it would make every factor a divisor. So the first pass either returns
what the dividing search returns or returns nothing.

`FactorizeBudget::with_trial_filter(false)` has no filter point and so divides at every
candidate: it remains the reference, and the unit tests compare the default against it on every
polynomial they factor. A unit test holds both outcomes of the first pass, on `x^2 - y - 1`
filtered at the point it was lifted at, where each lifted factor passes the filter and neither
divides.

**The budget.** A pass that ends on `FactorizeBudget::with_recombinations` is run again
dividing, so the refusal is the dividing search's own.

## 3. The figures

`lift_cost` in `tests/multivariate_factorize_small_fields.rs`; milliseconds for the whole
factorization on the default route.

| factors | field | variables | terms | degree | before | after | ratio |
|---|---|---|---|---|---|---|---|
| 8 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 109 | 32 | 1.39 | 1.78 | 1.28 |
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 235 | 48 | 3.64 | 3.53 | 0.97 |
| 24 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 901 | 96 | 20.84 | 12.81 | 0.61 |
| 8 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 1067 | 32 | 4.82 | 2.51 | 0.52 |
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 3446 | 48 | 42.35 | 8.37 | 0.20 |
| 16 of degree 1 in x, 2 in the rest | GF(32003) | 3 | 1665 | 32 | 17.01 | 3.34 | 0.20 |
| 6 of degree 3 in x, 5 in the rest | GF(32003) | 3 | 1295 | 42 | 5.06 | 2.29 | 0.45 |
| 6 of degree 2 in x, 3 in the rest | GF(32003) | 4 | 1745 | 24 | 5.99 | 2.48 | 0.41 |
| 8 of degree 2 in x, 4 in the rest | GF(32003) | 4 | 13963 | 40 | 309.15 | 25.55 | 0.08 |
| 8 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 109 | 32 | 2.61 | 2.52 | 0.97 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 235 | 48 | 4.87 | 4.33 | 0.89 |
| 24 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 901 | 96 | 26.87 | 18.10 | 0.67 |
| 8 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 1067 | 32 | 7.46 | 4.24 | 0.57 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 3446 | 48 | 48.95 | 11.75 | 0.24 |
| 16 of degree 1 in x, 2 in the rest | Goldilocks | 3 | 1665 | 32 | 19.98 | 5.34 | 0.27 |
| 6 of degree 3 in x, 5 in the rest | Goldilocks | 3 | 1295 | 42 | 6.84 | 3.82 | 0.56 |
| 6 of degree 2 in x, 3 in the rest | Goldilocks | 4 | 1745 | 24 | 7.55 | 4.06 | 0.54 |
| 8 of degree 2 in x, 4 in the rest | Goldilocks | 4 | 13963 | 40 | 274.41 | 28.89 | 0.11 |
| 8 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 109 | 32 | 28.73 | 28.53 | 0.99 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 235 | 48 | 53.94 | 53.15 | 0.99 |
| 24 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 901 | 96 | 178.37 | 166.16 | 0.93 |
| 8 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 1067 | 32 | 35.60 | 31.59 | 0.89 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 3446 | 48 | 111.17 | 68.77 | 0.62 |
| 16 of degree 1 in x, 2 in the rest | BN254 Fr | 3 | 1665 | 32 | 64.05 | 46.44 | 0.73 |
| 6 of degree 3 in x, 5 in the rest | BN254 Fr | 3 | 1295 | 42 | 39.38 | 35.30 | 0.90 |
| 6 of degree 2 in x, 3 in the rest | BN254 Fr | 4 | 1745 | 24 | 29.84 | 25.76 | 0.86 |
| 8 of degree 2 in x, 4 in the rest | BN254 Fr | 4 | 13963 | 40 | 362.13 | 114.28 | 0.32 |

- **The gain follows the size of the polynomial**: 12 times at 13,963 terms over GF(32003), 9
  over Goldilocks, 3 over BN254 `Fr`; 4 to 5 times at 3,446 terms over the small fields.
- **Over BN254 `Fr` the small shapes do not move**: the univariate factorizations at the points
  are most of the time there.
- **One cell is higher**, `8 of degree 2` bivariate over GF(32003), 1.39 to 1.78 ms. The same
  cell read 2.02 and 2.57 ms in #2410's two reads the same day; it is a 2 ms figure on a loaded
  machine and its Goldilocks twin is 0.97.

**The other harnesses, as a regression read**, at the same two commits: the sparse-point column
of `lift_timings` (#2409), 24 cells, has ratios of 0.95 to 1.06, and the default-route
column of `power_timings` (#2412), 18 cells, 0.98 to 1.04. Those shapes have two
or three factors, so there was little division to remove, and the second pass is not being paid
for.

## 4. Checks

- 130 factorization tests: the unit tests, which compare the default with the reference on every
  polynomial, and the Sage-checked corpora of #2352, #2370 and #2371 with their counts unchanged.

## 5. The heap division, tried first and not adopted

`exact_div` through `multi_div_rem_with(.., DivisionRoute::Heap)`, Monagan and Pearce's
division, which the crate has had since the interreduction study, was written and measured
before the change of §2, at `02cd733e` with that one function changed. One read of `lift_cost`,
not committed and not tagged: the last row went from 309 to 32.5 ms over GF(32003), 275 to 36.1
over Goldilocks and 362 to 125 over BN254 `Fr`.

It is not adopted because the debug build of the library test harness then fails to link on an
arm64 Mac (`ld: fixup error (kind=arm64_b26) ... B/BL out of range`): the harness's `__text` is
583 MB at `02cd733e`, and `exact_div` is instantiated for every field and variable count the
tests use. #2450 holds it, blocked by #2167, which shrinks the harness. It would speed up the
GCD's divisions as well as the dividing search that §2 keeps as its second pass.

## 6. Not done

- The heap route for `exact_div`, #2450.
- A count of how often the second pass runs. None of the harness shapes takes it; the unit test
  of §2 does, by construction.
