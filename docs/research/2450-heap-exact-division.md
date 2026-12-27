# `exact_div` by the heap division where the dividend is many times the divisor (#2450)

**Verdict:** adopted, by a rule and not outright. The heap division is 4 to 45 times faster than the term-at-a-time one when the divisor is a few terms of a large dividend, and up to 1.6 times slower when the dividend has under 15 times the divisor's terms. `exact_div` takes the heap where the dividend has at least 16 times the divisor's terms. The multivariate GCD is then faster on all 15 measured cells, 13 of them outside the noise band and up to 5 times, and four factorization harnesses do not move.

**Status:** laptop stage, 2026-12-26. Closes #2450.
**Measured at:** `b75ee1e5892cc73b2915439408d2b66261eb6bb2` (tag `measured/2450-heap`; the branch may be rebased after the read),
2026-12-26 UTC. §2 is two routes of the one binary; §3 is that commit against the same source
with the rule switched off. Apple M4 Pro laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc
1.95.0, `--release` (`[profile.release]`: thin LTO, 16 codegen units) on both sides of every
ratio. Unpinned, with other work on the machine: the load average was 1.7 to 5.1 through the
reads. **Development figures.** Each cell is the median of three reads; read nothing from a
ratio between 0.8 and 1.25.

## 1. The two divisions

`MultivariatePolynomial::exact_div` was `div_rem` under the lexicographic order: for each term
of the quotient it finds the leading term of what is left of the dividend, subtracts a multiple
of the divisor and goes round again. Its work is about the quotient's terms times the
dividend's. The crate has had Monagan and Pearce's heap division since the interreduction study
(`DivisionRoute::Heap`), whose work is about the quotient's terms times the divisor's, with a
logarithm. #2445 measured the first on a large dividend and a six-term divisor, 35 ms a
division, and went round it in the factor search. This is the general case.

`exact_div_with(divisor, DivisionRoute)` is new and takes either. `DivisionRoute::Merge` there
is `div_rem`, the reference.

## 2. One against the other

`division_timings` in `tests/multivariate_factorize_small_fields.rs`: the products of
`lift_cost` (#2410), divided by the product of the first one or the first half of their
factors, and the same with one added to the dividend so that nothing divides. Milliseconds; the
ratio is heap over merge.

| shape | field | variables | terms | divisor terms | merge | heap | ratio | not dividing: merge | heap |
|---|---|---|---|---|---|---|---|---|---|
| 12 of degree 2 in x, 3 in the rest, by 1 | GF(32003) | 2 | 235 | 4 | 0.56 | 0.15 | 0.269 | 0.40 | 0.09 |
| 12 of degree 2 in x, 3 in the rest, by 6 | GF(32003) | 2 | 235 | 64 | 0.32 | 0.37 | 1.148 | 0.27 | 0.30 |
| 8 of degree 2 in x, 3 in the rest, by 1 | GF(32003) | 3 | 1067 | 5 | 3.65 | 0.49 | 0.134 | 3.10 | 0.33 |
| 8 of degree 2 in x, 3 in the rest, by 4 | GF(32003) | 3 | 1067 | 156 | 0.87 | 1.14 | 1.315 | 0.79 | 1.10 |
| 12 of degree 2 in x, 3 in the rest, by 6 | GF(32003) | 3 | 3446 | 477 | 6.94 | 11.08 | 1.596 | 6.83 | 11.07 |
| 6 of degree 2 in x, 3 in the rest, by 1 | GF(32003) | 4 | 1745 | 5 | 2.82 | 0.35 | 0.123 | 2.82 | 0.32 |
| 6 of degree 2 in x, 3 in the rest, by 3 | GF(32003) | 4 | 1745 | 120 | 0.71 | 0.83 | 1.158 | 0.67 | 0.82 |
| 8 of degree 2 in x, 4 in the rest, by 1 | GF(32003) | 4 | 13963 | 6 | 195.15 | 4.37 | 0.022 | 196.26 | 4.40 |
| 8 of degree 2 in x, 4 in the rest, by 4 | GF(32003) | 4 | 13963 | 537 | 23.15 | 19.42 | 0.839 | 23.30 | 19.38 |
| 12 of degree 2 in x, 3 in the rest, by 1 | Goldilocks | 2 | 235 | 4 | 0.15 | 0.03 | 0.170 | 0.15 | 0.02 |
| 12 of degree 2 in x, 3 in the rest, by 6 | Goldilocks | 2 | 235 | 64 | 0.10 | 0.12 | 1.160 | 0.10 | 0.09 |
| 8 of degree 2 in x, 3 in the rest, by 1 | Goldilocks | 3 | 1067 | 5 | 1.73 | 0.21 | 0.123 | 1.70 | 0.19 |
| 8 of degree 2 in x, 3 in the rest, by 4 | Goldilocks | 3 | 1067 | 156 | 0.81 | 0.98 | 1.219 | 0.75 | 0.99 |
| 12 of degree 2 in x, 3 in the rest, by 6 | Goldilocks | 3 | 3446 | 477 | 7.27 | 11.09 | 1.526 | 7.26 | 11.09 |
| 6 of degree 2 in x, 3 in the rest, by 1 | Goldilocks | 4 | 1745 | 5 | 2.89 | 0.35 | 0.120 | 2.88 | 0.32 |
| 6 of degree 2 in x, 3 in the rest, by 3 | Goldilocks | 4 | 1745 | 120 | 0.73 | 0.88 | 1.218 | 0.70 | 0.79 |
| 8 of degree 2 in x, 4 in the rest, by 1 | Goldilocks | 4 | 13963 | 6 | 177.95 | 4.39 | 0.025 | 179.83 | 4.43 |
| 8 of degree 2 in x, 4 in the rest, by 4 | Goldilocks | 4 | 13963 | 537 | 21.49 | 19.46 | 0.906 | 21.25 | 19.44 |
| 12 of degree 2 in x, 3 in the rest, by 1 | BN254 Fr | 2 | 235 | 4 | 0.23 | 0.04 | 0.159 | 0.22 | 0.03 |
| 12 of degree 2 in x, 3 in the rest, by 6 | BN254 Fr | 2 | 235 | 64 | 0.19 | 0.20 | 1.051 | 0.17 | 0.16 |
| 8 of degree 2 in x, 3 in the rest, by 1 | BN254 Fr | 3 | 1067 | 5 | 2.08 | 0.27 | 0.131 | 2.04 | 0.24 |
| 8 of degree 2 in x, 3 in the rest, by 4 | BN254 Fr | 3 | 1067 | 156 | 1.28 | 1.46 | 1.138 | 1.25 | 1.46 |
| 12 of degree 2 in x, 3 in the rest, by 6 | BN254 Fr | 3 | 3446 | 477 | 13.18 | 15.84 | 1.202 | 13.18 | 15.89 |
| 6 of degree 2 in x, 3 in the rest, by 1 | BN254 Fr | 4 | 1745 | 5 | 3.25 | 0.42 | 0.129 | 3.21 | 0.44 |
| 6 of degree 2 in x, 3 in the rest, by 3 | BN254 Fr | 4 | 1745 | 120 | 1.02 | 1.12 | 1.094 | 1.01 | 1.10 |
| 8 of degree 2 in x, 4 in the rest, by 1 | BN254 Fr | 4 | 13963 | 6 | 184.63 | 5.25 | 0.028 | 185.51 | 5.25 |
| 8 of degree 2 in x, 4 in the rest, by 4 | BN254 Fr | 4 | 13963 | 537 | 29.01 | 25.23 | 0.870 | 28.98 | 25.16 |

- **A divisor of 4 to 6 terms**: the heap is 4 to 8 times faster at 235 to 1,745 terms and 36
  to 45 times at 13,963.
- **A divisor of half the factors** (64 to 537 terms): the heap is 1.05 to 1.6 times slower on
  the four shapes below 13,963 terms, and 1.1 to 1.2 times faster on that one.
- **A division that fails costs what one that succeeds does**, by either route: neither stops
  at the first term of a remainder.

## 3. The rule

The heap where `dividend terms >= 16 * divisor terms` (`HEAP_DIVISION_FROM`). In §2 the heap
wins every row whose ratio of sizes is 26 or more and loses every row at 14.5 or less, so the
line is between them. No row falls in the gap, and the constant was not tuned further.

**The GCD**, which divides by contents and by candidate GCDs, at the commit against the rule
switched off: the GCD of the products of the first and of the last `count - 1` factors of each
shape. Milliseconds.

| shape | field | variables | terms of the whole product | before | after | ratio |
|---|---|---|---|---|---|---|
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 2 | 235 | 2.23 | 1.69 | 0.76 |
| 8 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 1067 | 13.25 | 7.48 | 0.56 |
| 12 of degree 2 in x, 3 in the rest | GF(32003) | 3 | 3446 | 106.61 | 22.45 | 0.21 |
| 6 of degree 2 in x, 3 in the rest | GF(32003) | 4 | 1745 | 173.23 | 57.34 | 0.33 |
| 8 of degree 2 in x, 4 in the rest | GF(32003) | 4 | 13963 | 363.94 | 103.19 | 0.28 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 2 | 235 | 0.59 | 0.48 | 0.81 |
| 8 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 1067 | 11.73 | 5.79 | 0.49 |
| 12 of degree 2 in x, 3 in the rest | Goldilocks | 3 | 3446 | 111.45 | 24.52 | 0.22 |
| 6 of degree 2 in x, 3 in the rest | Goldilocks | 4 | 1745 | 182.88 | 64.29 | 0.35 |
| 8 of degree 2 in x, 4 in the rest | Goldilocks | 4 | 13963 | 385.72 | 111.63 | 0.29 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 2 | 235 | 1.43 | 1.23 | 0.86 |
| 8 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 1067 | 19.87 | 12.21 | 0.61 |
| 12 of degree 2 in x, 3 in the rest | BN254 Fr | 3 | 3446 | 148.78 | 57.12 | 0.38 |
| 6 of degree 2 in x, 3 in the rest | BN254 Fr | 4 | 1745 | 316.73 | 190.39 | 0.60 |
| 8 of degree 2 in x, 4 in the rest | BN254 Fr | 4 | 13963 | 555.98 | 268.83 | 0.48 |

**The factorization harnesses**, same pair of builds: `lift_cost` (#2410), 27 cells, ratios of
0.93 to 1.05; the sparse-point column of `lift_timings` (#2409), 24 cells, 0.95 to 1.02; the
default-route column of `power_timings` (#2412), 18 cells, 0.88 to 1.04; the linear column of
`recombination_timings` (#2411), 24 cells, 0.89 to 1.07. The factor search no longer divides
where it can multiply back (#2445), so there was little left there to gain.

## 4. The link

#2445 could not land this: with the heap division instantiated for every field the tests use,
the debug build of the library test harness did not link on an arm64 Mac (`__text` of 583 MB,
`ld: fixup error (kind=arm64_b26)`). #2452 moved the factorization's public-interface tests out
of the harness. With this change the harness is 544 MB and links; all 4,795 library tests pass.

## 5. Not done

- **An early exit** on the first term of a remainder, which would make a failing division cheap
  by either route. The GCD's trial divisions of wrong candidates would gain.
- **The constant** is one reading of nine shapes of one family. A dense divisor, or one in many
  more variables, may put the line elsewhere.
