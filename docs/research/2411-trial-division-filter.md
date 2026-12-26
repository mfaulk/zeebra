# A filter before each trial division in the subset search of multivariate factorization (#2411)

**Verdict:** adopted. The subset search of `MultivariatePolynomial::factorize` tests each candidate at one random point before it divides by it. On shapes whose images split it is up to 6,000 times faster, and no shape is slower beyond the noise; the search that divides by every candidate stays as the reference, `FactorizeBudget::with_trial_filter(false)`.

**Status:** laptop stage, 2026-12-25. The filter is the smaller of the issue's two items. The polynomial-time recombination is not built, and `RecombinationBudgetExceeded` remains (§6).
**Measured at:** `4014a6275a520a98da5373d7bd5cb8ba801709ed` (tag `measured/2411-trial-filter`),
2026-12-26 UTC, both arms from the one binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS
15.7.3 arm64, rustc 1.95.0, `--release` (`[profile.release]`: thin LTO, 16 codegen units) on both
sides of every ratio. Unpinned, with another session's build running on the machine: the load
average was 2.7 when the run began and 4.3 when it ended. **Development figures.** Each cell is
the median of three reads, or a single read where the first took more than two seconds; read
nothing from a ratio between 0.8 and 1.25. The pinned read, if one is wanted, belongs to the
bench host.

## 1. What was there

After the Hensel lift, `Lift::recombine` in `src/poly/multivariate/factorize.rs` tries the subsets
of the lifted factors in order of size. For each it multiplies the subset's factors with the
leading coefficient as truncated series, makes the product primitive in the main variable, and
divides what is left of the polynomial by it exactly. #2371's note
(`docs/research/2371-bivariate-image-route.md` §5) measured where the time goes on a shape whose
images split: in the divisions that fail. The candidates that do not divide are dense, and an
exact division runs a long way before it finds a remainder.

## 2. What was built

One point `a` for the other variables is drawn before the search. For a subset `S`, let `T` be
its truncated product before it is made primitive, `r` what is left of the polynomial, and `c`
the polynomial's leading coefficient in the main variable `x`.

- If `S` is a true factor `h`, then `T = (c / lc(h)) * h`, so `T` divides `c * h`, and `h` divides
  `r`. At a point where `c(a)` is not zero, `T(a)` therefore divides `r(a)` up to a nonzero
  constant.
- So a subset whose `T(a)` does not divide `r(a)`, as polynomials in `x` alone, is not a factor.
  It is passed over with no multivariate division and without being made primitive, which for a
  nonconstant leading coefficient is a content computation by GCDs.
- A subset that passes is made primitive and divided as before. The filter never accepts
  anything.

A point with `c(a) = 0` says nothing, and the search then runs without a filter. An image `T(a)`
that is zero passes. `r(a)` is recomputed when a factor is found.

The filter runs in both subset searches: the one over multivariate candidates and the one on the
bivariate image that `FactorizeRoute::BivariateImage` begins with. A filtered candidate still
counts against `FactorizeBudget::with_recombinations`, so the same searches are refused with the
filter and without it. Over GF(2) and GF(3) the point is often one at which everything divides,
and the filter then rejects little; it costs one evaluation and one univariate remainder a
candidate.

`FactorizeBudget::with_trial_filter(false)` is the search as it was.

**Not built: a filter before the product.** `T` is still formed for every subset. The truncated
product does not commute with evaluation at a point, so filtering before it needs the lifted
factors evaluated along a line through `a`, as series in one parameter. §5 says where that would
matter.

## 3. The shapes

All are built by `trial_filter_timings` in `tests/multivariate_factorize_small_fields.rs`, from
the public API, over GF(32003), Goldilocks (`2^64 - 2^32 + 1`) and BN254 `Fr`. Seven are #2371's;
`roots-8-2` and `roots-16-2` are new, and are the two-variable case the bivariate-image route
does not help.

| Shape | What it is |
|---|---|
| `quartic-2` | `x^4 - 2*(2*y + 1)*x^2 + 1`: irreducible, every image splits. Two variables. |
| `quartic-pair-3` | that quartic at `y + z` times the same at `y + z^2 + 3` |
| `quartic-pair-4` | the quartic at `y + z*w`, times the quartic at `z + y*w + 2`, times `x^2 + y*z + w` |
| `roots-8-2`, `roots-8-3`, `roots-8-4` | the polynomial whose roots in `x` are `± sqrt(c_1) ± sqrt(c_2) ± sqrt(c_3)` for radicands in the other variables: irreducible of degree 8, every univariate image a product of factors of degree at most two |
| `roots-16-2`, `roots-16-3` | the same with four radicands, of degree 16 |
| `sparse-4` | three factors of four or five terms each in four variables: a control, with nothing to search |

## 4. The figures

Milliseconds. *Divided* is `with_trial_filter(false)`, every candidate divided; *filtered* is the
default. *Ratio* is divided over filtered, so above 1 the filter is faster. Both arms of a read
start from one rng seed, so they draw the same evaluation points and search the same lifted
factors; the three reads of a cell use three seeds.

| Shape | Field | Variables | Terms | Factors | Univariate image: divided | filtered | Ratio | Bivariate image: divided | filtered | Ratio |
|---|---|---|---|---|---|---|---|---|---|---|
| `quartic-2` | GF(32003) | 2 | 4 | 1 | 0.06 | 0.06 | 1.1 | 0.06 | 0.05 | 1.2 |
| `quartic-pair-3` | GF(32003) | 3 | 18 | 2 | 4.40 | 0.29 | 15 | 0.22 | 0.14 | 1.6 |
| `quartic-pair-4` | GF(32003) | 4 | 58 | 3 | 6,202 (single read) | 3.61 (single read) | 1,700 | 0.50 | 0.31 | 1.6 |
| `roots-8-2` | GF(32003) | 2 | 15 | 1 | 0.15 | 0.13 | 1.1 | 0.05 | 0.05 | 1.0 |
| `roots-8-3` | GF(32003) | 3 | 35 | 1 | 0.41 | 0.33 | 1.3 | 0.07 | 0.06 | 1.1 |
| `roots-8-4` | GF(32003) | 4 | 103 | 1 | 9.92 | 3.48 | 2.9 | 2.24 | 1.26 | 1.8 |
| `roots-16-2` | GF(32003) | 2 | 31 | 1 | 64.43 | 2.15 | 30 | 64.23 | 1.93 | 33 |
| `roots-16-3` | GF(32003) | 3 | 136 | 1 | 49.68 | 49.23 | 1.0 | 38.31 | 1.52 | 25 |
| `sparse-4` | GF(32003) | 4 | 47 | 3 | 84.22 | 70.44 | 1.2 | 1.26 | 1.32 | 1.0 |
| `quartic-2` | Goldilocks | 2 | 4 | 1 | 0.49 | 0.42 | 1.2 | 0.38 | 0.41 | 0.9 |
| `quartic-pair-3` | Goldilocks | 3 | 18 | 2 | 6.30 | 1.05 | 6.0 | 0.90 | 0.72 | 1.3 |
| `quartic-pair-4` | Goldilocks | 4 | 58 | 3 | 29,555 (single read) | 4.94 (single read) | 6,000 | 1.37 | 0.99 | 1.4 |
| `roots-8-2` | Goldilocks | 2 | 15 | 1 | 0.39 | 0.33 | 1.2 | 0.21 | 0.21 | 1.0 |
| `roots-8-3` | Goldilocks | 3 | 35 | 1 | 0.60 | 0.59 | 1.0 | 0.21 | 0.21 | 1.0 |
| `roots-8-4` | Goldilocks | 4 | 103 | 1 | 12.17 | 4.41 | 2.8 | 2.82 | 1.54 | 1.8 |
| `roots-16-2` | Goldilocks | 2 | 31 | 1 | 90.27 | 3.83 | 24 | 78.85 | 3.34 | 24 |
| `roots-16-3` | Goldilocks | 3 | 136 | 1 | 57.22 | 55.54 | 1.0 | 0.63 | 0.58 | 1.1 |
| `sparse-4` | Goldilocks | 4 | 47 | 3 | 61.09 | 61.39 | 1.0 | 2.06 | 2.02 | 1.0 |
| `quartic-2` | BN254 Fr | 2 | 4 | 1 | 3.25 | 3.29 | 1.0 | 2.98 | 2.98 | 1.0 |
| `quartic-pair-3` | BN254 Fr | 3 | 18 | 2 | 15.32 | 8.99 | 1.7 | 9.80 | 9.33 | 1.1 |
| `quartic-pair-4` | BN254 Fr | 4 | 58 | 3 | 82,082 (single read) | 21.98 (single read) | 3,700 | 13.17 | 12.42 | 1.1 |
| `roots-8-2` | BN254 Fr | 2 | 15 | 1 | 2.95 | 2.90 | 1.0 | 2.39 | 2.44 | 1.0 |
| `roots-8-3` | BN254 Fr | 3 | 35 | 1 | 2.07 | 2.08 | 1.0 | 0.97 | 0.95 | 1.0 |
| `roots-8-4` | BN254 Fr | 4 | 103 | 1 | 14.27 | 12.60 | 1.1 | 15.66 | 6.34 | 2.5 |
| `roots-16-2` | BN254 Fr | 2 | 31 | 1 | 172.13 | 32.67 | 5.3 | 153.64 | 30.29 | 5.1 |
| `roots-16-3` | BN254 Fr | 3 | 136 | 1 | 156.43 | 154.72 | 1.0 | 8.20 | 8.14 | 1.0 |
| `sparse-4` | BN254 Fr | 4 | 47 | 3 | 256.27 | 249.09 | 1.0 | 7.44 | 7.42 | 1.0 |

To reproduce:

```text
cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
    --test-threads 1 trial_filter_timings
```

The harness asserts that every read of both routes and both arms returned the same factors.

## 5. Reading them

**Where the search was the cost, it is gone.** `quartic-pair-4` by the reference route took 6, 30
and 82 seconds with every candidate divided, each a single read, and 4, 5 and 22 milliseconds
filtered. Those three figures are one seed each, and the unfiltered time depends on which point
the seed draws, so the ratio is an order of magnitude and not a number. `roots-16-2`, which has
two variables and so is the same on either route, goes from 64 to 172 ms down to 2 to 33 ms: this
is the case #2371 left unchanged.

**The bivariate-image route gains where its image has many factors.** `roots-16-3` over GF(32003)
is 38 ms against 1.5 ms: at the points those seeds draw, the bivariate image splits and its own
subset search runs. Over Goldilocks and BN254 `Fr` the same shape is unchanged at under a
millisecond and 8 ms, because there the points gave an image with few factors.

**`roots-16-2` over BN254 `Fr` keeps more than the smaller fields do.** 30 ms remain of 154 to
172, a ratio of 5 where the two smaller fields have 24 to 33. What the 30 ms are was not
measured. The filter removes the division and the primitive part and leaves the truncated
product `T` of every subset, the lift and the univariate factorization, each of them dearer on
32-byte coefficients. If it is the product, a filter before the product (§2) is the next step.

**The filter does not show where there is nothing to search.** `sparse-4`, `roots-16-3` by the
reference route (whose time is the squarefree decomposition), and the shapes under a millisecond
read between 0.9 and 1.3, which is noise at this size. The largest figure the wrong way is
`quartic-2` over Goldilocks on the bivariate route, 0.38 ms against 0.41.

**An unpaired read misleads.** A first run of the harness carried one rng through both arms, so
the arms drew different evaluation points. It read `roots-16-3` over BN254 `Fr` three times slower
with the filter and over GF(32003) eighty times faster, both of them the points and not the
filter. The figures above are from arms that share a seed.

## 6. The default, and what is left

**The filter is on by default in the same pull request.** The grounds: it only ever passes over a
candidate, and a candidate it passes over provably does not divide (§2), so the factors, the
order they are found in and the budget's count are those of the unfiltered search; the equality
corpus passes (below); and no shape is slower beyond the noise. No route changes: both routes
keep their names and their results.

**The equality corpus.** Every polynomial the unit tests of `factorize.rs` factor is now factored
three ways and the factors, the unit and the kind of refusal are compared: by
`FactorizeRoute::UnivariateImage` with every candidate divided, which is the reference, and by
each route with the filter. That covers the literal cases, the 269 reference cases of #2352 over
eight fields, the random products over every field of `for_each_field!`, and the exhaustive sets
over GF(2) and GF(3), in characteristic 2, 3 and above, with multiplicities the characteristic
divides. Two tests are new: the smallest recombination budget that suffices is the same with the
filter and without, and a filter point on the leading coefficient filters nothing.

**What is left of the issue.**

| Item | State |
|---|---|
| A filter before each trial division | done, in both subset searches |
| A filter before the truncated product | not built; `roots-16-2` over BN254 `Fr` is where it would show |
| Polynomial-time recombination on the bivariate image | open. The search is still by subsets, so an image with many factors is still exponential in their number and `RecombinationBudgetExceeded` remains; the filter makes each subset cheap and does not reduce how many there are |
| A pinned read | the bench host's, if one is wanted |
