# Multiplicities in multivariate factorization from one Hensel lift, without the squarefree decomposition's GCDs (#2412)

**Verdict:** adopted. On a polynomial with a repeated factor in every variable, `MultivariatePolynomial::factorize` lifts one power per distinct multiplicity and takes its root as a series, in place of the squarefree decomposition. On six shapes over three fields it is 1.3 to 140 times faster on seventeen of the eighteen cells and 1.3 times slower on one, by 2 ms. The decomposition stays as the reference route and as the fallback.

**Status:** laptop stage, 2026-12-26. The first of the issue's two ways is built. The second, a faster GCD inside `squarefree_decomposition`, is not (§6).
**Measured at:** `78b79b38e244c0803658c1f8ccd2445efea90ae7` (tag `measured/2412-powers`), 2026-12-26 UTC, both routes
from the one binary. Apple M4 Pro laptop (14 cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0,
`--release` (`[profile.release]`: thin LTO, 16 codegen units) on both sides of every ratio.
Unpinned, with other sessions' work on the machine: the load average was about 6.
**Development figures.** Each cell is the median of three reads; read nothing from a ratio
between 0.8 and 1.25. The pinned read, if one is wanted, belongs to the bench host.

## 1. What was there

`FactorizeRoute::BivariateImage`, the default, skips the squarefree decomposition when an image
of the polynomial in some variable keeps its degree and is squarefree (#2371). A polynomial with
a repeated factor in every variable has no such image, and paid for
`squarefree_decomposition`: multivariate GCDs by the subresultant sequence. #2371's note measured
that as the whole cost of such a factorization.

## 2. What was built

`src/poly/multivariate/factorize/powers.rs`, reached from `factor_certified` when no variable has
a squarefree image, on the default route only.

For a main variable `x` and the polynomial made primitive in it:

1. **A point.** Up to three points that keep the degree in `x` are looked at, and the first whose
   image has a radical of the highest degree is taken: where the fewest factors collide. The
   origin is tried first and keeps a sparse polynomial sparse. Above the characteristic the
   degree of the radical is read off a GCD of the image with its derivative, and only the image
   at the chosen point is factored.
2. **One lifted factor per multiplicity.** The image is `c * ∏ u_k^(e_k)`. For each `e` that
   occurs, `R_e` is the product of the `u_k` that have it. The `R_e^e` are pairwise coprime, and
   Hensel's lemma asks nothing more, so the existing lift takes them as they are. At a good
   point the lift of `R_e^e` is `F_e^e`, with `F_e` the product of the factors of multiplicity
   `e`: this is the squarefree decomposition, by a lift. There is no search over subsets, and
   with a single multiplicity there is no lift.
3. **The root.** `F_e` is the `e`-th root of the lifted power as a series in the other variables,
   graded by total degree: with the power scaled so its image is `R^e`, grade `j` of the root is
   what is left of grade `j` of the power, divided by `e * R^(e-1)`. The powers of the
   characteristic in `e` are taken out first by `pth_root`, so the `e` that is divided by is
   invertible. The root found is raised to the power again and compared.
4. **The factors.** `F_e` has the squarefree image `R_e` and goes to `factor_separable`, the
   lifting and subset search of the two routes, unchanged.

**No point is assumed good.** A lifted power is kept only if it divides the polynomial and is
`c * H^e`. Then `H` has a squarefree image of full degree, so it is squarefree and separable in
`x`, its factors are found by the existing search, and each has multiplicity exactly `e` because
the rest of the polynomial has an image coprime to `R_e`. A power that fails either test says
the point was bad for it, two factors of different multiplicities sharing a root there or one
factor having a repeated root, and it is left to the next main variable. What no variable
resolves goes to the squarefree decomposition as before.

### A first form that was dropped

The first form lifted every prime power `u_k^(e_k)` and searched their subsets for the minimal
ones that divide, taking a root of each. A minimal dividing subset with one exponent and a root
is an irreducible factor outright. It was correct and it put the subset search on the whole
polynomial, where a failed division costs the most: `repeated-3-sparse` below, whose image at the
origin has six prime powers over Goldilocks, took 50 s against 133 ms for the reference, and
14 s over the other two fields. One factor per multiplicity has nothing to search, and leaves
the search to `factor_separable` on the squarefree `F_e`, where the degree bounds from several
points and #2411's filter apply.

## 3. The shapes

`power_timings` in `tests/multivariate_factorize_small_fields.rs`, from the public API:

| shape | polynomial |
|---|---|
| `repeated-2` | `(x^3 + y^2 + 1)^2 * (x*y + x + 2)^3 * (x^2 + y^3 + y)` |
| `repeated-3` | `(x^2*y + z^3 + 1)^2 * (x*z + y^2 + 2)^3 * (x^3 + y + z)`, the shape of #2371's note |
| `repeated-3-high` | `(x^2 + y*z + 1)^5 * (x + y + z^2)^4` |
| `repeated-3-sparse` | `(x^5 + 2*y^3*z^2 + 3*z + 1)^2 * (x^3 + y*z^4 + 5*y^3 + z + 2)^2` |
| `repeated-4` | `(x^2 + y*z + w)^2 * (x*w + y^2 + z + 1)^3` |
| `repeated-4-no-constant` | `(x^3 + y*z*w + 2*w^2)^2 * (x^2*y + z^3 + w)^2` |

## 4. The figures

Milliseconds. *Decomposition* is `squarefree_decomposition` alone; *reference* is
`FactorizeRoute::UnivariateImage`, which begins with it; *default* is
`FactorizeRoute::BivariateImage` with the lift of powers.

| shape | field | variables | terms | degree | decomposition | reference | default | default / reference |
|---|---|---|---|---|---|---|---|---|
| `repeated-2` | GF(32003) | 2 | 82 | 15 | 4.34 | 4.21 | 0.84 | 0.199 |
| `repeated-3` | GF(32003) | 3 | 176 | 15 | 238.33 | 239.13 | 1.94 | 0.008 |
| `repeated-3-high` | GF(32003) | 3 | 315 | 18 | 8.34 | 8.59 | 1.61 | 0.187 |
| `repeated-3-sparse` | GF(32003) | 3 | 123 | 20 | 118.73 | 118.24 | 0.80 | 0.007 |
| `repeated-4` | GF(32003) | 4 | 120 | 10 | 13.93 | 13.88 | 1.83 | 0.132 |
| `repeated-4-no-constant` | GF(32003) | 4 | 36 | 12 | 1.14 | 1.20 | 0.50 | 0.417 |
| `repeated-2` | Goldilocks | 2 | 82 | 15 | 2.07 | 2.23 | 0.95 | 0.426 |
| `repeated-3` | Goldilocks | 3 | 176 | 15 | 252.83 | 253.03 | 2.64 | 0.010 |
| `repeated-3-high` | Goldilocks | 3 | 315 | 18 | 11.34 | 11.83 | 2.34 | 0.198 |
| `repeated-3-sparse` | Goldilocks | 3 | 123 | 20 | 132.94 | 133.05 | 1.65 | 0.012 |
| `repeated-4` | Goldilocks | 4 | 120 | 10 | 17.51 | 17.55 | 2.43 | 0.138 |
| `repeated-4-no-constant` | Goldilocks | 4 | 36 | 12 | 1.70 | 1.81 | 0.87 | 0.484 |
| `repeated-2` | BN254 Fr | 2 | 82 | 15 | 4.57 | 6.45 | 8.52 | 1.321 |
| `repeated-3` | BN254 Fr | 3 | 176 | 15 | 630.89 | 632.19 | 6.87 | 0.011 |
| `repeated-3-high` | BN254 Fr | 3 | 315 | 18 | 19.99 | 21.89 | 7.52 | 0.344 |
| `repeated-3-sparse` | BN254 Fr | 3 | 123 | 20 | 302.57 | 309.81 | 10.49 | 0.034 |
| `repeated-4` | BN254 Fr | 4 | 120 | 10 | 36.63 | 36.50 | 6.15 | 0.168 |
| `repeated-4-no-constant` | BN254 Fr | 4 | 36 | 12 | 2.84 | 5.88 | 4.66 | 0.793 |

- **The decomposition was the reference's whole cost** on every shape: the two columns differ by
  the few milliseconds of factoring squarefree parts.
- **The gain follows the cost of the GCDs**, which is what was removed: 30 to 140 times on the
  two three-variable shapes with sparse factors of degree three to five, where the subresultant
  sequence is slowest, and 1.3 to 8 times where the decomposition took milliseconds.
- **`repeated-2` over BN254 `Fr` is slower, 8.5 ms against 6.5.** In two variables the
  decomposition's GCDs are univariate-coefficient and cheap (4.6 ms), and the lift works on the
  whole polynomial of degree 15 where the reference lifts three squarefree parts. An earlier read
  of the same cell was 7.4 ms against 6.3. It is 2 ms, on the smallest shape.

## 5. Checks

- Both routes are compared on every polynomial the unit tests factor, including the exhaustive
  small-field tests (every bivariate polynomial of degree three over GF(2) and of degree two
  over GF(3), every trivariate one of degree two over GF(2)), whose factors are also checked
  irreducible by trial division.
- New unit tests in `powers.rs`: multiplicities the characteristic divides over GF(2), GF(3) and
  GF(2^8); a factor in `x^p`, resolved in another variable; a `p`-th power no variable
  differentiates; the square of a polynomial whose every image splits; contents; spent budgets;
  the root of what is and is not a power; and 54 random products of powers with multiplicities up
  to five over GF(2), GF(3), GF(5), GF(13) and GF(2^8) against the reference.
- The Sage-checked corpora of #2352, #2370 and #2371 pass on both routes.

**The default route now answers inside a small field where the reference refuses.** The lift of
powers needs no squarefree image, only a degree-preserving point, so some polynomials that had
no usable point over GF(q) and went through an extension are factored without one. Of the 1,023
bivariate polynomials of degree at most three over GF(2), 58 had no point and 55 have none now;
of #2370's 478 Sage-checked polynomials, 45 were refused with the factorization kept inside the
field and 41 are. The answers are the reference's through the extension, and the tests that
counted those refusals now count the new figures.

## 6. Not done

- **A faster GCD in `squarefree_decomposition`**, the issue's second way: routing its GCDs through
  `GcdRoute::Brown` where that applies. The decomposition is now reached only from the reference
  route and as a fallback at bad points, so it buys less than it did; it would still help
  `squarefree_decomposition` as an API of its own. Not built, and not measured.
- **The fallback is all or nothing per lifted power.** A power that fails at the chosen point is
  retried in the next variable and not at another point in the same one.
- **The lift is the dense one.** The lifted polynomial is the whole input, of the full degree,
  where the reference lifts squarefree parts; #2409 and #2410 are the issues for the lift.
