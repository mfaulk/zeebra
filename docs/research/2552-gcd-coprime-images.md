# Coprimality by images before the subresultant PRS (#2552)

**Verdict:** adopted: before the subresultant PRS, `gcd` evaluates the primitive parts at a few points in every variable but the main one, and images that keep their degrees and are coprime prove the GCD is the contents'. The squarefree decomposition, the squarefree part and the factorization's GCDs also try points of an extension where the field has too few. On #2501's degree-32 shape the decomposition, the part and the `UnivariateImage` factorization went from 131 s to over 600 s before to 0.9 ms to 34 ms after, in all four fields measured (GF(3), GF(5), GF(7), GF(32003)). The plain `gcd` went from 331 to 336 s to about 1.5 ms over GF(7) and GF(32003). Over GF(5) and GF(3) it is unchanged, because it cannot build an extension.

**Status:** laptop stage, 2026-12-27. Closes #2552.
**Measured at:** before `f7eee6c6` (main), after `3a3fa6b1` (tag `measured/2552-coprime-images`;
the branch may be rebased or squashed after the read), 2026-12-27 UTC. Apple M4 Pro laptop,
macOS 15.7.3 arm64, rustc 1.95.0, plain `--release` on both sides. Development figures,
unpinned, on a laptop with other work running: the before reads ran two at a time beside builds,
one read each with a 600 s cap; the after reads are the median of three, except the plain `gcd`
over GF(5) and GF(3), read once.

## 1. The question

#2501 (`docs/research/2501-small-characteristic-certificate.md` §3) traced `gcd(f, ∂f/∂x)` for
the degree-32 `sum_of_square_roots` shape in three variables (radicands `y + 1`, `y + z + 4`,
`z + 16`, `y + 2*z + 64`, `2*y + z + 256`). The subresultant PRS in `z` over `F[x, y]` grows
its pseudo-remainders from about a thousand terms to 200,000 by step 10, and the answer is one.
#2501 made `factorize` skip the GCD. `squarefree_decomposition`, `squarefree_part` and the
`UnivariateImage` route still paid for it. #2552 asked for the test its §6 proposed, a
coprimality test by images before the PRS.

## 2. The test

Let `a` and `b` be primitive in the main variable `v`. Evaluate every other variable at a point,
giving univariate images in `v`. If both images keep their degrees in `v` and are coprime, then
`a` and `b` are coprime. Proof: a common factor `g` of positive degree in `v` has a leading
coefficient dividing those of `a` and `b`. The point does not vanish on those, so the image of
`g` keeps its positive degree and divides both images. A common factor of degree zero in `v`
divides the contents, which are one. The GCD is then the GCD of the contents, which `gcd` has
already computed. The converse can fail at the points where a leading coefficient or the
resultant in `v` vanishes. So a failed image proves nothing, and the PRS runs as before. The
test certifies coprimality and never guesses.

`gcd` (and `gcd_by` with `GcdRoute::SubresultantPrs`) tries three points, drawn from a fixed
seed so that a GCD is deterministic. It skips the test when the two primitive parts have fewer
than 32 terms together, when `b` is constant in `v`, and when no other variable occurs. Below 32
terms the PRS costs about what the evaluations cost, and the recursion through contents makes
many such calls. The cut-off also keeps every small input in the library's tests on the PRS
exactly as before, including the `gcd_profile` assertions on a two-term remainder sequence.
`PrimitivePrs`, the reference route, and `Brown` do not take the test.

A field too small to have a good point fails every time. #2501 counted the points for this shape
(its §2): the images of `f` and `∂f/∂z` in `z` are coprime with kept degrees at 8 of 49 points of
GF(7), 2 of 25 of GF(5) and none of GF(3). Coprimality is a property of the polynomials and not
of the field the point is in. So the `KnownOrder` callers, which can build an extension, also try
points of `GF(q^k)` for `k = 2, 3, ...`, with eight points per degree
(`factorize::extension::coprime_over_extension`). Those callers are the squarefree decomposition,
the squarefree part (through the gradient radical and the decomposition's ladder) and
`factor_squarefree`'s GCD with a derivative. The extension uses #2501's guard. It stops once a
field of at least `2 D` elements has failed, where `D = d_a d_b + d_a + d_b` for the total degrees
`d_a` and `d_b`. That bounds the degree of the product of the leading coefficients and the
resultant, so at least half the points of such a field are good. A large field is never
extended, and the binary tower `GF(2^128)` of #2551 never reaches `first_irreducible`. The
extension is also skipped while another extension's context is in force, since an element of an
extension of an extension would need both contexts at once.

## 3. Before and after

One operation on the shape, release build (`ZB_2552_CASE=<field>:<operation>` with the ignored
probe `gcd_coprime_images_probe` in `tests/multivariate_factorize_small_fields.rs`; the before
reads used the same probe on `f7eee6c6`). Times in seconds; every answer was the same before and
after (the GCD is one, the decomposition is `f` alone, the factorization one factor).

| field | terms | operation | before, s | after, s |
|---|---|---|---:|---:|
| GF(32003) | 969 | `gcd(f, ∂f/∂x)` | 336 | 0.0017 |
| GF(32003) | 969 | `squarefree_decomposition` | 343 | 0.0019 |
| GF(32003) | 969 | `squarefree_part` | 363 | 0.0009 |
| GF(32003) | 969 | `factorize`, `UnivariateImage` | 414 | 0.0033 |
| GF(7) | 802 | `gcd(f, ∂f/∂x)` | 331 | 0.0015 |
| GF(7) | 802 | `squarefree_decomposition` | 311 | 0.0016 |
| GF(7) | 802 | `squarefree_part` | 300 | 0.0017 |
| GF(7) | 802 | `factorize`, `UnivariateImage` | > 600 (stopped) | 0.032 |
| GF(5) | 732 | `gcd(f, ∂f/∂x)` | 346 | 344 |
| GF(5) | 732 | `squarefree_decomposition` | 269 | 0.0033 |
| GF(5) | 732 | `squarefree_part` | 277 | 0.0030 |
| GF(5) | 732 | `factorize`, `UnivariateImage` | > 600 (stopped) | 0.025 |
| GF(3) | 350 | `gcd(f, ∂f/∂x)` | 142 | 136 |
| GF(3) | 350 | `squarefree_decomposition` | 178 | 0.0033 |
| GF(3) | 350 | `squarefree_part` | 131 | 0.0032 |
| GF(3) | 350 | `factorize`, `UnivariateImage` | 517 | 0.034 |

The before column is the PRS of #2501's trace. The `UnivariateImage` route costs more than the
decomposition alone. Over the small fields it takes the decomposition's GCD and then
`factor_squarefree`'s GCD with the derivative again, as #2501 §6 said. Over GF(32003) it takes
the content in `x` instead, a GCD of its own. That is from reading the code: the parts were not
timed apart. After the change, the three base-field points answer over GF(32003), and over GF(7)
too (one of the three is among the 8 good points of 49). Over GF(5) and GF(3) the certificate
comes from points of an extension. The `UnivariateImage` rows after are the factorization's own
cost: the lifting over an extension, as `factorize`'s default route has done since #2501.

The plain `gcd` over GF(5) and GF(3) is `FiniteField`-generic and cannot build an extension. Its
three points are all bad there, and it runs the PRS as before: 344 s and 136 s after, against 346 s
and 142 s before, one read each, so the failed images cost nothing measurable.
A caller in a small field who wants the GCD fast goes through the decomposition, or through
`try_gcd_by` once Brown's route can take extension points; that is not done here.

## 4. Tests

In `tests/multivariate_factorize_small_fields.rs`, the integration file that already has the
shape and the field types (#2167):

- `test_the_squarefree_decomposition_of_the_degree_32_shape_is_certified_by_images` checks the
  decomposition and the part over GF(3), GF(5), GF(7) and GF(32003). Before the change it failed
  at its 120 s timeout on GF(3). After, it passes in 6.5 s in a debug build, together with the
  next two tests.
- `test_the_gcd_of_the_degree_32_shape_and_its_derivative_is_certified_by_images` checks the
  plain `gcd` over GF(32003). Before, it failed at its timeout.
- `test_a_planted_square_and_cube_are_still_found_past_the_images` is the soundness side: a
  degree-8 shape of a few dozen terms times a square and a cube decomposes as before, and a GCD
  with a shared factor is still found, over GF(3), GF(5) and GF(32003). It passed before and
  after.

## 5. Not done

- **The plain `gcd` in a small field** (§3). The extension needs `KnownOrder`, which `gcd`'s
  `FiniteField` bound does not give.
- **The cut-off of 32 terms** is a judgement, not a measurement. The images cost one
  evaluation of each operand and a univariate GCD per point, and a failed test costs three of
  them before the PRS. On inputs that share a factor, which the squarefree ladder produces, that
  is overhead with no return. Over a small field the extension's points add up to eight per
  degree on top. The factorization suites showed no regression in time or answers (§4 and the
  PR's runs), but no sweep of `gcd` on shared-factor inputs was taken.
