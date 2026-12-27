# The squarefree step's GCD in small characteristic: certify over an extension instead (#2501)

**Verdict:** adopted: where no image over `GF(q)` certifies a polynomial separable, `factorize` now looks for the certificate at points of `GF(q^k)` and factors the certified part over that extension, skipping the squarefree decomposition. On #2501's degree-32 shape in three variables one factorization went from 828 s to 6 ms over GF(5) and from 515 s to 9 ms over GF(3). The GCD itself is unchanged: it is slow on this shape in every field, and small characteristic was only what sent the factorization to it.

**Status:** laptop stage, 2026-12-27. Closes #2501.
**Measured at:** before `2b0581ab` (main), after `2807c4ba` (tag `measured/2501-fix`; the
branch was rebased after the read), 2026-12-27 UTC. Apple M4 Pro laptop, macOS 15.7.3 arm64, rustc 1.95.0,
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on both
sides. Development figures, unpinned, on a laptop with other work running: one read each
before, the median of three after.

## 1. The question

#2454's probe (`docs/research/2454-small-characteristic.md` §3) found that `factorize` on the
degree-32 `sum_of_square_roots` shape in three variables, radicands `y + 1`, `y + z + 4`,
`z + 16`, `y + 2*z + 64`, `2*y + z + 256`, returns over GF(7) and every larger field and did not
return over GF(5) or GF(3). A sample had it in `squarefree_decomposition` → `gcd` →
`exact_div`. #2501 asked which GCD route that is, how large its operands get, and whether an
early-failing division would end it.

## 2. Why small characteristic reaches the GCD

The default route, `factor_certified`, factors without a squarefree decomposition when some
image of `f` in a variable `x`, at a point of the field, keeps its degree and is squarefree:
then the factors of `f` that `x` occurs in are distinct and separable in `x`, and `f`'s
primitive part in `x` goes straight to the lifting. Over GF(7) and above such a point exists
among the first twelve tried, and the decomposition is never called.

Over GF(5) and GF(3) there is none. Counting every point of the field (scratch probe, not
committed): the points at which the images of `f` and of its derivative in `v`, both taken in
`v`, keep their degrees and are coprime, of all points.

| field | `v = x` | `v = y` | `v = z` |
|---|---|---|---|
| GF(7) | 0 of 49 | 0 of 49 | 8 of 49 |
| GF(5) | 0 of 25 | 0 of 25 | 2 of 25 |
| GF(3) | 0 of 9 | 0 of 9 | 0 of 9 |

Over GF(7) one of the first twelve points `separable_variable` tries is among the eight; over
GF(5) neither of the two is, and over GF(3) there is nothing to find.
So the factorization falls through to `factor_decomposed`, whose first step,
`gcd(f, ∂f/∂x)`, is the call that does not return (and `factor_squarefree` would then take
the same GCD again, since the characteristic does not exceed the degree).

## 3. What the GCD does

`gcd` is the subresultant PRS (`GcdRoute::SubresultantPrs`, the default) in the highest
variable, `z`, over `F[x, y]`; `f` has degree 32 in `x` and 16 in `y` and `z`. Tracing each
step over GF(5) (`f` 732 terms, `f_x` 547):

| step | deg_z a, b | pseudo-remainder, terms | divisor `g h^δ`, terms | quotient, terms | exact division, s |
|---|---|---|---|---|---|
| 0 | 16, 15 | 645 | 1 | 645 | 0.000 |
| 3 | 13, 12 | 7,213 | 64 | 3,531 | 0.020 |
| 5 | 11, 10 | 30,898 | 694 | 9,208 | 0.56 |
| 7 | 9, 8 | 82,214 | 2,869 | 18,724 | 5.2 |
| 9 | 7, 6 | 157,750 | 8,373 | 30,508 | 21.9 |
| 10 | 6, 5 | 195,146 | … | … | (stopped) |

The coefficients in `F[x, y]` grow as the subresultant theorem allows, the exact divisions
are by divisors of thousands of terms into dividends of a hundred thousand, and each is the
term-at-a-time division because the dividend is under 16 times the divisor (#2450's
routing). The answer is one: `f` is squarefree. The growth is the same over GF(7) and
GF(32003), whose traces reach step 9 at the same sizes within a minute; it is not a property
of the characteristic. A profile of the stuck process over GF(5) has it in `exact_div`, inside
`MonomialOrder::cmp` and `merge_terms`, as #2501's sample did.

An early exit on the first remainder term would not help: every one of these divisions is
exact, by the subresultant theorem, so none fails.

## 4. The change

Separability is a property of `f` and not of the field the certifying point is in. So where
`GF(q)` has no certificate, `factor_certified` now asks for one at points of `GF(q^k)`,
`k = 2, 3, ...` up to the budget's extension degree (`extension::separable_variable`), and
factors the certified primitive part over that extension (`extension::factor_separable`, which
the general path already used after its GCDs). It stops once a field of at least `2 d^2`
elements has failed, `d` the degree of `f`, the coefficient field included: the points at
which a squarefree `f` has no certificate are zeros of a leading coefficient and a
discriminant of lower degree than that, so a failure there says that `f` has a repeated
factor, which is what the decomposition is for. So a large field is never extended here. That
is also a guard: over the binary tower `GF(2^128)`, `first_irreducible` of degree 2 does not
return, since every constant term it enumerates first lies in the subfield `GF(2^64)`, whose
elements have trace zero, and a first version of this change that extended every field hung
`random_products_factor_as_their_planted_factors_do::binary_tower_128` on a product with a
squared factor (#2551). If the lifting refuses over an extension, the next degrees are tried
before the general path; a refusal in `GF(q)` goes to the general path as before. A budget
of extension degree one (`with_extension_degree(1)`) behaves as before.

Over GF(5) and GF(3) the shape is certified at degree 2, and the decomposition is skipped.

## 5. Before and after

One `factorize` call on the shape, seed `0x2454`:

| field | terms | before, s | after, s | factors |
|---|---|---|---|---|
| GF(3) | 350 | 515 | 0.0086 | 1 |
| GF(5) | 732 | 828 | 0.0061 | 1 |
| GF(7) | 802 | 0.025 | 0.023 | 1 |
| GF(32003) | 969 | 0.059 | 0.054 | 1 |

GF(7) and GF(32003) take the same path before and after. The before reads return, which
#2454's did not: its probe stopped GF(5) at 15 minutes, a little past the 828 s here, and
its row makes at least three such calls; GF(3)'s three hours of processor time were not
traced further.

#2454's probe, `small_characteristic_recombination`, now runs to the end, in 910 s for all 90
rows beside a full test run, and fills the two missing ones. The table is the same at
`d0d400b8` (tag `measured/2501-first`), the first version of the change:

| shape | field | variables | terms | degree | factors | smallest budget, subset search | default |
|---|---|---|---|---|---|---|---|
| roots-32 | GF(5) | 3 | 732 | 32 | 1 | 0 | 0 |
| roots-32 | GF(3) | 3 | 350 | 32 | 1 | 0 | 0 |

Every other row has the factor count of #2454's table. Seven rows change their smallest
budgets, all in fields of 13 elements or fewer, where the certificate is now found over an
extension and the lifting runs from other points: by the subset search alone GF(13)'s roots-32
in two variables falls from 1,040 to 5 and GF(5)'s roots-16 rises from 108 to 162; the default's
largest change is GF(5)'s roots-16, from 2 to 0, and none rises by more than one. The largest
default budget in the table is still 7, so #2454's verdict stands.

## 6. Not done

- **The GCD** (#2552). `gcd(f, ∂f/∂x)` on this shape is as slow as it was, in every field, and
  `squarefree_decomposition` called directly still pays it. The before column is that GCD
  twice, the decomposition's and `factor_squarefree`'s, by the reading of the code and the
  profile; the two were not timed apart. A coprimality test by images before the PRS would
  end it in large fields and over GF(5) (2 of 25 points), not over GF(3) (none), where it
  would need extension points too; Brown's route refuses fields this small. A smaller main
  variable, or the heap division for these quotients, would cut constants and not the growth.
- **The `UnivariateImage` route** (`FactorizeRoute::UnivariateImage`) still begins with the
  decomposition, so on this shape over GF(5) and GF(3) it still takes minutes.
