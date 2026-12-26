# The private extension field of multivariate factorization: an image-degree filter, and an element sized to its degree (#2400)

**Verdict:** adopted. The filter answers an absolutely irreducible polynomial without an
extension, 6 to 20 times faster on the BN254 `Fr` reference cases, and an element of 8
coefficients in place of 16 takes a further 18% off that suite. The second element size costs
the library's test harness 93,609 instantiations (3.5%).

**Measured at:** `0e07a9c4b91c41e381311458dc517cd9ddebf3b5` against `000e40b7` (`main`),
2026-12-25 UTC. Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, `--release` on both sides,
unpinned, other builds running: development figures.

`MultivariatePolynomial::is_absolutely_irreducible` factors a polynomial that is irreducible over
`GF(q)` over `GF(q^k)`, for `k` a multiple of each prime that divides its total degree and its
degree in every variable (#2370). The extension is a private type holding a fixed number of
base-field coefficients. #2400 asked three things of it.

## 1. A filter before the extension

The number `r` of absolutely irreducible factors divides the degree of every irreducible factor
over `GF(q)` of a squarefree univariate image `f(x, a)` at a point `a` of `GF(q)`. Over
`GF(q^r)`, `f` is the product of the conjugates `g, σg, ...` under the Frobenius map `σ`; `σ`
fixes `a`, so the image is the product of the `σ^i` of `g(x, a)`, pairwise coprime because the
image is squarefree. An irreducible factor `h` of the image splits over `GF(q^r)` into
`gcd(deg h, r)` conjugates, and `σ` carries the ones dividing one `σ^i g(x, a)` onto the ones
dividing the next. Each of the `r` holds the same number, so `r` divides `gcd(deg h, r)`.

`conjugate_count_multiple` factors up to four such images per main variable and takes the
greatest common divisor of their factor degrees with the degrees' own. Only the primes that
survive go to an extension. `x^17 + y^17 + 1` over GF(13), which was
`ExtensionDegreeExceeded { degree: 17, limit: 16 }`, is answered yes: `x^17 + c` has exactly one
root in GF(13), because 17 is prime to 12.

A norm is never ruled out by it (its images' factors all have degree divisible by `r`), so a
norm still costs an extension.

## 2. An element sized to its degree

`Extension<F, C>` holds `C` coefficients, and `factor_separable` picks `C = 8` for a degree up
to 8 and `C = 32` above, in place of 16 always. `MAX_EXTENSION_DEGREE` goes from 16 to 32. Each
capacity is one more instantiation of the lifting per (field, variable count) a caller factors
at, which the library's test harness pays for every pair its tests use (#2167); that is why
there are two and not one per degree.

The price, by #2167's method (`research/2167-harness-memory/bisect.py 4 none`): the harness's
rustc goes from 2,644,016 instantiations and 19.67 GiB peak at `000e40b7` to 2,737,625 and
19.99 GiB at `d8a05aa1`, this branch before `main` was merged into it.

## 3. What it costs over BN254 `Fr`

The 18 BN254 `Fr` cases of `tests/fixtures/poly/2370-small-fields.txt`, each one call of
`is_absolutely_irreducible`, timed singly in one release run on each side (a scratch copy of
`tests/multivariate_factorize_small_fields.rs` with a clock around the call):

| Cases | Before | After |
|---|---|---|
| 6 absolutely irreducible (degree 2 and 3) | 5.9 to 19.8 ms | 1.0 to 1.5 ms |
| 3 norms of degree 2 | 14.6 to 19.5 ms | 13.7 to 15.8 ms |
| 6 norms of degree 3 | 49.4 to 94.6 ms | 45.8 to 67.1 ms |
| 3 norms of degree 4 | 11.2 to 102.3 ms | 12.3 to 31.2 ms |

The whole test, best of three under nextest:

| Build | Before | After |
|---|---|---|
| `--release` | 0.65 s | 0.47 s |
| debug | 12.2 s | 8.4 s |

The absolutely irreducible cases no longer reach an extension. The norms' ranges overlap
before and after, and one run a side does not read them apart. The whole test does, with the
filter in place and only the capacity for degrees up to 8 changed (`--release`, best of three):

| Element for a degree up to 8 | BN254 `Fr` test |
|---|---|
| 16 coefficients, no filter (before) | 0.65 s |
| 16 coefficients | 0.57 s |
| 8 coefficients (adopted) | 0.47 s |
| 32 coefficients, one size for every degree | 0.77 s |

So the filter is 0.08 s of the 0.18 s and the smaller element 0.10 s. One size of 32 for every
degree would have raised the limit at no compile cost, and is 19% slower than before over this
field: the additions, the scans for a base-field operand and the copies run over the whole
capacity, though the product stops at the degree.

**Not attributed.** A norm of degree 3 takes about 55 ms where the factorization of the same
polynomial over `Fr` takes 0.4 ms. Which of the modulus search (`first_irreducible` over a
254-bit field), the Frobenius images and the univariate factorization over `GF(q^3)` holds that
time was not measured.

## 4. The `'static` question

The modulus stays thread-local state behind the one cast. A `'static` bound on the coefficient
field would let a `TypeId` key replace it, and is a change to a public signature: left to the
owner, and nothing here depends on it.
