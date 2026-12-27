# `content()` folded from the smallest coefficient (#2437)

**Verdict:** adopted. `MultivariatePolynomial::content` takes its GCDs from the coefficient with the fewest terms up. On a product of eight polynomials monic in `x` the content in `x` goes from 110.8 s to 0.6 ms, and the factorization that begins with it from 108.9 s to 45 ms.

**Measured at:** `60e6e3f07206f3a8688fa6a9b97b73d02be9e06e` (tag `measured/2437-content`) against `d25a7c33` for the figures before, 2026-12-26 UTC. Apple M4 Pro laptop, macOS 15.7.3 arm64, rustc 1.95.0, `--release` on both sides, unpinned, other work on the machine: development figures, single reads.

## What was there

`content(index)` is the GCD of the coefficients of the polynomial read in one variable. It was
folded from the lowest power up, stopping when the running content reached one. A constant
coefficient makes the content one with no computation, and for a polynomial monic in the
variable that constant is the leading coefficient: the last one the fold reached, after the GCDs
of the large coefficients of the low powers.

`factorize` takes the content of its input in the main variable before it lifts
(`factor_certified`), so a polynomial monic in that variable paid for those GCDs, and they were
the whole cost.

## The change

The coefficients are sorted by their number of terms before the fold, zero ones left out. A
constant coefficient is first and ends the fold. Without one, each GCD has the smallest operand
there is, which is what bounds the length of a subresultant sequence. The GCD is the same in any
order, and it is normalized the same way.

## Figures

`content_timings` in `tests/multivariate_factorize_small_fields.rs`: over GF(32003), the product
of `x + y*z + w + 1`, `x + y^2 + z*w + 2`, `x + z^2 + y*w + 3`, `x + w^2 + y*z + 4`,
`x + y + z^2*w + 5`, `x + y*w + z + 6`, `x + z*w + y^2 + 7` and `x + w + y*z^2 + 8`: 2,056 terms
of total degree 18. Every content is one.

| | Before | After |
|---|---|---|
| `content(0)`, in `x` | 110.8 s | 0.57 ms |
| `content(1)`, in `y` | 742 ms | 1.07 ms |
| `content(2)`, in `z` | 82 ms | 1.02 ms |
| `content(3)`, in `w` | 2.47 s | 0.76 ms |
| `factorize` | 108.9 s | 44.6 ms |

In `y`, `z` and `w` no coefficient is a constant, and the gain is from the order alone: the
coefficient of the highest power has a handful of terms and its GCD with the next smallest is
already one.

## Checks

The 193 unit tests of the GCD, the squarefree decomposition and the factorization pass. A new
one counts the content calls of a monic polynomial: one, the outer call, where the fold from the
lowest power took three.

## Not done

A fold that stops early says nothing about a polynomial whose content is not one: there the
order changes which GCDs are taken and not how many. No such shape was timed.
