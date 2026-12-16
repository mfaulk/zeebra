# The Frobenius power `x^q mod f`: candidates 2–4 (#1205)

**Verdict:** adopted as opt-in routes — each of candidates 2, 3 and 4 beats its predecessor on every
field where it engages, so all three ship as `PowModRoute::{Shift, Transform, Wrapped}`. The
default (`pow_mod_limbs`, `roots`) is unchanged until the bench host takes the #1205 gate.

**Measured at:** `e7066878` (the #1205 branch on `d56f9c23`; the measured build differed only in formatting and tests), every arm in one
binary. Development figures: the shared bench host under a load average of 13–21 from other
sessions, each run `taskset` to one CPU with no CCD reservation, `--release` (thin LTO,
`codegen-units = 16`), `CARGO_INCREMENTAL=0`.

## What was tried

Candidate 1 (#1221) inverts `rev(f)` once and reduces each step by two truncated products
(`PowModRoute::Auto`). The three later candidates of #1205 build on it, in order:

| route | candidate | what changes |
|---|---|---|
| `Shift` | 2, base-`x` specialization | The exponent is walked from the top bit, so the multiply step is by the base. When the base is `x` that is a shift and at most one scaled subtraction of `f`: no product. |
| `Transform` | 3, transform-domain reuse | Each full-width squaring and both reduction products run on one power-of-two domain of `N ≥ 2n − 1` points, with `rev(f)^-1 mod x^(n−1)` and `f` kept in evaluation form and pre-scaled by `1/N`. A squaring transforms its operand once. Six transforms per step, none of them of a cached operand. |
| `Wrapped` | 4, the issue's "middle product" | `q·f` below `x^n` is read off a cyclic product on `N/2` points: the coefficients that wrap round are those of `q·f` at index `≥ n`, which equal the square's own because the remainder has degree below `n`. Uses `f mod (x^(N/2) − 1)`. |

`Transform` and `Wrapped` engage where `Auto` would prepare the inverse, the square is past
`fft_multiplication_crossover` (`2n − 1 ≥ 4096` on 4-byte fields, `≥ 512` otherwise) and the field
has a root of unity of order `N`. Elsewhere they are `Shift` step for step. Every route is exact.
The tests compare each one against the classical loop on KoalaBear, Goldilocks and BN254 `Fr`,
on both sides of the Newton crossover and past the transform crossover, plus GF(7),
characteristic 2 and `Gf13Pow4`.

## Counters

`PowModStats` now counts `shifts`, `forward_transforms`, `inverse_transforms` and
`transform_points` alongside the products. On the `roots` row, per Frobenius power:

| field, degree | `Auto` products | `Shift` products | `Transform` products / transforms | `Wrapped` points vs `Transform` |
|---|---:|---:|---:|---:|
| KoalaBear, 8 192 | 114 | 92 | 38 / 110 | 1 499 136 vs 1 802 240 |
| Goldilocks, 4 096 | 288 | 191 | 35 / 314 | 2 142 208 vs 2 572 288 |
| BN254 `Fr`, 1 024 | 1 062 | 761 | 29 / 1 466 | 2 501 632 vs 3 002 368 |

The products left on the transform routes are the squarings before the running power is half the
modulus's degree, which need no reduction, plus the one inversion.

## A/B, `univariate_scaling`'s `roots` shape

`examples/frobenius_power.rs -- <field> stage=roots a=<route> b=<route>`. That is `roots` on a
degree-`d` polynomial with four planted roots and a random cofactor, the `univariate_scaling`
row. The two arms are interleaved with the order alternated. Each figure is the median of 5
repetitions (3 on BN254). The ratio is `a / b`, so above 1 means the later candidate is faster.

| field | degree | 2 over 1 (`Auto/Shift`) | 3 over 2 (`Shift/Transform`) | 4 over 3 (`Transform/Wrapped`) | 4 over 1 (`Auto/Wrapped`) |
|---|---:|---:|---:|---:|---:|
| KoalaBear | 1 024 | 1.20x | 1.00x (not engaged) | 1.00x (not engaged) | |
| KoalaBear | 2 048 | 1.20x | 1.00x (not engaged) | 1.00x (not engaged) | |
| KoalaBear | 4 096 | 1.20x | 1.39x | 1.12x | 1.85x |
| KoalaBear | 8 192 | 1.19x | 1.34x | 1.13x | 1.76x |
| KoalaBear | 16 384 | 1.20x | 1.30x | 1.09x | 1.71x |
| Goldilocks | 256 | 1.49x | 0.99x (not engaged) | | |
| Goldilocks | 512 | 1.49x | 1.57x | 1.17x | |
| Goldilocks | 1 024 | 1.51x | 1.51x | 1.16x | 2.64x |
| Goldilocks | 2 048 | 1.49x | 1.54x | 1.15x | 2.60x |
| Goldilocks | 4 096 | 1.47x | 1.47x | 1.15x | 2.59x |
| Goldilocks | 8 192 | | 1.51x | 1.18x | 2.52x |
| BN254 `Fr` | 256 | 1.13x | 1.00x (not engaged) | 1.00x (not engaged) | |
| BN254 `Fr` | 512 | 1.37x | 1.67x | 1.26x | 2.73x |
| BN254 `Fr` | 1 024 | 1.38x | 1.60x | 1.21x | 2.65x |

Candidate 2's gain follows the exponent's popcount, since it removes one product per set bit.
KoalaBear's `q` has 8 set bits in 31, Goldilocks's 33 in 64 and BN254's about half of 254. Rows
marked "not engaged" are below the transform crossover, where the routes are identical. They read
1.00x, as they should. Candidate 1's own figures against the classical loop are in #1221.

## What remains

- The #1205 gate is still bench work. It needs a pinned run inside a reservation, at least 1.2x at
  degree ≥ 4 096 on two fields, and no row below 0.98x. The best route should then be read
  against `Classical`, then the default switched in `pow_mod_limbs`. After that, re-check
  `factorize`'s `pow_mod` rows (`modular-composition.md` §3).
- On KoalaBear and Goldilocks the transform routes could plausibly pay below
  `fft_multiplication_crossover`, since they save transforms a plain product does not. That
  threshold was not swept.
- `RootStream` still calls `pow_mod_limbs` and inherits whichever route becomes the default.
