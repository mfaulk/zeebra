# #2567: Newton division on cyclic products

**Verdict:** adopted. Above the transform's crossover each product of the Newton route is a
cyclic product on the fewest points that keep its wanted coefficients clear of the wrap, and an
operand used twice is transformed once. At 2^16 over Goldilocks on one thread, `divrem` is 0.74×
FLINT (gate: at most 1.5×), down from 2.32×, and 0.32× of `main`. Every field and size from 2^8
to 2^18 is 0.32–0.51× of `main` at 1 and 4 workers. Quotients and remainders are unchanged, which
the tests check against long division, against `q g + r` built directly, and against the linear
products alone. Development figures; the pinned read is the bench host's.

**Measured at:** Zeebra `a0bda3bc` (tag `measured/2567-middle-product-division`) against
`0fa7db16`, its base on `main` (#2564 merged; the same tree as `45667e80`, the binary that was
run). The PR was then rebased onto `5561ef6b` (#2558), which touches half-GCD and interpolation
and not the division route. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0,
`cargo build --release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`
on both arms, unpinned and unreserved, no concurrent build, load average 2.0–5.0 from other
agents' sessions, 2026-12-27. The two binaries run alternately, 5 rounds of 5 calls per cell.
FLINT 3.6.0 and NTL 11.6.0 from Homebrew. Records:
[`research/2567-middle-product-division/`](../../research/2567-middle-product-division/README.md).

**Issue:** #2567, from #2550's laptop read ([`2550-product-workers.md`](2550-product-workers.md)
§3): `divrem` cost 8.0× `mulfft` in Zeebra and 3.0× in FLINT.

## 1. What changed

Write `k` for the quotient length, `m` for the divisor length, and `T(N)` for one transform of `N`
points. The old route ran every product as a full linear product and truncated it.

- **Inversion step.** From precision `p` to `n <= 2p`, `g h` is known to be 1 below `x^p`, so only
  coefficients `[p, n)` are needed. A cyclic product on `N >= n - 1` points gives them: what wraps
  lands on the known low part, and when `n = N + 1` the one coefficient that wraps onto index 0
  is recovered by subtracting the known constant term (the middle product). The correction
  `h (g h - 1) / x^p mod x^(n - p)` has `n - 1` points and does not wrap. `h` is transformed once
  for both. Five `T(N)` per step, where the old step took two products on `2n` points, six
  `T(2n)`.
- **Top-down precisions.** The precisions are `k, ceil(k/2), ...`, read from the bottom. The
  harness's `divrem` at `n` has `k = n + 1`. Doubling from 1 overshot: its last step paid a full
  step on `2^17` points for one coefficient. Top-down, every step at `n = 2^j + 1` runs on `2^j`
  points.
- **Quotient (Karp–Markstein).** The inverse is taken only to `p = ceil(k/2)`. Then
  `q0 = rev(f) h mod x^p`, the error `rev(f) - rev(g) q0` vanishes below `x^p`, and
  `rev(q) = q0 + x^p (h * error / x^p mod x^(k - p))`. Three cyclic products on `N >= k - 1`
  points share `h`'s transform: eight `T(N)`, where a last inversion step and a full product on
  `2k` points cost about eleven.
- **Remainder.** `f - q g` has degree below `deg g`, so it is read off a cyclic product on
  `deg g` points, rounded up to a power of two, with `f` folded modulo `x^N - 1`. Taken when that
  is cheaper than the linear product's blocked transform, which keeps a long divisor against a
  short quotient on the blocked product.
- **Routes.** `fft::cyclic::Cyclic` serves a size in the field when its two-adicity hosts it,
  from `fft_multiplication_crossover`. Otherwise it serves it through the auxiliary primes of the
  multi-modular product, from `multimodular_multiplication_crossover`, for a word-size prime
  field. `multimodular::cyclic_multimodular` folds the operands modulo `x^N - 1` in the field
  first, so the CRT bound is the one for `N` terms, and skips the top-coefficient correction. Below
  those, and over fields with neither route, the same steps run on truncated linear products,
  which are themselves smaller than before. With more than one worker each transform takes the
  team #2550 gives it.

At a balanced `2^16` over Goldilocks this is about 16 `T(2^16)`, where the linear products took
about 48. Measured, `divrem` is 2.54× `mulfft` at 1 thread (FLINT: 3.08×).

## 2. Against `main`

`records/summary.md`, `records/summary-small.md`. Head ÷ base, medians of 5 processes:

| field | workers | 2^14 | 2^15 | 2^16 | 2^17 | 2^18 |
|---|--:|--:|--:|--:|--:|--:|
| Goldilocks | 1 | 0.338 | 0.332 | 0.323 | 0.320 | 0.322 |
| Goldilocks | 4 | 0.407 | 0.389 | 0.387 | 0.373 | 0.371 |
| KoalaBear | 1 | 0.361 | 0.367 | 0.351 | 0.339 | 0.339 |
| KoalaBear | 4 | 0.384 | 0.419 | 0.404 | 0.423 | 0.418 |
| 2^64 − 59 | 1 | 0.380 | 0.379 | 0.374 | 0.372 | 0.375 |
| 2^64 − 59 | 4 | 0.381 | 0.383 | 0.382 | 0.378 | 0.386 |

Goldilocks at 2^16 goes from 33.1 to 10.7 ms at 1 worker and from 16.6 to 6.4 ms at 4. The worst
round of any cell from 2^14 up is 0.47.

Below 2^14 (20 calls a process): 2^8 to 2^12 read 0.33–0.51 on all four fields, BN254 `Fr`
included. At 2^6 and 2^7, below the Newton crossover where long division runs, Goldilocks,
KoalaBear and `2^64 - 59` read 0.98–1.00. BN254 `Fr` reads 1.06–1.10 at 2^5 and 2^6
(`records/small.txt`, 11 rounds of 200 calls). That is long division, whose code this change does
not touch. Its machine code is identical in the two binaries except for relocations and its
address. Classical `gcd` over BN254, also untouched, reads 1.01–1.04 in the same binaries
(`records/layout-control.txt`). We read it as code placement, not as a cost of the change.

## 3. Against FLINT and NTL

The #1206 harness at `THREADS` = 1 and 4, outputs compared byte for byte before timing
(`records/harness.md`, 2 rounds). Zeebra ÷ FLINT for `divrem`:

| field | threads | 2^14 | 2^15 | 2^16 | 2^17 | 2^18 |
|---|--:|--:|--:|--:|--:|--:|
| Goldilocks | 1 | 0.81 | 0.77 | **0.74** | 0.73 | 0.71 |
| Goldilocks | 4 | 1.46 | 1.33 | 1.17 | 1.03 | 0.95 |
| KoalaBear | 1 | 1.00 | 1.06 | 0.97 | 0.91 | 0.88 |
| KoalaBear | 4 | 1.13 | 1.25 | 1.10 | 0.92 | 0.83 |
| 2^64 − 59 | 1 | 3.68 | 3.63 | 3.57 | 3.39 | 3.39 |
| 2^64 − 59 | 4 | 4.37 | 4.53 | 4.65 | 4.72 | 4.49 |

Zeebra is ahead of NTL in every Goldilocks and KoalaBear cell (0.09–0.45).

- At 4 threads over Goldilocks and KoalaBear the small sizes trail FLINT. The early doublings are
  below a team's grain (#2546) and run on one thread.
- Over `2^64 - 59` division now costs what the product does. `mulfft` itself is 3.6–3.7× FLINT at
  1 thread and 4.9–5.2× at 4. That is the multi-modular product's cost (three 64-bit primes, each
  a full transform), not the division's, and is #2570.

## 4. Gate

*Goldilocks `divrem` at 2^16 at most 1.5× FLINT at 1 thread, the result identical to today's, and
no size slower than today by more than 1.02×.* Met on this laptop: 0.74×. Every cell from 2^8 to
2^18 is faster than `main`. Below the Newton crossover the route is unchanged. There BN254
long division reads 1.06–1.10, which §2 attributes to code placement. The tests:

- `div_with_remainder::tests::test_the_cyclic_newton_route_recovers_the_quotient_and_remainder`:
  quotients of `N - 1`, `N` and `N + 1` coefficients against divisors of `k`, `k/3` and `2k`, on 1
  and 3 workers. It covers Goldilocks, KoalaBear, `2^64 - 59` through the auxiliary primes, and
  `GF(7681)`, whose two-adicity of 9 puts 512 points in the field, 1024–2048 on the linear products
  and 4096 through the primes. The route is asserted taken.
- `test_the_cyclic_newton_route_agrees_with_long_division_and_the_linear_route`: long division
  and `karatsuba_only` either side of the crossover.
- `test_invert_mod_xk_is_the_inverse_across_the_cyclic_sizes`, and
  `fft::cyclic::tests` against the folded linear product. The crossovers are read from
  `fft_multiplication_crossover`, so no test assumes aarch64's packed KoalaBear row.
- `poly::univariate::product::tests::test_the_primitives_built_on_the_product_agree_with_the_karatsuba_route`
  still holds for `divrem` and `quotient` over Goldilocks and `2^64 - 59`.
