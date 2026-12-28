# #2570: the multi-modular product over five 31-bit primes

**Verdict:** adopted. Where the 31-bit transform has a packed kernel (aarch64), the multi-modular
product runs over five 31-bit NTT primes instead of three 64-bit ones, and three instead of two for
Mersenne-31. Over `2^64 - 59` at 2^16 on one thread, `mulfft` is 1.74× FLINT (gate: at most 2×),
down from 3.70×. Every cell over `2^64 - 59` and Mersenne-31 from 2^14 to 2^18, at 1 and 4
workers, is 0.44–0.54× of `main` for `mulfft` and 0.50–0.94× for `divrem`. Goldilocks and KoalaBear
read 0.64–0.97× from a faster `powers_of`. Outputs match FLINT's and NTL's byte for byte in
every harness cell, and the 64-bit route's at 2^16.
Development figures; x86-64 keeps the 64-bit primes until the bench host has read the 31-bit
scalar transform against them.

**Measured at:** Zeebra `e4bf6b3e` (tag `measured/2570-multimodular-product`) against `6bdbc5ad`,
its base on `main`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0,
`cargo build --release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`
on both arms, unpinned and unreserved, no build of ours running, load average 3.3–9.2 from other
agents' sessions, 2026-12-27. The two binaries run alternately, 5 rounds of 5 calls per cell, the
order swapped each round. FLINT 3.6.0 and NTL 11.6.0 from Homebrew. Records:
[`research/2570-multimodular-product/`](../../research/2570-multimodular-product/README.md).

**Issue:** #2570, from #2567's laptop read
([`2567-middle-product-division.md`](2567-middle-product-division.md) §3): over `2^64 - 59`
`mulfft` was 3.6–3.7× FLINT at 1 thread and 4.9–5.2× at 4, where the in-field Goldilocks product
is 0.86–0.90×.

## 1. Where the time went

`sample` on `try_multiply_multimodular` at 2^16 over `2^64 - 59`, one worker
(`records/profile.md`):

| part | 3 × 64-bit primes | 5 × 31-bit primes |
|---|--:|--:|
| transforms (2 forward + 1 inverse per prime) | 79% | 61% |
| domain tables (`powers_of`, one per prime) | 7% | 6% |
| lift, pointwise product, output, allocation | 2% | 14% |
| Garner recombination | 12% | 16% |
| one call | 18.3 ms | 8.3 ms |

The product was nine transforms of 2^17 points. The Goldilocks prime took 23% of the time and each
Montgomery prime 32%. A Montgomery transform at 64 bits costs more than Goldilocks', which costs
about what FLINT's whole product does. Fewer or cheaper transforms were the only large lever.

## 2. What FLINT does

FLINT 3 multiplies over a word modulus with `fft_small` (`_nmod_poly_mul_mid_mpn_ctx`,
`fft_small.h`). Its NTT primes are held as doubles, about 50 bits each, and its butterflies run
four lanes of double-precision fused multiply-adds. Twiddle tables live in a thread-local context
that grows and is kept between calls, and up to 8 primes take part in its CRT. For a 64-bit modulus
at 2^16 the bound is `2^16 (p - 1)^2 < 2^144`, so three such primes suffice. FLINT runs the same
code for Goldilocks and `2^64 - 59`, which is why it reads 4.8–5.0 ms on both at 2^16.

## 3. What changed

- **Five 31-bit primes.** `SMALL_PRIMES` are the five largest primes `k 2^s + 1` below `2^31` with
  `s >= 22`: KoalaBear, `63 2^25 + 1`, `249 2^23 + 1`, `483 2^22 + 1` and BabyBear. Their product
  passes `2^154`, which covers a 64-bit modulus to `2^26` terms. The packed NEON kernel (#1208)
  serves each, at about 2.6× the per-point speed of a 64-bit transform. Five of them cost about
  two 64-bit primes. The planner (`Primes::choose`) takes them when
  `PrimeFieldElement32::packed_butterflies()` holds, the size is at most 2^22 points, and they need
  fewer than three times as many primes as the 64-bit set. The bound is checked exactly as before,
  against their product. Otherwise the 64-bit primes run as before: on x86-64, past 2^22 points,
  and for a bound between `2^62` and `2^64`, where one 64-bit prime beats three small ones.
- **Words in, words out.** Each small prime's operands enter as stored words
  (`PrimeFieldElement32::from_raw`). The inverse transform's `1/N` is folded into one operand's
  lift, so the residues come out canonical with no conversion pass. An indirect call per
  coefficient through `WordRepresentation`'s function pointers cost 2% and was removed.
- **Garner a digit at a time.** Digit `v_k` is `r_k / M_k - sum_(j < k) v_j M_j / M_k mod q_k`: one
  sum of 31-bit products in a `u64`, with one carry put back at five primes, and one remainder. The
  digits then meet `M_j mod p` in a `u128` and are reduced into the field once. Done coefficient by
  coefficient, the chain of five dependent digits made Garner 22% of the call. Done a digit at a
  time over blocks of 256 coefficients, it is 16%.
- **`powers_of`** runs eight independent chains of products in place of one, so the table no longer
  waits on a multiplication's latency per entry. The values are the same. Every transform product
  builds one, which is where the Goldilocks and KoalaBear gains in §4 come from.

Ideas not taken: caching the domain tables between calls, as FLINT does (6% here); 50-bit primes in
double precision, FLINT's design, which would need three primes instead of five but a new kernel;
and sharing work between the primes' forward transforms, which have nothing in common past the
lift.

## 4. Against `main`

`records/summary.md`. Head ÷ base, medians of 5 processes:

| field | primitive | workers | 2^14 | 2^15 | 2^16 | 2^17 | 2^18 |
|---|---|--:|--:|--:|--:|--:|--:|
| `2^64 - 59` | `mulfft` | 1 | 0.483 | 0.454 | 0.457 | 0.441 | 0.457 |
| `2^64 - 59` | `mulfft` | 4 | 0.538 | 0.504 | 0.499 | 0.504 | 0.517 |
| `2^64 - 59` | `divrem` | 1 | 0.561 | 0.548 | 0.515 | 0.507 | 0.499 |
| `2^64 - 59` | `divrem` | 4 | 0.652 | 0.617 | 0.584 | 0.580 | 0.568 |
| Mersenne-31 | `mulfft` | 1 | 0.472 | 0.451 | 0.443 | 0.435 | 0.438 |
| Mersenne-31 | `mulfft` | 4 | 0.503 | 0.475 | 0.488 | 0.499 | 0.507 |
| Mersenne-31 | `divrem` | 1 | 0.884 | 0.708 | 0.602 | 0.549 | 0.512 |
| Mersenne-31 | `divrem` | 4 | 0.935 | 0.810 | 0.702 | 0.632 | 0.589 |
| Goldilocks | `mulfft` | 1 | 0.918 | 0.931 | 0.945 | 0.937 | 0.972 |
| Goldilocks | `mulfft` | 4 | 0.827 | 0.859 | 0.852 | 0.868 | 0.853 |
| Goldilocks | `divrem` | 1 | 0.923 | 0.926 | 0.929 | 0.935 | 0.944 |
| Goldilocks | `divrem` | 4 | 0.944 | 0.904 | 0.904 | 0.890 | 0.885 |
| KoalaBear | `mulfft` | 1 | 0.809 | 0.779 | 0.812 | 0.818 | 0.807 |
| KoalaBear | `mulfft` | 4 | 0.848 | 0.729 | 0.740 | 0.652 | 0.637 |
| KoalaBear | `divrem` | 1 | 0.917 | 0.784 | 0.797 | 0.806 | 0.821 |
| KoalaBear | `divrem` | 4 | 0.782 | 0.929 | 0.697 | 0.775 | 0.737 |

No cell is slower. Three cells have one round above 1 among five: Goldilocks `mulfft` at 2^16 on
4 workers (1.20, median 0.85), at 2^18 on one (1.15, median 0.97), and KoalaBear `divrem` at 2^14
on one (3.78, one slow base process). The other rounds of those cells are all below 1.

- Mersenne-31 `divrem` gains least at 2^14. There its Newton products are below the 4-byte
  multi-modular crossover of 32 768 and take Karatsuba, which this change does not touch.
- The 31-bit primes scale less at 4 workers than the 64-bit ones did: five primes on four members
  take two rounds, where three took one. The product is still twice as fast as before at 4 workers.
- Goldilocks and KoalaBear take neither route. Their gain is `powers_of`. A KoalaBear table of
  2^17 entries was a chain of 2^17 dependent Montgomery products, about a fifth of its product.

## 5. Against FLINT and NTL

The #1206 harness at `THREADS` = 1 and 4, outputs compared byte for byte before timing
(`records/harness.md`, 2 rounds). Zeebra ÷ FLINT:

| field | primitive | threads | 2^14 | 2^15 | 2^16 | 2^17 | 2^18 |
|---|---|--:|--:|--:|--:|--:|--:|
| `2^64 - 59` | `mulfft` | 1 | 1.82 | 1.74 | **1.74** | 1.71 | 1.75 |
| `2^64 - 59` | `mulfft` | 4 | 2.90 | 2.70 | 2.64 | 2.64 | 2.63 |
| `2^64 - 59` | `divrem` | 1 | 2.04 | 1.98 | 1.89 | 1.78 | 1.72 |
| `2^64 - 59` | `divrem` | 4 | 2.62 | 2.68 | 2.42 | 2.05 | 2.63 |
| Mersenne-31 | `mulfft` | 1 | 1.82 | 1.77 | 1.70 | 1.78 | 1.66 |
| Mersenne-31 | `mulfft` | 4 | 2.12 | 1.54 | 1.65 | 1.63 | 1.84 |
| Mersenne-31 | `divrem` | 1 | 4.66 | 2.83 | 2.28 | 1.94 | 1.72 |
| Goldilocks | `mulfft` | 1 | 0.82 | 0.84 | 0.83 | 0.83 | 0.83 |

Over `2^64 - 59` Zeebra is now ahead of NTL at one thread (0.57–0.81) and within 1.17 of it at
four. The remaining factor of 1.7 against FLINT is about its prime count: five 31-bit transforms
against three 50-bit ones is 5/3. From 1 to 4 threads FLINT's product gets 3.1× faster at 2^16
and Zeebra's 2.0×, so the gap widens to 2.6×.

## 6. Gate

*`mulfft` over `2^64 - 59` at 2^16 at most 2× FLINT at 1 thread, outputs identical, no size
slower than 1.02×.* Met on this laptop: 1.74×, from 3.70×. The harness compared every output with
FLINT's and NTL's byte for byte, and the 64-bit primes' output at 2^16 (`f120a46d`) is
byte-identical to the head's. Every
cell of §4 is faster than `main`. The tests:

- `test_every_prime_set_agrees_with_schoolbook`: every prime count of both sets, from the bound's
  up to all of them, on 1 and 3 workers. It runs over `2^64 - 59`, a 61-bit prime, Mersenne-31 in
  both widths, `GF(1091)` and `GF(7)`. The route is chosen by hand, so x86-64 runs the 31-bit
  primes too.
- `test_the_small_primes_recover_worst_case_coefficients`, `test_the_small_prime_count_follows_the_bound`
  (each prefix's switch point, found from its product) and
  `test_one_small_prime_fewer_than_the_bound_requires_is_wrong`.
- `test_the_planner_takes_the_small_primes_where_they_are_packed`, which reads the route through
  `packed_butterflies`. No test assumes aarch64.
- `test_the_cyclic_product_agrees_on_either_set`, for Newton division's cyclic products (#2567).
- `test_powers_of_every_length_around_the_chains`.

## 7. What is left

- The multi-modular crossovers (`multimodular_multiplication_crossover`: 4 096 for 8-byte fields,
  32 768 for 4-byte) were measured against the 64-bit primes. On aarch64 the route is now twice as
  fast, so both are probably too high, the 4-byte one most: Mersenne-31 `divrem` at 2^14 is 4.66×
  FLINT. #2578 re-measures them.
- x86-64 keeps the 64-bit primes. Whether the five 31-bit primes on the scalar 32-bit transform
  beat them there is a bench-host read. The route is `Primes::choose`.
