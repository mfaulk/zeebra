# #2549: allocation churn in half-GCD and subproduct-tree interpolation

**Verdict:** adopted. At 2^16, `gcd` allocates 11.9× less over KoalaBear and 14.6× less over
Goldilocks, and `interpolate` 85× and 33× less (the gate is 10×). `gcd` runs 1.53× and 1.36×
faster, and `interpolate` 1.13× on both fields. The gate asked for 1.15× on `gcd` or
`interpolate` per field, and `gcd` meets it on both. `xgcd` and the half-GCD `resultant` share
the kernel and gain as much as `gcd` does. Every output is byte-identical to the base. Removing
the allocations alone bought 1.14× on Goldilocks `gcd`. The rest came from 2×2 matrix products
that share their transforms, and from transform domains built once per call rather than once
per product. Development figures.

**Measured at:** Zeebra `8517ab4f` against its base `416e2b18` (origin/main, which includes
#2548's resultant dispatch), with the intermediate `d70f3239`. Apple M4 Pro (aarch64), macOS
15.7.3, rustc 1.95.0, `--release` (thin LTO, 16 codegen units) on both arms, one worker,
unpinned and unreserved, load average 4–9, 2026-12-27. These are **development figures**: two
binaries of `examples/univariate_primitives` run on #1206's jobs, arm order alternating by round,
7 rounds of 5 timed calls each, plus one call counted by the example's allocator. Records:
[`research/2549-alloc-churn/`](../../research/2549-alloc-churn/README.md). The branch was then
rebased onto `b9a2a7f6` (#2545–#2547's transform changes), and `52a1a9c7` was re-read against
that base on the four gate jobs (§2, last table).

**Issue:** #2549, from #2428's allocation axis ([`2428-primitive-axes.md`](2428-primitive-axes.md)).
**Follow-ups:** #2560 (re-sweep the half-GCD crossovers and base case, now that half-GCD is
faster) and #2561 (the Karatsuba subproduct tree, which fields without a transform root take, still
churns).

## 1. Where the allocations came from

A counting allocator that sampled every 37th allocation's backtrace (a throwaway example, not
committed) ranked the sources. These are the base's sources, with what replaced each:

| route | source | fix |
|---|---|---|
| half-GCD base case | a quotient, a remainder and two matrix entries per Euclidean step, through `div_with_remainder` and `Transition::push_step`. One step per degree dropped, so about 10 allocations per degree. | `classical_reduce` steps in place: long division into the dividend's buffer, the matrix update `top -= q * bottom` in place, buffers sized once. |
| half-GCD recursion | `Add`/`Sub` copied every result twice (`new(&vec)`). `compose` and `apply` summed into fresh polynomials. `lift` built shifted sums. Every transform product rebuilt its root and twiddle table. Every Karatsuba product allocated its own arena. | `Add`/`Sub` trim in place. Sums go into an owned operand. `ProductCache` keeps the domains and the arena for the whole call. `push_step` subtracts small quotients in place. |
| half-GCD matrices | `compose` formed 8 products (24 transforms), `apply` 4 (12). | `sums_of_products_in`: each entry transformed once and each sum inverted once, 12 and 8 transforms, when the largest product takes the in-field transform in one block. |
| transform tree | a `Vec` per node per level in build, remainder and combine. `divide_long`'s quotient and remainder at each small node. Two forward transforms per product. | Levels stored flat (two allocations per level). Small nodes write into the level through `multiply_karatsuba_into` and an in-place monic long division. Transform nodes reuse three buffers. |

An uncommitted build with only the base-case change already took KoalaBear `gcd` at 2^16 from
765 873 to 141 255 allocations. The base case was five sixths of the churn. What is left at 2^16
(64 422 and 50 299) is mostly inside the transform (`src/fft`, untouched here: its blocked driver
allocates per call), Newton division at the full-length steps, and `multiply_blocked`'s operand
copies.

## 2. Before and after

Medians over 7 rounds. The speed-up is the median of the per-round ratios. The allocation
columns are one counted call, identical in every round. Peak is live heap above the operands.

| job | base ms | new ms | speed-up | base allocs | new allocs | fewer | base MiB allocated | new MiB allocated | base peak MiB | new peak MiB |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| koalabear-gcd-65536 | 169.4 | 111.3 | 1.53× | 765,873 | 64,422 | 11.9× | 425 | 181 | 3.0 | 3.8 |
| koalabear-interpolate-65536 | 184.4 | 163.6 | 1.13× | 599,249 | 7,041 | 85.1× | 132 | 116 | 15.8 | 12.0 |
| goldilocks-gcd-65536 | 359.8 | 263.6 | 1.36× | 736,297 | 50,299 | 14.6× | 665 | 224 | 5.8 | 7.4 |
| goldilocks-interpolate-65536 | 291.3 | 258.4 | 1.13× | 620,509 | 18,905 | 32.8× | 188 | 152 | 28.2 | 21.0 |
| koalabear-gcd-8192 | 14.9 | 10.3 | 1.45× | 93,334 | 7,179 | 13.0× | 34 | 12 | 0.4 | 0.5 |
| koalabear-interpolate-8192 | 19.2 | 16.7 | 1.15× | 74,829 | 1,081 | 69.2× | 10 | 8 | 1.8 | 1.4 |
| goldilocks-gcd-8192 | 26.7 | 20.5 | 1.31× | 90,173 | 5,740 | 15.7× | 56 | 15 | 0.7 | 1.0 |
| goldilocks-interpolate-8192 | 23.0 | 18.9 | 1.22× | 77,541 | 2,629 | 29.5× | 17 | 14 | 3.2 | 2.4 |
| koalabear-xgcd-65536 | 191.5 | 124.9 | 1.54× | 768,372 | 65,167 | 11.8× | 483 | 218 | 4.1 | 4.6 |
| goldilocks-xgcd-65536 | 435.5 | 321.9 | 1.35× | 738,277 | 50,746 | 14.5× | 749 | 272 | 8.0 | 9.0 |
| koalabear-resultant-65536 | 170.5 | 111.6 | 1.53× | 765,886 | 64,435 | 11.9× | 429 | 185 | 3.5 | 4.3 |
| goldilocks-resultant-65536 | 361.2 | 265.0 | 1.36× | 736,310 | 50,312 | 14.6× | 669 | 228 | 6.2 | 7.9 |
| p64m59-gcd-65536 | 884.7 | 854.9 | 1.03× | 732,807 | 52,771 | 13.9× | 726 | 353 | 6.2 | 6.0 |
| p64m59-interpolate-65536 | 907.9 | 909.3 | 1.00× | 1,022,947 | 958,909 | 1.1× | 523 | 516 | 20.8 | 20.8 |

`records/summary.md` has every row, including `xgcd` and `resultant` at 8192 (1.30–1.46×).

**The allocation work alone.** `d70f3239`, the branch before the shared matrix transforms, measured
1.37× (KoalaBear) and 1.14× (Goldilocks) on `gcd` at 2^16, against the same base in the same
session (`records/summary-d70f3239.md`). A `sample` profile of that build over Goldilocks `gcd`
put 55% of the time in `transform_in_place` and 28% in `karatsuba_into`, with allocation
nowhere near the top. Once the allocations were gone the products were the cost, so the last
commit halves the transforms in the matrix products rather than removing more allocations.

**Peak heap rises slightly on `gcd`** (5.8 → 7.4 MiB over Goldilocks at 2^16): a shared matrix
product holds the eight transformed entries at once, where separate products held two. It falls
on `interpolate` (28.2 → 21.0 MiB), where the per-node `Vec` headers and slack are gone.

**After the rebase.** On `b9a2a7f6`, whose transforms now wrap products a few coefficients past a
power of two and run the blocked 64-bit driver on aarch64, the same change reads as follows: 5 rounds,
load average 3–4, `records/summary-52a1a9c7.md`. The new transform code allocates more per call
on both arms, so the allocation ratio is lower than above, but every row still clears the gate.

| job | base ms | new ms | speed-up | base allocs | new allocs | fewer |
|---|--:|--:|--:|--:|--:|--:|
| koalabear-gcd-65536 | 163.2 | 114.4 | 1.42× | 771,851 | 74,894 | 10.3× |
| koalabear-interpolate-65536 | 180.6 | 160.3 | 1.13× | 599,249 | 7,041 | 85.1× |
| goldilocks-gcd-65536 | 311.7 | 247.1 | 1.26× | 746,071 | 59,894 | 12.5× |
| goldilocks-interpolate-65536 | 235.1 | 203.7 | 1.16× | 638,495 | 36,891 | 17.3× |

**2^64 − 59.** `gcd` gains only 1.03×. Its products take the multi-modular transform, which
`sums_of_products_in` does not share, so only the allocation savings apply. `interpolate` over
that field takes the Karatsuba `SubproductTree`, which this change does not touch (#2561).

## 3. What did not change

- No dispatch constant moved. The half-GCD crossovers (`gcd` 6144 / 3072 / 1536, `xgcd`,
  `partial_bezout`, the resultant's 3072 / 3584 / 1024 from #2548) and `HALF_GCD_BASE_CASE = 64`
  were measured against the slower kernel, so each is now probably too high. #2560 re-sweeps them.
- Classical Euclid below the crossovers, the resultant's two-buffer Euclidean kernel (#2548), and
  `src/fft` are untouched.
- Every route computes the same polynomial. The harness compared every job's output with the
  base's byte for byte, and the lib's differential tests (`gcd`, `xgcd`, `partial_bezout`, the
  resultant routes, the transform tree against the Karatsuba tree at thresholds 0 to `usize::MAX`)
  pass. `sums_of_products_in` has its own test on both sides of the transform.
