# #2428: input structure, worker count and allocation on the FLINT and NTL primitive map

**Verdict:** reference. Structure moves Zeebra's ratio on one row, in Zeebra's favour (a tiny
squarefree part: 0.2–0.8× FLINT from 2^13). Worker count moves it only over Goldilocks, where
FLINT and NTL parallelize the product and Zeebra does not (3.2× → 6.3× FLINT at 8 threads). The
largest rows on the map are not about structure: the public `resultant` is still Euclidean (21×
FLINT at 2^16), a degree-2^k product pads to four times its length (1.9–2.3× slower than degree
2^k − 1), and Zeebra's non-power-of-two transforms cost more than padding. Six issues filed (§6).
Development figures; the pinned read and 16–64 workers ride on #2005.

**Measured at:** `31cc9753` (branch `research/2428-primitive-axes`; the example binary was built
from `35b9adac`, which differs only in `research/2428-primitive-axes/run.sh`). Apple M4 Pro
(aarch64, 14 cores, 48 GB), macOS 15.6, `--release` with thin LTO and 16 codegen units
(`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`), Homebrew FLINT 3.6.0
and NTL 11.6.0, 2026-12-27. **Unpinned and unreserved**, with other agents' builds running (load
average 4–9, `records/load.txt`): these are development figures, and only the ratios within a row
carry over. No `taskset`, no `peak_resident_bytes` (Linux only); memory is `getrusage`'s
`ru_maxrss` and a counting global allocator. Records:
[`research/2428-primitive-axes/`](../../research/2428-primitive-axes/README.md).

## 1. What was added to the #1206 harness

The harness is #1206's (`univariate-primitives-comparison.md` §1): one process per arm on the same
job file, agreement byte for byte with Zeebra before any timing, rotated arm order. Nothing was
written beside it. The three axes are new arguments:

- **Structure** (`export structure=`, harness `STRUCTURES`). `dense` is #1206's operands, with
  #1206's seeds. `sparse16` and `sparse256` keep each interior coefficient with probability 1/16
  or 1/256. The planted structures are gcd-shaped pairs (a of degree n, b of degree n − 1):
  `gcdhalf` shares a monic factor of degree n/2, `gcdone` one root, `gcdnear` is `gcdhalf` with a
  random quadratic added to a, so the remainder sequence drops from about n/2 to below 3 in one
  step, and `sqfree` is `a = s^(n/4)`, `b = a'` for a random quartic s. Every operand is built by
  the example's own code, the planted products by a schoolbook loop, never by a library under
  test. Each planted row also checks its invariant on Zeebra's output (gcd degree n/2, 1, 0 or
  n − 4; resultant zero or not) before timing.
- **Workers** (`THREADS`, passed to every arm as `PRIMITIVE_THREADS`): FLINT's
  `flint_set_num_threads`, NTL's `SetNumThreads`, and the `workers` of Zeebra's one parallel
  univariate primitive, the transform (`evaluate_parallel`), added as `ntt`.
- **Allocation** (`RECORDS`, one JSONL line per row and arm). Every arm reports its first call
  apart from the median of the rest, and `rss_growth_bytes`, the peak RSS after the calls minus
  before them, operands already built. Zeebra also reports the conversion from decimal
  (`convert_ns`, `convert_allocs`), precomputation kept outside the call (`ntt`'s domain), and, from
  one further untimed call under a counting allocator, `allocs`, `alloc_bytes` and
  `peak_heap_bytes`.

Fields: BabyBear, KoalaBear, Mersenne-31 (two-adicity 1), Goldilocks, and 2^64 − 59 (two-adicity
1). Degrees 2^10, 2^13, 2^16, and 2^15 at most for the planted pairs, whose schoolbook generation
is quadratic. Measurement took 12 minutes (`run.sh`, five sets). A first, larger plan was stopped
after 7 minutes because NTL's quadratic interpolation at 2^16 alone took 23 s a call; its rows
are not used.

### 1.1 The dense map has moved since #1206

#1225 routed `&a * &b` to the transform, #1226 added the multi-modular product, and #1208 packed
the 31-bit butterflies. The dense rows here are therefore the current map, not #1206's. KoalaBear
`mul` is 2.78× FLINT at 2^16 (#1206: 163× at 2^19 through Karatsuba), and `divrem` 3.69×.
Over 2^64 − 59, `mul` is still 9.7× and `divrem` 14.4×: #1226's product exists but sits at
4–10× FLINT's multi-prime FFT.

## 2. Input structure

Zeebra ÷ FLINT. The full table is in `records/summary.md`.

| primitive | field | n | dense | sparse16 | sparse256 | gcdhalf | gcdone | gcdnear | sqfree |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `gcd` | KoalaBear | 2^13 | 1.44 | 1.49 | 1.47 | 1.41 | 1.46 | 1.46 | **0.70** |
| `gcd` | Goldilocks | 2^13 | 1.32 | 1.34 | 1.33 | 1.29 | 1.32 | 1.34 | **0.60** |
| `gcd` | 2^64 − 59 | 2^13 | 2.38 | 2.41 | 2.38 | 2.56 | 2.38 | 2.33 | **0.82** |
| `resultant` | KoalaBear | 2^13 | 3.75 | 3.68 | 3.63 | 4.68 | 3.73 | 3.73 | **0.34** |
| `resultant` | Goldilocks | 2^13 | 2.59 | 2.60 | 2.41 | 3.10 | 2.62 | 2.56 | **0.28** |
| `mul` | 2^64 − 59 | 2^16 | 9.71 | 9.70 | 10.21 | | | | |
| `divrem` | KoalaBear | 2^16 | 3.69 | 3.73 | 3.78 | | | | |

At 2^15 (planted) and 2^16 (dense and sparse), gcd stays at 1.3–1.5× FLINT over the NTT fields and
2.1–3.4× over the two fields without a two-adic root. The resultant climbs to 4.7–21× whatever
the structure.

- **Sparsity moves nothing.** Neither side has a sparse univariate representation, so a sparse
  operand is a dense one with zeros. The largest move is gcd at n = 2^10 with sparse256 operands
  (about four interior terms), 1.33 → 1.92 over Goldilocks, on a call of 0.4 ms. Left: no
  algorithm on either side looks at the zeros.
- **A shared factor moves nothing for gcd.** `gcdhalf`, `gcdone` and `gcdnear` read like dense.
  The half-GCD recursion handles the early stop and the abnormal degree drop without a penalty on
  either side. Left.
- **A tiny squarefree part moves the ratio below 1.** On `gcd(s^m, (s^m)')` the remainder
  sequence ends after a handful of steps, and Zeebra's gcd stops with it: 0.33 ms at 2^15 on
  KoalaBear against FLINT's 0.74 and NTL's 4.5. That is 0.44× FLINT and 0.07× NTL, and the
  resultant is 0.23× and 0.04×. FLINT and NTL pay their half-GCD's setup on a problem that
  Euclid finishes at once. Left: Zeebra is ahead.
- **The resultant is the default kernel, not the structure.** The public `resultant` is Euclidean
  at every degree, while #1207's half-GCD kernel is reached only from the bivariate route. Dense
  KoalaBear is 3.75× FLINT at 2^13 and 21.3× at 2^16, at 14× Zeebra's own `gcd` on the same pair.
  Filed as #2548.

## 3. Worker count

Time at k threads ÷ time at 1, n = 2^16. Zeebra's products, division, gcd and interpolation have
no worker count, so their column is 1.00 ± 0.05 throughout and is omitted.

| primitive | field | FLINT 2 · 4 · 8 | NTL 2 · 4 · 8 | Zeebra ÷ FLINT at 1 → 8 |
|---|---|---|---|---|
| `mulfft` | Goldilocks | 0.66 · 0.52 · 0.51 | 0.65 · 0.58 · 0.52 | 3.18 → **6.33** |
| `divrem` | Goldilocks | 1.01 · 0.53 · 0.51 | 0.84 · 0.67 · 0.68 | 4.82 → **9.20** |
| `interpolate` | Goldilocks | 0.86 · 0.84 · 0.80 | — | 1.67 → 2.06 |
| `gcd` | Goldilocks | 0.89 · 0.90 · 0.90 | 0.94 · 0.93 · 0.97 | 1.38 → 1.51 |
| `mulfft` | KoalaBear | 0.74 · 0.97 · 0.80 | 1.11 · 1.08 · 1.03 | 2.67 → 3.40 |
| `divrem` | KoalaBear | 0.78 · 0.94 · 0.85 | 1.10 · 1.09 · 0.99 | 3.67 → 4.34 |

Over a 64-bit modulus both comparands roughly halve the product and the division by 4 threads.
Over KoalaBear neither scales, so the ratio stays put. Filed as #2550 (a worker count on the
transform product). It is blocked by #2546, because Zeebra's parallel transform itself is slower
than its serial one on the 31-bit fields:

| `ntt`, k workers ÷ 1 | 2^12: 2 · 4 · 8 | 2^16: 2 · 4 · 8 | 2^20: 2 · 4 · 8 |
|---|---|---|---|
| BabyBear | 4.6 · 8.1 · 21.9 | 1.50 · 1.15 · 1.77 | 1.05 · 0.62 · 0.54 |
| KoalaBear | 5.6 · 8.0 · 18.3 | 1.56 · 1.16 · 1.71 | 1.08 · 0.63 · 0.54 |
| Goldilocks | 0.99 · 2.37 · 5.05 | 0.36 · 0.28 · 0.38 | 0.27 · 0.15 · 0.13 |

`evaluate_parallel` runs the blocked driver with the scalar row, while the serial transform over
BabyBear and KoalaBear has run the packed row since #1208. It also accepts teams from 2^12, where
spawning costs more than the transform. Filed as #2546.

The Goldilocks column also shows something about the serial path. Two workers are 3.7× faster than
one at 2^20, which is more than a second core can buy. The serial transform over a field without
packed butterflies is the reference kernel, and the blocked driver with one worker beats it at
every size, by 0.77 (2^12) down to 0.51 (2^20) (`examples/ntt_layout.rs goldilocks`,
`records/ntt-layout-goldilocks.txt`). Filed as #2545. Over BN254 and BLS12-381 the same driver
reads 0.93–0.95 from 2^15 up, the same as #1367's x86 figures.

## 4. Allocation and memory

One thread, dense, n = 2^16, one steady-state call:

| primitive | field | allocations | allocated | peak live | RSS growth: Zeebra · FLINT · NTL | first ÷ median: Zeebra · FLINT |
|---|---|--:|--:|--:|---|---|
| `mul` | KoalaBear | 24 | 5.4 MiB | 5.1 MiB | 6.4 · 7.8 · 17.0 MiB | 1.04 · 1.31 |
| `mul` | Goldilocks | 9 | 10.0 MiB | 10.0 MiB | 14.3 · 12.5 · 18.6 MiB | 1.02 · 1.17 |
| `divrem` | Goldilocks | 303 | 65 MiB | 14.0 MiB | 62.1 · 11.6 · 39.8 MiB | 0.96 · 1.05 |
| `gcd` | KoalaBear | 765 873 | 425 MiB | 3.0 MiB | 13.3 · 25.9 · 12.1 MiB | 1.00 · 1.00 |
| `gcd` | Goldilocks | 736 297 | 665 MiB | 5.8 MiB | 29.2 · 27.5 · 45.1 MiB | 1.00 · 1.00 |
| `interpolate` | Goldilocks | 620 509 | 188 MiB | 28.2 MiB | 68.1 · 20.6 · — MiB | 1.00 · 1.00 |
| `resultant` | Goldilocks | 262 142 | 32 GiB | 2.0 MiB | 26.5 · 27.4 · 55.7 MiB | 1.00 · 1.00 |

- **The product is lean** at every size: 5–50 allocations. Its peak heap and FLINT's RSS growth
  are within 1.5× of each other.
- **Half-GCD and the subproduct tree churn.** About 11 allocations per degree in `gcd` and 9 per
  point in `interpolate`, with 100–150× the peak in bytes. The Euclidean `resultant` allocates
  one remainder per step, n − 1 of them, which comes to 32 GiB at 2^16. On macOS the churn shows
  up in RSS as well: Zeebra's RSS growth tracks bytes allocated more than the peak (`divrem`: 62
  MiB of RSS on a 14 MiB peak). Filed as #2549, and the resultant part as #2548.
- **No hidden precomputation in Zeebra.** Zeebra's first call is within 1.0–1.3× of its steady
  state, and 2.0× only at `mul` n = 2^10. FLINT's first call is 1.3–4.6× its steady state up to
  2^13, which is its transform context. A one-shot caller pays that, and a repeated one does not.
  `ntt`'s domain, the n powers of the root, is the one precomputation kept outside Zeebra's
  timer. At 2^16 it costs 1.7× the transform over the 31-bit fields (0.30 ms against 0.18) and
  0.7× over Goldilocks, so a caller that builds a domain per transform pays about double.
- **Conversion from text is 10× the product.** Parsing 2 × 2^16 decimal residues and building the
  polynomials takes 41 ms and 3.3 M allocations over KoalaBear (about 25 per element), against a
  3.8 ms product. It is outside every timer, on both sides. Left: it is the job format's cost,
  and no solve path parses decimal.

## 5. Non-power-of-two lengths

Zeebra does have transforms of length other than 2^k. `fft/prime_factor.rs` is Good–Thomas, with
the `O(m^2)` definition for an odd prime-power factor, and `fft/bluestein.rs` handles a prime
length through a power-of-two convolution. `evaluate` reaches both through any `FFTDomain` of
that size. **No product uses them.** `multiply`, the operator and the multi-modular product all
pad to the next power of two. What a non-power-of-two length costs today, by `ntt`:

| length | BabyBear | Goldilocks |
|---|--:|--:|
| 3·2^13 against 2^15 | 2.87× slower | 1.13× |
| 5·2^13 against 2^16 | 2.67× | 0.90× |
| 3·2^14 against 2^16 | 3.03× | 1.02× |
| 5·2^14 against 2^17 | 2.55× | 0.91× |
| 3·2^15 against 2^17 | 2.91× | 1.06× |

Over BabyBear the power-of-two transform is packed, while the prime-factor route is scalar and
copies strided sub-domains: 8 200 to 32 776 allocations a call, against 2 to 5 for a power of two.
Over Goldilocks the two are level. So no length would be cheaper today
by switching to it.

What padding costs the product is the `cliff` set. A product of two degree-n operands has 2n + 1
coefficients, so n = 2^k pads to 2^(k+2) where n = 2^k − 1 needs 2^(k+1):

| `mulfft` | 2^k − 1 → 2^k, Zeebra | FLINT | Zeebra ÷ FLINT, 2^k − 1 → 2^k |
|---|--:|--:|---|
| BabyBear | 1.90–2.18× | 1.17–1.28× | 1.5–1.7 → 2.6–2.7 |
| Goldilocks | 2.14–2.28× | 1.13–1.20× | 1.5–1.8 → 3.0–3.3 |
| Mersenne-31 | 1.57–2.21× | 1.16–1.40× | 6.4–8.2 → 10.3–11.2 |
| 2^64 − 59 | 2.03–2.11× | 1.13–1.23× | 5.1–5.7 → 9.5–10.0 |

That is the largest single move on the map that a caller can trigger by choice of degree, and a
degree that is a power of two is the common case. A mixed-radix transform would remove it, but
the table above shows the existing one costs more than the padding. The cheaper fix needs no new
transform. With n = 2^k, a cyclic product of length 2^(k+1) wraps exactly one coefficient,
`lc(a)·lc(b)`, which can be subtracted back. #2547 records that and the general 2^m + r case, the
split product, and a truncated transform. It is the "own piece of work" the issue anticipated.
#1226 is the multi-modular neighbour, and the Mersenne-31 and 2^64 − 59 rows inherit both.

## 6. Rows where the ratio moves, and what was done with each

| row | move | outcome |
|---|---|---|
| `resultant`, every field and structure | 1.8× (2^10) → 12–21× (2^16) | #2548: route to half-GCD above #1207's crossover |
| `mulfft` at n = 2^k | 1.9–2.3× against 2^k − 1 (NTT fields), 1.6–2.2× (multi-modular); FLINT 1.1–1.4× | #2547 |
| Goldilocks `mulfft`, `divrem` at 8 threads | 3.2 → 6.3, 4.8 → 9.2 | #2550, blocked by #2546 |
| `ntt` at 2–8 workers on the 31-bit fields | slower than serial up to 2^20; every field at 2^12 | #2546 |
| Goldilocks serial transform | the blocked driver at one worker is 1.3–2.0× faster | #2545 |
| `gcd`, `interpolate` allocations | 0.6–0.77 M allocations per call at 2^16 | #2549 |
| `sqfree` gcd and resultant | 0.2–0.8× FLINT from 2^13, 0.02–0.1× NTL | left: Zeebra ahead |
| sparse operands | at most 1.4×, only at n = 2^10 | left: no sparse representation on either side |
| `gcdhalf`, `gcdone`, `gcdnear` gcd | none | left |
| Mersenne-31 and 2^64 − 59 product, `divrem`, gcd | 2–14× at every structure | #1226, already open |
| decimal conversion | 10× the product, outside every timer | left: the job format, not a solve path |

## 7. What #2005 should add

- The same three sets on the bench host, pinned with `tools/benchlock.sh` and `taskset`
  (`research/2428-primitive-axes/run.sh`, which passes the harness's environment). The x86 build
  floor differs (Zeebra at `x86-64-v3`, FLINT with AVX2 fft_small), and #2545's and #2546's gates
  need the x86 read before the default changes there.
- `THREADS=16 32 64` on `mulfft`, `divrem`, `gcd` and `interpolate` over Goldilocks and
  KoalaBear, and on `ntt`. The laptop reaches 8, and its cores are not uniform.
- `peak_resident_bytes` beside `getrusage`, since Linux reports `VmHWM`. The allocation counts
  are platform-independent and need not be repeated.
