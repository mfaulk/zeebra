# #2550: a worker count for the transform product and Newton division

**Verdict:** adopted. `ProductOptions { workers }` reaches the transform product
(`multiply_over_domain_with`, `try_multiply_multimodular_with`), `multiply_with` and Newton
division (`div_with_remainder_with`). At 2^16 over Goldilocks, 4 workers make `mulfft` 2.36× and
`divrem` 2.01× faster than 1, against the gate's 1.8×. At 1 worker every cell reads 0.92–1.01 of
`main`, inside the spread between runs, and the one-worker code path is the old one. Development
figures; the 16–64-worker read is the bench host's (#2005's session).

**Measured at:** Zeebra `0e09e577` (tag `measured/2550-product-workers`) against `b9a2a7f6`, its
base on `main`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0,
`cargo build --release` (thin LTO, 16 codegen units), unpinned and unreserved, no concurrent
build, load average 3.6–5.4 from other agents' sessions, 2026-12-27. The two binaries run
alternately, 5 rounds of 5 calls per cell. FLINT 3.6.0 and NTL 11.6.0 from Homebrew. Records:
[`research/2550-product-workers/`](../../research/2550-product-workers/README.md).

**Issue:** #2550, from #2428's laptop stage
([`2428-primitive-axes.md`](2428-primitive-axes.md) §3). Built on #2546 (the parallel transform
on the field's own row, with a per-size grain), #2545 and #2547.

## 1. What changed

- `ProductOptions` (in `src/fft/multiply.rs`) holds `workers`, 1 by default, with
  `with_workers`, following `BorderBatch::with_workers`. Zero and one both mean the calling
  thread. It is a value passed to each call, not a global.
- `multiply_over_domain_with`: on a power-of-two power sequence the two forward transforms run
  at once, each on half the workers, through `FiniteField::run_concurrent`. Each runs the
  blocked driver on the field's own row with #2546's team. The pointwise product is then split
  across as many members as a transform of that size would take, and the inverse runs as
  `interpolate_parallel`. The concurrent route is taken only where a transform of the domain would
  itself get a team, so small products stay on the calling thread.
- `try_multiply_multimodular_with`: the residue products modulo the 2 or 3 auxiliary primes are
  independent, so up to one member per prime computes them at once (`util::team::map`). The
  leftover workers go to each residue product's own transforms. Garner recombination stays serial.
- `multiply_with` is `multiply` on those two. `div_with_remainder_with` passes the options to
  every product of the Newton route (the inversion's two products per doubling, the quotient
  product and the remainder product) through the univariate layer's dispatcher
  (`multiply_coefficients_with`). The route choice (long division or Newton, Karatsuba or a
  transform) is unchanged, so the answer and the work are the same.
- At one worker `multiply_over_domain_with` runs the old code verbatim. A first version sent one
  worker through the new structure, and KoalaBear `mulfft` at 2^14 read 1.3–2.3% slower in three
  interleaved runs. Restoring the old path closed that gap.

## 2. Worker scaling

`research/2550-product-workers/run.sh`, `records/summary.md`. Time at 1 worker over time at k,
with the head ÷ base column at 1 worker:

| field | primitive | n | head ÷ base at 1 | 1 ÷ 2 | 1 ÷ 4 | 1 ÷ 8 |
|---|---|--:|--:|--:|--:|--:|
| Goldilocks | `mulfft` | 2^14 | 1.001 | 1.47 | 1.60 | 1.65 |
| Goldilocks | `mulfft` | 2^16 | 0.999 | 1.70 | **2.36** | 2.68 |
| Goldilocks | `divrem` | 2^14 | 0.996 | 1.33 | 1.43 | 1.40 |
| Goldilocks | `divrem` | 2^16 | 1.011 | 1.57 | **2.01** | 2.15 |
| KoalaBear | `mulfft` | 2^14 | 0.999 | 1.06 | 1.08 | 1.05 |
| KoalaBear | `mulfft` | 2^16 | 0.994 | 1.39 | 1.60 | 1.45 |
| KoalaBear | `divrem` | 2^14 | 0.922 | 1.03 | 1.01 | 1.00 |
| KoalaBear | `divrem` | 2^16 | 1.000 | 1.26 | 1.35 | 1.29 |
| 2^64 − 59 | `mulfft` | 2^14 | 0.963 | 1.43 | 2.08 | 2.43 |
| 2^64 − 59 | `mulfft` | 2^16 | 0.985 | 1.45 | 2.13 | 2.86 |
| 2^64 − 59 | `divrem` | 2^14 | 0.971 | 1.36 | 1.82 | 2.03 |
| 2^64 − 59 | `divrem` | 2^16 | 0.983 | 1.42 | 2.04 | 2.57 |

- No cell is slower at k workers than at 1. A first version gave the pointwise product one
  member per worker. KoalaBear `mulfft` at 2^14 on 8 workers was then 0.89 of one worker, its team
  of eight costing more to start than 2^15 four-byte products. Sizing that team as the
  transform's (`0e09e577`) put the cell at 1.05.
- KoalaBear gains least. Its packed transform is 2–3× cheaper per point than Goldilocks's, so a
  team pays only from a larger size (#2546's grain of 2^14 points per member). A product of two
  2^14 operands has 2^15 points, one team of two. FLINT and NTL do not scale over KoalaBear
  either (#2428: 0.74–1.2).
- Division scales less than the product. The Newton iteration's early doublings are below a
  team's grain and run on one thread, and their products are sequential.
- The multi-modular field scales best: its 3 residue products are independent work before any
  transform is split.
- At 1 worker, KoalaBear `divrem` at 2^14 is 0.922 and 2^64 − 59 0.96–0.98. Both are on the old
  code path. The KoalaBear cell's base arm read 3.27–3.31 ms in this run and 3.05 ms in the
  harness. Read them as the spread between runs, not as gains.

## 3. Against FLINT and NTL at equal thread counts

The #1206 harness at `THREADS` = 1, 2, 4, 8, outputs compared byte for byte before timing
(`records/harness.md`, 2 rounds). Zeebra ÷ FLINT:

| field | primitive | n | 1 | 2 | 4 | 8 |
|---|---|--:|--:|--:|--:|--:|
| Goldilocks | `mulfft` | 2^16 | 0.86 | 0.81 | 1.08 | 1.02 |
| Goldilocks | `divrem` | 2^16 | 2.32 | 2.18 | 3.11 | 2.90 |
| KoalaBear | `mulfft` | 2^16 | 1.23 | 1.22 | 1.09 | 1.18 |
| KoalaBear | `divrem` | 2^16 | 2.76 | 2.79 | 2.55 | 2.64 |

#2428 measured Goldilocks `mulfft` at 3.18 → 6.33 and `divrem` at 4.82 → 9.20 from 1 to 8
threads, before #2545, #2546 and #2547. The product now holds level with FLINT at every thread
count. Division stays 2.2–3.1× behind. That gap is the serial cost of the Newton route: on one
thread, `divrem` is 8.0× `mulfft` in Zeebra and 3.0× in FLINT.

## 4. Gate

*Goldilocks `mulfft` and `divrem` at 2^16 at least 1.8× faster at 4 workers than at 1, and
nothing slower at 1 worker than today.* Met on this laptop: 2.36× and 2.01×. Every 1-worker cell
is within 0.92–1.011 of `main`, and the 1-worker path is the code `main` runs. The 16–64-worker
read is left for the bench host (#2005's session): `run.sh` with `THREADS_LIST="1 16 32 64"`.
