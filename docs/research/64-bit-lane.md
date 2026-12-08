# A 128-bit delayed-reduction lane for 64-bit primes (#1408)

**Verdict:** superseded by [the pinned lane read](reducer-column-scan.md). The 128-bit lane stays opt-in.

**Status:** the lane, its carry proof as tests and its wiring into the signature engine are in
(laptop stage, 2026-12-01). The engine's switch, `SigF4Options::prime64_lane`, is **off by
default**: the issue's acceptance read is the bench host's, against the column scan of #1407.
**That read rejected it as a default** ([`reducer-column-scan.md`](reducer-column-scan.md) §6).

**Measured at:** `dc49376b` (branch `perf/1408-u128-lane`) against `fb2c1966` (`origin/main`).
Apple M4 Pro laptop, unpinned, other agents' builds running (load average 5 to 18). rustc 1.95.0,
the crate's `release` profile (thin LTO, 16 codegen units), aarch64 with no `target-cpu`, through
a scratch driver calling `sig_f4_reported` with `research-sigf4` on. Every figure below is a
laptop figure at one worker and says nothing about x86: the
[CPU review](cpu-performance-review.md) §9.2 measured the same arithmetic as an instruction-count
gain on the Zen 3 bench host, and only the bench host settles the default.

## 1. What it is

A third width in `src/linalg/lane.rs` beside the small and 31-bit lanes
([31-bit-lane.md](31-bit-lane.md)): `u64` pivot values and `u128` working cells. With
`K = 2^128 mod p`, a product `raw(v) * (p - f)` is at most `(p - 1)^2`; on a carry out of the
128-bit add the wrapped sum is at most `(p - 1)^2 - 1`, and adding `K < p` leaves it below
`p^2 < 2^128`. So there is never a second carry, and a cell takes any number of products before its
one read. The proof is in the module's documentation; the tests check every step of it at
Goldilocks, 2^64 - 59 and 2^32 + 15.

`PrimeFieldElement64` offers the lane for `P >= 2^32` (`FiniteField::prime64_lane`). A read reduces
a whole `u128`: Goldilocks with its own reduction, a Montgomery modulus by folding the high word
modulo `p`, then `redc`, then a product with `R^2`. The signature engine takes it per batch under
the 31-bit lane's reuse rule (#1273), with its own threshold `prime64_lane_min_reuse` (4).

Through `LaneWorkspace` the lane also scans its columns from the row's first column to the furthest
tail any pivot reached, as both narrow lanes do. The figures below therefore measure the cells
*and* the scan of #1407 together, which is the "cells + scan" arm of §9.2, not its "cells only".

## 2. Dense rows cost memory and time at 25%

The narrow lanes store a pivot dense from 25% of its span. A dense `u64` row at that density takes
32 bytes per nonzero, twice the 16 of the `(u32, u64)` field row it replaces, and each zero still
costs a 16-byte cell and an add. Single runs of Katsura-12 over Goldilocks, lane on:

| Dense from | Wall s | Peak RSS MiB |
|---:|---:|---:|
| 25% | 1.85, 1.87 | 437, 447 |
| 50% | 1.38, 1.42 | 325, 284 |
| 67% | 1.37, 1.40 | 342, 338 |
| never | 1.37, 1.41 | 333, 335 |
| lane off | 2.98, 3.01 | 327, 349 |

Eco-12 over Goldilocks and 2^64 - 59, and Katsura-12 over 2^32 + 15, put 50% and "never" within
3% of each other in time. The lane uses 50% (`LaneKernel::DENSE_PERCENT_64`), where a dense row is
never larger than its field row; the bench host should read 50% against "never" before the
default flips.

## 3. Lane on against lane off

Seven rounds, the three arms' order rotated each round, one process per solve, at `dc49376b`.
`on` is the rule at 4 products per entry, `forced` the lane on every batch. Every arm of every row
returned the same basis digest.

| Row | Off, median s | On, median s | On/off | On, lane batches | Forced/off | Forced, lane batches | Peak RSS on/off |
|---|---:|---:|---:|---|---:|---|---:|
| `katsura-12@goldilocks` | 2.938 | 1.376 | 0.47 | 9/12 | 0.46 | 12/12 | 1.00 |
| `eco-12@goldilocks` | 1.404 | 0.823 | 0.59 | 13/25 | 0.57 | 25/25 | 0.97 |
| `noon-9@goldilocks` | 0.720 | 0.711 | 0.99 | 0/17 | 1.11 | 17/17 | 1.01 |
| `katsura-12@w59` | 2.967 | 1.358 | 0.46 | 9/12 | 0.45 | 12/12 | 1.02 |
| `eco-12@w59` | 1.417 | 0.835 | 0.59 | 13/25 | 0.59 | 25/25 | 1.01 |
| `noon-9@w59` | 0.709 | 0.738 | 1.04 | 0/17 | 1.13 | 17/17 | 0.98 |
| `katsura-12@above32` | 2.936 | 1.367 | 0.47 | 9/12 | 0.46 | 12/12 | 1.10 |

`w59` is 2^64 - 59 and `above32` is 2^32 + 15, both in Montgomery form. Minimum-of-runs ratios
agree with the medians to 0.04. Noon's two "on" rows take no lane batch, so they are an A/A read:
the laptop's noise is about 5% here. Forced on Noon costs 11-13%, as forcing the 31-bit lane did,
and the rule keeps the lane off it.

Peak RSS is `/usr/bin/time -l` on macOS, which moved by up to 15% between runs of one arm; the
2% bound of the issue is the bench host's to read.

## 4. The narrow lanes and the field route are unchanged

The lane kernels became generic over a residue type to admit the third width. Eight alternating
rounds of `origin/main` (`fb2c1966`) against the branch, lane switch off on both:

| Row | Main, median s | Branch, median s | Branch/main |
|---|---:|---:|---:|
| `katsura-12@babybear` (31-bit lane) | 1.200 | 1.174 | 0.98 |
| `eco-12@babybear` (31-bit lane) | 0.776 | 0.765 | 0.99 |
| `katsura-12@goldilocks` (field route) | 3.055 | 3.156 | 1.03 |

Minimum-of-runs ratios are 1.00 to 1.01 on all three rows.

## 5. What the bench host reads

The issue's protocol: `tools/bench-job`, `release-fat`, rotation, nine repetitions, 1 and 16
workers, over Goldilocks, `w59` and `wide64`, plus one matrix above 30,000 columns, where `u128`
cells pass the 512 KiB L2. `m34_matrix --engine sig --lane64` against `--no-lane64` is the A/B;
`--lane-min-reuse` sets the threshold. The acceptance is relative to #1407's scan. On this path the
scan is already part of the lane, so the "with T1 in place" baseline is #1407's field route. Then:

- whether to turn `prime64_lane` and `F4Options::signature_prime64_lane` on by default;
- the threshold at 16 workers, where the serial conversion pass is shared by fewer products;
- 50% against "never" for `DENSE_PERCENT_64`.
