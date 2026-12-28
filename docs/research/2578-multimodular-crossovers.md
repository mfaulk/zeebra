# #2578: the multi-modular crossovers on the 31-bit primes

**Verdict:** adopted on aarch64. Where the 31-bit primes run (their transform is packed),
`multimodular_multiplication_crossover` is 1024 for 8-byte fields and 4096 for 4-byte ones, down
from 4096 and 32768. `multiply` and Newton division's cyclic products also check how much of the
transform a product fills, so a product just past a power of two keeps Karatsuba. Mersenne-31
`divrem` at 2^14 is 1.91× FLINT at one thread (gate: at most 2.5×), down from 4.66×, and 0.405× of
`main`. No cell of 192 is slower than `main` by more than 1.02 except two that take the same route
on both sides (§5). x86-64 keeps 4096 and 32768 until the bench host reads the 31-bit route.
Development figures.

**Measured at:** Zeebra `db4f1c55` (tag `measured/2578-multimodular-crossovers`) against
`0ffe5031`, its base on `main` (the base binary was built from #2577's head, whose `src/` and
`examples/` are identical to `0ffe5031`). Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3,
rustc 1.95.0, `cargo build --release` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every arm. Unpinned and unreserved, one other agent's
build running (two `rustc`), load average 3.1–8.7 (`records/load.txt`), 2026-12-28. Arms run
alternately, 5 rounds of one process per arm timing 5 calls, the order reversed every other round.
FLINT 3.6.0 and NTL 11.6.0 from Homebrew. Records:
[`research/2578-multimodular-crossovers/`](../../research/2578-multimodular-crossovers/README.md).

**Issue:** #2578, from #2570 ([`2570-multimodular-product.md`](2570-multimodular-product.md) §7).
The crossovers were measured in #1226 against the three 64-bit primes. #2570 moved aarch64 to five
31-bit primes, about 2.2× faster, which left Mersenne-31 `divrem` at 2^14 4.66× FLINT, because its
Newton products below 32768 points took Karatsuba.

## 1. The crossings

`examples/multimodular_crossover.rs` times Karatsuba against `try_multiply_multimodular` on
balanced operands. #2578 gives it four lengths per octave (`fine`) and explicit lengths (`lens=`).
Medians of three sweeps (`records/sweep/`), Karatsuba ÷ CRT, above 1 the CRT side is ahead:

| product degree | 510 | 766 | 894 | 1022 | 1278 | 1534 | 2046 | 2558 | 3070 | 3582 | 4094 | 5118 | 6142 | 8190 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `2^64 - 59` | 0.70 | 0.81 | 1.03 | 1.11 | 0.92 | 1.22 | 1.67 | 1.31 | 1.81 | 2.30 | 2.46 | 1.93 | 2.65 | 3.56 |
| `2^31 - 1` in a `u64` | 0.87 | 0.81 | 1.00 | 1.35 | 1.06 | 1.21 | 2.05 | 1.45 | 1.80 | 2.21 | 2.99 | 2.11 | 2.61 | 4.40 |
| Mersenne-31 | 0.36 | 0.39 | 0.47 | 0.56 | 0.46 | 0.58 | 0.84 | 0.68 | 0.87 | 1.05 | 1.24 | 1.00 | 1.24 | 1.80 |

Before #2570 the 8-byte crossing was at (3070, 4094] and the 4-byte one at (24574, 32766]. Now
the CRT side first wins at product degree 1022 over the 8-byte fields and 4094 over Mersenne-31,
the first powers of two (as `2^k - 2`) it is ahead on.

The curve is not monotone. Past a power of two the product pays for a transform of twice the
size, as soon as it spills more than the 64 coefficients #2547 can wrap. `lens=` pins it
(`records/sweep/edges.md`):

| Mersenne-31 product degree | 3584 | 3838 | 4096 | 4352 | 4608 | 4864 | 5120 |
|---|--:|--:|--:|--:|--:|--:|--:|
| Karatsuba ÷ CRT | 1.08 | 1.14 | 1.27 | **0.72** | 0.83 | 0.88 | 1.01 |

| `2^64 - 59` product degree | 1280 | 1408 | 1472 | 1536 | 1664 |
|---|--:|--:|--:|--:|--:|
| Karatsuba ÷ CRT | **0.90** | 1.05 | 1.17 | 1.23 | 1.38 |

## 2. One constant cannot serve both consumers

Three things read the crossover, and they want different numbers.

- **`multiply`** (`transform_crossover`) compares the product degree with it, nothing more. The
  safe constant for it is where the CRT side stays ahead: 1536 for 8-byte fields and 5120 for
  Mersenne-31.
- **The operator** (`&a * &b`, `poly::univariate::product`) has a cost model anchored at the
  crossover. It assumes a power of two `c` at which a `c`-point transform equals Karatsuba on two
  `c/2` operands (`karatsuba_cost`), and its tests build their shapes on that (`crossover_shapes`).
  Given 1536 it rates a 2048-point transform 1.4× dearer than Karatsuba on two 768s, where it is
  1.2× cheaper, and declines CRT at 1536 × 1536, where CRT wins 1.8×. Its tests fail on aarch64 for the same reason.
- **Newton division's cyclic products** (`Cyclic::past_crossover`) compare a power-of-two size
  with the crossover. The precision fills that size from half to whole.

The first candidate set 1536 and 5120 for all three (`e2c632f7`, `records/first-head/`). It won
everywhere on the main grid, but it regressed `divrem` just past each power of two, where a
half-full cyclic product went through CRT (`records/first-head/edges.txt`):

| `divrem` | `2^64 - 59` n = 1032 | 1056 | 1088 | 1152 | 1216 | Mersenne-31 n = 4128 | 4224 | 4352 | 4608 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| head ÷ `main` | 1.07 | **1.18** | 1.16 | 1.12 | 1.05 | 1.16 | **1.18** | 1.16 | 1.06 |

An exploratory build that took the cyclic route from half the crossover (`records/arms/`, arm C)
showed the same pattern one octave down, up to 1.51× at `2^64 - 59` n = 528. At full fill it
showed the gain: Mersenne-31 `divrem` at n = 4096 was 0.62× and at 2^14 0.41×.

The second candidate kept the cyclic route on the 64-bit figures (`17897b73`,
`records/cyclic-unchanged/`). It regressed nothing, but Mersenne-31 `divrem` at 2^14 only reached
0.54× of `main`, 2.50× FLINT, exactly the gate.

## 3. What changed

- **`multimodular_multiplication_crossover`** is the power of two the operator's model expects:
  1024 and 4096 where `small_primes_are_packed()` holds (`PrimeFieldElement32::packed_butterflies`,
  the condition `Primes::choose` uses), and the 64-bit primes' 4096 and 32768 elsewhere
  (`word_primes_crossover`).
- **A fill rule, `small_primes_fill(points, size)`.** A multi-modular transform of `size` points,
  of which a product needs `points`, pays from the crossover's size on when `points >= f size`,
  with `f = 0.83` at that size and falling by `0.82` per doubling. The transform grows as
  `N log N` and Karatsuba as `n^1.585`, so `f` falls by `(2.2)^0.631 / 2 = 0.82` per doubling. The
  measured break-even shares are 0.81–0.85 at 1024 points (8-byte) and 4096 (Mersenne-31), for a
  linear product and for `divrem` alike, and 0.61–0.66 at the next size, where the rule asks 0.68.
  So it is exact at the first size and conservative at the next.
- **`multiply`** keeps Karatsuba where the product degree is past the crossover but the product
  fills less than that share of its transform. Only where the 31-bit primes run.
- **The cyclic route** (`Cyclic::for_points`, called by `div_with_remainder` with the precision
  it needs) takes the 31-bit primes below the 64-bit primes' crossover only where the rule holds.
  At and past that crossover it does what it did, so no case `main` took is dropped.
- x86-64, or any target without the packed 31-bit kernel, is unchanged: the same constants and no
  fill rule. No test assumes an architecture. Each test reads the crossover through its function,
  or the route through `small_primes_are_packed()`.

## 4. Against `main`

`records/summary.md` and `records/edges-summary.md`. Head ÷ base, median of 5 processes, one
worker. The main grid, at `n` (`mul`/`mulfft`: two operands of degree `n`; `divrem`: `2n` by `n`):

| field | primitive | 1024 | 1536 | 2048 | 3072 | 4096 | 5120 | 6144 | 8192 | 2^14 | 2^15 | 2^16 | 2^18 |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Mersenne-31 | `divrem` | 1.00 | 1.00 | 0.91 | 1.00 | **0.63** | 0.89 | 0.64 | **0.44** | **0.405** | 0.66 | 0.80 | 0.94 |
| Mersenne-31 | `mul` | 1.00 | 1.00 | 0.82 | 1.00 | 0.57 | 1.00 | 0.55 | 0.38 | 1.00 | 1.00 | 1.01 | 1.00 |
| Mersenne-31 | `mulfft` | 1.00 | 1.01 | 0.81 | 0.81 | 0.56 | 0.69 | 0.55 | 0.38 | 1.01 | 1.00 | 1.00 | 1.00 |
| `2^64 - 59` | `divrem` | **0.65** | 0.64 | 0.57 | 0.58 | 0.80 | 0.60 | 0.96 | 0.89 | 0.95 | 0.98 | 0.99 | 0.99 |
| `2^64 - 59` | `mul` | 0.61 | 0.55 | 0.99 | 0.37 | 1.01 | 0.35 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 | 1.00 |
| `2^64 - 59` | `mulfft` | 0.62 | 0.55 | 1.02 | 1.01 | 1.02 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 | 0.99 | 1.00 |

From 2^14 up a `mul` already ran on CRT in `main` (its operands pass 32768 or 4096), so it is
unchanged. `divrem` gains there because its inversion's products are a size or two smaller.

Just past each power of two, where the first candidate regressed, the fill rule keeps Karatsuba
until the product fills enough, and then takes CRT:

| `divrem` | `2^64 - 59` n = 832 | 896 | 1032 | 1056 | 1088 | 1216 | 1408 | Mersenne-31 n = 3328 | 3456 | 4128 | 4224 | 4352 | 4864 | 8320 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| head ÷ `main` | 1.00 | 0.71 | 0.79 | 1.00 | 0.94 | 0.92 | 0.72 | 0.99 | 0.75 | 0.91 | 1.00 | 0.93 | 0.90 | 0.88 |

## 5. Cells above 1.02

Of 192 cells, two read above 1.02 after a recheck at 9 rounds of 20 calls
(`records/recheck-summary.md`): Mersenne-31 `mul` at n = 2816 (1.018, rounds 1.01–1.06) and at
4608 (1.024, rounds 0.99–1.04). Both take Karatsuba in both binaries. The operator's model
declines CRT at both, and `main` never reaches it there, so the head does only a few more float
operations of planning, against calls of 0.27 and 0.56 ms. That reads as code layout or load, not
a route. The same cells through `mulfft` read 0.85 and 0.84, because `multiply` takes CRT there.
Every other cell whose route is unchanged reads 0.91–1.02, after the same recheck for five that
first read 1.02–1.08. The round ranges reach 0.87–1.13 on cells under 0.1 ms, from load (3.1–8.7).

## 6. Against FLINT and NTL

The #1206 harness at one thread, outputs compared byte for byte before timing
(`records/harness.md`, 3 rounds). Zeebra ÷ FLINT, with #2570's figures from `main`:

| field | primitive | 2^12 | 2^13 | 2^14 | 2^16 | 2^18 | 2^14 on `main` |
|---|---|--:|--:|--:|--:|--:|--:|
| Mersenne-31 | `divrem` | 1.92 | 1.92 | **1.91** | 1.77 | 1.59 | 4.66 |
| Mersenne-31 | `mulfft` | 1.94 | 2.01 | 1.92 | 1.72 | 1.65 | 1.82 |
| `2^64 - 59` | `divrem` | 2.12 | 1.98 | 1.93 | 1.80 | 1.67 | 2.04 |
| `2^64 - 59` | `mulfft` | 1.95 | 1.95 | 1.87 | 1.68 | 1.64 | 1.82 |

Mersenne-31 `divrem` is now ahead of NTL at every size (0.43–0.56).

## 7. Gate

*Mersenne-31 `divrem` at 2^14 at most 2.5× FLINT at 1 thread, no size slower than today by more
than 1.02×.* Met on this laptop: 1.91×, from 4.66×. No route change makes any measured size slower
than 1.02×. The two cells above 1.02 in §5 take the same route on both sides.

## 8. What is left

- The bench host has to read the 31-bit route on x86-64 before these figures, or any, apply there
  (#2570 §7).
- `multiply` and the operator still decide differently. The operator's model declines CRT at
  Mersenne-31 `mul` n = 2816 and 4608, where `multiply` takes it and wins 15%. Calibrating the
  model's Karatsuba scale at the anchor, rather than assuming equality there, would close that.
- The fill rule's constants come from two fields on one machine. A 4-byte field other than
  Mersenne-31, or a 64-bit modulus that takes three small primes, is covered by the rule's shape,
  not by a measurement.
