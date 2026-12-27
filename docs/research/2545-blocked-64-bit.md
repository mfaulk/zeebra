# #2545: the 64-bit serial transform on the blocked driver

**Verdict:** adopted on aarch64. The serial transform over `PrimeFieldElement64` runs the blocked
driver with the scalar row on one worker, over Goldilocks from 2^7 points and over every other
64-bit modulus from 2^15. Over Goldilocks `evaluate` is 1.70–1.98× faster from 2^16 to 2^20
(gate: 1.3×) and 1.1–1.3× from 2^9 to 2^14, with no size slower; a Goldilocks product by the
transform goes from 3.0–3.3× FLINT to 1.85–1.89× at 2^14–2^18. x86-64 keeps the reference kernel
until the bench host reads it at `x86-64-v3`. Development figures.

**Measured at:** Zeebra `fe4d996e` (tag `measured/2545-blocked-64-bit`) against `927e1716`, its
parent (`main` at `b2e14af1` plus the `ntt_layout` fields). Apple M4 Pro (aarch64, 14 cores,
48 GB), macOS 15.7.3, rustc 1.95.0, `--release` with thin LTO and 16 codegen units, FLINT 3.6.0
(Homebrew), unpinned and unreserved, other agents' processes running (load average 4–6),
2026-12-27. The two commits are two binaries run alternately. Records:
[`research/2545-blocked-64-bit/`](../../research/2545-blocked-64-bit/README.md).

**Issue:** #2545, from #2428's laptop stage
([`2428-primitive-axes.md`](2428-primitive-axes.md) §3). **Before it:**
[`1208-packed-caller.md`](1208-packed-caller.md), which did the same for the packed 31-bit
fields, and [`1367-multicore-wide-ntt.md`](1367-multicore-wide-ntt.md), which kept the serial
default over the wide fields.

## 1. What changed

- `FiniteField::scalar_blocked_from`, a hidden hook, `None` by default: the size from which the
  serial transform runs the blocked driver with the scalar row on one worker.
- `PrimeFieldElement64` answers on aarch64 only: `2^7` for Goldilocks and `2^15` for every other
  modulus (the Montgomery moduli of `2^32` and up, and the canonical ones below `2^32`).
- `transform_in_place` takes that route after the packed one, so `evaluate`, `interpolate`, the
  transform product, the multi-modular product's auxiliary primes (`fft/multimodular.rs`, whose
  first prime is Goldilocks), Bluestein, the prime-factor transform and the univariate layer all
  run it. The driver makes the reference kernel's check of the domain.

## 2. Where the layout pays, per representation

`ntt_layout … min=5 max=20 rounds=5`, the blocked driver on one worker ÷ the reference kernel,
median of three runs (each a median of five interleaved rounds; below 1 the blocked layout is
faster):

| n | Goldilocks | 2^64 − 2^34 + 1 | 2^64 − 2^40 + 1 | KoalaBear in a u64 |
|--:|--:|--:|--:|--:|
| 2^5 | 2.51 | 2.02 | 2.02 | 2.02 |
| 2^6 | 1.20 | 1.40 | 1.40 | 1.51 |
| 2^7 | **0.93** | 1.14 | 1.07 | 1.18 |
| 2^8 | 0.85 | 1.09 | 1.06 | 1.11 |
| 2^9 | 0.81 | 1.05 | 1.03 | 1.05 |
| 2^10 | 0.78 | 1.02 | 1.00 | 1.04 |
| 2^11 | 0.76 | 1.00 | 0.99 | 1.01 |
| 2^12 | 0.75 | 0.99 | 0.99 | 1.02 |
| 2^13 | 0.78 | 1.02 | 1.01 | 1.06 |
| 2^14 | 0.76 | 1.01 | 1.01 | 1.06 |
| 2^15 | 0.64 | **0.87** | **0.87** | **0.91** |
| 2^16 | 0.61 | 0.81 | 0.86 | 0.97 |
| 2^17 | 0.58 | 0.79 | 0.80 | 0.87 |
| 2^18 | 0.58 | 0.81 | 0.80 | 0.83 |
| 2^19 | 0.56 | 0.77 | 0.77 | 0.79 |
| 2^20 | 0.53 | 0.70 | 0.71 | 0.76 |

Goldilocks gains from 2^7, where the driver's ladder stops costing more than it saves. The
Montgomery and canonical moduli are flat from 2^9 to 2^14 and gain only once the buffer (256 KiB
at 2^15) leaves the first-level caches, so their switch is 2^15. The canonical modulus at 2^16
read 0.84–0.98 across the runs, the thinnest margin in the table.

## 3. `evaluate` and the product, before and after

The #1206/#2428 harness, one worker, Zeebra's median of process medians, median of runs. `ntt` is
`evaluate` (three runs per binary):

| n | before (ms) | after (ms) | after ÷ before |
|--:|--:|--:|--:|
| 2^9 | 0.004 | 0.003 | 0.75 |
| 2^10 | 0.008 | 0.007 | 0.88 |
| 2^12 | 0.038 | 0.029 | 0.76 |
| 2^14 | 0.181 | 0.143 | 0.79 |
| 2^15 | 0.426 | 0.281 | 0.66 |
| 2^16 | 0.978 | 0.575 | **0.59** |
| 2^17 | 2.091 | 1.194 | 0.57 |
| 2^18 | 4.528 | 2.686 | 0.59 |
| 2^19 | 10.146 | 5.454 | 0.54 |
| 2^20 | 22.832 | 11.520 | 0.50 |

2^7 and 2^8 read 1.00 at the harness's microsecond resolution; `ntt_layout` puts them at 0.93
and 0.85. Every size is in `summarize.py`'s output.

`mulfft`, operands of n coefficients (two runs per binary):

| field | n | after ÷ before | Zeebra ÷ FLINT, before → after |
|---|--:|--:|--:|
| Goldilocks | 2^10 | 0.82 | 2.25 → 1.86 |
| Goldilocks | 2^12 | 0.81 | 2.37 → 1.94 |
| Goldilocks | 2^14 | 0.64 | 2.92 → 1.87 |
| Goldilocks | 2^16 | 0.62 | 3.03 → 1.89 |
| Goldilocks | 2^18 | 0.56 | 3.27 → 1.85 |
| 2^64 − 59 | 2^10 | 0.99 | 3.26 → 3.24 |
| 2^64 − 59 | 2^12 | 0.94 | 7.64 → 7.39 |
| 2^64 − 59 | 2^14 | 0.77 | 9.47 → 7.30 |
| 2^64 − 59 | 2^16 | 0.76 | 9.78 → 7.40 |
| 2^64 − 59 | 2^18 | 0.68 | 9.48 → 6.56 |

`2^64 − 59` has no two-adic root and multiplies through the auxiliary primes (#1226), so it gains
from Goldilocks at every size and from the other two primes once their transforms reach 2^15.
It stays 6.6–7.4× FLINT: the gap is the auxiliary-prime route itself, not its transforms.

`fft_multiplication_crossover` stays 512 for 8-byte fields: `multiplication_dispatch goldilocks`
puts the Karatsuba-transform crossing in product degrees (254, 510] at both commits (the transform
is 1.14× Karatsuba at degree 510 before and 1.34× after).

## 4. Gate

*At least 1.3× on the transform at 2^16 and above over Goldilocks on one worker, and no size
slower than 1.02×.* Met on aarch64: 1.70× at 2^16, 1.75× at 2^17, 1.69× at 2^18, 1.86× at 2^19
and 1.98× at 2^20 through `evaluate`; the kernel ratio is at most 0.93 at every size the route
takes (2^7 up), and below 2^7 nothing changed. The other moduli: at most 0.97 (median) from
2^15, the size they switch at.

*The x86 read (Zeebra at `x86-64-v3`) belongs on the bench host before the default changes
there.* Not done here: `scalar_blocked_from` answers `None` off aarch64, so x86-64 runs what it
ran. The bench-host read is `ntt_layout goldilocks aux34 aux40 koalabear64 min=5 max=20` at
`x86-64-v3`; if it reads as here, the `cfg!` in `PrimeFieldElement64::scalar_blocked_from` is the
one line to change.
