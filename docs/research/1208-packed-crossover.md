# #1208: the multiplication crossover where the transform is packed

**Verdict:** adopted. `fft_multiplication_crossover` is 256 for a 4-byte field whose transform
runs packed butterflies (BabyBear and KoalaBear on aarch64) and stays 4096 for every other
4-byte field and target. `x^q mod f` over KoalaBear is 5.0× and 7.3× faster at degrees 1,024 and
2,048, 1.2–1.3× at 256, 512 and from 4,096 to 16,384, and level below; `roots` is 3.9× and 4.8×
at 1,024 and 2,048 and 1.1–1.8× elsewhere from 256. No size read is slower. Development figures.

**Measured at:** Zeebra `6b631d23` (tag `measured/1208-packed-crossover`) against its parent
`d8cb1e5d`, Apple M4 Pro (aarch64), macOS 15.6, rustc 1.95.0, `--release` with thin LTO and 16
codegen units, one worker, unpinned and unreserved, 2026-12-23. These are **development
figures**: the two commits are two binaries run in turn. Records:
[`research/1208-packed-crossover/`](../../research/1208-packed-crossover/README.md).

**Issue:** #1208. **Before it:** [`1208-packed-caller.md`](1208-packed-caller.md), which put the
packed kernel under the serial transform and found the crossing had moved.

## 1. Why

The 4-byte tier's 4096 was measured when the transform ran scalar butterflies, against a
Karatsuba whose base case vectorizes on x86-64 (`fft_multiplication_crossover`'s doc comment).
With the packed kernel the transform is 2–3× faster and Karatsuba is unchanged.
`multiplication_dispatch koalabear` at `8f08a70c`
([`research/1208-packed-caller/`](../../research/1208-packed-caller/README.md),
`multiply.routed.{1,2}.md`) reads, in µs:

| Operand length | Product degree | Karatsuba | Transform | Karatsuba / transform |
|---:|---:|---:|---:|---:|
| 64 | 126 | 1.4–1.8 | 1.5–1.7 | level |
| 128 | 254 | 4.1–5.2 | 2.5–2.6 | 1.6–2.0 |
| 512 | 1,022 | 37–46 | 9.7–10.0 | 3.7–4.7 |
| 2,048 | 4,094 | 362–368 | 40.8–41.1 | 8.9 |

The crossing is in (126, 254] in both processes, which rounds up to 256 as the other tiers
round. Between 256 and 4096 the dispatcher was choosing a route 1.6 to 8.9 times slower.

## 2. What changed

One arm in `fft_multiplication_crossover`: `0..=4 if F::packed_butterflies() => 256`. The
function feeds the `*` operator's plan, `multiply`, the transform routes of `pow_mod` and the
division built on them, so all of those change route between product degrees 256 and 4096 over
the two fields. Results are the same polynomials; the route tests in `poly::univariate` and
`fft::multiply` compare the routes across the threshold whatever its value.

## 3. Read

`frobenius_power koalabear min_log=6 max_log=14 reps=9`, the default (`Auto`) route's column,
seconds, median of 9 in a process, two processes a commit (both shown where they differ).

| Degree | `x^q mod f` before | lowered | Ratio | `roots` before | lowered | Ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0.0001 | 0.0001 | 1.0 | 0.0002 | 0.0002 | 1.0 |
| 128 | 0.0004 | 0.0004 | 1.0 | 0.0005 | 0.0005 | 1.0 |
| 256 | 0.0014 | 0.0011–0.0012 | 1.27 | 0.0015 | 0.0013 | 1.15 |
| 512 | 0.0048 | 0.0040 | 1.20 | 0.0050 | 0.0043 | 1.16 |
| 1,024 | 0.0101–0.0102 | 0.0020–0.0021 | 5.05 | 0.0108 | 0.0028 | 3.86 |
| 2,048 | 0.0290 | 0.0040–0.0041 | 7.25 | 0.0316 | 0.0066–0.0067 | 4.79 |
| 4,096 | 0.0101 | 0.0079–0.0080 | 1.28 | 0.0195–0.0197 | 0.0174–0.0175 | 1.12 |
| 8,192 | 0.0183–0.0184 | 0.0151 | 1.21 | 0.0475–0.0478 | 0.0294–0.0295 | 1.62 |
| 16,384 | 0.0356–0.0358 | 0.0297 | 1.20 | 0.1118–0.1123 | 0.0620–0.0621 | 1.80 |

Before, degree 2,048 took longer than degree 4,096: the products of a degree-2,048 modulus sat
just under the old threshold. The example prints four decimals, so the ratios under 1 ms are
coarse.

## 4. Limits

- One field (KoalaBear), one machine. BabyBear shares the kernel and the element width and was
  not read.
- The threshold is the multiplication crossing. The other crossovers of the univariate layer
  (division, half-GCD, the `pow_mod` routes' own) were measured over scalar transforms and were
  not re-read; the table shows none of them losing from 64 to 16,384.
- x86-64 is untouched until an AVX2 kernel answers `packed_butterflies`. Its own crossing is the
  bench host's to read.
