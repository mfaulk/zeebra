# #1208: the serial transform on the packed driver, and the end-to-end clause

**Verdict:** adopted. Over BabyBear and KoalaBear on aarch64 the kernel behind `evaluate`,
`interpolate`, `multiply` and the univariate layer now runs the blocked driver with the packed
row from 2^7 elements. Polynomial multiplication by the transform is 1.5–2.3× faster up to
operands of 2^14 coefficients and 2.9–3.4× from 2^15 to 2^20; a Graeffe root find is 2.4–3.3×
faster. The gate's end-to-end clause asks 1.3×. Every other field and target runs what it ran.
Development figures; the AVX2 form and the pinned read are the bench host's.

**Measured at:** Zeebra `8f08a70c` (tag `measured/1208-packed-caller`) against `099afa5a`, its
parent, Apple M4 Pro (aarch64), macOS 15.6, rustc 1.95.0, `--release` with thin LTO and 16
codegen units, one worker, unpinned and unreserved, 2026-12-23. These are **development
figures**: the two commits are two binaries run in turn, not paired within a process. Records:
[`research/1208-packed-caller/`](../../research/1208-packed-caller/README.md).

**Issue:** #1208 (laptop stage, second part). **Before it:**
[`1208-packed-butterflies.md`](1208-packed-butterflies.md) (the kernel) and
[`2268-tiled-bit-reversal.md`](2268-tiled-bit-reversal.md) (the permutation).

## 1. What changed

- `FiniteField::packed_butterflies`, a hidden hook, `false` by default. `PrimeFieldElement32`
  answers `true` where its butterfly row is packed: aarch64, an odd modulus below 2^31 in
  Montgomery form.
- `fft::transform::transform_in_place` is the one kernel every serial caller reaches. For a
  field that answers `true` it now calls the blocked driver with the field's own row and the
  one-worker plan from 2^7 elements. Below that, and for every other field, it calls the loop it
  always did, now named `transform_reference`, which stays the differential oracle.
- The driver makes the reference kernel's check that the domain is the powers of a primitive
  root, so a bad domain is refused on either route.
- The driver allocates its twiddle ladder (at most 128 KiB) per call, where the reference
  allocates nothing. The figures below include it.

The threshold is where the read starts, not a measured crossover: packed against the reference
is 0.40 at 2^7 and 0.42 at 2^8 (`ntt_layout koalabear babybear kernel=packed min=7`, not
recorded), and the example's clock does not resolve a call below that.

## 2. Polynomial multiplication

`multiplication_dispatch koalabear max_log=20`, the `ntt` arm: two operands of the given length
through `multiply_above(.., 0, ..)`, which always takes the transform. Minimum of 7 repetitions
in a process and then of two processes a commit, µs.

| Operand length | Before | Routed | Ratio |
|---:|---:|---:|---:|
| 2^5 | 1.2 | 1.2 | 1.00 (transform of 2^6, below the threshold) |
| 2^6 | 2.3 | 1.5 | 1.53× |
| 2^8 | 9.8 | 5.0 | 1.96× |
| 2^10 | 43.2 | 19.9 | 2.17× |
| 2^12 | 190.5 | 88.1 | 2.16× |
| 2^14 | 884.8 | 397.0 | 2.23× |
| 2^15 | 2,142 | 728 | 2.94× |
| 2^16 | 4,755 | 1,592 | 2.99× |
| 2^18 | 22,850 | 7,264 | 3.15× |
| 2^20 | 106,361 | 31,763 | 3.35× |

The step at 2^15 is #2268's tiled bit reversal, which starts at a transform of 2^16 elements.
The Karatsuba arm is the control: it reads the same in both binaries to within 2% from 2^11 up.
Below that the two binaries' Karatsuba arms differ by up to 25% in single processes, so the rows
under 2^10 are loose.

**The crossover moved.** The example's Karatsuba-against-transform crossing is product degree
(254, 510] before and (126, 254] routed. `fft_multiplication_crossover` is not changed here.

## 3. Root finding

`graeffe_root koalabear32 degrees=6561,59049,531441`: a Graeffe root find, 72 transforms a call.
Seconds, two processes a commit.

| Degree | Before | Routed | Ratio |
|---:|---|---|---:|
| 6,561 | 0.0048, 0.0044 | 0.0019, 0.0019 | 2.4× |
| 59,049 | 0.0380, 0.0376 | 0.0137, 0.0138 | 2.7× |
| 531,441 | 0.641, 0.637 | 0.193, 0.196 | 3.3× |

The forward phase, which is the transforms, goes from 0.625 s to 0.177 s at the largest degree;
the gcd descent (0.015 s) does not move. The same example's `roots` sweep runs over KoalaBear in
a `u64`, which has no packed row: it reads level in both binaries (4.87–4.89 s against 4.85–4.86 s
at degree 2^18) and is the control that nothing else changed.

`Polynomial::roots` over the 32-bit type was not read alone. Its `x^q mod f` takes the transform
routes of `pow_mod` only past their own crossovers.

## 4. Against the gate

| Clause | Reading | Status |
|---|---|---|
| ≥ 2× on the transform at 2^16 and above, two 31-bit fields | 2.6–3.0× before the tiled permutation ([`1208-packed-butterflies.md`](1208-packed-butterflies.md) §4), and 1.7× more at 2^20 with it | Met on NEON as development figures |
| ≥ 1.3× on `roots` or polynomial multiplication end to end | Multiplication 1.5–3.4× from operands of 2^6; Graeffe root finding 2.4–3.3× | Met on NEON as development figures |
| Comparand: Plonky3's DFT at 2^12–2^24, 1 and 16 threads | Not read | Bench host |
| Multicore: ≥ 4× at 16 workers at a size a named caller reaches | Not read | Bench host |

## 5. What remains

1. **AVX2**, behind the same three hooks. Until it exists, x86-64 answers `false` and runs the
   reference kernel, so this change does nothing there.
2. **The pinned read** and the Plonky3 comparand.
3. **The multiplication crossover** over the packed fields, which now sits one doubling lower.
   Done since ([`1208-packed-crossover.md`](1208-packed-crossover.md)).
4. **The layout alone.** Over KoalaBear with the scalar row and over Goldilocks the blocked
   driver is 0.46–0.85 of the reference kernel from 2^8 to 2^20 on this laptop
   (`ntt_layout koalabear goldilocks`, not recorded). Routing every field of 8 bytes or less
   would be a second change, and x86-64 has not been read.
