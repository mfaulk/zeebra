# #1208: packed butterflies for the 31-bit fields, the NEON stage

**Verdict:** pending. A four-lane NEON butterfly row and a packed first two passes make the blocked
transform over BabyBear and KoalaBear 2.6–3.0× the reference kernel from 2^10 to 2^22 on an Apple
M4 Pro, and 1.6–2.0× the same driver with the scalar row. The kernel is in the tree and no public
transform calls it. What remains is the AVX2 form, the pinned read against Plonky3 and the
end-to-end clause of the gate, and the bit reversal, which is now a third to a half of the packed
transform. Development figures.

**Measured at:** Zeebra `7ef2907b`, Apple M4 Pro (aarch64), macOS 15.6, rustc 1.95.0, `--release`
with thin LTO and 16 codegen units, one worker unless stated, unpinned and unreserved, 2026-12-22.
These are **development figures**: the ratios are paired within one process, the absolute times
are this laptop's. Records:
[`research/1208-packed-butterflies/`](../../research/1208-packed-butterflies/README.md).

**Issue:** #1208 (laptop stage). **Sibling:** #1367
([`1367-multicore-wide-ntt.md`](1367-multicore-wide-ntt.md)), whose driver this reuses.

## 1. What changed

- `FiniteField::butterfly_row` and `FiniteField::butterfly_first_passes`, hidden hooks with scalar
  defaults. A field with packed arithmetic overrides them; an override must leave the same
  elements.
- `PrimeFieldElement32` overrides both on aarch64 for an odd modulus below 2^31 held in
  Montgomery form, which covers BabyBear and KoalaBear and leaves Mersenne-31 (canonical residues,
  two-adicity 1) on the default. The type is now `repr(transparent)`, so a slice of elements is a
  slice of words.
- `fft::blocked::Packed`, a kernel for #1367's driver that calls the hooks. The driver asks a
  kernel for the passes of length 2 and 4 in one sweep before its per-pass loop.
- `transform_packed_unstable` and `ntt_layout kernel=packed against=blocked workers=N` reach the
  kernel for measurement. `evaluate`, `interpolate` and their `_parallel` forms are unchanged.

## 2. The kernel

The product is a signed Montgomery reduction on four lanes. With `C = x y < p^2` and
`q = C p^{-1} mod 2^32` read as a signed word, `C - q p` is a multiple of 2^32 and
`d = (C - q p) / 2^32` lies in `(-p, p)`; adding `p` where `d` is negative gives the residue of
`C 2^{-32}`. NEON has no widening 32-bit multiply that keeps four lanes, but `vqdmulhq_s32` returns
the high word of a doubled product, so `d` is half the difference of two of them, which
`vhsubq_s32` takes without overflow. Two low multiplies, two doubling high multiplies, a halving
subtract, a compare and a multiply-subtract. Plonky3's NEON packing (MIT/Apache-2.0) is built on
the same doubling-high-multiply reduction, as I recall it; its source was not opened for this
work, and the code here was written from the identity above.

Sums and differences reduce by an unsigned minimum: of `x + y` and `x + y - p` exactly one wraps
below zero, and the other is the residue.

Every word leaves reduced, in `[0, p)`, in the same Montgomery form as the scalar operations. So
the packed transform equals the scalar one word for word, not only as field elements, and nothing
downstream sees a lazy representative.

The passes of length 2 and 4 have rows of one and two butterflies, which a four-lane row cannot
serve. `butterfly_first_passes` loads four groups of four with a de-interleaving load, so each
lane holds one group, and runs both passes with one product a group. Without it the packed row
alone read 0.76–0.90 of the scalar blocked transform at 2^12 to 2^22, in a build before the
measured commit that is not among the records.

## 3. Correctness

- `test_butterfly_row_matches_the_scalar_butterfly`: every row length from 0 to 19, rows seeded
  with the extreme residues, over nine moduli of each kind (Montgomery below 2^31, above it,
  Mersenne-31, even).
- `test_butterfly_first_passes_match_the_scalar_passes`: lengths 0 to 256, any element as the
  quarter twiddle, and a check that the override runs exactly where it claims to.
- `test_the_packed_kernel_agrees_with_the_reference_over_the_narrow_fields`: forward and inverse
  from 2^1 to 2^16 over KoalaBear, BabyBear and GF(65537), at eight plans including forced tiny
  blocks and teams of up to 8.
- Reversing the kernel's sign compare fails the row test and the kernel test (checked before the
  first-passes test existed).

The NEON path is compiled only on aarch64, so CI on x86-64 runs these tests through the scalar
defaults. They were run on aarch64 on the measuring machine.

## 4. Figures

Packed / other, median of 7 rounds, the two processes' ratios side by side. Microseconds are the
first process's minima; the reference column is from the packed-against-reference process and the
scalar column from the packed-against-scalar one, whose packed minimum is the one shown.

| Size | Reference kernel, µs | Scalar blocked, µs | Packed, µs | Packed / reference | Packed / scalar blocked |
|---|---:|---:|---:|---:|---:|
| BabyBear 2^10 | 5.2 | 3.8 | 1.9 | 0.36, 0.36 | 0.50, 0.50 |
| 2^12 | 24.3 | 16.9 | 8.6 | 0.35, 0.35 | 0.50, 0.51 |
| 2^14 | 118 | 75.0 | 38.4 | 0.35, 0.35 | 0.51, 0.51 |
| 2^16 | 608 | 371 | 188 | 0.34, 0.33 | 0.54, 0.54 |
| 2^18 | 3,094 | 1,856 | 1,071 | 0.37, 0.35 | 0.59, 0.58 |
| 2^20 | 14,894 | 8,993 | 5,558 | 0.37, 0.36 | 0.62, 0.62 |
| 2^22 | 68,076 | 40,424 | 25,422 | 0.38, 0.37 | 0.63, 0.63 |
| KoalaBear 2^10 | 5.2 | 3.9 | 1.9 | 0.36, 0.36 | 0.48, 0.48 |
| 2^12 | 24.5 | 16.9 | 8.4 | 0.35, 0.34 | 0.50, 0.48 |
| 2^14 | 110 | 78.0 | 37.8 | 0.35, 0.35 | 0.50, 0.50 |
| 2^16 | 591 | 358 | 199 | 0.34, 0.34 | 0.54, 0.53 |
| 2^18 | 3,096 | 1,908 | 1,127 | 0.36, 0.35 | 0.59, 0.58 |
| 2^20 | 14,898 | 9,031 | 5,563 | 0.37, 0.37 | 0.62, 0.61 |
| 2^22 | 67,922 | 40,359 | 25,452 | 0.38, 0.37 | 0.63, 0.63 |

Over all 26 cells and both processes, packed / reference is 0.33–0.39 with two exceptions in one
process (0.49 at BabyBear 2^11 and 0.44 at 2^15, each 0.33–0.39 in the other), and packed / scalar
blocked is 0.48–0.64.

- **Against the reference kernel, 2.6–3.0×.** That is the transform `evaluate` runs today, so it
  is the comparison the gate's first clause names. Part of it is #1367's layout, which over a
  4-byte element is worth more than it was over the wide fields: scalar blocked / reference is
  0.59–0.73 in the table.
- **Against the same driver with the scalar row, 2.0× to 2^15 and 1.6–1.9× from 2^16.** The row's
  own gain shrinks with size because the part it does not touch grows (§5).
- **On a team of 8, packed / scalar is 0.75–0.86 from 2^14 to 2^22**, 0.91–0.93 at 2^13 and level
  at 2^12, where the team's start dominates. One process.

## 5. What bounds it now: the bit reversal

`bit_reverse.rs` times the driver's permutation alone on 32-bit words.

| Size | Bit reversal, µs | Packed transform, µs | Share |
|---|---:|---:|---:|
| 2^12 | 1.8 | 8.6 | 21% |
| 2^16 | 72 | 188 | 38% |
| 2^18 | 523 | 1,071 | 49% |
| 2^20 | 2,955 | 5,558 | 53% |
| 2^22 | 13,237 | 25,422 | 52% |

The two columns are from different processes, so the shares are approximate. With the permutation
subtracted from both arms, the passes alone are about 2.2–2.6× at 2^16 to 2^22 (371 − 72 against
188 − 72 at 2^16; 8,993 − 2,955 against 5,558 − 2,955 at 2^20).

A tiled permutation (COBRA, 2^8 by 2^8 tiles through a buffer), written only in that scratch
program, takes 1,099 µs at 2^20 and 4,519 µs at 2^22 where the plain loop takes 2,955 and 13,237:
2.7–2.9× on the permutation there, 1.6× at 2^18, nothing at 2^16 and below. In the library that
would be a change to #1367's driver, shared by every field and split across the team, so it is a
follow-up and not part of this kernel.

## 6. Against the gate

| Clause | Laptop reading | Status |
|---|---|---|
| ≥ 2× on the transform at 2^16 and above, two 31-bit fields | 2.6–3.0× the reference kernel on both; 1.6–1.9× the scalar row in the same driver | Met against the transform in use, on NEON, as development figures. The pinned AVX2 read decides |
| ≥ 1.3× on `roots` or polynomial multiplication end to end | Not read | Those callers run the reference kernel on strided twiddles; none is routed through the blocked driver |
| Comparand: Plonky3's DFT at 2^12–2^24, 1 and 16 threads | Not read | Bench host |

## 7. What remains

1. **AVX2.** Eight lanes behind the same two hooks. The hooks, the kernel type and the tests are
   in place; the x86-64 override is the bench host's stage, since it cannot be run here.
2. **A caller.** Done since ([`1208-packed-caller.md`](1208-packed-caller.md)). Route the serial power-of-two transform over a field whose hooks are packed
   through the blocked driver, then read `multiply` and `roots` for the 1.3× clause. #1367 left
   the serial default on the reference kernel because the layout alone was within 2–3% over wide
   fields; over 31-bit fields the layout alone is 1.4–1.7× before the packed row.
3. **The bit reversal** (§5). Done since, in #2268
   ([`2268-tiled-bit-reversal.md`](2268-tiled-bit-reversal.md)).
4. **The pinned read** against Plonky3 at 1 and 16 threads, with `tools/bench-job`.
