# #2614: the schoolbook kernel's read-modify-write, and why no generic replacement ships

**Verdict:** rejected. The kernel is not changed. The 43-zero hole is pinned to the schoolbook kernel
reading back what its previous row stored: a kernel that stores each output coefficient once
removes it. Over KoalaBear, 43 zeros then run 1.09x the time of 42 instead of 1.51-1.62x, and 47
run 1.07-1.09x the time of 45 instead of 1.28-1.29x. Mersenne-31 shows the same. But every generic
form of such a kernel tried here loses elsewhere at some width, because LLVM vectorizes each form
for some fields and not for others. Three cheaper changes keep the read-modify-write and only
shrink the hole: register blocking leaves 1.25x, the first row storing instead of adding leaves
1.42x, and aligning rows to a store grid leaves 1.37x. None passes the issue's gate (no shape and
width slower than 1.02x, and the hole gone). `FROM_ZEROS_CROSSOVER` stays at 48. Development figures.

**Measured at:** `d9fdab76` (origin/main) with the instruments of `52c84853`, plus one kernel patch
per arm from [`research/2614-schoolbook-layout/kernels/`](../../research/2614-schoolbook-layout/README.md).
Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (Thin LTO, 16
codegen units, as `Cargo.toml` sets it), one worker, unpinned and unreserved, load average 2.3-5.1
for the final runs, 2026-12-29. In-tree figures are medians over separate processes (so over
address-space layouts), with the arms rotated each round. The tag
`measured/2614-schoolbook-layout` (`52c84853`) keeps the instruments reachable after a squash merge.
Records: [`research/2614-schoolbook-layout/`](../../research/2614-schoolbook-layout/README.md).

**Issue:** #2614, from #2596 ([`2596-subproduct-43-zeros.md`](2596-subproduct-43-zeros.md) §2, §5).
**Follow-ups:** #2648 (an output-stationary kernel with explicit SIMD per width).

## 1. The cause: a row reads back what the previous row stored

`schoolbook_into` adds row `i`'s products into `out[i..i+n]`, so row `i + 1` loads, at an offset of
one element, coefficients that row `i` has just stored. #2596 found the extra time around those
loads and stores, and found that it moved with the allocator. To test whether that traffic is the
cause, the diagnostic arm `diag` removes it entirely. Each output coefficient is summed in
registers and stored once: by 8-lane chunks over a zero-padded copy of the inner operand for
inner lengths 12-64, and by a scalar per-coefficient sum below 12. `product_of_factors_unstable`,
`records/final_tree.txt`, medians of three processes at each of three held-allocation pads (0, 160,
640 bytes), range over the pads:

| zeros | KoalaBear `main` | KoalaBear `diag` | Mersenne-31 `main` | Mersenne-31 `diag` |
|---:|---:|---:|---:|---:|
| 42 | 1642-1649 ns | 1756-1770 ns | 1412-1419 ns | 1660-1673 ns |
| 43 | 2484-2655 | 1921-1928 | 2107-2164 | 1791-1812 |
| 44 | 2041-2068 | 1926-1937 | 1687-1718 | 1824-1827 |
| 45 | 1774-1797 | 1873-1900 | 1520-1527 | 1774-1788 |
| 47 | 2277-2294 | 2039-2051 | 1959-2019 | 1915-1919 |
| 43 / 42 | 1.51-1.62 | 1.09-1.10 | 1.49-1.53 | 1.08-1.09 |
| 47 / 45 | 1.28-1.29 | 1.07-1.09 | 1.29-1.32 | 1.07-1.08 |

43 does 4% more coefficient products than 42 (#2596 §2), so 1.09 is the work plus the cost of the
scalar sum on 43's extra small products. The all-scalar arm `os` gives the same verdict on its own
(`records/tree-scalar-os-kb.json`): 43 / 42 of 1.13-1.14 against `main`'s 1.51-1.57, though it is
1.17x slower on average. The hole is gone at every pad and in every process. `diag` is not a
candidate, since it is 6-18% slower at the sizes without a hole. It is the control that shows the
hole belongs to the read-modify-write.

What the read-modify-write costs at the hardware level is still not pinned, but two things are
known. It is not misaligned store-to-load forwarding alone: `grid` aligns every row's vector loop
to multiples of 8 elements from `out`'s start, so each load meets one earlier store of the same
size, and it leaves 43 / 42 at 1.37-1.43. And it needs the real call context. In isolation the
kernel stays within 4% across all 16 offsets of `out` within a cache line, with or without the
`fill` before it (`records/final_offsets.txt`). A copy of the tree in an example (`TREE=1
zz_kern_2614`), with the same kernel behind a function pointer, showed no hole at 43 either, though
that run was taken at load 13 and is not kept as a record. A hazard whose cost depends on the
surrounding mix of loads and stores fits, as memory-dependence misprediction would, but no CPU
counters were read. One isolated run did catch a placement outlier (`records/final_kern.txt`,
Goldilocks 47 × 47). There the two kernels that read back `out` (`v0`, `wf`) took 3.9 µs, against
1.5 µs in other runs. The register-blocked and output-stationary copies in the same process took
1.3-1.7 µs.

## 2. Changes that keep the read-modify-write

| arm | change | KoalaBear 43 / 42 | Mersenne-31 43 / 42 | tree geomean vs `main` (kb, m31) |
|---|---|---:|---:|---|
| `main` | — | 1.51-1.62 | 1.49-1.53 | — |
| `wf` | the first row stores, so `out` is not zeroed first | 1.42-1.45 | 1.29-1.38 | 0.965, 0.972 |
| `grid` | rows aligned to an 8-element store grid | 1.37-1.43 | 1.29-1.33 | 1.009, 1.070 |
| `rb` | 4 rows per pass, 8-lane chunks summed in registers, for inner length ≥ 12 and width ≤ 8 bytes | 1.25-1.31 | 1.21-1.23 | 0.966, 1.037 |

Each shrinks the hole and none removes it. `rb` reads `out` once per four rows instead of once per
row and gets the furthest. Its remaining products below an inner length of 12 still read back
every row.

## 3. Why no output-stationary form ships

The schoolbook kernel serves every short product in the library at every width, and it is the base
case the Karatsuba constants were tuned against (`karatsuba.rs`, 48 / 16 / 4). So a replacement has
to hold at every width. Copies of six kernels in one process, 30 shapes per width
(`records/final_kern.txt`), ratio to the shipped kernel `v0`:

| kernel | KoalaBear | Mersenne-31 | Goldilocks | BN254 |
|---|---|---|---|---|
| `wf`, first row stores | 0.90, worst 1.06 | 0.88, worst 1.02 | 0.96, worst 1.10 | 0.99, worst 1.05 |
| `zf4`, 4 rows fused in one zip loop | 1.02, worst 1.17 | **0.80**, worst 1.11 | 1.24, worst 1.58 | 1.01, worst 1.09 |
| `rb48`, register-blocked 4 × 8 | **0.95**, worst 1.12 | 1.21, worst 1.70 | 0.95, worst 1.09 | 1.02, worst 1.08 |
| `op8`, output-stationary, padded | 1.09, worst 1.82 | 1.34, worst 2.63 | 1.36, worst 2.38 | 1.59, worst 4.25 |
| `os`, scalar output-stationary | 1.63 | 2.28 | 1.88 | 1.07 |

(geomean, then worst shape). Through the dispatcher at the shipped base case, 27 shapes from 1 × 64
to 512 × 512 (`records/final_school.txt`), the library build of `rb` runs at a geomean of 0.94 over
KoalaBear, with 4 × 256 to 47 × 300 at 0.69-0.79. Over Mersenne-31 the same build's geomean is 1.40,
and 20 of 27 shapes are slower than 1.02.

The reason is the compiler, not the arithmetic. LLVM's loop vectorizer handles a loop over output
positions, and its SLP vectorizer handles a fixed-size block of lanes. Which one succeeds depends
on the field's multiply:

- Over Mersenne-31, the 8-lane block forms (`rb48`, `op8`) get the reduction vectorized but not the
  multiply. The disassembly of `op8` shows eight scalar `umull`s and lane inserts per row. The
  zip-loop form `zf4` is loop-vectorized and is the fastest kernel measured for that field.
- Over KoalaBear, the loop vectorizer declines `zf4`, whose fused loop body is four Montgomery
  products, and leaves it scalar. Only its one-row remainder vectorizes. The block forms are
  vectorized.

So a generic kernel that stores each output once is fast for one 4-byte field and slow for the
other, and Goldilocks and BN254 differ again. Keeping both would mean choosing the loop by field
identity, inside a kernel written once for every `FiniteField`. Even then, `rb`, the best block
form for KoalaBear, still leaves 43 at 1.25x.

## 4. What would

An output-stationary kernel with explicit SIMD per width, in the manner of the packed 31-bit
butterflies of #1208, would store each output once without relying on either vectorizer. That is
the shape the `diag` result asks for, at `rb`'s speed or better. It is a per-width, per-ISA kernel
(NEON and AVX2 at least) and needs its own gate, so #2648 carries it. The shipped tests now pin the
kernel's accumulate contract over all four widths, so that a replacement must pass them unchanged.
If the hole goes, #2583's aarch64 4-byte `from_zeros` crossover can come down from 48 toward 23.
