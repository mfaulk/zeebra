# #2648: an output-stationary schoolbook kernel in NEON and AVX2, and the 43-zero hole it leaves

**Verdict:** adopted for the longer products, but the issue's gate is not met. A vector kernel
that sums 16 outputs in 64-bit lanes and stores each once runs the 31-bit fields' longer
schoolbook products 1.4-5x faster over KoalaBear and BabyBear and up to 2.1x over Mersenne-31. It
takes the dispatcher's 27-shape table to a geomean of 0.52 over the Montgomery fields and 0.89
over Mersenne-31. It does not remove the hole. The hole lives in the subproduct tree's short
products (inner length below 16), and every output-stationary form tried there runs slower than
the generic kernel in isolation, by 2-35%. So those products keep the generic kernel. 43 / 42 over
KoalaBear falls from 1.48-1.56 to 1.24, and over Mersenne-31 it does not move (1.40-1.44). The
declined short shapes read 2-9% slower than `main`, which is as large as the drift on Goldilocks,
whose code did not change. `FROM_ZEROS_CROSSOVER` stays at 48. Development figures; x86 is
compiled and tested but not timed.

**Measured at:** `d33d4458` against `8fe3c4b8` (origin/main), and the dispatcher table again at
`95d19903`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (Thin
LTO, 16 codegen units, as `Cargo.toml` sets it), one worker, unpinned and unreserved, load average
1.6-6.4, 2026-12-29. Figures are medians over separately started processes with the arms
interleaved. Records and instruments:
[`research/2648-schoolbook-simd/`](../../research/2648-schoolbook-simd/README.md).

**Issue:** #2648, from #2614 ([`2614-schoolbook-layout.md`](2614-schoolbook-layout.md) §4).

## 1. The kernel

`src/fields/packed_schoolbook.rs`, behind a hidden `FiniteField::schoolbook_accumulate` hook. The
hook works the way #1208's `butterfly_row` does: the default declines, and `PrimeFieldElement32`
serves every odd modulus below 2^31. `schoolbook_into` asks the hook first and keeps its row
loop as the fallback.

- **Output-stationary.** A block of 16 consecutive outputs stays in registers while every row
  that reaches it is added in. The block is stored once, so no row reads what another row stored.
  The rows read the inner operand directly, and windows at its two ends read zero-padded
  16-word copies. When 16 does not divide the output length, the last block is the last 16 words
  and leaves alone the words an earlier block wrote, so no partial block is copied.
- **Products are summed, not reduced one by one.** A stored word is below `p < 2^31`, so a
  product is below 2^62. The products go into 64-bit lanes: `umlal`/`umlal2` on NEON, and
  `vpmuludq` on the even and odd words on AVX2. Every four rows a lane is folded,
  `h 2^32 + l -> h c + l` with `c = 2^32 mod p`. That keeps it congruent and below `p 2^32`, and
  four products still fit beside it for every `p < 2^31`; the tests check the tightest moduli.
- **One reduction per output.** Montgomery-form words multiply to `R^2` times the product, so a
  single Montgomery reduction of the sum gives the product's stored word. Mersenne-31 words are
  residues, and one `2^31 = 1` fold of the folded sum reduces them. The result is added onto
  `out`. The kernel keeps the accumulate contract, and `karatsuba.rs`'s contract tests pass
  unchanged.
- **No new modular multiply.** #1208's packed Montgomery product reduces every product. Here the
  sums are 64 bits wide and reduced once per output, the way the 31-bit elimination lane is
  (`linalg/lane/band.rs`). That reduction costs about half as many multiplies per output-row.

`packs` picks the shapes. It takes products with an inner operand of 16 or more. Over a
Montgomery field it takes those with an outer operand of 6 or more, or `outer x inner >= 128`.
Over Mersenne-31, whose own row loop is about twice as fast, it takes outer >= 24 with inner >= 32,
outer >= 12 with inner >= 48, outer >= 8 with inner >= 128, or outer >= 4 with inner >= 256. The
bounds come from the grid in §2. x86 takes the same shapes until the bench host reads them.

## 2. What it gains

The dispatcher table, 27 shapes through `karatsuba_unstable` at the shipped base case
(`records/final/school.txt`, three processes; `records/final3/school.txt`, five, agrees within
0.01 on every geomean). Ratio is new / `main`:

| shape | KoalaBear `main` | KoalaBear | Mersenne-31 `main` | Mersenne-31 | BabyBear | Goldilocks | BN254 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2x2 | 17 ns | 1.05 | 17 ns | 1.04 | 1.05 | 0.99 | 1.00 |
| 3x3 | 22 | 1.09 | 22 | 1.09 | 1.04 | 1.00 | 1.00 |
| 9x9 | 47 | 1.03 | 41 | 0.99 | 1.02 | 1.00 | 0.99 |
| 2x512 | 506 | **0.52** | 228 | 1.00 | 0.52 | 0.99 | 0.98 |
| 12x33 | 187 | **0.43** | 81 | 1.04 | 0.43 | 1.01 | 1.00 |
| 16x16 | 127 | 0.54 | 79 | 1.00 | 0.53 | 1.00 | 0.99 |
| 24x24 | 281 | 0.37 | 133 | 1.00 | 0.36 | 1.00 | 1.00 |
| 32x32 | 494 | 0.31 | 210 | **0.72** | 0.31 | 0.99 | 0.99 |
| 47x47 | 997 | **0.30** | 421 | **0.68** | 0.28 | 1.01 | 0.98 |
| 4x256 | 502 | 0.36 | 212 | 0.85 | 0.37 | 1.00 | 1.00 |
| 47x300 | 6536 | **0.19** | 2680 | **0.47** | 0.19 | 1.00 | 1.02 |
| 64x64 | 1556 | 0.35 | 689 | 0.76 | 0.35 | 1.00 | 1.00 |
| 512x512 | 40674 | 0.33 | 17707 | 0.74 | 0.33 | 1.01 | 0.94 |
| geomean, 27 shapes | | **0.52** | | **0.89** | 0.52 | 1.00 | 1.00 |
| worst | | 1.09 (3x3) | | 1.09 (3x3) | 1.06 (4x4) | 1.05 (1x64) | 1.02 |

The isolated schoolbook kernel (`KERN=1`, 30 shapes, `records/final/kern.txt`) gives geomeans of
0.70 over KoalaBear and BabyBear and 0.94 over Mersenne-31. The finer grid (`records/final/grid.txt`)
is 0.52 and 0.92. Shapes from 64x64 up gain through Karatsuba's leaves, which are 25-47
coefficients long. Mersenne-31's 100x100 is flat because its leaves, 25x25 and 25x50, stay below
its bounds.

**The declined shapes.** Every shape below 16 takes exactly the code it took before, after one
inlined length test, and still reads 2-9% slower than `main`: 3x3 at 1.07-1.09, 2x2 at 1.04-1.05.
Goldilocks never reaches the hook, so its code is unchanged, yet its 1x64 reads 1.05 and 1.07 in
the same two runs. On this laptop a few percent on a 17-40 ns call is within what code placement
moves, and inlining the decline path at `95d19903` did not change it. Whether these shapes really
cost anything needs the pinned bench host. That is one reason the issue's 1.02 bound is not
claimed as met.

**In the tree** (`records/final/tree.txt`, `product_of_factors` at 40-48 zeros, three processes at
each of three held-allocation pads):

| zeros | KoalaBear `main` | KoalaBear new | Mersenne-31 `main` | Mersenne-31 new |
|---:|---:|---:|---:|---:|
| 42 | 1635-1653 ns | 1534-1538 | 1420-1450 | 1427-1437 |
| 43 | 2453-2551 | 1898-1910 | 2046-2109 | 2013-2068 |
| 45 | 1759-1772 | 1625-1632 | 1506-1519 | 1518-1545 |
| 47 | 2290-2303 | 2044-2070 | 1952-1974 | 1959-2000 |
| 43 / 42 | 1.48-1.56 | **1.24** | 1.44-1.47 | **1.40-1.44** |
| 47 / 45 | 1.30 | **1.25-1.27** | 1.29-1.31 | **1.29-1.30** |
| geomean, 40-48 | | 0.91 | | 1.00 |

KoalaBear's tree gets faster at every size, because its top products (17x17, 33x11-33x15) now
take the kernel. Mersenne-31's tree products all stay below its bounds, so its tree does not move.

## 3. Why the hole stays

At 43 zeros the tree's products are 21 of 2x2, 10 of 3x3, one 3x2, 5 of 5x5, 2 of 9x9, a 9x4, a
17x17 and a 33x12. Giving the kernel every longer product (`t1`, `all`) leaves the hole at 1.17-1.24
(`records/screening/hole_t1_all.txt`). Removing it takes the short ones (inner below 16). The
screens, two rounds at pad 0, `records/screening/`:

| arm | short products | KoalaBear 42 / `main` | 43 / 42 | Mersenne-31 42 / `main` | 43 / 42 |
|---|---|---:|---:|---:|---:|
| `fold4` | vector kernel, blocks of 16 | 1.37 | 1.04 | 1.56 | 1.03 |
| `t4` | vector kernel, blocks of 8 | 1.32 | 1.01 | 1.29 | 1.00 |
| `t2` | scalar, 64-bit sum per output | 1.26 | 1.11 | 1.44 | 1.09 |
| `t5` | scalar, unrolled for outer 1-8 | **0.96-0.97** | 1.12-1.13 | 1.06-1.08 | 1.11 |
| `t6` | `t5` for outer 1-3, generic above | 0.95 | 1.23 | 1.04 | 1.17 |

(`fold4` is a one-round screen, not kept. `main`'s 43 / 42 in the same files is 1.28-1.76.) An
output-stationary kernel on the short products does take the hole away: 43 runs within 0-4% of
42's time per unit of work. But the cost moves to every size. The vector forms waste most of a
block on a 5-coefficient output. The scalar form `t5` is the cheapest, and it leaves 43 / 42 at
1.11-1.13, so it does not meet the gate either. It is no slower than `main` in KoalaBear's tree,
yet it is 5-29% slower than the generic kernel on those shapes in isolation
(`records/screening/kern_t5.txt`: KoalaBear 4x4 1.19, 8x8 1.25, 9x9 1.29; Mersenne-31 up to 1.35),
and 6-8% slower in Mersenne-31's tree. `t6` shows that 5x5 and 9x9 carry part of the hole, so a
cheaper form for outer 1-3 alone is not enough.

So the issue's gate fails on two counts: no tested form brings 43 / 42 within 1.10 without slowing
the short products in isolation, and the shipped kernel, which declines them, leaves the hole.
#2614's diagnostic made the same trade (6-18% slower at the sizes without a hole). What the hole
needs is a short-product kernel that stores each output once and is no slower than the row loop
at 2x2-9x9 in isolation. On this core none of the forms in
`kernels/packed_schoolbook_explored.rs.txt` is.

## 4. What is left

- **x86.** The AVX2 path compiles, and its tests pass under Rosetta 2's AVX2 translation, which
  checks results, not speed. Nothing was timed. The bench host should run §2's three tables and
  set `packs` for x86. If AVX2 loses anywhere before then, the bound for that reduction goes up.
- **The declined short shapes**, at 1.02-1.09 here: a pinned read on the bench host decides
  whether they are code placement or cost.
- **The hole and `FROM_ZEROS_CROSSOVER`.** These stay as #2614 left them. The crossover comes down
  toward 23 only once a short-product kernel passes §3's bar.
- **Karatsuba's base case.** A 4-byte schoolbook 3x faster at 47x47 probably moves the 48-coefficient
  base case, and the transform crossovers measured against it, up. That was not re-measured here.
