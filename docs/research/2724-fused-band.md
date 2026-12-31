# A fused band step with 32-bit cells: bounds, the kernel, and a development screen (#2724)

**Verdict:** pending: built and proved, not adopted; stage 1 of #2724, with adoption left to the bench host (#2735).

- **Built.** A band step over `u32` cells that sums *K* pivots' products in `u64` and reduces once (`linalg::lane::fused`, feature `research-fused-band`). It is proved exact at *K* = 4 for every prime of the 31-bit lane and agrees with the shipped step.
- **Laptop figures** (unpinned, M4 Pro, development figures): portable code against the shipped NEON kernel, on eight-row dense spans.
  - Folding at 2³¹ − 1 reads **0.94–0.98×** of the shipped step's time per product.
  - Barrett's reduction at BabyBear and KoalaBear reads **1.10–1.12×**, slower.
  - Two pivots fused twice reads 1.13–1.46×.
- **Correction to #2723.** Montgomery's REDC, which #2723's model A assumed at *K* = 2, cannot serve this step at all (§2).
- **Not done.** No sweep defers pivots to fuse them yet, so there are no engine digests. That stage is #2735's.

**Measured at:** `6464f131`, `fused_band_screen` built `--release` (thin LTO, rustc 1.95.0, binary `76be13b8…4c2e`), macOS laptop, Apple M4 Pro, 2026-12-31, unpinned. Records: [`research/2724-fused-band/`](../../research/2724-fused-band/).

**Issue:** #2724. Static analysis that proposed the build: [`2723-band-static.md`](2723-band-static.md) §4 (#2723).

## 1. The headroom

A cell below *p* plus *K* products of at most (*p* − 1)² each must stay at or below 2⁶⁴ − 1. The largest such *K* is `depth(p)`:

| Prime | (*p* − 1)² | *K* | 5 (*p* − 1)² + *p* − 1 |
|---|--:|--:|--:|
| 2³¹ − 1 | 2⁶² − 2³³ + 4 | **4** | above 2⁶⁴ |
| BabyBear, 2³¹ − 2²⁷ + 1 | about 0.88 · 2⁶² | **4** | above 2⁶⁴ |
| KoalaBear, 2³¹ − 2²⁴ + 1 | about 0.98 · 2⁶² | **4** | above 2⁶⁴ |

Smaller primes have more headroom. The tests check, for each edge prime and every prime below 2000, that `depth` names a *K* that fits while *K* + 1 does not. They also check:

- both reductions at the edges of `u64`;
- a band whose every cell, value and multiplier is *p* − 1;
- every two-pivot sum at the primes 2 to 11;
- agreement with the shipped band step on four random pivots at each edge prime.

w59 has no band (the band exists only on the 31-bit lane), so the issue's `u128` variant has nothing to attach to.

## 2. The reduction

- **Barrett.** Exact for every `u64`, with the lane's own constant. It needs a 64×64 → 128 high product per cell, which neither NEON nor AVX2 has as a vector instruction.
- **Folding at 2³¹ − 1.** Two folds by 2³¹ and a subtract, all in vector lanes.
- **REDC does not apply.** REDC returns *s* / *R*. With the cell added to the sum, the cell is divided by *R* too. Pre-scaling the multipliers by *R* cancels that only for the products. Keeping the cell correct means entering it as *c* · (*R* mod *p*), a product of its own. Under REDC's ceiling of *p* · 2³² that leaves room for one pivot, not two. Keeping cells in Montgomery form instead breaks at the columns a pivot does not touch, whose scale would drift.

  #2723's model A counted instructions, and its figure (0.446 cycles a product) is for a step that would give wrong residues. The folding model (0.361, 2³¹ − 1 only) is unaffected.

## 3. Development screen

`fused_band_screen` applies four dense pivots to an eight-row band:

- the shipped step one pivot at a time (NEON on this laptop);
- the fused step with four pivots a column (`fused-4`);
- the fused step with two pivots a column, twice (`fused-2x2`).

All three make the same products and leave the same residues, which the screen asserts before it times anything. Medians of 15 rounds, ns per product; three repetitions agree within 0.002 ns:

| Prime | Reduction | Span | Shipped | fused-4 | fused-2x2 | fused-4 / shipped |
|---|---|--:|--:|--:|--:|--:|
| 2³¹ − 1 | folding | 4096 | 0.171 | 0.166 | 0.194 | **0.97** |
| 2³¹ − 1 | folding | 256 | 0.165 | 0.156 | 0.184 | **0.94** |
| BabyBear | Barrett | 4096 | 0.170 | 0.190 | 0.250 | 1.12 |
| BabyBear | Barrett | 256 | 0.165 | 0.181 | 0.240 | 1.10 |
| KoalaBear | Barrett | 4096 | 0.170 | 0.190 | 0.250 | 1.12 |
| KoalaBear | Barrett | 256 | 0.165 | 0.181 | 0.241 | 1.10 |

**What the screen shows.** On this machine the shipped step is already fast: the M4's NEON kernel takes about 0.17 ns a product, near one product a cycle per lane pair. Fusing four pivots saves loads and stores but adds the reduction, and only folding's reduction is cheap enough to come out ahead. Two pivots a column spend a reduction per two products and lose everywhere.

**What it does not show.**
- An AVX2 fused kernel against Z0's AVX2 step, where #2723 measured Z0 at 1.9–2.3× its model, and where bytes may matter more.
- A sparse span: the fused step needs pivots over the same columns, which in a sweep means deferring each pivot's tail to the next lead.

## 4. What stage 2 needs (#2735)

1. **A sweep that fuses.** Defer each pivot's tail until *K* pivots share it. Compute the later multipliers by looking ahead at the cells of their lead columns. Apply the shared span in one fused step and the ragged heads one pivot at a time. Then check digest equality with the shipped sweep on the research corpus and the guard set.
2. **AVX2 and NEON fused kernels.** Folding at 2³¹ − 1. At BabyBear and KoalaBear, a special-form fold (2³¹ ≡ 2²⁷ − 1, 2³¹ ≡ 2²⁴ − 1) in place of Barrett.
3. **The bench-host read #2723 recommended first:** cache and branch counters on Z0's `apply_band` at planted MQ-20, before any clock.

Until a sweep fuses, nothing in the engines calls this step.
