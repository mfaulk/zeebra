# The band kernel's inner loops against msolve's, instruction by instruction (#2723)

**Verdict:** reference: **the 0.52 cycles a product are not in the instructions.** On a static Zen 3 model (`llvm-mca -mcpu=znver3`), Z0's shipped four-row dense loop costs **0.59 cycles a product**, and msolve 0.12.0's interleaved Shoup loop costs **0.56**. #2626's Shoup band costs 0.61 at four rows and 0.52 at eight. Every steady-state loop of the three kernels models at 0.52–0.68 cycles a product, at 2.1–3.4 instructions a product, and every one is bound on the four vector ALU pipes. None carries a dependency from one iteration to the next. Against the measured kernel cycles, Zeebra's four builds run at **1.9–2.3 times their modelled bound** while msolve's two routes run at 1.1. So the gap is in what the model leaves out: the memory system and the work around the inner loop. The 4-byte cell did not change Zeebra's excess (#2626: 2.3× and 2.0×), so the cell's width is not the cause on its own. **For #2724:** a delayed reduction applied once per product cannot recover more than the 4–10% that separates the loops' models. The lever is fusing *k* pivots per column, so that a cell is loaded and stored once for *k* products. At eight rows with 32-bit cells, that models at **0.45 cycles a product at *k* = 2** (Montgomery) and 0.36 at *k* = 4 (2³¹ − 1 only), and moves 2.5–4.5 bytes a product against Z0's 17. Its first read on the bench host should take cache counters on Z0, because the model cannot say whether the bytes are the cause.

**Correction (#2724):** the *k* = 2 Montgomery model (0.45 cycles a product) is of a step that would give wrong residues. REDC divides the cell by *R* along with the products, and keeping the cell exact costs a product slot, which leaves *k* = 1 under REDC's ceiling ([`2724-fused-band.md`](2724-fused-band.md) §2). The folding model (*k* = 4, 2³¹ − 1) stands, and Barrett's reduction allows *k* = 4 at every 31-bit prime.

**Measured at:** not measured here — no clock was read. The cycle counts are `llvm-mca` 21.1.8's model of loops from cross builds of `v0.12.0` (`8c8b6836`, Z0) and `measured/2626-band-u32` (`91dd73d6`) on a macOS laptop (`rustc` 1.99.1, `--release`, `x86-64-v3`), and of msolve 0.12.0's `gb.c` (GCC 15.3.0, `-O2 -march=znver3`). The measured kernel cycles are quoted from [`1970-product-attribution.md`](1970-product-attribution.md) (§3, at `8c8b6836`) and [`2626-band-u32.md`](2626-band-u32.md) (§2, at `91dd73d6`). Records: [`research/2723-band-static/`](../../research/2723-band-static/README.md).

**Issue:** #2723, from #1970 and #2626; it decides what #2724 builds. Related: #2632 (M48), #1196, #1972.

## 1. What was read

For each kernel, the inner loops of the AVX2 path, cut from the disassembly at the backward branch:

| Kernel | Loop | Rows a pass | Cell |
|---|---|--:|---|
| Z0 `linalg::lane::band::apply_band` | dense and sparse pivot, four and eight rows | 4, 8 | `u64` below the lane's bound, one compare and subtract a product |
| #2626 (`91dd73d6`) | the same four loops | 4, 8 | `u32` in [0, p), Shoup's quotient a product |
| msolve `reduce_dense_rows_by_known_pivots_ff_32` (`submul_interleaved_rows`, `LA_ACC_REDUCED`, `lazy = 0`) | sparse known pivot | 8 | `u32` in [0, p), Shoup's quotient a product |
| msolve `reduce_dense_row_by_dense_new_pivots_31_bit` | one dense row, dense new pivots | 1 | `int64` in [0, p²], a borrow corrected a product |

At 2³¹ − 1, msolve's `acc_lazy` returns 0 on AVX2 (the [0, 2p) form needs p < 2³⁰), so the loop
the bench host ran is the `lazy = 0` loop read here. The Z0 loops are those the shipped code
compiles to with `x86-64-v3`: the AVX2 step is inlined into `apply_band`, beside an
auto-vectorized copy of the portable step that the AVX2 dispatch never reaches.

## 2. The loops on the model

`llvm-mca -mcpu=znver3`, 500 iterations, every load an L1 hit. Products are the coefficient
products one iteration does.

| Loop | Products an iteration | Instructions a product | Cycles a product (model) | Bottleneck |
|---|--:|--:|--:|---|
| Z0 dense, 4 rows (the shipped hot loop, #2626 §2) | 8 | 2.50 | **0.587** | FP pipes 0–3 and the store pipe |
| Z0 sparse, 4 rows | 8 | 2.88 | 0.587 | FP pipes |
| Z0 dense, 8 rows | 8 | 2.38 | 0.558 | FP pipes |
| Z0 sparse, 8 rows | 8 | 2.50 | 0.606 | FP pipes |
| #2626 dense, 4 rows (two columns a vector) | 8 | 2.62 | 0.607 | FP pipes 0 and 3 (`vpmulld`, `vpmuludq`) |
| #2626 sparse, 4 rows (two pivot entries a vector) | 8 | 3.38 | 0.683 | FP pipes, shuffles |
| #2626 dense, 8 rows | 8 | 2.12 | 0.521 | FP pipes |
| msolve sparse, 8 rows | 8 | 2.50 | **0.563** | FP pipes 0 and 3 |
| msolve dense, one row | 8 | 3.00 | 0.607 | FP pipes |

- **Z0's loop is not longer than msolve's.** Per eight products Z0's dense loop issues 20
  instructions: two broadcasts, two `vpmuludq`, two `vpaddq` with the cell's load, and per half
  an `xor`, `vpcmpgtq`, `vpsubq` and `vpblendvb` for the bound, and the store. msolve's issues 20
  too: one broadcast, two `vpmuludq`, two `vpmulld`, a shift and a blend for Shoup's quotient, three
  subtracts, two `vpminud`, the load and the store. Z0's compare costs as much as msolve's quotient.
- **No loop carries a dependency.** Each iteration reads and writes its own cells. The register
  chains that `llvm-mca` reports as data dependencies are within one iteration (multiply, add,
  compare, blend), and out-of-order issue overlaps them across iterations.
- **#2626's arithmetic costs 3% more than Z0's on the model at four rows,** and it measured 18%
  more. The model does not explain that difference either.

## 3. Model against measurement

Measured kernel cycles a product: planted MQ-20 at 2³¹ − 1, 8 workers, the bench host
(#1970 §3, #2626 §2). Bytes a product: cell bytes read and written, plus the pivot stream (a
4-byte value per row pass, and a 4-byte column on a sparse pivot).

| Kernel | Model (dense, sparse) | Measured | Measured ÷ model | Bytes a product |
|---|--:|--:|--:|--:|
| Z0, 4 rows | 0.587, 0.587 | 1.17 | **1.99** | 17–18 |
| Z0, 8 rows (`--band-width 8`) | 0.558, 0.606 | 1.08 | 1.8–1.9 | 16.5–17 |
| #2626, 4 rows | 0.607, 0.683 | 1.38 | 2.0–2.3 | 9–10 |
| #2626, 8 rows | 0.521 | 1.03 | 2.0 | 8.5–9 |
| msolve, sparse route | 0.563 | 0.62 | **1.10** | 9 |
| msolve, dense one-row route | 0.607 | 0.68 | 1.12 | 20 |

- **msolve runs near its model and Zeebra at twice its model.** Of the 0.53 cycles a product
  between 1.17 and 0.64, about 0.03 is the loops' instructions and the rest is outside the model.
- **Halving the cell did not change the excess.** Ratios of 2.0 at 17 bytes a product and at 9
  rule out the bytes a product as the sole cause. Bytes alone also do not decide msolve's dense
  route, which moves 20 bytes a product at 1.12× its model. That route streams one 120 KB row front
  to back, which the prefetcher follows. Zeebra's band is 480 KB at degree 5 and is touched at the
  pivot's columns.
- **What the model leaves out, and what is shared by Zeebra's builds and not msolve's:** where
  the cells are when a pivot reads them (L1, L2 or L3; #2250 found the sparse step 15 times an
  L2-resident band's cost at bilinear 9×9's shape), how long each pivot application runs (the call
  sets up its constants, about 40 instructions, then runs a loop whose trip count is the pivot's
  length), and how the sweep between pivots (`LaneBand::sweep`, its own symbol) leaves the cache.
  The model cannot rank these. Cache and branch counters on the bench host can.

## 4. What #2724 should target

**Not the reduction per product.** A per-product kernel spends 2.1–3.4 instructions a product
whatever its reduction; the best of them (#2626 at eight rows, 0.521) is 11% under Z0's shipped
loop on the model and measured 0.95× of Z0 at the same width. #2724 as a per-product kernel would
repeat #2626.

**Fusing pivots a column.** The delayed reduction #2724 names pays when one load and one store of
a cell serve *k* products of *k* pivots, reduced once. The headroom that sets *k* at a 31-bit prime is
small: a `u64` lane holds 2⁶⁴ / (p − 1)² ≈ 4 products at 2³¹ − 1, and a cell reduced to [0, p) by
Montgomery's REDC needs the sum below p·2³², so *k* = 2 (`model/kernels.rs` writes each out):

| Model (`model/kernels.rs`) | Products an iteration | Instructions a product | Cycles a product (model) | Bytes a product |
|---|--:|--:|--:|--:|
| Z0 dense, 4 rows (today) | 8 | 2.50 | 0.587 | 17 |
| `u64` cells, 4 rows, *k* = 2 fused, one compare a column | 16 | 1.62 | 0.362 | 9 |
| **`u32` cells, 8 rows, *k* = 2 fused, Montgomery once a column** | 16 | 1.69 | **0.446** | 4.5 |
| `u32` cells, 8 rows, *k* = 4 fused, 2³¹ − 1 folding (lower bound) | 32 | 1.34 | 0.361 | 2.5 |

Each fused form cuts the instructions a product by a third to a half, and the bytes a product by
2–7×. Fusing is possible because, past the lead of a band's later pivot, the two pivots touch the
same columns with multipliers already known. In a band sweep a pivot is applied when its lead
column is reached, so fusing pivot *j* with the next one means deferring *j*'s tail past the next
lead. That is the blocked sweep of M45 K ([`m45-k-band-kernel.md`](m45-k-band-kernel.md)). It
replayed at 2.45× on the degree-10 cascade's sweeps and about 1.0× elsewhere, on a sparse sweep it
found bound by the pivot stream.

- **The build to try**: eight-row bands of `u32` cells, pairs of pivots fused where their spans
  overlap, Montgomery once per fused column, under a feature, as #2724 describes. The 32-bit cell
  is what makes eight rows fit one 256-bit vector and halves the band's working set.
- **The read to take first**: on the bench host, before any clock, `perf stat` L1 and L2 miss
  and branch-miss counters for Z0's `apply_band` on planted MQ-20 at 2³¹ − 1, and the length
  distribution of the pivots it applies. If the misses carry the excess, the fused kernel's bytes
  are the lever; if short pivots do, fusing helps less than the model says, and the fix is the
  sweep's batching of short applications.
- **The bound that #2724's tests must prove**: *k* products of at most (p − 1)² each, plus a cell
  below p, stay below p·2³² for REDC (*k* = 2 at 2³¹ − 1, BabyBear and KoalaBear), and below 2⁶⁴
  for folding (*k* = 4 at 2³¹ − 1).

## 5. What is not answered

- **Why Zeebra's loops run at twice their model.** Static analysis bounds the instructions; it
  cannot see misses, prefetch, or the trip-count distribution. §4 names the counters that can.
- **The pinned binaries' loops.** These are cross builds with the same compiler, flags and source;
  the pinned `m34_matrix` was not disassembled here (it is on the bench host). A code-layout
  difference between the two would move addresses, not the loops' instructions.
- **msolve's build flags.** `-march=znver3` stands in for the provisioned `-march=native` on
  the host; with AVX2 and no AVX-512, `LA_NR` is 8 either way.
- **The fused kernel's correctness.** `model/kernels.rs` is written to be modelled, not tested.
  #2724 owns the tests.
