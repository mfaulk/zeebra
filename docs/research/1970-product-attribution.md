# M48 P: the 31-bit gap by stage and per product on 0.12.0, beside msolve's F4 (#1970)

**Verdict:** reference: on the route 0.12.0 ships, the product gap to msolve 0.12.0's conventional F4 is the elimination kernel's inner loop and nothing else. Zeebra's band kernel spends 1.16–1.19 user cycles a coefficient product at 2³¹ − 1 where msolve's interleaved kernel spends 0.64–0.67, at 1, 8 and 32 workers alike, and the difference follows the accumulator: 8-byte cells against msolve's 4-byte Shoup-reduced ones (2-byte at GF(31), 0.25–0.28 cycles). The one build for #2626 is a 32-bit accumulator in `linalg::lane::band`, projected at 1.56× on planted MQ-20 at 2³¹ − 1 at 8 workers (1.34× if it reaches only 0.80 cycles a product; break-even 0.87): **go**.

**Measured at:** Zeebra `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`, also
`measured/1970-product-attribution`): Z0 of M48, `m34_matrix` SHA-256 `a4b53f90…dcae387` from the
pinned store (`git archive`, `--release --locked -j24`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`,
empty target directory). No instrument was built: every Zeebra figure is that binary's reply, with
and without `--stages`, or a `perf record` of it. msolve 0.12.0 (`ee8e27aa`), the provisioned
binary (SHA-256 `dd49faeb…242f`), through `comparand_arm` (`559a2b7f`) with `--signature-f4 0`.
Bench host (Threadripper PRO 5995WX), CPUs 8–39 (CCDs 1–4), **publication mode**, 2026-12-30 UTC:
jobs `5dc53bd65cf8` (clocks, three pairs) and `c65976ee7fd5` (profiles, one a cell). Product
counts by round are #2458's (`research/2458-msolve-f4-products/records/`, measured at
`32b7c645`), checked here batch by batch against the staged replies' matrices.

**Issue:** #1970, as restated by M48 package P
([`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §3 P). The build it chooses is #2626.
Method for msolve: [`msolve-012-work.md`](msolve-012-work.md) (#2257), its stage clocks from its
own `TIMINGS` block. Counts: [`m46-f-msolve-f4-products.md`](m46-f-msolve-f4-products.md). The
laptop stage of this issue is [`1970-31bit-reattribution.md`](1970-31bit-reattribution.md).
Records and every table: [`research/1970-product-attribution/`](../../research/1970-product-attribution/README.md),
[`tables.md`](../../research/1970-product-attribution/tables.md).

## Summary

| Question | Answer |
|---|---|
| What ships on these rows at 0.12.0? | The signature engine on all three. On the two planted rows #2459's `coprime_stop_on_overdetermined` fires and the run ends after degree 5 (no batch past it in any reply), so Zeebra does 0.41× of msolve's products (143.7 against 351.2 billion at 2³¹ − 1). Bilinear 4×12 is square: no stop, the ranked cascade above one worker. |
| The call against msolve's F4 | Planted MQ-20 at 2³¹ − 1: **0.848, 0.882, 1.137** of msolve at 1, 8, 32 workers. GF(31): 2.28, 2.08, 1.65. Bilinear 4×12: 1.52, 2.23, 2.90 (§1). |
| Where the call goes (2³¹ − 1, 8 workers) | Elimination passes 5.49 s of 6.93 s staged (79%), the pair update 0.84 s (12%), setup and settle 0.41 s (6%), symbolic 0.16 s. msolve: linear algebra 7.35 s of 7.64 s (96%), every other stage 0.29 s (§2). |
| Per product | Wall 0.038 ns against 0.021 (1.83×); kernel cycles 1.17 against 0.64 (1.84×). The same 1.8× at 1 and 32 workers: the gap is per core, not in scaling (§3). |
| Why | The kernels have the same form: a sparse pivot applied to a group of interleaved rows, one column at a time. Zeebra's cells are `u64`, msolve's `u32` in [0, p) by Shoup's method: 8 bytes a cell against 4. On the planted rows, across both engines and three widths, the kernel costs 0.13–0.17 cycles per accumulator byte (§4). |
| Share of a batch that is not products | 14% of the degree-5 batch at 1 and 8 workers, 28% at 32 (planted MQ-20). Bilinear's degree-7 batch, which holds 64% of its products, is 2.5–12% outside elimination; its other batches 17–64% (§3, `tables.md` §4). |
| Ranked candidates (planted MQ-20, 2³¹ − 1, 8 workers) | 32-bit band accumulator **1.56×** (1.34× at 0.80 cycles); the last degree's pair update under the stop 1.13×; setup and settle 1.06×; the rest ≤ 1.01× (§5). |
| #2626 | **Go**: the 32-bit accumulator in `src/linalg/lane/band.rs`, projected 1.56× against the bar of 1.25×. |

## 1. What ran

| Arm | What |
|---|---|
| `z0` | Z0, the panel's command line (`research/2279-panel/plan.py`, `discovery` tier), no flag: the call |
| `z0-stages` | the same with `--stages`: the split. It reads 1.00–1.03× of `z0` |
| `msolve-f4` | `comparand_arm --arm msolve-f4`: msolve 0.12.0 `--signature-f4 0 -g 2 -v 1 -t N`; its `TIMINGS` block from the kept log |
| `prof-z0`, `prof-msolve-f4` | `perf record -e cycles:u -F 1999` around Z0 and around msolve on the input file the `msolve-f4` arm wrote; flat samples, no stacks (`perf_event_paranoid` 2) |
| `count-stop`, `count-sig` | the forced signature engine for its product counters. Refused: the forced engine needs `research-sigf4`. The products come from #2458 instead (below) |

Rows: planted MQ-20 at 2³¹ − 1 (`m31/mq-dense-20-s20`) and at GF(31), bilinear 4×12 at BabyBear,
the panel's bytes. Workers 1, 8, 32 on CPUs 8, 8–15, 8–39. Three repetitions, arms rotated; 87 of
90 clock attempts clean (three 32-worker attempts on 2³¹ − 1 flagged for a busy SMT sibling, one
of each arm), 18 of 18 profiles. One basis digest a row across every attempt.

**Products.** Z0's adaptive reply carries no product count. #2458 counted the same route (the
signature engine, with the stop on the planted rows) at `32b7c645`; since then the signature
engine changed only in the ranked cascade (#2518). Every batch of every staged reply here has
#2458's matrix: rows, columns, reducer rows, entries and zero rows, at every degree, row and worker
count (`tables.md` §4, column *match*). So the counts transfer, with one exception: on bilinear
above one worker the ranked cascade makes the products depend on the schedule (#2518), and the
figures there are per one-worker product.

## 2. The call by stage, beside msolve

msolve's six `TIMINGS` terms, with Z0's staged clocks mapped onto them (`tables.md` §2 gives the
mapping). Seconds, medians, Z0 / msolve.

| Row | Workers | select | symbolic | update | convert | passes / linear algebra | reduce gb | call |
|---|--:|---|---|---|---|---|---|---|
| planted MQ-20, 2³¹ − 1 | 1 | 0.00 / 0.72 | 0.68 / 0.22 | 5.64 / 0.07 | 0.36 / 0.04 | 38.16 / 51.82 | 0.01 / 0.00 | 44.86 / 52.89 |
| | 8 | 0.01 / 0.15 | 0.16 / 0.11 | 0.84 / 0.01 | 0.43 / 0.02 | **5.49 / 7.35** | 0.00 / 0.00 | 6.93 / 7.64 |
| | 32 | 0.01 / 0.11 | 0.15 / 0.11 | 0.71 / 0.07 | 0.43 / 0.04 | 1.76 / 2.38 | 0.00 / 0.00 | 3.07 / 2.70 |
| planted MQ-20, GF(31) | 1 | 0.01 / 0.70 | 0.70 / 0.22 | 5.63 / 0.07 | 0.29 / 0.04 | 40.52 / 19.44 | 0.00 / 0.00 | 47.14 / 20.46 |
| | 8 | 0.01 / 0.14 | 0.16 / 0.11 | 0.86 / 0.01 | 0.26 / 0.02 | 5.31 / 2.84 | 0.00 / 0.00 | 6.61 / 3.12 |
| | 32 | 0.01 / 0.18 | 0.16 / 0.15 | 0.71 / 0.18 | 0.27 / 0.03 | 1.66 / 1.15 | 0.00 / 0.00 | 2.82 / 1.67 |
| bilinear 4×12, BabyBear | 1 | 0.83 / 0.92 | 3.12 / 0.23 | 9.12 / 0.03 | 1.20 / 0.07 | 55.38 / 47.24 | 5.34 / 0.00 | 75.00 / 48.54 |
| | 8 | 0.89 / 0.25 | 0.94 / 0.13 | 2.21 / 0.01 | 1.37 / 0.02 | 10.38 / 6.85 | 0.81 / 0.00 | 16.64 / 7.27 |
| | 32 | 0.91 / 0.35 | 1.00 / 0.31 | 1.43 / 0.21 | 1.24 / 0.17 | 5.55 / 2.48 | 0.24 / 0.00 | 10.42 / 3.49 |

- **On the planted rows Zeebra's passes are shorter than msolve's linear algebra at 2³¹ − 1**
  (5.49 s against 7.35 s at 8 workers), because the stop leaves it 0.41× of the products. What is
  left outside the passes is Zeebra's: the pair update is 12% of the call at 1 and 8 workers and
  23% at 32, where msolve's is under 3%.
- **The pair update is the last degree's.** The degree-5 batch's bookkeeping is 5.52 s, 0.78 s
  and 0.64 s at 1, 8 and 32 workers (`tables.md` §4): `criteria_ns` for the pairs of the elements
  degree 5 produced, which the stop then never selects.
- **At 32 workers the fixed terms decide the row.** Passes scale 3.1× from 8 to 32 workers;
  the update (0.84 → 0.71 s) and setup with settle (0.41 → 0.41 s) do not, and they are 37% of
  the 32-worker call. That is why 2³¹ − 1 is ahead of msolve at 8 workers and 1.14× behind at 32.
- **Bilinear's terms outside the passes** are 4.9 s of 10.4 s at 32 workers: package S's
  question (#2627), not this one.

## 3. Per product

| Row | Workers | Zeebra products | msolve products | wall ns/product, Zeebra | msolve | ratio | kernel cycles/product, Zeebra | msolve | ratio |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | 1 | 143.7 × 10⁹ | 351.2 × 10⁹ | 0.266 | 0.148 | 1.80 | 1.16 | 0.65 | 1.79 |
| | 8 | | | 0.038 | 0.021 | 1.83 | 1.17 | 0.64 | **1.84** |
| | 32 | | | 0.012 | 0.007 | 1.81 | 1.19 | 0.67 | 1.77 |
| planted MQ-20, GF(31) | 1 | 134.6 × 10⁹ | 329.5 × 10⁹ | 0.301 | 0.059 | 5.10 | 1.29 | 0.26 | 5.04 |
| | 8 | | | 0.039 | 0.009 | 4.57 | 1.18 | 0.25 | 4.70 |
| | 32 | | | 0.012 | 0.003 | 3.54 | 1.29 | 0.28 | 4.65 |
| bilinear 4×12, BabyBear | 1 | 176.4 × 10⁹ | 286.4 × 10⁹ | 0.314 | 0.165 | 1.90 | 1.49 | 0.72 | 2.07 |
| | 8 | | | 0.059 | 0.024 | 2.46 | 1.62 | 0.72 | 2.25 |
| | 32 | | | 0.031 | 0.009 | 3.63 | 1.79 | 0.76 | 2.34 |

*Wall* is the passes' (Zeebra) or linear algebra's (msolve) wall over the products. *Kernel
cycles* are the user cycles of the profile's `kernel` class (the band and field elimination
kernels; msolve's `reduce_dense_row*` functions) over the products. The two measures agree at 2³¹ − 1
to 2%. At GF(31) at 32 workers they part (3.54 and 4.65): msolve spends 49% of that profile's
cycles in `gomp_barrier_wait_end`, which the wall counts and the kernel class does not.

- **The gap is per core.** At 2³¹ − 1 the ratio is 1.77–1.84 at every worker count on both
  measures. Zeebra's added workers do not wait on anything the kernel ratio misses: its profiles
  show no user-mode spin, and its passes scale 7.0× to 8 workers against msolve's 7.1×.
- **Where the kernel's cycles are.** At 2³¹ − 1, 8 workers, `apply_band` holds 87.7% of Z0's
  cycles and the band's sweep 2.8%: every product of the call is in the band. msolve's
  interleaved-row kernel (`reduce_dense_rows_by_known_pivots_ff_32`) holds 65.7%, its dense route
  for new pivots 27.6%. Per product the two msolve routes cost about the same, 0.62 and 0.68
  cycles (#2458's split: 95.4 billion of its products are dense): msolve's lead is not its dense
  route.
- **Bilinear** adds a scaling gap on top of the same per-core one (1.90 at one worker, 3.63 wall at
  32), and its kernel class includes the field kernels outside the band (`subtract_shared`, 8% of
  the 32-worker profile).
- **The batches that are not products.** On the planted rows the degree-5 batch holds 98% of the
  products; 14% of its wall at 1 and 8 workers is outside elimination (bookkeeping 11.8–12.6%,
  symbolic 1.5–2.0%), 28% at 32. Bilinear's degree-7 batch (113.0 of 176.4 billion products) is 2.5%,
  5.2% and 12.4% outside elimination; its degree-6 batch spends 29–42% of its wall in the pair update.
  Sorting and allocation are each under 1% of every Zeebra profile (`tables.md` §5).

## 4. Why: the accumulator's width

Both kernels apply one sparse pivot to a group of rows held interleaved, column-major, so a term
of the pivot updates one column of every row of the group with a vector operation. The difference
is the cell:

| Kernel | Cell | Rows a group | Bytes a column | Reduction | Kernel cycles a product |
|---|---|--:|--:|---|--:|
| Zeebra `linalg::lane::band` (`apply_band`, AVX2), both fields | `u64`, kept below a bound, compare and subtract each step | 4 or 8 | 32 or 64 | one compare a step | 1.16–1.29 |
| msolve `la_ff_32.c` (2³¹ − 1, BabyBear) | `u32` in [0, p), Shoup's method (`LA_ACC_REDUCED`) | 8 | 32 | Shoup quotient each step | 0.64–0.76 |
| msolve `la_ff_8.c` (GF(31)) | `u16` in [0, p²] | 16 | 32 | borrow corrected by p² | 0.25–0.28 |

Cycles a product per accumulator byte on the planted rows: 0.15–0.16 (Zeebra), 0.16–0.17 (msolve,
32-bit), 0.13–0.14 (msolve, 16-bit). The cost tracks the bytes a product moves, not the prime and not the arithmetic:
Zeebra pays the same 1.2 cycles at GF(31) as at 2³¹ − 1. At degree 5 a band of 8 rows over 15,002
columns is 0.96 MB of `u64` cells and 0.48 MB of `u32` (which band width each batch took was not
recorded): the one spills the 512 KB L2 of a Zen 3
core and the other fits it. That is a reading, not a measurement: no cache counter was taken.

## 5. Candidates, ranked by return on planted MQ-20 at 2³¹ − 1 at 8 workers

The call is 6.77 s (`z0`, three pairs; 0.882 of msolve). A saving is read on the staged split and
scaled by staged ÷ unstaged (1.023). Each projection is the call over the call less the saving.

| # | Candidate | Saving at 8 workers | Projected | At 32 workers | Line |
|---|---|---|--:|--:|---|
| 1 | **32-bit band accumulator**: `u32` cells in [0, p) with Shoup's reduction, 8 rows a 256-bit vector, for primes below 2³¹ | the passes at msolve's 0.64 cycles a product: 5.49 × (1 − 0.64/1.17) = 2.48 s staged | **1.56×** (1.34× at 0.80 cycles) | 1.34× | **go**, #2626 |
| 2 | Check the coprime stop before the finished degree's pair update | the degree-5 bookkeeping, 0.78 s | 1.13× | 1.26× | follow-up, not this build |
| 3 | Elimination setup and settle down to msolve's convert | 0.41 − 0.02 s | 1.06× | 1.15× | — |
| 4 | The rest of the pair update | 0.06 s | 1.01× | — | — |
| 5 | Symbolic step and selection | Zeebra is already under msolve's (0.17 s against 0.26 s) | 1.00× | — | — |
| 6 | Added workers | the kernel ratio is the same at 1, 8 and 32 workers | 1.00× | see 2, 3 | — |

- **Only the kernel clears 1.25×.** Break-even is 0.87 cycles a product, 56% of the way from
  1.17 to msolve's 0.64. Candidates 2–5 together are 1.22× at most.
- **The projection is msolve's measured rate with the same kernel form,** not a Zeebra prototype.
  A 4-byte cell has to buy back the Shoup quotient's extra multiply; msolve's kernel shows that it
  does, at 0.62 cycles on its sparse route.
- **The same build reaches the other rows**: BabyBear is below 2³¹, so bilinear 4×12's kernel
  (1.49 cycles at one worker against 0.72) is in scope, as are KoalaBear rows. GF(31) needs a
  16-bit cell for the 4.7–5.0× there, which is #1196's question and not this build.
- **Candidate 2 is the 32-worker cell's lever** (1.26× there, 21% of that call) and costs no
  kernel work; it is filed as a follow-up.
- **The rejections stand.** No figure here touches the row cache, linear substitution, the
  hand-over probe or `2149-elimination-reuse.md`: msolve's lead on these rows is in one function,
  and its products are not fewer than the ones Zeebra would do without the stop (#2458).

## 6. For #2626

**The one build:** a 32-bit accumulator in `src/linalg/lane/band.rs` (`apply_band`, `sparse_avx2`,
`dense_avx2`, the sweep's read-out), cells `u32` in [0, p) or [0, 2p) by Shoup's method, eight
rows a 256-bit vector, for primes below 2³¹ (2³¹ − 1, BabyBear, KoalaBear). **Projected 1.56× on
planted MQ-20 at 2³¹ − 1 at 8 workers** (to 4.34 s from 6.77 s), 1.34× if the kernel reaches only
0.80 cycles a product. **Go** against 1.25×. The scored target of 0.80 of Z0 is 1.25×.

What #2626 should read first, on the band alone: cycles a product at degree 5 against 1.17 (this
note's `prof-z0` at 8 workers), with the basis digest `0446f6014289` unchanged.

## 7. What is not answered

- **Why exactly the 8-byte cell costs what it does.** The L2 reading in §4 is arithmetic on sizes;
  no cache or memory counter was taken, and the profiles are flat (no stacks).
- **Products on bilinear above one worker** depend on the schedule (#2518); its per-product
  figures at 8 and 32 workers are per one-worker product.
- **msolve's build.** The provisioned binary's kernel width (AVX2 against AVX-512) was not read
  from its configuration; `LA_NR` is 8 with AVX2 and 16 with AVX-512 at 32-bit cells. The host
  is Zen 3, which has no AVX-512, so 8 is the only choice it can have run.
- **Budget.** 2,132 s of child wall (0.59 P620 hours: clocks 1,759 s, profiles 373 s) of the
  four hours #1970 had; P's other 11.4 hours go to #2626.
