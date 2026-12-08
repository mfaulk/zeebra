# CPU performance review: SIMD, layout, locality and parallel execution (#1406)

**Verdict:** reference. CPU profiles and bounded experiments that informed subsequent kernel work.

**Status:** review and three bounded experiments, 2026-12-01. Nothing here changes the crate. The
experiments are a retained patch, not a branch to merge.

**Measured at:** `3176a60e` (`main`, 0.3.0), `examples/m34_matrix.rs` built with `--release`
(Thin LTO, 16 codegen units, `-C target-cpu=x86-64-v3`, line-table debug info) by rustc 1.99.1 /
LLVM 23.1.1. Experiment arms are that commit plus
[`research/cpu-performance-review/experiment.patch`](../../research/cpu-performance-review/experiment.patch),
built from a working tree and not from `git archive`. **Development mode:** Threadripper PRO 5995WX,
no CCD reservation, no exclusive lock, load average 1.0 to 6.1 at attempt start. Read the paired
ratios; the absolute walls are indicative. Every arm of a comparison is one binary, selected by an
environment variable. Records, scripts and tables are in
[`research/cpu-performance-review/`](../../research/cpu-performance-review/README.md).

## 1. Summary

1. **Every panel row runs in the signature engine, and its time is in two reducer loops.** On
   64-bit fields one scalar loop in `Workspace::reduce` is 50 to 83% of single-worker cycles. On
   31-bit fields `LaneWorkspace::reduce` is 36 to 47%.
2. **The 64-bit loop is instruction-bound, not memory-bound, and a third of its instructions are
   bookkeeping.** Replacing the per-entry "touched" bitset with a column scan takes whole solves to
   0.77 to 0.84x at one worker with no arithmetic change. Adding 128-bit delayed-reduction cells
   takes them to 0.59 to 0.79x. Both were measured on whole solves with identical basis digests.
3. **Explicit AVX2 has little left to win in the kernels as they stand.** The 31-bit lane's dense
   arm already compiles to 4-lane AVX2. A cheaper correction step measured 0.98x. The sparse arm is
   a scatter, which AVX2 does not have. 64-bit primes need a 64x64 to 128 multiply, which no AVX2 or
   AVX-512F instruction provides.
4. **At 16 workers the serial symbolic side is the wall.** The main thread holds 21 to 44% of all
   cycles, and its top symbol is the monomial table. Kernel gains shrink there (0.74 to 0.92x).
5. **Huge pages, prefetch into the accumulator, non-temporal stores and NUMA work are not
   supported by the counters.** dTLB misses cost about 1.5% of cycles and the working rows fit L2.

Recommended order: the column scan with a sparsity guard, then the 128-bit cell as a third lane
width, then the same two changes in conventional F4's accumulator after profiling a workload that
reaches it, then the monomial table. Section 10 has the issue-ready tasks.

## 2. Baseline and coverage

### 2.1 Machine

Measured on the primary target itself.

| Property | Value |
|---|---|
| CPU | AMD Ryzen Threadripper PRO 5995WX (Zen 3), 64 cores, 128 threads, one socket |
| Caches | L1d 32 KiB and L2 512 KiB per core; L3 32 MiB per CCD, 8 CCDs (CPUs 0-7 with 64-71, and so on) |
| NUMA | one node |
| Memory | 502 GiB, eight-channel DDR4 |
| Vector ISA | AVX2, FMA, BMI1/2, ADX, PCLMULQDQ, VPCLMULQDQ, VAES, SHA. **No AVX-512.** |
| OS | Linux 7.3.3, transparent huge pages `madvise`, `perf_event_paranoid` 2 (user-mode counters only) |

The M4 Pro laptop was not measured. AArch64 code generation was inspected by compiling for an
installed AArch64 target (§5.3).

### 2.2 Toolchain and build

- MSRV 1.91; installed rustc 1.99.1 with LLVM 23.1.1.
- `.cargo/config.toml` sets `-C target-cpu=x86-64-v3` for x86_64. Setting `RUSTFLAGS` for any
  reason replaces it; `tools/vec_census.sh` confirmed the floor in the measured binary.
- `release` is Thin LTO with 16 codegen units. `release-fat` is the publication build. This review
  used `release` for every arm, so no figure here is a publication figure.
- The library has one intrinsic, PCLMULQDQ in `src/fields/binary_field.rs`, runtime-detected. All
  other vector code is auto-vectorized.

Stability of what a proposal would need, from the primary documentation:

| Mechanism | Status |
|---|---|
| `core::arch` AVX2 intrinsics, `is_x86_feature_detected!` | stable (the macro since 1.27) |
| AVX-512 intrinsics (`avx512f`, `avx512ifma`, ...) | stable since 1.89, below the MSRV |
| `#[target_feature]` on safe functions | stable; callable safely only from a caller enabling the same features |
| `std::simd` | nightly-only (`portable_simd`), so not available under the toolchain policy |

Sources: [std::arch](https://doc.rust-lang.org/std/arch/index.html),
[code generation attributes](https://doc.rust-lang.org/reference/attributes/codegen.html),
[std::simd](https://doc.rust-lang.org/std/simd/index.html),
[LLVM vectorizers](https://llvm.org/docs/Vectorizers.html).

### 2.3 Workloads and method

Workloads are M36 panel rows (`research/1333-m36-panel/catalog.py`), task `gb`, engine `adaptive`,
over Mersenne-31 (`m31`), Goldilocks, 2^64 - 59 (`w59`) and `wide64`. Every row profiled routed to
the signature engine.

- **Profiles:** `perf record -e cycles:u -F 1999`, flat, no call stacks. One process at a time,
  because concurrent `perf record` sessions exhaust the mlock budget.
- **Counters:** `perf stat` user-mode cycles, instructions, L1d misses, cache misses, dTLB misses,
  branch misses.
- **A/B:** `ab.sh`, one fresh process per solve, arm order rotated per repetition, 5 or 7
  repetitions, `taskset` to CPU 8 or CPUs 8-23. An A/A arm ran in every session.

Limitations that matter:

- The harness digests the basis after the solve. SHA-256, integer formatting and a term sort take 7 to 36%
  of sampled cycles and are outside `call_ns`, so a kernel's share of the solve is higher than its
  share of samples.
- The signature engine reports no stage timers and no product counts through this runner. The
  cycles-per-product figure in §4.1 is an estimate from instruction counts.
- Not profiled here: FGLM, the NTT, BN254 and other 256-bit fields, GF(2), primes below 46,337, and
  conventional F4 as a whole-solve route. Sections 6 and 9 mark what that leaves as hypothesis.
- No hardware other than the 5995WX was measured.

## 3. Prior work this review builds on

The repository has already tested most of the obvious candidates. Verified against the tree at
`3176a60e`:

| Tried | Outcome | Record | What would reopen it |
|---|---|---|---|
| Hand AVX2 axpy over `u64` cells (#49) | rejected: 0.86x in L1, matched by auto-vectorization | `MILESTONE-SIMD-PARALLELISM.md` §5.3 | answered by the next row |
| 8-lane AVX2 over `u32` (#62, #149, PR #541) | field shipped, intrinsics declined: they fit only `Backend::Dense`, which nothing selects | same, §8 and §10 | raw-cell access plus a policy that selects a contiguous kernel |
| Scalar delayed reduction at GF(32003) (#269) | rejected: MQ10 0.912x but Noon-6 +4 to 8.5% | `elimination-kernels.md` | superseded by the lanes |
| Small-prime and 31-bit lanes (#945, #1183, #1273) | 31-bit lane default in the signature engine; off in conventional F4 (Noon +7 to 9%) | `31-bit-lane.md`, `research/1183-m35-lane31/` | a per-batch rule, #1308 |
| Four-row bands and 4-lane AoSoA (#715) | rejected: 0.974 to 0.980x scalar, `lanes4` 1.11 to 1.15x slower and not vectorized | `multirow-reuse.md` | recover the layout cost first, #1196 |
| Row layouts: source-backed coefficients, `u16` columns (#1078) | rejected: memory 0.2 to 0.65x but time wins on few rows | `research/1078-m35-layout/` | none stated |
| Blocked `f64` echelon (#1193) | not wired: 1.0 to 1.4x on the batch, laptop only | `blocked-dense-elimination.md` | bench-host confirmation |
| Parallel forward (#752), parallel interning (#861) | shipped, capped at 16 workers | `parallel-forward.md`, `m30-parallel-interning.md` | 64 workers fail the RSS gate |
| Persistent worker pool (#592), multicore NTT (#732) | deferred: batches too small, no caller at the crossover | `worker-pool.md`, `multicore-ntt.md` | a kernel with enough work per dispatch |
| Thin LTO `release` (#1173) | shipped: about 0% on F4, +20 to 39% on multi-limb fields | `release-profile.md` | #1350 |

Never tried, by the record: PGO, another allocator, huge pages, software prefetch, AVX-512 kernels,
NEON kernels, and any delayed reduction for primes above 2^31.

Two standing policies shape the proposals. A candidate with a complete-solve regression is rejected
whatever its microbenchmark says (`docs/guide/development.md`, *Gating a performance candidate*).
And primitives are implemented in-crate, so no SIMD dependency is proposed.

## 4. Where the time goes

### 4.1 One worker

Share of sampled user cycles, whole process. `profiles.txt` has the full lists.

| Row | Call s | Peak RSS | Reducer kernel | Monomial table | Other engine | Harness digest |
|---|---:|---:|---:|---:|---:|---:|
| `mq-full-12-s0@goldilocks` | 27.49 | 724 MiB | 83.4% | 2.3% | 8% | 7% |
| `katsura-12@goldilocks` | 3.65 | 227 MiB | 70.0% | 5.8% | 10% | 14% |
| `eco-12@w59` | 1.68 | 105 MiB | 63.2% | 7.4% | 20% | 9% |
| `gen-chandrasekhar-h-12@goldilocks` | 5.18 | 450 MiB | 50.3% | 7.4% | 22% | 20% |
| `mq-full-12-s0@m31` | 6.95 | 678 MiB | 47.0% (lane) | 7.4% | 25% | 21% |
| `katsura-12@m31` | 1.63 | 216 MiB | 40.5% (lane) | 9.9% | 24% | 26% |
| `eco-12@m31` | 1.05 | 100 MiB | 36.3% (lane) | 10.2% | 40% | 13% |
| `noon-9@m31` | 1.32 | 282 MiB | under 10% | 9.3% | 45% | 36% |

"Reducer kernel" is `Engine::batch` with `Workspace::reduce` inlined on the 64-bit rows and
`LaneWorkspace::reduce` on the 31-bit rows. "Monomial table" is
`sigf4::table::MonomialTable::find_or_insert`. "Harness digest" sums the digest's symbols among the
top 40, and "Other engine" is the remainder. Noon is the control family: its rows are so sparse
that no arithmetic kernel dominates.

**The 64-bit loop.** `perf annotate` puts 99.45% of `Engine::batch`'s samples in one loop,
`src/grobner/sigf4/engine.rs:2566`:

```rust
for (cc, v) in &row[1..] {
    let cc = *cc as usize;
    self.acc[cc] -= v.mul_prepared(&factor);
    self.touched[cc >> 6] |= 1 << (cc & 63);
}
```

Over Goldilocks it compiles to 36 instructions per entry
([`goldilocks-loop.annotated.txt`](../../research/cpu-performance-review/goldilocks-loop.annotated.txt)):
one `mulx`, 16 for the Goldilocks fold and the modular subtract (four conditional corrections), two
bounds checks, and a load-OR-store on the bitset word (`orq %rdi, (%rbp,%rdx,8)`).

| Counter, `katsura-12@goldilocks`, whole process | Baseline | 128-bit cells + batched bitset |
|---|---:|---:|
| Cycles | 18.96 G | 15.53 G |
| Instructions | 67.58 G | 54.91 G |
| Instructions per cycle | 3.56 | 3.54 |
| L1d load misses | 0.92 G | 1.23 G |
| Branch misses | 24 M | 83 M |

Instructions fell 19% and cycles fell 18% at an unchanged IPC, while L1 misses rose by a third. So
the loop's cost follows its instruction count, and the L1 misses it takes (the accumulator is 86 KiB
at 10,779 columns, inside L2) overlap in the out-of-order window. From the instruction counts the
baseline spends roughly 10 cycles, about 2.2 ns, per product. That agrees with the 2.0 to 2.2 ns
`m33-grobx-attribution.md` reports. **Classification: arithmetic throughput and bookkeeping, not
memory latency or bandwidth.**

**The 31-bit lane.** Its two arms behave differently (`src/linalg/lane.rs`, `apply`):

| Row | Lane samples in AVX2 instructions | In scalar instructions |
|---|---:|---:|
| `mq-full-12-s0@m31` | 89.7% | 10.2% |
| `katsura-12@m31` | 28.5% | 71.5% |
| `eco-12@m31` | 5.2% | 94.9% |

Dense MQ batches run in the dense arm, which is already vectorized (§5.1). Katsura and Eco run in
the sparse arm, a 12-instruction scalar gather-multiply-scatter.

**Memory.** For `katsura-12@m31`: 190 M cache misses and 5.2 M dTLB load misses against 9.99 G
cycles. At a generous 30 cycles per page walk the TLB costs 1.5%. The lane owns 55% of cache misses
and 73% of dTLB misses (it walks the stored pivots); the monomial table owns 14% of cache misses.

### 4.2 Sixteen workers

| Row | Call s at 1 | Call s at 16 | Speedup | Main thread's share of cycles | Top main-thread symbol |
|---|---:|---:|---:|---:|---|
| `mq-full-12-s0@goldilocks` | 27.49 | 4.85 | 5.7x | 21.4% | reducer 23%, table 11% |
| `katsura-12@goldilocks` | 3.65 | 1.12 | 3.3x | 28.9% | not broken out |
| `mq-full-12-s0@m31` | 6.95 | 3.32 | 2.1x | 43.7% | table 16%, `run` 15% |
| `katsura-12@m31` | 1.63 | 0.96 | 1.7x | 41.8% | table 21% |
| `gen-chandrasekhar-h-12@goldilocks` | 5.18 | 2.69 | 1.9x | 42.5% | table 12%, `covering_masked` 10% |

With 16 workers sharing the kernel, a thread that holds 40% of all cycles is busy for most of the
wall. The bottleneck moves from the reducer to serial symbolic work: the monomial table, pair and
syzygy bookkeeping, and sorting. This matches `m33-grobx-attribution.md` and is the subject of the
open #1040. There is no sign of memory-bandwidth saturation, and `sparse-matvec-throughput.md`
found none either.

### 4.3 Amdahl bounds

With kernel share `f` of the solve and kernel speedup `s`, the solve runs in `1 - f + f/s`.

| Target | `f` at 1 worker | Solve ratio at `s` = 1.5 | at `s` = 2 | at `s` = infinity |
|---|---:|---:|---:|---:|
| 64-bit reducer, MQ-12 | about 0.89 | 0.70 | 0.56 | 0.11 |
| 64-bit reducer, Katsura-12 | about 0.82 | 0.73 | 0.59 | 0.18 |
| 31-bit lane, MQ-12 | about 0.60 | 0.80 | 0.70 | 0.40 |
| 31-bit lane, Katsura-12 | about 0.54 | 0.82 | 0.73 | 0.46 |
| Monomial table, any row | 0.03 to 0.15 | 0.95 to 0.99 | 0.93 to 0.99 | 0.85 to 0.97 |
| Monomial product and compare | 0.03 to 0.09 | | | 0.91 to 0.97 |

`f` is the sample share rescaled to exclude the harness. At 16 workers the monomial table's share of
wall is larger than its share of cycles, perhaps 0.1 to 0.2, which makes it the next target after
the reducer.

## 5. Generated code and SIMD

`codegen.sh` compiles standalone copies of the audited loops
([`kernels.rs`](../../research/cpu-performance-review/kernels.rs)) for `x86-64-v3`, `znver4` and
AArch64 and counts instructions. The AVX-512 and NEON listings show what the compiler would emit.
They are not performance evidence.

### 5.1 The 31-bit lane's dense arm

A lane is one adjacent column: `u32` pivot values widen to `u64` cells, four per `ymm`. The shipped
step is `sum = cell + value * negated; cell = min(sum, sum - bound)`.

| Step | AVX2 ops per 4 cells | AVX-512 | NEON (2 cells) |
|---|---|---|---|
| Shipped, unsigned min | 8: `vpmovzxdq`, `vpmuludq`, `vpaddq`, `vpsubq`, 2 `vpxor`, `vpcmpgtq`, `vblendvpd` | 5, with `vpminuq` | `umlal`, `sub`, `cmhi`, `bsl` |
| Signed correction | 6: `vpmovzxdq`, `vpmuludq`, `vpsubq`, `vpcmpgtq`, `vpand`, `vpaddq` | 5, with `vpmovq2m` | `umlsl`, `cmlt`, `and`, `add` |
| Mersenne-31 fold, no correction | 6: `vpmovzxdq`, `vpmuludq`, `vpsrlq`, `vpand`, 2 `vpaddq` | 6 | `umull`, `usra`, `and`, `add` |

AVX2 has no unsigned 64-bit minimum, so the shipped step pays three extra operations to emulate one.
The loop is already unrolled four times in the solver binary. Hand-written intrinsics would produce
the same instructions; the lever is the formulation, and experiment 3 measured it.

**Signed correction, bounds.** With `B = p(p - 1)`, the smallest multiple of `p` at or above
`(p - 1)^2`:

- Input: every cell in `[0, B)`; pivot value and factor in `[0, p)`.
- Intermediate: `cell - value * factor` lies in `(-(p - 1)^2, B)`. `B < 2^62` for `p < 2^31`, so
  the difference is exact as an `i64`.
- Correction: add `B` when negative. Result in `[0, B)` because `B >= (p - 1)^2`.
- Accumulation count: unbounded. Output: any `u64` below `B`, reduced on read as today.

**Mersenne-31 fold.** `t = value * negated < 2^62`, and `(t & (2^31 - 1)) + (t >> 31) < 2^32` is
congruent to `t`. A `u64` cell then absorbs 2^32 products with no correction, more than any
realistic column count. It applies to one modulus only and was not measured.

### 5.2 The 31-bit lane's sparse arm

```rust
for (&c, &value) in columns.iter().zip(values) {
    W::step::<CORRECT>(&mut cells[c as usize], value, negated, bound);
}
```

Twelve instructions per entry, one bounds check, and `bound` reloaded from the stack each time. It
is a scatter. AVX2 has a gather and no scatter. AVX-512F has both, and the columns of one pivot are
distinct, so a scatter would be correct; whether it is fast depends on the microarchitecture and was
not measurable here. LLVM's cost model declines to vectorize scatter-shaped loops unless forced.

The remaining lever on AVX2 is layout, not instructions: store runs of adjacent columns as dense
segments so part of a sparse pivot goes through the vector loop. `accumulator_span` found span over
support of 9.8x on Katsura-7 in conventional F4, which argues against whole-row densification. A
segmented pivot is a narrower idea and needs a run-length census before any code (§9, O7).

### 5.3 64-bit primes

A lane would be one coefficient needing a 64x64 to 128 product. AVX2 and AVX-512F multiply 32x32 to
64 per lane only, so a 64-bit modular multiply costs four vector multiplies plus carries against one
scalar `mulx`. **AVX2 is not a candidate for 64-bit-prime row updates.** The scalar path is the one
to fix, and experiment 2 does.

AVX-512 IFMA (`vpmadd52luq`, `vpmadd52huq`) multiplies 52-bit limbs, eight per `zmm`. A Goldilocks
element would need two limbs and a new redundant representation with its own range proof. That is a
separate design for hardware this machine lacks, with subsets `avx512f` and `avx512ifma`. It is
listed in §9 as unmeasured.

On AArch64 the 128-bit cell step compiles to `mul`, `umulh`, `adds`, `adcs` and two `csel`, so the
experiment-2 design carries to the laptop without NEON.

### 5.4 Monomial arithmetic

`Monomial<N>` is `[u32; N]`, 48 bytes at `N = 12`. The product
(`src/poly/multivariate/monomial_arithmetic.rs:11`) uses `checked_add(..).expect(..)` per variable:

```rust
exponents[i] = self.exponents[i].checked_add(rhs.exponents[i]).expect("monomial exponent overflow");
```

It compiles to 12 scalar `add` and 12 `jb`, in the solver binary and standalone. Deferring the test
keeps the check and vectorizes:

```rust
let (s, o) = a[i].overflowing_add(b[i]); e[i] = s; over |= o;   // then assert!(!over)
```

That becomes two `vpaddd` and a mask test. `checked_div`'s early exit per variable is the same
story: the flat form compiles to `vpmaxud` and `vpcmpeqd`. The product is 1.5 to 2.9% of cycles and
`MonomialOrder::cmp` 1 to 4.6%, so the whole-solve bound is a few percent.

### 5.5 Dispatch and portability

No proposal ranked in §9 needs a feature above the `x86-64-v3` floor, so none needs runtime
dispatch. If an AVX-512 kernel is ever added, dispatch belongs at the batch boundary
(`LaneWorkspace::reduce` is called once per row, and one row is thousands of products), selected
once by `is_x86_feature_detected!` and stored as a function pointer, as PCLMULQDQ is today. A
fallback must be tested in a build without the feature; a `target-cpu=native` binary proves nothing
about it.

## 6. Data layout

| Structure | Layout today | Read pattern | Finding |
|---|---|---|---|
| Signature-engine pivot row | `&[(u32, F)]`, 16 bytes per entry for 64-bit `F` (4 padding) | sequential, column then value | SoA would be 12 bytes, 25% less pivot traffic. Sequential and prefetched, so a small effect. Hypothesis. |
| Lane pivot | SoA `Vec<u32>` columns plus `Vec<V>` values, or dense from lead to tail at 25% fill | sequential | already the right shape |
| Conventional F4 row | `SparseRow { entries: Vec<(usize, F)> }`, 16 bytes at 64 bits, 40 at BN254, one `Vec` per row | sequential | `u32` columns were tried in #1078 and did not pay in time |
| Reducer accumulator | `Vec<F>` plus a `Vec<u64>` bitset | random within the row's span | the bitset is the finding of experiment 1 |
| Monomial table entry | `{ mono: [u32; 12], hash: u64, stamp: u32, local: u32 }`, 64 bytes | random, one slot probe then one entry | two dependent misses per lookup; §9, O5 |
| Monomial | `[u32; N]` | compared, multiplied, hashed | `u8` or `u16` exponents would cut the entry to 32 bytes and make compare one vector op; open as #268 |

AoSoA has one prior trial (#715's `Interleaved { cells: Vec<[F; 4]> }`) and it lost 11 to 15% to the
layout before any SIMD. Nothing measured here argues for retrying it: the wins found are in
bookkeeping and reduction count, not in lane packing.

## 7. Locality and work reduction

- **Accumulator residency.** 10,779 columns is 86 KiB of `u64` cells or 172 KiB of 128-bit cells.
  Both sit in the 512 KiB L2. The 128-bit cells raised L1 misses by a third and still lowered
  cycles. A matrix above about 30,000 columns would push 128-bit cells past L2 into the 32 MiB L3;
  that regime was not measured.
- **Pivot traffic.** The lane takes most of the cache misses, reading stored pivots sequentially.
  The hardware prefetcher covers that pattern, so software prefetch has no measured case.
- **Huge pages.** 5.2 M dTLB misses in a 10 G-cycle solve. Not worth an experiment.
- **Non-temporal stores.** No kernel writes a buffer it does not immediately re-read.
- **Zero rows.** `m35-gap-profile.md` found 55.9% of products landing on rows that reduce to zero
  on Eco-13. That is algorithmic work no kernel change recovers, and it is larger than any SIMD
  gain available. It belongs to the selection work, not to this review.
- **Allocation.** `Workspace::reduce` allocates its output `Vec` per row, and `LaneKernel::pivot`
  one or two `Vec`s per pivot. Neither shows in the profiles above 1%.

## 8. Parallel execution and build configuration

- **Scaling.** 5.7x at 16 workers where the kernel is 89% of the solve, 1.7 to 2.1x on 31-bit rows
  where it is half. The limit is the serial fraction, not contention: no lock or atomic appears in
  any profile above 1%.
- **Thread creation.** Teams are spawned per batch through `std::thread::scope`. These solves have
  about 12 batches, so a persistent pool has nothing to recover here, as `worker-pool.md` concluded.
- **Kernel changes under parallelism.** The experiments held at 16 workers with smaller ratios, as
  Amdahl predicts. Peak RSS moved by under 2%.
- **SMT and placement.** 16 workers ran on CPUs 8-23, two CCDs, siblings idle. A 64-worker run was
  not made; `parallel-forward.md` records 10 to 13% more speed and a failed memory gate.
- **Build settings.** `target-cpu=znver3` against the `x86-64-v3` floor, and PGO, are both
  unmeasured. Neither adds an instruction the hot loops lack (the loops already use `mulx`, BMI2 and
  AVX2), so the expected gain is layout and inlining decisions only. PGO is worth one bounded trial
  because the engine is branch-heavy outside the kernels; it must train and evaluate on different
  rows and stay out of the default build.

## 9. Experiments and ranked opportunities

### 9.1 Experiment 1: column scan in place of the touched bitset

**Hypothesis.** The per-entry bitset update is a large part of the 64-bit loop, and the lane's
method (scan the cells from the row's first column to the furthest column any applied pivot
reached) costs less.

**Change.** Variant 5 of the patch: same field arithmetic, no `touched`, a `column < tail` scan
that skips zero cells.

| Row | Workers | Median s, base | Median s, scan only | Ratio | Ratio range |
|---|---:|---:|---:|---:|---|
| `katsura-12@goldilocks` | 1 | 3.637 | 2.794 | 0.768 | 0.766-0.778 |
| `eco-13@goldilocks` (held out) | 1 | 12.170 | 9.780 | 0.804 | 0.803-0.807 |
| `katsura-12@w59` | 1 | 3.465 | 2.758 | 0.798 | 0.791-0.803 |
| `eco-12@w59` | 1 | 1.697 | 1.421 | 0.837 | 0.832-0.844 |
| `noon-9@goldilocks` (held out) | 1 | 1.318 | 1.389 | 1.060 | 1.015-1.070 |
| `noon-9@w59` (held out) | 1 | 1.321 | 1.390 | 1.051 | 1.039-1.126 |
| `katsura-12@goldilocks` | 16 | 1.102 | 1.005 | 0.918 | 0.906-0.928 |
| `eco-13@goldilocks` | 16 | 8.177 | 6.741 | 0.824 | 0.810-0.830 |
| `mq-full-12-s0@goldilocks` | 16 | 4.645 | 4.059 | 0.873 | 0.867-0.884 |
| `eco-12@w59` | 16 | 1.355 | 1.196 | 0.878 | 0.871-0.898 |

**Supported**, with a regression. Noon rows are short and spread over a wide matrix, so the scan
visits far more cells than it applies products. This is the same family that kept the 31-bit lane
out of conventional F4. The change needs a guard before it can ship (task T1).

A register-batched bitset (variant 1) was also tried: 0.92x on Katsura-12 in a single run, with
branch misses up from 24 M to 83 M. The scan is the better form.

### 9.2 Experiment 2: 128-bit delayed-reduction cells for 64-bit primes

**Hypothesis.** One 128-bit add per product, with reduction once per column on read, is cheaper
than a modular multiply and subtract per product.

**Arithmetic.** Let `p < 2^64` be the prime and `K = 2^128 mod p`.

- Cell: any `u128` congruent to the entry's raw representative (canonical for Goldilocks,
  Montgomery form otherwise). No range invariant beyond the type.
- Product: `raw(v) * (p - f)` with `raw(v) <= p - 1` and `f` the canonical multiplier in
  `[1, p - 1]`, so at most `(p - 1)^2`. Raw times canonical is the raw form of the product in both
  representations, as in `linalg::lane`.
- Step: `(sum, carry) = cell + product` in 128 bits. On carry the true value is `sum + 2^128`, so
  add `K`. The wrapped `sum` is at most `(2^128 - 1) + (p - 1)^2 - 2^128 = (p - 1)^2 - 1`, and
  `(p - 1)^2 - 1 + K <= (p - 1)^2 + p - 2 < p^2 < 2^128`. One correction, never a second carry.
- Accumulation count: unbounded.
- Read: Goldilocks reduces any `u128` directly. A Montgomery modulus folds the high word modulo
  `p`, applies `redc`, and multiplies by `R^2`, giving `t mod p` as the raw form.

The step compiles to `mulx`, `add`, `adc`, a carry-selected constant, `add`, `adc`, two loads and
two stores.

| Row | Workers | Median s, base | Cells only | Cells + scan | Ratio, cells + scan | Ratio range |
|---|---:|---:|---:|---:|---:|---|
| `mq-full-12-s0@goldilocks` | 1 | 27.395 | 21.828 | 16.244 | 0.592 | 0.592-0.594 |
| `katsura-12@goldilocks` | 1 | 3.653 | 3.039 | 2.330 | 0.635 | 0.611-0.645 |
| `eco-13@goldilocks` (held out) | 1 | 12.206 | 10.642 | 8.556 | 0.702 | 0.697-0.703 |
| `gen-chandrasekhar-h-12@goldilocks` | 1 | 5.130 | 4.535 | 3.875 | 0.756 | 0.753-0.765 |
| `katsura-12@w59` | 1 | 3.458 | 3.437 | 2.551 | 0.739 | 0.734-0.755 |
| `eco-12@w59` | 1 | 1.697 | 1.678 | 1.340 | 0.782 | 0.771-0.796 |
| `noon-9@goldilocks` (held out) | 1 | 1.285 | 1.295 | 1.373 | 1.067 | 1.060-1.094 |
| `eco-13@goldilocks` | 16 | 8.195 | 7.224 | 6.048 | 0.735 | 0.733-0.739 |
| `mq-full-12-s0@goldilocks` | 16 | 4.606 | 3.981 | 3.546 | 0.765 | 0.727-0.782 |
| `katsura-12@goldilocks` | 16 | 1.088 | 1.012 | 0.936 | 0.860 | 0.854-0.873 |
| `katsura-13@goldilocks` | 16 | 5.505 | 5.110 | 4.782 | 0.867 | 0.860-0.876 |
| `eco-12@w59` | 16 | 1.356 | 1.331 | 1.145 | 0.842 | 0.839-0.858 |
| `gen-chandrasekhar-h-12@goldilocks` | 16 | 2.658 | 2.565 | 2.487 | 0.940 | 0.929-0.943 |

The A/A arm stayed within 0.991 to 1.005 at the median on every row. Basis digests matched across
all arms of every row.

**Supported.** Over the scan alone the cells are worth a further 0.83 to 0.88x on Goldilocks and
0.92 to 0.94x on `w59`. With the bitset still in place the cells gain 0.80 to 0.88x on Goldilocks
and about nothing on `w59`: there the bitset, not the Montgomery product, was the binding cost. MQ-12
at 0.592x with a kernel share near 0.89 implies the loop itself ran about 1.8x faster.

### 9.3 Experiment 3: signed correction in the 31-bit lane

| Row | Workers | Median s, base | Median s, signed | Ratio | Ratio range | A/A range |
|---|---:|---:|---:|---:|---|---|
| `mq-full-12-s0@m31` | 1 | 6.807 | 6.693 | 0.981 | 0.973-0.989 | 0.992-1.018 |
| `katsura-12@m31` | 1 | 1.598 | 1.567 | 0.980 | 0.971-1.181 | 0.982-1.017 |
| `eco-12@m31` | 1 | 1.046 | 1.037 | 0.991 | 0.984-1.000 | 0.998-1.006 |
| `gen-chandrasekhar-h-12@m31` | 1 | 3.342 | 3.326 | 0.998 | 0.988-1.040 | 0.997-1.007 |
| `noon-9@m31` | 1 | 1.295 | 1.293 | 0.998 | 0.994-1.005 | 0.988-1.004 |
| `mq-full-12-s0@m31` | 16 | 3.176 | 3.152 | 0.991 | 0.987-1.007 | 0.986-1.002 |
| `katsura-12@m31` | 16 | 0.918 | 0.918 | 0.982 | 0.959-1.032 | 0.978-1.300 |

**Weakly supported, and small.** Two fewer vector operations out of eight buy about 2% on the row
that is 90% vector code. Only MQ-12 at one worker separates from its A/A range. The dense arm is
therefore not limited by its correction step, and the result lowers the priority of every "better
AVX2 for the lane" idea, AVX-512's `vpminuq` included.

### 9.4 Ranked opportunities

| # | Opportunity | Evidence | Effect | Effort and risk |
|---|---|---|---|---|
| O1 | Column scan instead of the touched bitset in `sigf4::engine::Workspace::reduce` | **measured**, §9.1 | 0.77-0.84x at 1 worker, 0.82-0.92x at 16, on 64-bit fields; Noon +5-6% | small; needs a sparsity guard |
| O2 | 128-bit delayed-reduction cells for primes in `[2^32, 2^64)` | **measured**, §9.2 | with O1: 0.59-0.78x at 1 worker, 0.74-0.94x at 16 | medium; new arithmetic with the proof above; 16 bytes per column per worker |
| O3 | O1 and O2 in conventional F4's `linalg::dense::DenseAccumulator::subtract_scaled` | **code inspection**: same per-entry shape plus two zero tests per entry | unmeasured; no panel row routes there under `adaptive` | medium; profile MQ10 through `mq10_profile` first |
| O4 | Lazy reduction for 256-bit fields in the same loop | **hypothesis**; BN254 forward is 95% of Katsura-9 at one worker (`gpu-kernel-classification.md`) | unmeasured | medium to large; 9-limb cells, carry proof |
| O5 | Monomial table: smaller entries, batched probes | **measured share**, 6-10% of cycles, 12-21% of the main thread at 16 workers; effect is a **hypothesis** | bound 0.85-0.97x at 1 worker, larger at 16 | medium; overlaps #268 and #1040 |
| O6 | Vectorizable monomial product, divide and compare | **code inspection** and assembly, §5.4 | bound 0.91-0.97x | small; the overflow check is kept |
| O7 | Segmented pivots for the lane's sparse arm | **hypothesis**; the sparse arm is 71-95% of lane time on Katsura and Eco | unknown; prior evidence against whole-row densification | medium; census first |
| O8 | Signed or folded correction in the lane's dense arm | **measured**, §9.3 | 0.98-0.99x | small; a new bound and proof for one percent or two |
| O9 | PGO, `target-cpu=znver3` | **hypothesis** | unknown, likely a few percent | small to try; local tuning only |
| O10 | AVX-512: `vpminuq` lane, scatter, IFMA limbs | **compiles**; unmeasured, needs hardware | unknown; O8 suggests the `vpminuq` gain is small | large for IFMA |
| O11 | SoA pivot rows in the signature engine | **hypothesis** | small | medium; touches every pivot producer |

Not recommended: huge pages, software prefetch into the accumulator, non-temporal stores, a
different allocator, NUMA placement, a persistent pool, hand-written AVX2 for any existing loop, and
a retry of the 4-lane AoSoA band.

## 10. Issue-ready tasks

Dependencies: T1 is independent. T2 is independent of T1 in code but shares `Workspace::reduce`, so
sequence them (T1 first). T3 depends on T1 and T2. T4 and T5 are independent of all three.
`src/grobner/sigf4/` and `src/linalg/` are contention magnets; claim T1 to T3 as a cluster.

### T1 (#1407). Scan the reducer's columns; drop the per-entry bitset

- **Scope.** `sigf4::engine::Workspace::reduce`: replace `touched` with the lane's `column < tail`
  scan. Add a guard so wide, sparse rows keep a cheap path. Two candidates: keep the bitset but
  write it one word at a time only when the row's span exceeds some multiple of its expected
  products; or choose per batch from the reuse statistic the 31-bit lane's rule already computes
  (#1273).
- **Correctness.** Bit-identical output against the current path on the engine's test corpus;
  identical `basis_sha256` on the panel rows. The scan relies on pivot tails lying to the right of
  their lead, which the function's contract already states.
- **Benchmarks.** The rows of §9.1 plus Noon-9, Noon-10 and one row not used here (Katsura-13,
  MQ-13), at 1 and 16 workers, `bench-job` with rotation and 9 repetitions.
- **Accept.** At most 0.85x on Katsura-12 and Eco-13 over Goldilocks at one worker; no row above
  1.02x, Noon included; A/A within 2%.

### T2 (#1408). A 128-bit lane for 64-bit primes

- **Scope.** A third width beside the two in `linalg::lane`: `u64` values, `u128` cells, the step
  and read of §9.2. Wire it into the signature engine as the 31-bit lane is. Offer it from
  `PrimeFieldElement64` for `P >= 2^32`.
- **Correctness.** The bound of §9.2 as a doc comment and as tests: cells at `2^128 - 1`, products
  at `(p - 1)^2`, the carry case with a wrapped sum at its maximum, `K` for Goldilocks, `w59` and a
  prime just above 2^32, read of values with a high word at and above `p`. Differential tests
  against the field path on random and all-maximum rows, including length 0 and 1.
- **Benchmarks.** As T1, over Goldilocks, `w59` and `wide64`, and one matrix above 30,000 columns to
  cover the L2 boundary of §7.
- **Accept.** With T1 in place, at most 0.90x of T1 on Goldilocks kernel-heavy rows and at most
  0.95x on `w59`; no row above 1.02x; peak RSS within 2%.

### T3 (#1409). The same in conventional F4

- **Scope.** First a profile: `mq10_profile 2147483647 --stages` and a Goldilocks row forced
  through `--engine f4`, to find whether `DenseAccumulator::subtract_scaled` holds the share the
  code suggests. Only then port T1's and T2's changes. The per-entry `nonzeros` accounting has to
  move to the gather in `take`, which already counts entries.
- **Accept.** Decided by the profile. If the accumulator is under 40% of an F4 solve, close with
  the profile as the result.

### T4 (#1410). Monomial table

- **Scope.** A study before code: count probes and entry compares per lookup, and the miss rate, on
  three rows. Then try, separately, (a) probing a row's terms as a batch with the slot loads issued
  before the compares, and (b) a 32-byte entry from narrower exponents, which is #268's
  representation question.
- **Accept.** A whole-solve gain of at least 3% at 16 workers on two of Katsura-12, MQ-12 and
  Chandrasekhar-12 over Mersenne-31, with no row above 1.02x.

### T5 (#1411). Vectorizable monomial product and divisibility

- **Scope.** `monomial_arithmetic.rs`: deferred overflow test in `mul`, flat comparison in the
  divisibility test, keeping the panic and the `Option`.
- **Correctness.** The existing overflow test must still panic; add one where only the last
  variable overflows.
- **Accept.** `tools/vec_census.sh`-style confirmation that the product has no per-variable
  branch, and no row above 1.01x. A measurable gain is not required; this is a cleanup with a bound
  of a few percent.

## 11. Recommendation

1. **T1, the column scan.** Smallest change, measured on every 64-bit row, and it is most of the
   gain on Montgomery moduli. It needs the Noon guard before it is a candidate.
2. **T2, the 128-bit lane.** The largest measured effect on Goldilocks, which is the 64-bit field
   that matters most to the project's users. The proof is short and the design mirrors a lane the
   crate already ships.
3. **T3, conventional F4.** The same code shape, so the same gain is plausible, but nothing here
   measured it. Profile before porting.
4. **T4, the monomial table.** After the reducer shrinks it is the largest remaining item, and at
   16 workers it already is.
5. **T5.** Cheap, bounded and safe; do it when someone is in the file.

All five target the existing P620 and need no instruction beyond the current floor. AVX-512 (O10)
is the only item that needs other hardware, and experiment 3 suggests its simplest form is worth
little.

What could change the ranking:

- **The Noon guard.** If no rule keeps Noon within 2% without giving back the Katsura and Eco gain,
  T1 becomes a per-batch choice and its effort rises to T2's.
- **Publication build.** Every figure here is Thin LTO in development mode. Inlining differs under
  `release-fat`; the ratios should be confirmed there before any is quoted.
- **Wider matrices.** 128-bit cells past the L2 boundary are unmeasured.
- **Route mix.** If important workloads run in conventional F4 and not the signature engine, T3
  moves ahead of T2.
- **Zero rows.** A selection change that removes the 56% of products spent on rows that vanish
  would shrink the kernel's share and every ratio in this document with it.
