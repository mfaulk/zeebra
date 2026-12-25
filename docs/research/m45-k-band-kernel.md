# M45 K: the band kernel replayed, and what it can gain (#2280)

**Verdict:** rejected: **no kernel lands**; the table is the result. On the final tree `apply_band` is 98.4% of user cycles in bilinear 9×9's degree-10 phase A and 51.6% over bilinear 8×8's whole call, but a waiting cascade worker spins in the kernel, so on 8×8 the scatter is only 18–21% of worker time. The one candidate built, a blocked two-pass sweep, replays at **2.45×** on the degree-10 cascade's sweeps and about 1.0× on every other trace; live it reads **0.988** on the 8×8 call at 32 workers (gate 1.25) and finishes **0.68–0.86** of the shipped sweep's rows in 9×9's degree-10 cascade at matched time. Development figures, one pair each. The sparse sweep is bound by the pivot stream, not the accumulator, and the cascade by its rank order, not its kernel. `band_width = 8` stays opt-in.
**Status:** M45 package K, read 2026-12-25 in two exclusive lock holds, 18:44–20:04 and 20:21–22:00 UTC, 2.98 bench-hours of the 5.0 allowed (`holds.md` in the records). No scored read was taken: the go rule failed before one was owed.
**Measured at:** `f9e3459f5be726a8a0c3cad5226a5a30ba439cbf` (tag `measured/2280-band-trace`; the profiles, the traces, and the controls) and `2d4b8e7570490c7c6914800d1c85a0a2b03673e1` (tag `measured/2280-band-block`; the dense-only sweep and both live pairs). Each is the final tree's engine, `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`), plus this study's instrument; `m34_matrix` SHA-256 `f9662c85…` and `0738d111…`. `--release` (thin LTO, 16 codegen units), `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs of 8 cores and 32 MiB of L3 each, 512 KiB of L2 a core, 502 GB), CCDs 1–4 reserved, everything on CPUs 8–39 under the exclusive benchlock with nothing else building or running. **Development mode**: no `bench-job`, one attempt an arm unless a table says otherwise, and the solver runs carried the probe.
**Records:** [`research/2280-band-kernel/`](../../research/2280-band-kernel/README.md): the scripts, the probe's counts, the profiles' symbol shares, every replay output, and the tables ([`tables.md`](../../research/2280-band-kernel/tables.md), [`tables-2.md`](../../research/2280-band-kernel/tables-2.md)).
**Issue:** #2280; tracker #2270. Rule: [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 K and §4. It follows [`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md) §8–§9 and [`2250-band-rows.md`](2250-band-rows.md), and owns the follow-up of S4 in [`m45-s-signature.md`](m45-s-signature.md).

## 1. The question and the rule

On bilinear 9×9 at BabyBear the signature engine was read at 89.7% of user cycles in
`apply_band`, the band sweep's scatter (#2137 §9). K asks what a faster scatter can gain: replay
a degree-9 and a bounded degree-10 batch, separate memory traffic from arithmetic, rank at most
three candidates, and build one only if it projects 1.5× on the replay.

**Go rule:** a kernel that is at least 1.5× on the replay **and** at least 1.25× on bilinear
8×8's call at 32 workers, with every guard inside 1.02. Without both, the table is the result and
no kernel lands.

## 2. The instrument

#1952's capture cannot take a ranked batch, and since #2378 every bilinear batch is ranked. The
study's feature, `research-band-trace`, works one level down, at `LaneBand::sweep`:

- **Probe.** It counts every live sweep of a wide band (rows, pivot applications, pivot entries,
  products, the sweep's clock) by thread, band shape and phase. Phase A is the reduction against
  the batch's reducer block; the cascade is the reduction against the batch's own finished rows.
- **Trace.** A sweep is determined by its rows and by what its two callbacks answer. A sampled
  sweep is saved as those answers in call order plus every pivot row an answer named. Sweeps
  number 32, 51, 82, … of a shape and phase are sampled, 9 to 12 a file.
- **Replay.** `band_replay` runs a file on N threads, each with its own band, every thread
  sweeping every saved sweep from its own offset. A replayed sweep must make the saved calls in
  the saved order, and every arm must return the shipped sweep's rows.
- **Controls.** The applications of the saved sweeps, outside the sweep: `scatter` is the shipped
  `apply_band` on the band; `folded` reads the same pivots but folds the cells onto 256 columns
  (8 KiB, L1); `resident` also reads one short pivot again and again, which leaves arithmetic.
  All three run the shipped step, in the same binary, on the same threads, rotated a pass.

Eight traces were saved in hold 1: both phases of 8×8's two widest batches (182,828 and 214,899
columns) and of 9×9's degree-9 (318,393) and degree-10 (384,973) batches. The 9×9 run was stopped
601 s into degree 10's elimination, about 200 s into its cascade.

**How well the replay reproduces the live kernel.** On the five phase-A and sparse files the
replayed shipped sweep at 32 threads costs 1.09–1.37 of the live sweeps it was saved from
(`replay ÷ live`, tables §2). The replay is the slower side: live workers sweep adjacent bands,
which take nearly the same pivots, so they share pivot rows through a CCD's L3. On the cascade
files the ratio is far below 1 for another reason (§4).

## 3. The profile on the final tree

One `perf record -e cycles:u` session a run, 199 Hz, no call stacks.

| Run, 32 workers | Window | `apply_band` | Next symbols |
|---|---|--:|---|
| 9×9, degree 10 | 51–351 s into elimination | **98.4%** | `LaneBand::sweep` 0.9%, `MonomialOrder::cmp` 0.3% |
| 8×8, whole call (823.0 s, digest `b7363eee…`) | all of it | **51.6%** | no user symbol 13.0%, `signature::first_hit` 11.9%, `LaneWorkspace::reduce` 12.1%, `subtract_field` 6.4% |

- **The premise holds where it was read, and that is phase A.** The probe puts the end of degree
  10's phase A at about 400 s (61,176 rows, 12,770 thread-seconds). The window above lies inside
  it. #2137 §9's window (121–841 s) was mostly the same phase: 88% of its `apply_band` samples
  were on the sparse path, and degree 10's cascade takes dense pivots only (§4). Neither profile
  describes the cascade, which is the rest of the batch's 11,217 s of elimination in #2137's
  attempt.
- **A waiting worker counts as busy.** The cascade's waits spin 64 times and then call
  `sched_yield` (`claim::backoff`). That is kernel time, which `cycles:u` does not see and CPU
  time does. In the 300 s phase-A window the 32 workers retire user cycles at 3.04 GHz a worker.
  Over the whole 8×8 call they retire 3.20 × 10¹³ user cycles against 23,696 s of CPU time, an
  effective 1.35 GHz; the two pinned 8×8 attempts of [`m45-s-signature.md`](m45-s-signature.md)
  read 1.39 and 1.34 GHz in their journals, at a mean core clock of 3.56 GHz. So user mode is
  **38–44%** of 8×8's CPU time. #2137's 9×9 attempt (job `1e9ebd9a3940`) recorded 5.05 × 10¹⁴ user
  cycles over 434,553 s of task clock, 1.16 GHz: about a third. Its "30.2 of 32 cores busy" is
  therefore not evidence that nothing waits (#2137 §8.2), and the "1.33 GHz median clock" of
  #2250 §3 is this same effective figure, not a clock.
- **`apply_band`'s share of 8×8's worker time** is 51.6% of 38–44% of 28.8 busy cores of 32:
  **17.6–20.6%**. The probe agrees: 3,750 thread-seconds in the phase-A sweeps of the two counted
  batches, and about 760 of the 8,436 in their cascade sweeps are kernel (§4). The degree-9
  batch (98,910 columns) was under the probe's 100,000-column floor and is not in that count.

## 4. Counts per band

Live counts, summed over the 32 workers (`counts.py`):

| Batch | Phase | Rows | Applications / sweep | Entries / application | Thread-seconds in sweeps | Live ns / product |
|---|---|--:|--:|--:|--:|--:|
| 8×8, 182,828 columns | A | 19,284 | 21,795 | 7,086 | 1,011 | 0.344 |
| 8×8, 182,828 columns | cascade | 19,282 | 3,954 | 16,561 | 6,877 | 5.451 |
| 8×8, 214,899 columns | A | 29,832 | 38,565 | 6,237 | 2,738 | 0.382 |
| 8×8, 214,899 columns | cascade | 29,832 | 2,638 | 14,028 | 1,560 | 1.413 |
| 9×9 degree 9, 318,393 columns | A | 33,900 | 18,186 | 15,014 | 2,853 | 0.310 |
| 9×9 degree 9, 318,393 columns | cascade | 33,899 | 4,619 | 24,668 | 1,952 | 0.508 |
| 9×9 degree 10, 384,973 columns | A | 61,176 | 25,258 | 24,159 | 12,770 | 0.343 |
| 9×9 degree 10, 384,973 columns | cascade, first 200 s | 6,648 | 2,038 | 52,564 | 5,679 | 7.992 |

An entry here is a nonzero of the pivot; every sweep took four rows, and 3.95–4.00 of the four
take each pivot. From the saved sweeps (tables §1):

| Trace | Distinct pivots / sweep | Stored entries / pivot | Dense pivots | Cache lines / entry | Replay ÷ live, 32 threads |
|---|--:|--:|--:|--:|--:|
| 8×8 182,828 A | 8,760 | 9,910 | 0.2% | 0.532 | 1.09 |
| 8×8 182,828 cascade | 1,372 | 30,830 | 42.5% | 0.511 | 0.086 |
| 8×8 214,899 A | 14,177 | 15,454 | 13.0% | 0.523 | 1.13 |
| 8×8 214,899 cascade | 1,289 | 30,822 | 47.5% | 0.510 | 0.107 |
| 9×9 318,393 A | 12,396 | 17,138 | 0.2% | 0.507 | 1.14 |
| 9×9 318,393 cascade | 1,824 | 23,807 | 0.9% | 0.506 | 0.447 |
| 9×9 384,973 A | 20,450 | 24,150 | 0.1% | 0.510 | 1.34 |
| 9×9 384,973 cascade | 888 | 126,365 | 100% | 0.500 | 0.163 |

- **Real pivots are clustered.** A four-row cell is half a cache line, so 0.50 lines an entry is
  the floor, and every file reads 0.50–0.53. #2250's screen drew pivot columns uniformly at
  random, which is one line an entry, and read 3.6 ns a product at eight threads. The live phase
  A reads **0.30–0.38 ns** at 32. The screen measured what it built; the batch is not that shape.
- **Phase A is sparse, and its cost per product does not move from degree 9 to degree 10**
  (0.310 and 0.343 ns). Degree 10 costs more because it does more products, the other reading
  #2137 §9 left open.
- **The live cascade sweeps are mostly waits.** Replayed with no one to wait for, their kernel
  takes 9–16% of the live sweep's clock on three of the four cascade files and 45% on the fourth.
  The rest is the rank order: a row waiting for the announcement or the finished row of a smaller
  signature.
- **Degree 10's cascade is a dense elimination.** In its first 200 s every pivot a sweep takes is
  a finished row of the batch stored dense, 126,000 columns long on average, and the count per
  sweep grows as rows finish (124, 200, 320, … in the first saved sweeps). If each of the 61,176
  rows ends up taking a large share of the rows before it, the cascade is of the order of 10¹⁴
  cell steps, which is the size of the 11,217 s #2137 measured. That extrapolation is a count,
  not a measurement: the run stopped 200 s in.

## 5. Memory against arithmetic

Thread-nanoseconds per pivot entry (one step of a whole four-row cell), median over passes, at 32
threads unless marked (tables §2; 1, 8 and 16 threads are there too):

| Trace | `resident` (arithmetic) | `folded` (+ pivot stream) | `scatter` (+ accumulator) | Shipped sweep | scatter ÷ folded | Shipped ÷ resident |
|---|--:|--:|--:|--:|--:|--:|
| 8×8 182,828 A | 0.759 | 1.698 | 1.759 | 1.402 | 1.04 | 1.85 |
| 8×8 214,899 A | 0.678 | 1.264 | 1.430 | 1.312 | 1.13 | 1.93 |
| 8×8 182,828 cascade | 0.677 | 1.327 | 1.237 | 1.140 | 0.93 | 1.68 |
| 8×8 214,899 cascade | 0.676 | 1.280 | 1.228 | 1.098 | 0.96 | 1.62 |
| 9×9 318,393 A | 0.718 | 1.737 | 1.834 | 1.368 | 1.06 | 1.91 |
| 9×9 318,393 cascade | 0.716 | 1.597 | 1.779 | 1.482 | 1.11 | 2.07 |
| 9×9 384,973 A | 0.709 | 1.768 | 1.861 | 1.703 | 1.05 | 2.40 |
| **9×9 384,973 cascade** | 0.621 | 0.868 | 2.037 | 2.020 | **2.35** | **3.25** |
| 9×9 384,973 A, 1 thread | 0.564 | 0.571 | 0.728 | 0.733 | 1.28 | 1.30 |

- **At 32 workers the sparse sweep's memory cost is the pivot stream, not the accumulator.**
  Folding the cells into L1 gains 4–13% on seven files. Arithmetic alone is 1.6–2.4× faster than
  the shipped sweep, and nearly all of that gap is reading eight bytes of pivot an entry from
  DRAM on 32 threads. With one thread the pivot stream is free and the accumulator is the whole
  28%: the two change places as the team grows.
- **The dense cascade is the exception, and it is the screen's picture.** A dense pivot is a
  sequential four-byte stream, and it walks the whole band: 12.3 MB a worker at degree 10, eight
  workers to a 32 MiB L3. There the accumulator costs 2.35× and the sweep runs at 3.25 times
  arithmetic.
- The control's `scatter` is slower than the shipped sweep on the sparse files because its
  threads start far apart in one list and share no pivots; it is compared with `folded`, which
  has the same handicap.

## 6. The candidates

| Candidate | What it attacks | Projection from the counts | Built |
|---|---|---|---|
| Column reordering for locality | accumulator lines per entry | Lines per entry are 0.50–0.53 against a floor of 0.50, and the accumulator's whole cost is 1.04–1.13 on the sparse files. A dense span has nothing to reorder. **At most 1.13×.** | no |
| Delayed-reduction accumulator | the conditional subtract, 4 of the step's 8 vector operations | A 64-bit cell holds four unreduced products of BabyBear residues and not a fifth, and a scatter cannot know how many a cell has taken, so the subtract cannot simply be skipped; a representation that drops it (a reduced product, or split cells) pays it back in arithmetic or in traffic. Even free, it removes half of arithmetic, which is 31–62% of the sweep: **at most 1.18–1.45×**, and 1.18× on the degree-10 cascade. | no |
| Blocked two-pass scatter | accumulator traffic | scatter ÷ folded: 1.04–1.13 on seven files, **2.35 on the degree-10 cascade** | **yes** |

Neither unbuilt candidate contradicts #1972 (which batches enter the band), #2250 (how wide a
band is) or [`2149-elimination-reuse.md`](2149-elimination-reuse.md) (which rows a batch
reduces): all three leave the rows, the pivots and the admission rule alone.

**The blocked sweep.** The sweep goes on column by column. A pivot is applied only up to the end
of the current block of columns; the rest of it is deferred, and on entering a block every
deferred pivot is applied across that block. The cells of a block then stay in L2 (16,384
columns of a four-row band are 512 KiB) or L3 while every pivot crosses them. A cell is the same
sum modulo the same bound whatever order its products arrive in, so the sweep makes the same
callbacks in the same order and returns the same rows; a row frozen mid-sweep first settles what
the cells owe. Only the AVX2 and portable steps were written. `test_the_blocked_sweep_equals_one_row_at_a_time`
checks blocks of 1 to 1,000 columns against the one-row reduction in phase A, in the cascade and
across freezes, and every replay arm must reproduce the shipped rows.

Shipped ÷ blocked, wall of a 32-thread pass, median of three passes and the range of the
pass-wise ratios (tables §3 of both files):

| Trace | Defer every pivot, 16,384 columns | Defer dense pivots only, 16,384 | Dense only, 65,536 |
|---|--:|--:|--:|
| 8×8 182,828 A | 0.77 [0.72, 0.92] | 0.99 [0.82, 1.05] | 1.05 [0.89, 1.18] |
| 8×8 182,828 cascade | 0.93 [0.89, 1.08] | 1.25 [1.09, 1.41] | 0.98 [0.82, 1.14] |
| 8×8 214,899 A | 0.88 [0.82, 0.97] | 1.07 [0.98, 1.08] | 1.13 [1.03, 1.19] |
| 8×8 214,899 cascade | 1.03 [0.83, 1.08] | 0.95 [0.80, 1.31] | 0.93 [0.93, 1.23] |
| 9×9 318,393 A | 0.82 [0.61, 1.08] | 0.93 [0.75, 1.07] | 0.94 [0.83, 0.94] |
| 9×9 318,393 cascade | 0.77 [0.67, 0.87] | 1.03 [1.03, 1.05] | 1.27 [0.90, 1.40] |
| 9×9 384,973 A | 0.94 [0.93, 0.94] | 1.04 [1.04, 1.10] | 1.06 [1.01, 1.07] |
| **9×9 384,973 cascade** | **2.14 [1.89, 2.37]** | **2.34 [2.30, 2.50]** | **2.45 [2.28, 2.52]** |
| 9×9 384,973 cascade, 8 threads on one CCD | – | 1.84 [0.80, 1.85] | 1.87 [0.80, 2.16] |

- **Deferring a sparse pivot loses**, 0.77–0.94 on the phase-A files: its remainder is read in
  short pieces, a block at a time, from DRAM, and the accumulator it spares was not the cost.
- **Deferring dense pivots only is neutral where pivots are sparse and 2.3–2.5× on the degree-10
  cascade.** On the files with under 1% dense pivots the dense-only arm is the shipped sweep, and
  its 0.93–1.27 is the replay's pass-to-pass noise: read nothing under about 1.3 from one of
  these rows. 8×8's cascade, 43–48% dense, does not move: its bands are half the size and its
  accumulator was not the cost (scatter ÷ folded 0.93–0.96).

So the replay half of the rule is met on one of the two batches it names, and only in its
cascade: **2.45× on the bounded degree-10 cascade, about 1.0× on degree 9 and on degree 10's
phase A.**

## 7. Bilinear 8×8 at 32 workers

One development pair on the hold-2 binary, no flags, the probe counting and saving nothing; the
blocked arm sets `ZEEBRA_BAND_BLOCK=d65536`, the size the replay chose.

| Arm | Call (s) | Elimination (s) | CPU (s) | Peak RSS (GiB) | Basis digest |
|---|--:|--:|--:|--:|---|
| shipped | 818.18 | 706.2 | 23,738 | 27.49 | `b7363eee…` |
| blocked, dense pivots only | 828.45 | 716.1 | 24,044 | 27.26 | `b7363eee…` |
| shipped ÷ blocked | **0.988** | 0.986 | | | equal |

- **The 8×8 half of the rule is not met**: 0.988 against a gate of 1.25, as the replay of 8×8's
  own sweeps said it would be (§6). One pair is descriptive; with the gate a quarter away it was
  not repeated, and no scored read was staged.
- **Bound by work.** `apply_band` is 17.6–20.6% of 8×8's worker time (§3). A kernel at the
  arithmetic floor, 1.6–1.9× on 8×8's sweeps (§5), would return 7–10% of worker time, and a
  kernel that cost nothing 18–21%.
- **Bound by order.** The probe, counting every banded batch in this pair, puts 3,925
  thread-seconds in phase-A sweeps and 14,747 in cascade sweeps, 56% of the call's worker time,
  about nine-tenths of the latter waiting on the rank order. A waiting row waits on some row's
  kernel, so the wall can follow the kernel further than its share of thread time says. Taking
  that at its most generous, with the whole of the banded batches' elimination (655 s of the
  call) following the kernel, 1.25× on the call needs every banded sweep 1.33× faster.
- **What would have to be true for a kernel to pay on 8×8.** Its sweeps' memory cost is the pivot
  stream (§5), so a kernel has to remove more than half of that cost on sparse and dense pivots
  alike: fewer pivot bytes a product (a wider band, a narrower pivot encoding), not a better-placed
  accumulator. Nothing built or ranked here does.

## 8. The degree-10 cascade, live and bounded

The replay's 2.45× is for 32 workers all sweeping at once. The live cascade is not that, so the
dense-only sweep was run in it: 9×9 at 32 workers, each arm stopped 700 s into degree 10's
elimination, the probe counting only ([`progress-9x9.md`](../../research/2280-band-kernel/progress-9x9.md)).

| Arm | Phase A done by (s) | Phase A thread-seconds | Cascade rows finished by 450 s | 500 s | 550 s | 600 s | 650 s | 700 s |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| shipped | 421 | 12,679 | 3,080 | 5,028 | 5,876 | 6,728 | 9,012 | 10,196 |
| blocked, dense pivots only, 65,536 columns | 429 | 12,957 | 2,144 | 4,096 | 5,056 | 5,776 | 6,392 | 6,940 |
| blocked ÷ shipped | | 1.022 | 0.70 | 0.81 | 0.86 | 0.86 | 0.71 | 0.68 |

- **The blocked sweep is behind at every mark**, and no slower batch precedes it: degree 9 read
  the same in both arms (2,881 and 2,877 thread-seconds in phase A, 1,951 and 1,967 in the
  cascade).
- **Why the replay did not carry over** (an inference from the counts, not a measurement). The
  shipped arm's cascade made 1.44 × 10¹² products in 285 s. At the replayed kernel's cost, 0.35 ns
  a product alone and 1.29 ns with 32 at once, that is 500–1,860 of the 9,288 thread-seconds its
  workers spent in sweeps: **two to six workers computing, the rest waiting.** Six bands over four
  CCDs are at most two to an L3, 25 MB of 32 MiB. So the accumulator the blocked sweep keeps in
  cache was already in cache, and with one thread the blocked sweep is the slower one (0.97 on
  this file, tables §3).
- One pair, and the cascade's order differs from run to run, so 0.68–0.86 is not a ratio to
  quote. It is enough to refuse the kernel: nothing in it says "faster".

## 9. The eight-row switch (S4)

`band_width = 8` stays **opt-in**; this study changes its explanation, not its verdict.

- #2250 gave the gain to halved accumulator traffic. §5 says the accumulator is 4–13% of the
  sparse sweep at 32 workers. What eight rows halve is the **pivot stream per product**: one
  read of a pivot serves eight rows.
- That fits both S4 figures. At 32 workers the stream is the cost and eight rows gain: 0.949 on
  8×8, whose band sweeps are about a fifth of its worker time (§3). At 8 workers on one CCD the
  stream is cheaper and a band twice the size is not: 1.053 on BabyBear Chandrasekhar-H 13.
- The rule this suggests is a width chosen by the team's size and the band's bytes against L3,
  not a flag. It is untested: the traces here are four rows wide and cannot be regrouped, since a
  saved sweep is the callbacks of four rows. A guard at 1 and 8 workers cannot see a rule that
  acts only above 8, so it would need its own rows at 16 and 32, and nine pairs for a 5% claim
  (plan §4). That is #2130's worker-count question as much as this kernel's, and no issue is
  filed for it here.

## 10. Kernel problem or algorithm problem

**Phase A is a kernel problem with a small prize; the cascade is an algorithm problem.**

- **Phase A** (the first 420 s of degree 10's elimination; a fifth of 8×8's worker time). The sweep runs at
  1.6–2.4 times arithmetic, and the gap is pivot bytes read from DRAM by 32 workers. A better
  accumulator does not touch it. What would: fewer pivot bytes a product. Eight rows to a band is
  that lever and is already measured (§9); a 16-bit column delta in place of the 32-bit column
  would cut a sparse entry from 8 bytes to 6 and is not built.
- **The cascade** (the rest of degree 10's 11,217 s in #2137's attempt, and 79% of 8×8's banded
  sweep time). Its workers wait on the rank order: about nine-tenths of a live cascade sweep's
  clock is waiting, and two to six of 32 workers compute at a time in degree 10. A scatter twice
  as fast under load is not twice as fast there, because the cascade never applies that load.
  The work that would pay is in the schedule: what a row waits for, and how many rows can be
  reduced against the same finished pivots before the next one is announced. That is #2137 and
  #1957, not this kernel.

**What would have to be true for a band kernel to pay.** Either the cascade stops being ordered
(then all 32 workers stream dense pivots at once, the replay's 2.45× becomes the live figure, and
the blocked sweep of `2d4b8e75` is the kernel to revive), or phase A grows to dominate a call that
matters, and then the lever is the pivot stream.

No follow-up issue is filed: the one design built was tested live and lost, and the two that
remain are #2137's schedule and the width rule of §9. The findings are recorded on #2137.

## 11. Not verified

- **Every figure is a development figure**: one attempt an arm outside `bench-job`, the probe
  compiled in. The 8×8 pair and the 9×9 pair are one pair each.
- **Degree 10's cascade was seen for its first 200–285 s only**, of some three hours. Its pivots are
  all dense there; whether the worker count that computes stays at two to six later was not read.
- **The share of user mode in CPU time** (38–44% on 8×8, a third on 9×9) comes from cycle counts
  and a 3.04 GHz calibration in one phase-A window, not from a kernel-mode profile. `perf` ran
  user-only by this host's rule.
- **The mechanism of §8** (the shipped accumulator already L3-resident at the live concurrency)
  is an inference. No live run counted cache misses.
- **A regenerated trace holds other sweeps** of the same batch: sampling follows the order in
  which workers finish. The 43 GB of traces are not committed; their hashes are.
- **Only BabyBear, only bilinear, only four-row bands.** The portable and AVX2 steps of the
  blocked sweep were written; AVX-512 and NEON were not.
- The two unbuilt candidates are bounded from the controls, not measured.

## 12. The instrument

`research-band-trace` (the probe, the trace format, `band_replay`, and the blocked sweep behind
`ZEEBRA_BAND_BLOCK`) was last carried at `2d4b8e7570490c7c6914800d1c85a0a2b03673e1`, tag
`measured/2280-band-block`. The pull request that lands this note deletes it; the tree it leaves
has the final tree's `src/linalg/lane/band.rs` unchanged.
