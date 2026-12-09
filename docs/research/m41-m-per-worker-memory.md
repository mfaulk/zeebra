# M41 M: per-worker memory at 64 workers (#1735)

**Verdict:** rejected. Per-worker state is 1–4% of peak RSS at 64 workers, under the 15% go
rule, so no bound is built.
**Status:** done, 2026-12-08. Going from one worker to 64 adds 0.04–0.06 GiB to the peak of live
heap bytes on four workstation rows, which is under 1 MiB per worker and 0.6–3.9% of peak RSS at
64 workers. The 0.4–1.1 GiB by which peak RSS grows over the same range
([package C](m41-c-stage-table.md), which read it as a proxy for per-worker state) is memory the
allocator holds and the program does not: resident bytes above the live heap go from about
0.04 GiB at one worker to 0.3–1.1 GiB at 64. Peak RSS at 64 workers is already 1.07–1.12× the
peak at 8, inside the 1.25× the package asked for. The instrument is removed.
**Measured at:** Zeebra `d6169e13` (tag `measured/1735-heap-count`), `--release` with
`research-heap-count,research-sigf4`, Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-08.
Records: [`research/1735-per-worker-memory/`](../../research/1735-per-worker-memory/).

## 1. Question

Package M's go rule: per-worker state is at least 15% of peak RSS at 64 workers on two
workstation rows. Package C could only offer the growth of peak RSS with the worker count, which
was 13–34% of the peak at 64 workers. That growth can be state each worker keeps, or memory the
allocator retains for each thread. Only the first is something a bound on per-worker state, or a
charge to the live budget, would change.

## 2. Method

`m34_matrix` ran under a counting allocator that tags each block with whether the calling
thread allocated it, and reports the peak of live bytes over the call, the peak of bytes
allocated by other threads, and the bytes other threads held at the overall peak. Five rows ran
at 1, 8, 32 and 64 workers, one run each: four on the signature route and Poseidon2 R_P = 3
under the dispatcher. The same computation runs at every count, so the growth of the heap peak
from one worker to 64 bounds what the workers add.

Bytes allocated by other threads are not per-worker state. On three rows the team builds the
matrix rows, and 96–97% of the heap at its peak was allocated by team threads at 64 workers and
86% at 8. That is the product of the step, which one worker would also hold.

## 3. Result

| Row | Heap peak, 1 worker (GiB) | Heap peak, 64 (GiB) | Growth (GiB) | Per worker (MiB) | Peak RSS, 64 (GiB) | Growth ÷ RSS at 64 | RSS above heap, 1 → 64 (GiB) | RSS 64 ÷ RSS 8 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear 4×12, BabyBear | 0.914 | 0.964 | 0.050 | 0.8 | 1.286 | 3.9% | −0.07 → 0.32 | 1.07 |
| dense MQ-13, Goldilocks | 1.899 | 1.938 | 0.039 | 0.6 | 2.326 | 1.7% | 0.04 → 0.39 | 1.10 |
| MinRank (3, 2, 8, 2) | 3.202 | 3.259 | 0.057 | 0.9 | 3.998 | 1.4% | 0.04 → 0.74 | 1.08 |
| dense MQ-14, BabyBear | 7.164 | 7.216 | 0.052 | 0.8 | 8.288 | 0.6% | 0.04 → 1.07 | 1.12 |
| Poseidon2 R_P = 3 (dispatcher, 8 → 64) | 34.304 | 34.559 | 0.255 | 4.6 | 36.692 | 0.7% | −0.25 → 2.13 | 1.08 |

The Poseidon2 line starts at 8 workers because its one-worker run stopped on the wall limit. The
full table, with the other threads' bytes, is
[`tables.md`](../../research/1735-per-worker-memory/tables.md).

- **The go rule is not met.** The largest share is 3.9%, on the smallest row.
- **The growth of peak RSS is allocator retention.** The live heap barely moves, and the gap
  between resident and live bytes grows by 0.3–1.0 GiB on the signature rows. A bound on
  per-worker state would not reduce it, and the live budget already counts what is live.
- **The adoption bar is already met.** Peak RSS at 64 workers is 1.07–1.12× the peak at 8.
- On bilinear 4×12 other threads peak at 0.67 GiB but hold 0.06 GiB at the overall peak: their
  blocks are transient and do not coincide with the caller's peak.

## 4. What follows

Package M stops here: no bound on per-worker state, and no change to `options/` or `limits.rs`.
The retained memory is at most 13% of peak RSS at 64 workers. If a later row makes it matter,
the lever is the allocator (fewer arenas, or returning freed pages), not the engine's state.

The `research-heap-count` feature, the tagged mode of the tracking allocator, the `heap_*`
fields of `m34_matrix` and the nightly set are deleted by the pull request that lands this note.
The last commit carrying them is `d6169e13`.
