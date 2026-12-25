# Operator construction's memory: the closure's monomial-keyed rows hold the peak (#1778, M42 package O)

**Verdict:** rejected as a default: the border ceiling and `ClosureRows::Multipliers` stay opt-in, by citation ([`m45-a-baseline.md`](m45-a-baseline.md) §5; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: Katsura-14's peak, 6.24× of its operators against a bound of 6×. When written: The structure holding the peak is named and counted (go rule met at 4 and 8 workers); the bounds that remove it are built behind opt-in switches and wait for the bench-host read against M42's frozen baseline.
**Status:** laptop stage, 2026-12-09. Katsura-13 at 8 and 16 pinned workers and Katsura-14 in the discovery tier are bench-host reads, still open on #1778.
**Measured at:** Zeebra `c8f515a7` (before) and branch `perf/1778-conversion-memory` (after; the same construction code as its PR head), `examples/fglm_border_memory` built `--release` with thin LTO and 16 codegen units, M4 Pro macOS arm64 (14 cores, 48 GiB), unpinned, one run a cell, 2026-12-09. Development figures: heap peaks are allocator counts and hold on any host; the clocks were taken on a shared laptop and the pinned read belongs to the bench host.

## 1. What was measured

`fglm_border_memory` builds one grevlex basis of Katsura-*n* over 2⁶⁴ − 353 and then one `QuotientAlgebra` per border-worker count, each inside its own heap-peak window of the tracking allocator (`examples/support/tracking_allocator.rs`). The peak is the construction's own heap above the basis, not the process's resident size, which `peak_resident_bytes` does not read on macOS. A digest of the operators' action on a fixed vector checks that the answer does not move. Katsura-13 rows ran with `--lift`, the per-closure counts `m34_matrix --conversion-mb` uses (#1452), since the recommended 20 million entries stop it.

```bash
cargo build --release --example fglm_border_memory
target/release/examples/fglm_border_memory 13 1 4 8 14 --lift             # default build
target/release/examples/fglm_border_memory 13 1 4 8 14 --lift --compact   # ClosureRows::Multipliers
target/release/examples/fglm_border_memory 13 8 14 --ceiling 16G --bounded # with_border_ceiling
```

## 2. The count: what a closure holds against what it returns

Each border batch (64 targets) builds a closure of reducer multiples. On Katsura-13 the 357 batches build 3.12 million reducer rows and 2.15 billion reducer entries between them; the largest single closure holds 34.7 million entries. The operators they return are 1.05 GiB, so the closures' entries summed are about 30 times the operators' 67 million.

The default build (`ClosureRows::Terms`) holds every reducer row twice when it numbers the closure's columns: as `(Monomial, F)` terms keyed by monomial, 64 bytes an entry at 13 variables, and as `(column, F)` pairs, 16 bytes. **The monomial-keyed term vectors are the structure holding the peak.** At 34.7 million entries they are 2.07 GiB in the largest closure, one per worker in flight.

**Go rule** (M42 O: one structure holding at least half of the peak). Removing exactly that structure (`ClosureRows::Multipliers`, §3) takes Katsura-13's construction peak from 10.18 to 2.96 GiB at 4 workers and from 14.92 to 4.23 GiB at 8: the structure held 7.2 GiB (71%) and 10.7 GiB (72%) of the peak. **Met at 4 and 8 workers.** At one worker it is not the peak: operator assembly is, where the shared border normal forms and the operators' copies of them are live together, about twice the operators' bytes (3.01 GiB against 2.96 without the structure). Katsura-12 agrees: 1.51 → 0.69 GiB at 4 workers, 2.27 → 0.73 at 8.

## 3. Before and after, Katsura-13 and 12

Construction heap above the basis and its wall clock; digests equal in every row of a system. "After" is `--compact`.

| Row | D | Workers | Operators (GiB) | Heap, Terms (GiB) | Heap, Multipliers (GiB) | Time, Terms (s) | Time, Multipliers (s) |
|---|--:|--:|--:|--:|--:|--:|--:|
| Katsura-12 | 2,048 | 1 | 0.245 | 0.686 | 0.686 | 23.5 | 14.2 |
| Katsura-12 | 2,048 | 4 | 0.245 | 1.511 | 0.686 | 11.5 | 3.8 |
| Katsura-12 | 2,048 | 8 | 0.245 | 2.273 | 0.732 | 5.3 | 2.2 |
| Katsura-12 | 2,048 | 14 | 0.245 | 2.961 | 1.226 | 2.9 | 1.8 |
| Katsura-13 | 4,096 | 1 | 1.052 | 3.011 | 2.956 | 177.8 | 136.7 |
| Katsura-13 | 4,096 | 4 | 1.052 | 10.182 | 2.956 | 57.3 | 35.4 |
| Katsura-13 | 4,096 | 8 | 1.052 | 14.917 | 4.231 | 24.4 | 23.9 |
| Katsura-13 | 4,096 | 14 | 1.052 | not run | 6.512 | not run | 18.2 |

The process's maximum resident size (`/usr/bin/time -l`, the basis included) over the Katsura-13 sweep was 19.7 GB for `Terms` (1, 4 and 8 workers) and 9.7 GB for `Multipliers` (1, 4, 8 and 14). Against M42's adoption ratio, peak heap at 8 workers is 14.2× the operators under `Terms` and 4.0× under `Multipliers`, a heap figure and not the resident size the rule names. The clocks are unpinned laptop reads and only say that `Multipliers` is not slower here.

## 4. The closures live at once, under a ceiling

`FglmOptions::with_border_ceiling` (and `ResourcePolicy::border_batch`) derive `BorderBatch::max_live_bytes`, a quarter of the ceiling, and each closure's entry and column caps from that quarter, and select `Multipliers`. A worker starts a batch only while the batches already running, each priced at the largest closure finished so far, leave room; one batch may always run. `with_memory_ceiling` alone leaves the border batch as it is.

| Row | Ceiling | Border budget (GiB) | Workers | Most live | Heap (GiB) |
|---|--:|--:|--:|--:|--:|
| Katsura-12 | 64 GiB | 16 | 14 | 14 | 1.202 |
| Katsura-12 | 4 GiB | 1 | 14 | 13 | 1.152 |
| Katsura-13 | 64 GiB | 16 | 14 | 14 | 6.578 |
| Katsura-13 | 16 GiB | 4 | 8 | 8 | 4.235 |
| Katsura-13 | 16 GiB | 4 | 14 | 9 | 4.244 |

The admission prices a batch at the closures seen so far, so a border whose closures grow admits more than the budget over its largest closure: Katsura-12 under 1 GiB admitted 13 where 1 / 0.106 is 9. The resident check at the conversion's safe points stays the backstop (#1744). These runs' clocks are not reported: the laptop's load average was above 30 from other builds while they ran.

## 5. What is left

- The bench-host read at the merged commit, `m34_matrix --border-ceiling 64G` beside `--memory-ceiling 64G`: Katsura-13 and Katsura-14 at 8 and 16 workers, against M42 A's baseline.
- Assembly's double copy of the shared normal forms (§2), the one-worker peak, if Katsura-14 still does not fit.
- Item 3 of #1778, a closure shared across batches or #1233's read-off, was not attempted.
