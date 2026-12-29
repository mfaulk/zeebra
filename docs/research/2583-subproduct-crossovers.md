# #2583: the subproduct-tree crossovers against #2561's flat tree

**Verdict:** adopted, on aarch64 only. Once #2561 stopped the Karatsuba `SubproductTree` allocating
per node, every crossover it decides came down: interpolation 64 / 128 → 40 / 28 points (4-byte /
8-byte element), multipoint evaluation, now split from interpolation, 64 / 128 → 52 / 40, and
`from_zeros` 256 → 48 at 4 bytes (8 bytes keeps 32). Over KoalaBear the flat tree also beats #783's
transform tree at every size read, so 4-byte fields no longer dispatch to it on aarch64. End to
end against the base, `lagrange_interpolate` and `multipoint_evaluate` run 1.28–2.86× faster in
the moved bands and 1.77–1.89× faster over KoalaBear at 2048–16 384 points, with byte-identical
results. No size in a moved band is slower than the arm it replaces (every median ≥ 1.04×). x86
keeps the old values until the bench host re-reads them (#2594). Development figures.

**Measured at:** Zeebra `a0bcace7` (the sweeps: every forced-route timing below; the library code
they time is identical at `2855984f`, which changes only the dispatch flag) and `2855984f` against
its base `e02d70a4` (origin/main) for the end-to-end A/B. Apple M4 Pro (aarch64, 14 cores, 48 GB),
macOS 15.7.3, rustc 1.95.0, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every binary, one worker, unpinned and unreserved, load
average 2–14 during the sweeps (another session was building) and 6.7–7.4 during the A/B,
2026-12-28. These are **development figures**; the sweep's ratios are taken within one process,
arms interleaved, which is what makes them usable under that load. The tag
`measured/2583-subproduct-crossovers` (`2855984f`) keeps both measured commits reachable after a
squash merge. Records: [`research/2583-subproduct-crossovers/`](../../research/2583-subproduct-crossovers/README.md).

**Issue:** #2583, from #2561 ([`2561-karatsuba-tree-allocations.md`](2561-karatsuba-tree-allocations.md)).
**Follow-ups:** #2594 (the bench-host read for x86), #2595 (the transform tree over Goldilocks),
#2596 (the unbalanced root at 43 zeros).

## 1. Method

`examples/subproduct_crossover.rs` times each pair of arms through the library's own entry points,
forced to one route, checked equal before the clock starts. Three changes made it fit to place
these crossovers:

- **The tree arm is the route the dispatcher takes**, `tree_interpolate_unstable` and
  `tree_evaluate_unstable`: the transform tree where `TransformKernel::dispatched` serves the
  products, the Karatsuba tree otherwise. The old arm always took the Karatsuba tree, which is not
  what Goldilocks runs above 128 points.
- **A timed sample repeats the call until it has run 200 µs** and divides. Below 100 points one
  call is 2–30 µs; the old single-call samples, printed to the microsecond, quantized the ratio by
  up to 20% at exactly the sizes in question. The first read of this study had to be discarded for
  that reason.
- **`every=20..300`** times every size, not a power-of-two grid: odd sizes carry nodes up unpaired,
  and one of them (§2, 43 zeros) behaves unlike its neighbours.

Each figure is the fastest of up to seven interleaved samples; each field ran five times, field
order rotated by round, and the tables give the median across the five (the minimum is in the
record). A ratio above 1 means the tree is faster.

## 2. The crossovers

The constant `c` sends `n > c` to the tree. The *band* is every size the move hands to the tree:
from the new constant to the old one.

| Sweep | Field | old | new | tree first ahead (every larger `n` ≥ 1.00) | slowest in band | at the old constant |
|---|---|---:|---:|---:|---:|---:|
| interpolation | KoalaBear | 64 | 40 | 28 | 1.38× at 41 | 2.06× |
| interpolation | Mersenne-31 | 64 | 40 | 39 | 1.06× at 41 | 1.71× |
| interpolation | Goldilocks | 128 | 28 | 26 | 1.05× at 33 | 2.87× |
| interpolation | 2^64 − 59 | 128 | 28 | 24 | 1.16× at 33 | 3.24× |
| evaluation | KoalaBear | 64 | 52 | 44 | 1.38× at 55 | 1.54× |
| evaluation | Mersenne-31 | 64 | 52 | 49 | 1.12× at 53 | 1.28× |
| evaluation | Goldilocks | 128 | 40 | 40 | 1.04× at 41 | 2.13× |
| evaluation | 2^64 − 59 | 128 | 40 | 34 | 1.23× at 41 | 2.74× |
| `from_zeros` | KoalaBear | 256 | 48 | 48 | 1.09× at 50 | 2.84× |
| `from_zeros` | Mersenne-31 | 256 | 48 | 44 | 1.18× at 50 | 2.44× |

Each tier takes the larger field's crossing plus a margin, so that every size handed to the tree
is ahead by more than 3% on both fields. The earlier exploratory read (built from `b4836b24` plus
the example's `every=` option, three rounds) agreed to within a size or two on every row.

- **Interpolation and evaluation came apart.** They shared one constant because the tree's cost
  decided both. With the allocation gone the comparands decide it: interpolation's quadratic form
  makes two passes over flat arrays, Horner is one tight loop, and the tree needs 10–16 more points
  to beat Horner. A shared constant would have had to sit at the evaluation crossing and give up
  1.05–1.9× on interpolation between them, so `multipoint_evaluate` now reads
  `evaluation_crossover`.
- **The 8-byte tier fell furthest**, 128 → 28 and 40.
- **`from_zeros` at 4 bytes falls from 256 to 48.** The fold was ahead to about 23 zeros. One size
  is the exception: at **43 zeros** the fold is 1.2–1.3× faster on every round (0.70× KoalaBear,
  0.77× Mersenne-31), where 42 and 44 favour the tree by 1.15–1.2×. 43 carries an odd node at three
  levels, leaving a 33 × 12 root product. The constant sits past it at 48 rather than at 23 with a
  hole; #2596 is the shape fix. The 8-byte tier crosses between 27 and 32 and keeps 32: 29–32 are
  only 1–9% ahead over Goldilocks (1.01× at 32), short of a clear win. Goldilocks at 33, already on
  the tree before this change, reads 0.98×.
- **The wide tier (BN254) was not swept** and keeps 128 / 128 / 8.

## 3. The transform tree

`examples/transform_tree_ab.rs` compares the shipped Karatsuba tree (`subproduct_interpolate_unstable`)
with #783's `TransformTree` at several thresholds, three rounds of 7–11 interleaved calls. The
shipped tree is not Karatsuba all the way up: its products go through the library's dispatched
multiplication, which takes the transform where that pays. Since #2561 it beats the transform tree
over KoalaBear at every size and threshold read:

| n | shipped tree | transform tree at 2048 (shipped) | best transform threshold |
|---:|---:|---:|---:|
| 1024 | 0.81 ms | 1.19× slower (no transform: control) | 1.05× slower |
| 2048 | 1.79 ms | 1.79× slower | 1.09× slower |
| 4096 | 3.84 ms | 1.87× slower | 1.13× slower |
| 16 384 | 17.9 ms | 1.88× slower | 1.21× slower |
| 65 536 | 83.4 ms | 1.87× slower | 1.26× slower |

So on aarch64 a 4-byte field no longer dispatches to the transform tree (`DISPATCHED` in
`transform_tree.rs`); its products still take the transform through the generic multiplication.

Over Goldilocks the same comparison is mixed. The transform tree at its shipped 128 threshold is
1.19–1.35× slower than the shipped tree from 129 to 160 points, 1.04–1.08× at 192–256, 1–4%
**faster** at 384–512, and 1.05–1.35× slower from 1024 to 65 536. Turning it off would cost 3–4% at
512, beyond the 1.02× this issue allows, so the 8-byte tier keeps dispatching and #2595 takes it
up.

## 4. End to end

Two builds of `examples/univariate_primitives` on #1206's jobs: `e02d70a4` (base) and `2855984f`,
arm order alternating by round, 5 rounds of 21 timed calls each, median of the per-round medians.
All 22 outputs are byte-identical between the arms.

| Job | base | new | base / new |
|---|---:|---:|---:|
| Goldilocks `interpolate` 40 | 13.3 µs | 10.0 µs | 1.34× |
| Goldilocks `interpolate` 64 | 34.5 µs | 16.9 µs | 2.04× |
| Goldilocks `interpolate` 128 | 136.8 µs | 47.8 µs | 2.86× |
| Goldilocks `multieval` 50 | 10.0 µs | 7.8 µs | 1.28× |
| Goldilocks `multieval` 128 | 70.3 µs | 32.2 µs | 2.18× |
| 2^64 − 59 `interpolate` 40 | 15.9 µs | 10.5 µs | 1.51× |
| 2^64 − 59 `multieval` 100 | 47.6 µs | 20.6 µs | 2.31× |
| KoalaBear `interpolate` 48 | 17.2 µs | 10.3 µs | 1.67× |
| KoalaBear `multieval` 60 | 12.8 µs | 8.1 µs | 1.57× |
| Mersenne-31 `interpolate` 48 | 10.8 µs | 8.2 µs | 1.32× |
| Mersenne-31 `multieval` 60 | 7.8 µs | 6.0 µs | 1.30× |
| KoalaBear `interpolate` 2048 | 3.41 ms | 1.92 ms | 1.77× |
| KoalaBear `interpolate` 16 384 | 36.3 ms | 19.3 ms | 1.88× |
| KoalaBear `multieval` 4096 | 6.05 ms | 3.33 ms | 1.82× |
| KoalaBear `multieval` 16 384 | 29.1 ms | 15.4 ms | 1.89× |

The full 22-job table is `records/ab.tsv`; every round of every job favours the new build.

## 5. What did not change

- **x86.** Every moved value is behind `cfg(target_arch = "aarch64")`; the other arm keeps the
  constants as they were, and the tests read each crossover through its function. #2594 is the
  bench-host read.
- **The wide tier**, the 8-byte `from_zeros` crossover, the transform-tree thresholds themselves
  and the 8-byte transform dispatch.
- **Results.** Each route returns the same polynomial or values as the one it replaces; the sweep
  asserts it before timing and the A/B compared every output byte for byte.
