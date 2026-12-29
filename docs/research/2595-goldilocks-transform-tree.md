# #2595: why the transform tree lost to the flat tree over Goldilocks, and where it now wins

**Verdict:** adopted. The transform tree lost because its remainders went through its own Newton
division, two linear products per doubling, while the flat tree's go through the library's
division, which since #2567 forms the quotient from cyclic products with the inverse's transform
reused. Its twiddle tables and cyclic tricks were not the cause, and neither were the kernels
behind the generic multiplication. A transform kernel now divides through the library. On aarch64,
Goldilocks interpolation goes to the transform tree from 384 points and evaluation never does.
Against the base at 8d93de81, interpolation over Goldilocks is 1.19–1.44× faster from 2048 to
65 536 points and multipoint evaluation 1.06–1.47× faster from 129 to 16 384. Against the better of
the base route and the flat tree, no size from 20 to 65 536 is slower than 1.02× beyond the noise
floor (§3). The results are byte-identical. The x86 dispatch is unchanged. The division change
applies on every ISA and is a gain wherever the transform tree runs. Development figures.

**Measured at:** Zeebra `38337e14` (new) against its base `8d93de81` (origin/main, #2583 merged),
both carrying the instrument from `d987d19a` (`examples/transform_tree_ab.rs`, `mode=dispatch`).
Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker, unpinned and
unreserved, load average 2–4.5, 2026-12-28. Every ratio comes from one process with the arms
interleaved. The tag `measured/2595-goldilocks-transform-tree` (`38337e14`) keeps the measured
commit reachable after a squash merge. Records:
[`research/2595-goldilocks-transform-tree/`](../../research/2595-goldilocks-transform-tree/README.md).

**Issue:** #2595, from #2583 ([`2583-subproduct-crossovers.md`](2583-subproduct-crossovers.md) §3).
**Follow-ups:** #2594 (the x86 read, unchanged here). The BN254 tier on aarch64 has the same
small-size loss (§4) and is left for its own issue.

## 1. Where the time went

`transform_tree_ab` now also prints the flat tree's stages, read off its public arms: build,
`M'` down the tree, and combine. The base library, Goldilocks, transform tree at its shipped
threshold of 128, fastest of 7:

| n | arm | build | `M'` eval | combine |
|---:|---|---:|---:|---:|
| 512 | flat | 51.5 µs | 216 µs | 110 µs |
| 512 | transform | 48.5 µs | 223 µs | 79.4 µs |
| 2048 | flat | 294 µs | 1425 µs | 618 µs |
| 2048 | transform | 281 µs | 1846 µs | 468 µs |
| 16 384 | flat | 3.75 ms | 18.2 ms | 7.38 ms |
| 16 384 | transform | 3.68 ms | 28.2 ms | 5.88 ms |

The transform tree builds as fast as the flat tree, or slightly faster, and combines 20–28% faster.
Combine is where the cyclic monic product and the shared inverse transform pay. It lost all of
that and more in evaluating `M'` down the tree: 1.30× slower at 2048 points and 1.55× at 16 384.
Evaluating `M'` is a Newton remainder at every large node. `TransformKernel::rem` inverts by
Newton with two linear products of length `2·precision` per doubling, then takes a full product
for the quotient. The library's `rem_monic_into` (#2567) takes the inverse to half the precision,
forms the quotient Karp–Markstein style in three cyclic products on `k` points, and reuses the
inverse's transform. The kernel's construction, root and twiddle tables, costs 3–6 µs per call at
160–512 points and about 0.1 ms at 16 384: 1.6% of the call at 512 points and under 0.6% from 2048
up. The transform kernels are the same blocked ones
(#2545) on both sides, because `TransformKernel` calls `transform_in_place`, which dispatches to
them.

With the library's division in place, from an exploratory build, `M'` costs the same in both trees
(18.2 ms against 18.0 ms at 16 384, 1.42 ms against 1.43 ms at 2048). What remains is the faster
build and combine.

## 2. Where the transform tree pays now

The same exploratory build, with the threshold and a floor on the shorter operand read from the
environment (`records/threshold-sweep.txt`, `records/floor-sweep.txt`, 5 × 5 samples), gave three
findings:

- **Interpolation gains 2–6% from about 450 points up to 65 536**, which is the combine saving. It
  crosses between 352 and 384 points: 1.00 at 352, 1.00–1.03 from 368 to 416, 1.02–1.06 from 448.
- **Evaluation gains nothing.** It has no combine, and the faster build does not make up for the
  kernel: 1–4% behind the flat tree from 384 to 1024 points, level with it (0.99–1.00) from 2048
  to 8192.
- **Below 384 points the transform tree loses**, by up to 1.37× at 129. This comes from the
  kernel's construction and from transforms on products of 129–256 coefficients. An unbalanced
  product such as the 128 × 2 at 129 points pays for a 256-point transform. No transform threshold
  (128, 256, 512) and no floor on the shorter operand (64, 128, 256) took that loss away while
  keeping the gain above. Threshold 128 is best or tied from 384 up, so it stays.

So on aarch64 the dispatch became a point floor per entry point (`transform_tree_dispatch_from`):
Goldilocks interpolation from 384 points, evaluation never, and KoalaBear never, as #2583 left it.
The wide tier keeps dispatching at its threshold. x86 keeps every tier at its threshold.

## 3. The gate

`transform_tree_ab mode=dispatch` times the route each entry point takes (`tree_interpolate_unstable`,
`tree_evaluate_unstable`) against the flat tree forced (`subproduct_*_unstable`), four arms
interleaved. Three runs per build alternate base and new, each run being 3 rounds × fastest of 3.
The flat tree is the same code in both builds, so each build's route is read against it. The gate
is `max(1, base flat/route) / new flat/route`, which means the new route against the better of the
base route and the flat tree. Medians over the three runs (`records/{base,new}-*-r*.txt`,
`summarize.py`):

| n | interp: base route | new route | gate | eval: base route | new route | gate |
|---:|---:|---:|---:|---:|---:|---:|
| 129 | 0.721 | 1.000 | 1.000 | 0.756 | 1.001 | 0.999 |
| 160 | 0.850 | 1.001 | 0.999 | 0.831 | 1.003 | 0.997 |
| 256 | 0.984 | 0.998 | 1.002 | 0.936 | 1.001 | 0.999 |
| 257 | 0.815 | 1.000 | 1.000 | 0.844 | 1.000 | 1.000 |
| 368 | 1.008 | 0.999 | 1.009 | 0.943 | 1.000 | 1.000 |
| 384 | 1.003 | 1.024 | 0.979 | 0.951 | 0.999 | 1.001 |
| 448 | 0.985 | 1.050 | 0.952 | 0.917 | 0.999 | 1.001 |
| 512 | 1.027 | 1.051 | 0.977 | 0.957 | 1.001 | 0.999 |
| 768 | 1.061 | 1.064 | 0.997 | 1.001 | 1.002 | 0.999 |
| 2048 | 0.883 | 1.050 | 0.952 | 0.798 | 1.003 | 0.997 |
| 16 384 | 0.780 | 1.054 | 0.949 | 0.685 | 1.000 | 1.000 |
| 65 536 | 0.738 | 1.050 | 0.952 | 0.648 | 0.999 | 1.001 |

(Route columns are flat/route, so above 1 means the route is faster.) The full table has 32 sizes
from 20 to 65 536. Its worst gate above 128 points is 1.009, at 368, where the base transform tree
was 0.8% ahead of the flat tree and the new route is the flat tree. At 128 points and below, the
route is the flat tree in both builds, so the ratio there measures noise. A second read of 20–128
points, 3 runs of 5 rounds per build (`records/small/`), scatters 0.96–1.02 around 1.00 for the
identical arms. The 1.027 at 40 points in the first read is that noise.

**2^64 − 59** shares the tier but has no transform root past order four, so neither build reaches
the transform tree over it. Every gate value is within 0.995–1.005.

End to end, `examples/univariate_primitives` on #1206's jobs, built at both commits, arm order
alternating, 5 rounds of 11 calls, median (`records/ab.tsv`). All 16 outputs are byte-identical
between the builds:

| Job | base | new | base / new |
|---|---:|---:|---:|
| Goldilocks `interpolate` 129 | 62.6 µs | 46.0 µs | 1.36× |
| Goldilocks `interpolate` 256 | 119.0 µs | 120.0 µs | 0.99× |
| Goldilocks `interpolate` 384 | 232.6 µs | 234.3 µs | 0.99× |
| Goldilocks `interpolate` 512 | 369.2 µs | 360.3 µs | 1.02× |
| Goldilocks `interpolate` 2048 | 2.62 ms | 2.20 ms | 1.19× |
| Goldilocks `interpolate` 16 384 | 37.0 ms | 27.7 ms | 1.34× |
| Goldilocks `interpolate` 65 536 | 203 ms | 141 ms | 1.44× |
| Goldilocks `multieval` 129 | 35.3 µs | 29.3 µs | 1.20× |
| Goldilocks `multieval` 512 | 281.8 µs | 264.9 µs | 1.06× |
| Goldilocks `multieval` 2048 | 2.12 ms | 1.68 ms | 1.26× |
| Goldilocks `multieval` 16 384 | 31.6 ms | 21.5 ms | 1.47× |
| 2^64 − 59 `interpolate` 512, 4096 | 466 µs, 10.26 ms | 469 µs, 10.22 ms | 0.99×, 1.00× |
| 2^64 − 59 `multieval` 512, 4096 | 328 µs, 7.65 ms | 327 µs, 7.66 ms | 1.00×, 1.00× |

## 4. Other tiers

The division change applies wherever a transform kernel runs, including x86, where every tier
still dispatches. On this machine it moves the transform tree, read against the flat tree in the
same process by `transform_tree_ab`'s research arm (`records/wide/`, 2 runs each), as follows:

| field, threshold | n | base: flat/transform | new: flat/transform |
|---|---:|---:|---:|
| BN254 `Fr`, 128 | 129 | 0.74 | 0.70–0.73 |
| BN254 `Fr`, 128 | 512 | 0.99–1.00 | 1.07–1.08 |
| BN254 `Fr`, 128 | 8192 | 0.79 | 1.06 |
| KoalaBear, 2048 | 2049 | 0.54 | 0.73–0.75 |
| KoalaBear, 2048 | 16 384 | 0.53–0.54 | 0.81–0.82 |

These are an ISA-neutral algorithmic gain: three cyclic products on `k` points in place of two
linear products per doubling. The x86 dispatch itself is #2594's to re-read. BN254 on aarch64
still dispatches from 129 points, where the transform tree is about 1.4× behind the flat tree in
both builds. That loss is older than this change and has the same cause as Goldilocks below 384.
It needs its own dispatch read, which this note does not make.
