# #2598: where the transform tree pays over the wide tier on aarch64

**Verdict:** adopted, on aarch64 only, with two exceptions to the gate. Over the wide tier (BN254,
BLS12-381 and Pallas `Fr`, every field wider than 8 bytes with a deep two-adic subgroup),
`lagrange_interpolate` now takes the transform tree from 336 points instead of 129, and
`multipoint_evaluate` never takes it. Interpolation from 129 to 320 points is up to 1.33× faster,
and evaluation up to 1.23× faster from 129 to 335 and up to 1.07× just past a power of two. From 336
points to 65 536, interpolation keeps the transform tree's 2–9% lead. The results are
byte-identical, and x86 is unchanged.

Two exceptions remain against the better of the old route and the flat tree. From 208 to 256 points
the transform tree was 1–6% ahead, and a single floor gives that up. Just past a power of two (513,
1025, 2049) both builds take the transform tree, 4–8% behind the flat tree. Both come from one
cause in the transform tree, which #2616 takes up. Development figures.

**Measured at:** Zeebra `ca7a97ae` (base: origin/main `4b4276cc` plus the instrument), `cf42dae9`
(the floor at 352, the full gate) and `2c5b9cb4` (the floor at 336, confirmed around it). Apple M4
Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (Thin LTO, 16 codegen units),
one worker, unpinned and unreserved, load average 3.5–9.3 (another session was building),
2026-12-28/29. Every ratio comes from one process with its arms interleaved. The tag
`measured/2598-wide-dispatch-floor` (`2c5b9cb4`) keeps the measured commits reachable after a
squash merge. Records:
[`research/2598-wide-dispatch-floor/`](../../research/2598-wide-dispatch-floor/README.md).

**Issue:** #2598, from #2595 ([`2595-goldilocks-transform-tree.md`](2595-goldilocks-transform-tree.md) §4).
**Follow-ups:** #2616 (the transform tree just past each power of two), #2594 (x86).

## 1. Method

`examples/transform_tree_ab mode=dispatch` (#2595) times the route each entry point takes above
its tree crossover (`tree_interpolate_unstable`, `tree_evaluate_unstable`) against the flat
Karatsuba tree forced (`subproduct_*_unstable`). Its four arms are interleaved and checked equal
before the clock starts. This change adds the wide tier's fields to the mode: `bn254`,
`bls12-381` and `pallas`. A ratio is flat / route, so above 1 means the route is faster. Each
figure is the median of 3 rounds of the fastest of 3 samples. The gate runs alternate base and new,
3 runs each (`ab.sh`). The gate is `max(1, base flat/route) / new flat/route`, the new route
against the better of the old route and the flat tree, so above 1 means the new route is slower
(`summarize.py`).

## 2. Where the transform tree pays

The base build dispatches the wide tier from 129 points. Exploratory reads from 129 to 65 536 points
(`records/explore/`) and the gate's base runs agree:

- **Interpolation** loses below about 200 points, up to 1.33× at 129 (flat/route 0.754 BN254,
  0.766 BLS12-381, 0.777 Pallas). It is 1–6% ahead from 208 to 256, loses again just past 256
  (0.85–0.89 at 257, 0.93–0.99 at 288), and is ahead from 336 points to 65 536: 1.01–1.06 at 336,
  1.06–1.09 at 448–512, 1.05–1.08 from 768 up. The exception is the same loss just past each power
  of two (§3).
- **Evaluation** never pays enough to matter. It is up to 1.23× behind below 336 points (0.81–0.83
  at 129, 0.90–0.93 at 257), and 1.06–1.07× behind at 513 and 1.05–1.06× at 1025 and 2049. Elsewhere,
  from 336 points to 65 536, it is within 0.99–1.025 of the flat tree (gate medians). As over
  Goldilocks in #2595, evaluation has no combine, where this tree gains.

So on aarch64 the wide tier takes the same form #2595 gave the 8-byte tier: an interpolation floor
(`INTERPOLATION_FROM[2]`, 0 → 336) and no evaluation dispatch (`EVALUATION_FROM[2]`, 0 →
`usize::MAX`). The gate was first run with the floor at 352. 336 and 344 then read 1.02–1.05 for
the old route on every field, so a confirmation run around the floor placed it at 336
(`records/confirm/`). There, as at 352 and 384, the route is the transform tree in both builds and
the gate reads 1.007–1.026, the noise between identical arms on this machine. At 320 and 328 the old
route was 0.99–1.04, and the flat tree now runs there.

## 3. The gate

Medians of the three runs per build (`records/gate-summary.txt`, floor at 352, with 336 from the
confirmation run):

| n | BN254 interp: base, gate | BLS12-381 | Pallas | eval gate, worst field |
|---:|---:|---:|---:|---:|
| 128 | 0.946, 0.985 | 0.945, 1.000 | 0.966, 0.994 | 1.001 |
| 129 | 0.754, 0.984 | 0.766, 0.998 | 0.777, 0.996 | 0.992 |
| 160 | 0.910, 0.996 | 0.923, 0.992 | 0.952, 0.996 | 0.998 |
| 208 | 0.994, 0.999 | 1.009, 1.006 | 1.037, **1.034** | 0.995 |
| 240 | 1.013, 1.007 | 1.039, **1.030** | 1.047, **1.042** | 1.009 |
| 256 | 1.042, **1.030** | 1.033, **1.029** | 1.060, **1.057** | 1.009 |
| 257 | 0.849, 0.984 | 0.874, 0.995 | 0.893, 0.996 | 0.992 |
| 288 | 0.947, 0.991 | 0.969, 0.995 | 0.986, 0.996 | 0.998 |
| 320 | 0.990, 0.992 | 1.012, 1.006 | 1.026, **1.025** | 0.997 |
| 336 (confirm) | 1.015, 1.007 | 1.034, **1.026** | 1.055, 1.015 | 1.003 |
| 448 | 1.065, 1.013 | 1.071, 1.002 | 1.087, 1.017 | 1.019 |
| 512 | 1.072, 1.013 | 1.083, 1.007 | 1.080, 1.001 | 1.005 |
| 513 | 0.923, **1.086** | 0.953, **1.063** | 0.944, **1.067** | 0.996 |
| 1024 | 1.062, 0.999 | 1.074, 0.999 | 1.065, 1.000 | 1.007 |
| 1025 | 0.941, **1.056** | 0.958, **1.044** | 0.945, **1.055** | 0.999 |
| 2049 | 0.951, **1.050** | 0.962, **1.040** | 0.952, **1.052** | 1.000 |
| 4096 | 1.058, 1.000 | 1.064, 0.998 | 1.059, 1.000 | 1.006 |
| 16 384 | 1.054, 0.999 | 1.060, 1.001 | 1.055, 1.000 | 1.005 |
| 65 536 | 1.055, 0.999 | – | – | 1.002 |

The full table has 29 sizes from 20 to 16 384 per field, and 65 536 for BN254. Evaluation's gate is
at most 1.019 everywhere (Pallas at 448). Interpolation's gate is at most 1.02 except in two places:

- **208–256 points** (gate up to 1.057, Pallas at 256). Here the transform tree is ahead and the
  new route is the flat tree. Taking it back needs a band below the floor, because 257–320 loses up
  to 1.18×. No single floor passes on both sides, and 336 gives up the least.
- **Just past a power of two** (1.04–1.09 at 513, 1025 and 2049). Both builds take the transform
  tree, so the new route equals the old one, which is behind the flat tree. That loss predates this
  change and is not a regression from it.

Both share one cause, which shows when sizes are written `n = 2^k + r`. The transform tree loses
while the remnant `r`, the node carried up beside the `2^k`-leaf one, has fewer than about 64
leaves: 0.75–0.96 at `r = 1` for every `k`, and ahead from `r ≈ 64–80`. The kernel decides
transform or Karatsuba by a product's degree alone, so a `(2^k + 1) × (r + 1)` product pays for a
`2^(k+1)`-point transform. #2616 takes that up. If it closes, the floor can come down toward 208
and both exceptions go.

## 4. What did not change

- **x86.** Both constants are behind `cfg(target_arch = "aarch64")`, and the other arm keeps every
  tier at its threshold. The tests read the floors through `transform_tree_dispatch_from` and the
  crossovers through their functions, so they hold on either ISA. #2594 is the bench-host read.
- **The 4-byte and 8-byte tiers**, the transform-tree thresholds and the transform tree itself.
- **Results.** Each route returns the same polynomial or values. The instrument asserts it before
  timing at every size and field.
