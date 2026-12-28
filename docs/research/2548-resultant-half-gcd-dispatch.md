# #2548: the public univariate resultant on half-GCD above the crossover

**Verdict:** adopted. `resultant` now takes `resultant_half_gcd_unstable` once the smaller degree
reaches `half_gcd_resultant_crossover_unstable`, and the Euclidean kernel below it runs in two
reused buffers with a vectorized step. At 2^14 to 2^16, `resultant` reads 1.00–1.01× `gcd` on
KoalaBear and Goldilocks (the gate is 1.5×), 3.1–14.7× faster than before. No degree swept from
512 up is more than 1.02× slower than before. The crossover moves to 3 072 / 3 584 for 4- and
8-byte elements and stays at 1 024 for wider ones. Development figures.

**Measured at:** Zeebra `f912be0e` against its base `74b19e95` (origin/main), with the
intermediate `f8d90cb2`. Apple M4 Pro (aarch64), macOS 15.7.3, rustc 1.95.0, `--release` with
thin LTO and 16 codegen units on both arms, one worker, unpinned and unreserved, 2026-12-27.
These are **development figures**: two binaries of `examples/univariate_primitives` run in turn
on the #1206 harness's jobs, arm order alternated per round. Records:
[`research/2548-resultant-half-gcd/`](../../research/2548-resultant-half-gcd/README.md).

**Issue:** #2548, from #2428's laptop stage. **Before it:** [`fast-univariate.md`](fast-univariate.md)
§ on the half-GCD resultant (#1207), which measured the crossover this note moves.

## 1. What changed

- `resultant(f, g)` dispatches on `min(deg f, deg g) >= half_gcd_resultant_crossover_unstable::<F>()`,
  the same test `resultant_from_coefficients_auto_unstable` applies to slices. Below it, it calls
  the two-buffer `exact_resultant` on the coefficient slices, not `&a % &b` per step.
- `remainder_in_place`, that kernel's step, zips two slices as `divide_long` does. Written with
  indices it was 20–40% slower than the allocating `%` path. So the first cut (§2) made every
  degree below the crossover slower, although it removed the allocation.
- `HALF_GCD_RESULTANT_CROSSOVER` goes from `[2048, 1536, 1024]` to `[3072, 3584, 1024]`. #1207
  measured those values against the slow step, and the faster step moves where half-GCD wins (§3).
  `DeterminantKernel::HalfGcd` uses the same constant and the same step, so it moves with them.

## 2. The index-loop step: a regression under the crossover

With the dispatch and the old step (`f8d90cb2`), the degrees below the crossover read slower than
the allocating `%` path they replaced. On Goldilocks the band just above the old crossover was
also slower, because half-GCD there lost to the old `%` path:

| field | n | before (ms) | `f8d90cb2` (ms) | ratio |
|---|--:|--:|--:|--:|
| KoalaBear | 1 024 | 0.66 | 0.85 | 1.28 |
| KoalaBear | 2 048 | 2.39 | 3.28 | 1.37 |
| Goldilocks | 1 536 | 1.95 | 2.78 | 1.43 |
| Goldilocks | 2 049 | 3.36 | 3.94 | 1.17 |

`results-index-step.tsv`, three rounds, min of `reps=3`.

## 3. The crossover, re-read

`examples/resultant_crossover.rs` (Euclidean ÷ half-GCD on coefficient slices; above 1 means
half-GCD wins), with the vectorized step. Degrees 1 280, 1 792, 2 560 and 3 584 were added to its sweep:

| n | KoalaBear | Goldilocks | BN254 `Fr` |
|--:|--:|--:|--:|
| 1 024 | 0.70 | 0.66 | 1.03 |
| 1 536 | 0.75 | 0.74 | 1.18 |
| 2 048 | 1.01 | 0.85 | 1.37 |
| 2 560 | 1.01 | 0.96 | 1.47 |
| 3 072 | 1.16 | 0.98 | 1.61 |
| 3 584 | 1.44 | 1.11 | 1.85 |
| 4 096 | 1.58 | 1.21 | 2.07 |

The 4-byte tier ties from 2 048 to 2 560 and wins from 3 072; the 8-byte tier wins from 3 584.
BN254 is unchanged at 1 024. The ties are within run-to-run variation. Under the old constant
with the new step (`results-old-crossover.tsv`), Goldilocks read 1.17–1.35× slower than before
from n = 1 537 to 2 050, which is what the move removes.

## 4. Before and after

`results.tsv`, four rounds, min of `reps=3`, `n = deg f`, `deg g = n − 1`:

| field | n | before (ms) | after (ms) | after ÷ before | `gcd` after (ms) | `resultant` ÷ `gcd` |
|---|--:|--:|--:|--:|--:|--:|
| KoalaBear | 1 024 | 0.75 | 0.72 | 0.95 | | |
| KoalaBear | 2 048 | 2.59 | 2.56 | 0.99 | | |
| KoalaBear | 2 560 | 3.94 | 3.96 | 1.01 | | |
| KoalaBear | 3 072 | 5.54 | 5.63 | 1.02 | | |
| KoalaBear | 3 584 | 7.46 | 5.22 | 0.70 | | |
| KoalaBear | 8 192 | 37.27 | 14.22 | 0.38 | | |
| KoalaBear | 16 384 | 148.79 | 32.32 | 0.22 | 32.11 | 1.01 |
| KoalaBear | 32 768 | 592.35 | 72.60 | 0.12 | 72.40 | 1.00 |
| KoalaBear | 65 536 | 2 370.12 | 161.29 | 0.068 | 160.90 | 1.00 |
| Goldilocks | 1 024 | 1.02 | 0.98 | 0.96 | | |
| Goldilocks | 2 048 | 3.49 | 3.48 | 1.00 | | |
| Goldilocks | 3 072 | 7.37 | 7.42 | 1.01 | | |
| Goldilocks | 3 584 | 9.82 | 10.00 | 1.02 | | |
| Goldilocks | 4 096 | 12.75 | 10.49 | 0.82 | | |
| Goldilocks | 8 192 | 50.42 | 26.01 | 0.52 | | |
| Goldilocks | 16 384 | 197.60 | 62.92 | 0.32 | 62.82 | 1.00 |
| Goldilocks | 32 768 | 783.76 | 149.28 | 0.19 | 149.65 | 1.00 |
| Goldilocks | 65 536 | 3 108.49 | 351.26 | 0.11 | 348.83 | 1.01 |
| BN254 `Fr` | 1 024 | 16.80 | 16.33 | 0.97 | | |
| BN254 `Fr` | 1 536 | 37.51 | 30.29 | 0.81 | | |
| BN254 `Fr` | 3 072 | 147.18 | 87.54 | 0.60 | | |

The record also holds 512 and every degree from 1 535 to 2 050 on both narrow fields (all
0.91–1.00), and BN254 at 512, 1 025, 1 280, 2 048 and 2 560. The largest after ÷ before
anywhere is 1.018, at Goldilocks n = 3 584 (smaller degree 3 583, just under the 8-byte
crossover). That is the Euclidean step's tie with half-GCD, inside the 1.05× gate.

**Gate.** At 2^14 and above, `resultant` is within 1.5× of `gcd` on KoalaBear and Goldilocks:
it reads 1.00–1.01×. No degree reads slower than before by more than 1.05×. Met, as development
figures.

## 5. Not done here

- **FLINT.** #2543's harness (input-structure axes and the FLINT/NTL re-read) is not on `main`,
  so this note does not re-read Zeebra ÷ FLINT. From #2428's figures, `gcd` was 1.5× FLINT's
  `resultant` at 2^16 on KoalaBear (172 ms against 115 ms) and 1.4× on Goldilocks. With
  `resultant` now level with `gcd`, it should land near those ratios, down from 21.3× and 12.2×.
  That is an inference, not a measurement.
- **Planted structures.** A shared factor (resultant zero) and a near-shared one are checked for
  correctness at each tier's crossover (`resultant_agrees_with_euclid_across_the_crossover`), not
  timed. They are not in `main`'s harness.
- **The bench host.** The crossover is a laptop read. #1207's caveat stands, since route ranking
  has differed between the two machines before: re-read `resultant_crossover` there before tuning
  further.
