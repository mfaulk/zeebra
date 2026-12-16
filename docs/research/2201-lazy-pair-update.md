# #2201: form pair LCMs on demand in the dense Gebauer–Möller update

**Verdict:** pending. The candidate recovers the Cyclic-7 loss and keeps the AIR chain 2 gain on the laptop. The pinned #2018 guards on the bench host remain.

**Measured at:** Zeebra `2e0c4a20` and `1844c5e9` (before and after #1936), `9345424b` (main) and `25ce24b9` (candidate). Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release without LTO, development shapes only. Unpinned development figures.

**Records:** [builds, reader and raw replies](../../research/2201-lazy-pair-update/README.md).

## Where the regression appears

Conventional F4, rotating the order of four builds, four runs each at one worker and twelve each at eight. Each cell gives median pair update / median whole call in ms from the same runs with `--stages`. The update is `remainder_stages.pairs_ns`. Compare before with after to isolate #1936 and main with candidate to isolate this change. Other work landed between after and main, particularly on AIR.

| System and workers | Before | After | Main | Candidate |
|---|---:|---:|---:|---:|
| Cyclic-7 M31, 1 | 11.60 / 119.49 | 17.66 / 125.69 | 17.83 / 125.90 | 7.32 / 114.77 |
| Cyclic-7 M31, 8 | 11.89 / 60.59 | 17.94 / 66.73 | 18.05 / 66.84 | 7.48 / 55.75 |
| Cyclic-5 M31, 1 | 0.033 / 0.514 | 0.046 / 0.527 | 0.048 / 0.541 | 0.036 / 0.500 |
| AIR chain 1 BabyBear, 1 | 696 / 2107 | 265 / 1682 | 264 / 1378 | 136 / 1241 |
| AIR chain 2 BabyBear, 1 | 4996 / 14723 | 1893 / 11658 | 1871 / 6600 | 798 / 5398 |

On Cyclic-7 the update accounts for about 6 ms of the 6.2 ms call regression at one worker and almost all the difference at eight. AIR chain 1 goes the other way here, as it did in the original laptop read. This machine cannot establish the cause of the bench host's AIR chain 1 loss.

## What changed

Criterion B compares each witness coordinate directly after the degree and divisibility checks.
For criterion M, let L = lcm(h, g). Since h divides L, another lead k blocks the candidate exactly when k divides L. This removes the blocker LCM and the eager table. A coprime pair still enters the intermediate set and can block later candidates even when F discards it. The update stores each surviving pair immediately since B has already finished.

On Cyclic-7 this saves only 5,652 of 174,936 candidate LCMs. The short comparison matters too. It tests groups of four coordinates, overlapping the last group when necessary. On systems above 32 variables the update checks coprimality on the support of h and remembers one coordinate where each blocker failed. That coordinate is tested anew against the next candidate. A successful comparison there still needs the full test. On AIR chains 1 and 2 full LCM counts fall from 996,166 and 3,980,431 to 26,052 and 53,254. The separate sparse queue option is unchanged.

All four builds agree on basis hashes and inserted and reduced pair counts per row. Before adoption, repeat the pinned jobs from [PR #2169](https://github.com/mfaulk/zeebra/pull/2169) against both measured tags, checking the 1.02× guard bound and AIR chain 2 with the normal publication builds and unstaged call timings.
