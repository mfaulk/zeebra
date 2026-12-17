# #2201: the lcm gate removes #1936's Cyclic-7 regression and doubles AIR chain 2's pair-update gain; every guard is within 1.02×

**Verdict:** adopted: the gate passes. With PR #2241's pair update on #1936's tree, Cyclic-7 at 2³¹ − 1 reads **1.013× [1.004, 1.017]** of the pre-#1936 arm at eight workers, down from 1.166×, and 1.006× at one. AIR chain 2's pair update reads **0.53×** of the pre-#1936 arm (#1936 alone: 0.75×) and its call 0.84× and 0.80× at one and eight workers. AIR chain 1, which #1936 slowed, is now faster than before (call 0.99× and 0.97×, pair update 0.89×). Katsura-7 and Katsura-11 read within 1.001× of before. The first read's one median past the bound, Cyclic-5 at one worker (1.022× [0.986, 1.048] over 9 pairs, a 1 ms call), reads **1.000× [0.996, 1.006]** over 27 pairs, and 1.005× [0.996, 1.015] at eight workers (§4). The worst three medians are then Cyclic-7 at eight workers at 1.013, Cyclic-7 at one at 1.006 and Cyclic-5 at eight at 1.005.

**Measured at:** Zeebra `65c9294d` (`measured/2201-fix-on-1936`: #1936's tree `1844c5e9` with `src/grobner/pairs.rs` replaced by PR #2241's, merged to `main` as `e0dd04a2`), against `2e0c4a20` (`measured/2018-before`) and `1844c5e9` (`measured/2018-after`). Each `m34_matrix` was built from a `git archive` of its commit into an empty target directory, `--release --locked`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, no feature, thin LTO, 16 codegen units, rustc 1.99.1. The `before` and `after` binaries are byte-identical to #2018's (SHA-256 `ad6799d9…705c` and `3a54e314…0442`); `fix` is `88d2d83d…5744`.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). Three `tools/bench-job` jobs in publication mode on CPUs 8–39 under a reservation of CCDs 1–4, 2026-12-17 06:08–07:17Z and (Cyclic-5 again) 18:25–18:34Z. Each attempt ran on the first *w* cores with their SMT siblings idle.

**Records:** [`research/2201-pair-update-gate/`](../../research/2201-pair-update-gate/README.md); full tables in [`tables.md`](../../research/2201-pair-update-gate/tables.md).

**Issue:** #2201, the follow-up to #2018 ([`2018-pair-update-guards.md`](2018-pair-update-guards.md)) and #1936 ([`1936-pair-update-lcms.md`](1936-pair-update-lcms.md)).

## 1. What changed

#1936 formed `lcm(LM h, LM g)`, its degree and a 128-bit support mask for every older `g` on every push. Development stage clocks (`remainder_stages.pairs_ns`) put #1936's whole regression in the pair update: Cyclic-7's went from 13 to 26 ms at one worker although it formed 30 times fewer lcms. At seven variables the degree and mask prefilters cost as much as the divisibility tests they save. PR #2241:

- forms an lcm only for an older lead that shares a variable with the new one, and criterion B's witness lcms only for a pair `LM h` divides, as before #1936;
- above 16 variables, blocks under criterion M with `LM o | lcm(LM h, LM g)`. This is the same test as `lcm(LM h, LM o) | lcm(LM h, LM g)`, because `LM h` divides the right side. It is compared 16 exponents at a time;
- up to 16 variables, keeps the pre-#1936 blocking test, which the compiler turns into straight-line code that the divisor test did not match in development: Cyclic-7's pair update read 18 ms against 15.

The pair set and its order are unchanged, and every row's basis digest is the same across all clean attempts and arms.

## 2. The guards: call, fix ÷ before

Nine pairs a cell, arms rotated, 432 attempts, none flagged, 0.80 h of child wall. The ratio is the median of per-repetition ratios with a 95% bootstrap interval and a verdict against 1.02×, from `tools/bench_stats.py`.

| Row | Workers | Before (s) | Fix (s) | Fix ÷ before [95%] | At 1.02 | #1936 ÷ before |
|---|--:|--:|--:|--:|---|--:|
| Katsura-7 | 1 | 0.004 | 0.004 | 0.997 [0.992, 1.001] | no regression | 1.012 |
| Katsura-7 | 8 | 0.003 | 0.003 | 0.996 [0.990, 1.005] | no regression | 1.015 |
| Katsura-11 | 1 | 6.610 | 6.607 | 1.000 [0.998, 1.001] | no regression | 1.027 |
| Katsura-11 | 8 | 1.208 | 1.212 | 1.001 [1.000, 1.006] | no regression | 1.004 |
| **Cyclic-5** | **1** | 0.001 | 0.001 | **1.022 [0.986, 1.048]** | inconclusive; median past the bound | 1.053 |
| Cyclic-5 | 8 | 0.001 | 0.001 | 1.010 [0.998, 1.040] | inconclusive | 1.040 |
| Cyclic-7 | 1 | 0.210 | 0.212 | 1.006 [0.994, 1.020] | inconclusive | 1.087 |
| Cyclic-7 | 8 | 0.093 | 0.094 | 1.013 [1.004, 1.017] | no regression | 1.166 |
| AIR chain 1 | 1 | 2.000 | 1.978 | 0.992 [0.982, 0.998] | no regression | 1.037 |
| AIR chain 1 | 8 | 1.848 | 1.800 | 0.973 [0.970, 0.978] | no regression | 1.028 |
| AIR chain 2 | 1 | 14.352 | 12.178 | 0.844 [0.834, 0.860] | inconclusive (the precision rule on a gain; the interval lies below 1) | 0.940 |
| AIR chain 2 | 8 | 11.597 | 9.303 | 0.803 [0.799, 0.807] | no regression | 0.900 |

The `#1936 ÷ before` column re-reads #2018's comparison in the same session, and it agrees with #2018 (Cyclic-7 at eight workers: 1.166× here, 1.167× there).

## 3. The AIR chain's pair update

From the `--stages` twins, nine pairs a cell:

| Row | Workers | Pair update before / #1936 / fix (s) | Fix ÷ before [95%] | Fix ÷ #1936 [95%] | Staged call fix ÷ before |
|---|--:|--:|--:|--:|--:|
| chain 1 | 1 | 0.430 / 0.472 / 0.384 | 0.896 [0.893, 0.898] | 0.816 [0.806, 0.820] | 0.978 |
| chain 1 | 8 | 0.461 / 0.498 / 0.409 | 0.888 [0.878, 0.895] | 0.820 [0.812, 0.830] | 0.972 |
| chain 2 | 1 | 4.716 / 3.532 / 2.483 | 0.528 [0.511, 0.543] | 0.704 [0.699, 0.707] | 0.851 |
| chain 2 | 8 | 4.895 / 3.632 / 2.580 | 0.526 [0.517, 0.538] | 0.711 [0.709, 0.712] | 0.800 |

The gain #1936 found on chain 2 is kept and grows from 0.755× to 0.53×, and chain 1 now gains too.

## 4. Cyclic-5, read again

Cyclic-5's call is 1 ms, and nine pairs left its one-worker cell at a median of 1.022 with an interval
reaching 0.986. Job `8c5116a5556e` read it again on the same placement and binaries, `before` and
`fix` only, 27 pairs a cell (108 attempts, none flagged, 2026-12-17 18:25–18:34Z, under a reservation
of CCDs 1–4; [`tables-cyclic5.md`](../../research/2201-pair-update-gate/tables-cyclic5.md)):

| Row | Workers | Pairs | Fix ÷ before [95%] | At 1.02 |
|---|--:|--:|--:|---|
| Cyclic-5 | 1 | 27 | 1.000 [0.996, 1.006] | no regression |
| Cyclic-5 | 8 | 27 | 1.005 [0.996, 1.015] | no regression |

The first read's 1.022 was noise on a 1 ms call. No guard row is past 1.02×, and #2201 closes.
