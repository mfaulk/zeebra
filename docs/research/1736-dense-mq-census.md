# Dense MQ at one worker: the census and the interreduction lane (#1736, M41 Q)

**Verdict:** rejected. The interreduction lane is 1.11–1.15× at one worker on dense MQ, under the package's 1.15× bar at 2³¹ − 1, and stays off by default.

**Status:** done, 2026-12-09. The census puts 35–39% of the one-worker gap to grobx in final interreduction at MQ-14 (52–56% on the laptop at MQ-12 and 13), so the go rule is met. The existing lane switch (#1571) cuts that stage about fourfold with the basis and peak RSS unchanged. The call gains 1.148× on MQ-14 over BabyBear, 1.137× on MQ-13 over BabyBear and 1.108× on MQ-13 at 2³¹ − 1, on seven clean pairs each, and 1.10–1.12× at eight workers. No build was written. The 64-worker guard was not read.

**Measured at:** bench host: Zeebra `254a8dc5`, grobx 0.202.1 `0ac297af`, Threadripper PRO 5995WX (64 cores, 502 GB), `--release`, 2026-12-09. Laptop: Zeebra `868175b632f66fce809cb215f172f9644d81965b`, the same grobx, M4 Pro macOS arm64, Rust 1.99.1 release builds. See the [recipe and records](../../research/1736-mq-census/README.md), the per-degree tables for the [laptop](../../research/1736-mq-census/tables.md) and the [bench host](../../research/1736-mq-census/tables-bench-host.md), and the [paired read](../../research/1736-mq-census/adoption.md).

## Work census

All six exact comparisons agreed on the canonical reduced grevlex basis digest. The two fields gave identical work counts for each engine on these seed-zero rows.

| Variables | Zeebra batch products | Zeebra products on zero rows | grobx batch subtraction charges | Zeebra final rows / products | grobx final rows / subtraction charges |
|---:|---:|---:|---:|---:|---:|
| 12 | 12,269,906,657 | 6,127,941,732 | 12,309,690,558 | 1,463 / 556,355,256 | 1,463 / 556,506,115 |
| 13 | 83,078,728,088 | 39,697,350,143 | 83,167,352,941 | 2,708 / 3,673,965,044 | 2,708 / 3,674,476,171 |
| 14 | 580,502,892,331 | 269,189,654,614 | 580,820,006,653 | 5,142 / 26,779,198,021 | 5,142 / 26,781,054,165 |

The heavy late rounds have similar row and zero counts. On MQ-12, every degree from 7 through 13 has the same target and zero counts in both engines, and so has every degree from 7 through 15 on MQ-14. Nearly half of Zeebra's batch products go into zero rows, but the grobx report lacks a product count split by row outcome. Subtraction charges include implicit leading entries, so their numerical proximity is evidence about matrix work and gives no exact scalar-product ratio. The final matrices have the same row counts with closely aligned work counters. The two engines do the same amount of matrix work to within 0.4%: the gap is in how fast that work is done, and no term of the census is extra work to remove.

## Where the gap is

The share is the difference in the interreduction clocks divided by the difference in the full-call clocks. grobx's interreduction clock sums symbolic, encode, reduce and decode. These are single reads with the Zeebra stage census enabled, which replays bookkeeping, so the calls are slower than the timed ones below; the bench-host runs were pinned to one core each and not reserved.

| Row | Zeebra call (s) | grobx call (s) | Zeebra interreduction (s) | grobx interreduction (s) | With the lane (s) | Stage share of the gap |
|---|--:|--:|--:|--:|--:|--:|
| MQ-12 and 13, both fields (laptop) | | | 1.06–6.95 | | 0.17–0.95 | 52–56% |
| MQ-14, 2³¹ − 1 | 289.4 | 167.0 | 50.6 | 7.6 | 11.5 | 35% |
| MQ-14, BabyBear | 293.4 | 166.6 | 57.1 | 7.5 | 11.1 | 39% |

The go rule asks for one term holding at least 20% of the one-worker gap on two rungs. Final interreduction holds it on three. M40's pinned BabyBear MQ-12 stage table independently places 0.772 s of a 2.265 s call gap there, about 34% ([M40 stage table](../../research/1657-m40-integration/stage-tables.md)). With the lane on, the stage is still 1.5× grobx's, and the other 61–65% of the gap is in the batches.

## The paired read

The candidate is the existing `--interreduction-lane` switch from [#1571](m38-n-interreduction.md), which M38 set aside because its gain was concentrated in one family. Both arms are one binary, `m34_matrix --engine sig` built with `research-sigf4` for the stage clocks, under the discovery tier's limits, arm order rotated, in publication mode on a reserved CCD. The rows are seed 1, which no earlier read of this package used, and were declared on the issue before the read. The ratio is the lane-off call over the lane-on call, paired by repetition, with a bootstrap 95% interval.

| Row | Workers | Clean pairs | Lane off (s) | Lane on (s) | Off ÷ on | 95% interval | Interreduction off → on (s) | Peak RSS off → on (GiB) |
|---|--:|--:|--:|--:|--:|---|---|---|
| MQ-14 s1, BabyBear (held out) | 1 | 7 | 261.40 | 227.88 | 1.148 | 1.146–1.149 | 45.43 → 11.02 | 7.21 → 7.21 |
| MQ-13 s1, BabyBear | 1 | 7 | 41.22 | 36.23 | 1.137 | 1.133–1.140 | 6.65 → 1.70 | 1.69 → 1.69 |
| MQ-13 s1, 2³¹ − 1 | 1 | 7 | 40.45 | 36.49 | 1.108 | 1.106–1.109 | 5.79 → 1.78 | 1.94 → 1.94 |
| MQ-14 s1, BabyBear | 8 | 3 | 52.01 | 47.17 | 1.124 | 1.092–1.137 | 6.78 → 2.15 | 7.32 → 7.30 |
| MQ-14 s1, 2³¹ − 1 | 8 | 3 | 52.75 | 48.17 | 1.095 | 1.023–1.148 | 5.89 → 2.28 | 8.45 → 8.24 |

- **The bar is not met.** Adoption asks for at least 1.15× at one worker at 2³¹ − 1 and at BabyBear. The held-out row reads 1.148 and the 2³¹ − 1 row 1.108. Every attempt is clean and every basis digest equal across the arms.
- **Seven pairs, not nine.** The job stopped at its aggregate wall cap after seven repetitions. The held-out row's seven ratios lie in 1.141–1.149 and the 2³¹ − 1 row's in 1.090–1.110, so two more could not carry both medians to the bar. The speed-claim rule's nine pairs would be needed to adopt, and nothing is adopted.
- **The gain is real and costs no memory.** The interval's lower end is above 1.10 on every one-worker row, and peak RSS is unchanged.
- **Not read:** MQ-14 at 2³¹ − 1 at one worker as a pair (the census's single runs give 1.16 there, with the census instrument on), and the fastest count. A 64-worker read needs a whole-box window, and with the one-worker bar missed it was not opened. At 64 workers package C puts interreduction at 9% of the MQ-14 call.

## What follows

Package Q stops here. The switch stays off by default and no code changes. Whether a bit-identical 1.11–1.15× on one family is worth turning on below the bar is the owner's call; the remaining evidence that decision would need is the 64-worker guard and a second family's no-slower read (M38 saw 1.00–1.03× on Eco, Katsura and Chandrasekhar-H).

The larger part of the gap is not in this stage. The two engines do the same matrix work, so it is throughput in the batches, which the band (#1643, #1639) and the blocked dense kernel ([`blocked-dense-elimination.md`](blocked-dense-elimination.md)) have already been tried against.
