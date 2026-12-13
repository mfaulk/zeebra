# #1935: conventional F4's remainder, clocked: the pair update is a third of the AIR chain

**Verdict:** adopted. Four clocks and a setup stage leave 0.0–0.6% of conventional F4's call unattributed on all four rows, against the 5% gate. On the AIR chain the pair update is 33% of the call on both heights, the basis insert 7–12%, setup 7–12% and selection with its criteria 3%. On Katsura-11 and planted MQ-16 the named stages hold 98.6–98.7% and nothing outside them is above 1.1%. With the switch off, the build is 0.988–1.002× of its parent, with identical bases. Development figures.

**Measured at:** Zeebra `2e0c4a20` against its parent `9b61b171`, `m34_matrix` built `--release --features research-sigf4` with thin LTO and 16 codegen units, rustc 1.95.0. Apple M4 Pro, macOS 15.7.3, unpinned, one worker: **development figures**.

**Records:** [`research/1935-f4-remainder-clocks/`](../../research/1935-f4-remainder-clocks/README.md).

**Issue:** #1935, part of #1925. It supplies the counts #1936 and #1937 gate on.

## 1. What was added

Under `F4Diagnostics::measure_stages`, conventional F4 fills `F4Statistics::signature_stages`, the split #1907 made for the signature engine, so one reader handles both engines. `m34_matrix --stages` prints it as `remainder_stages` on either route:

| Key | Conventional F4 |
|---|---|
| `setup_ns` (new) | before the first batch: the generators normalized, `MonicBasis::new` with each element's term sort, the pair queue seeded |
| `selection_ns` | `PairQueue::select_batch` |
| `criteria_ns` | `PairQueue::filter_batch`: the product and chain criteria at selection |
| `pairs_ns` | `PairQueue::push_pairs_from_leads`: the Gebauer–Möller update |
| `update_ns` | the monic insert, its term sort and the leads |
| `other_ns` | the rest of the loop |

The named stages on this route are all five of `stages`, so `extraction_ns` stays zero: the row conversion (`sparse_row_polynomial`) is inside the named extraction stage. Each clock is read once per batch or per element. None is read with the switch off.

The always-on counts are `F4Statistics::pair_update` and `inserted_terms`, printed under `counters`. They cover the pair update's calls, the pairs it inserted, and the full-width lcms, divisibility tests and coprimality tests its criteria formed, plus the terms the basis inserts sorted. They are counted in locals and added once per update.

**The unresolved second sort** of #1909's profile is `MonicBasis::new` sorting the generators' terms. It now sits inside `setup_ns`, at 12% of chain 1 and 7% of chain 2 together with the rest of setup.

## 2. The split

Share of the call, the mean of two staged runs. The named stages are symbolic preprocessing, construction, elimination, extraction and interreduction.

| Row | Call (s) | Named | Setup | Selection | Criteria | Pairs | Update | Other |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| AIR chain 1, BabyBear (314 vars) | 2.07 | 39.5% | 11.7% | 0.8% | 2.4% | **33.2%** | 11.8% | 0.6% |
| AIR chain 2, BabyBear (612 vars) | 14.54 | 49.4% | 6.8% | 0.5% | 2.2% | **34.0%** | 6.8% | 0.3% |
| Katsura-11, 2³¹ − 1 | 4.14 | 98.7% | 0.0% | 0.0% | 0.1% | 0.2% | 0.9% | 0.2% |
| planted MQ-16, 2³¹ − 1 | 13.35 | 98.6% | 0.0% | 0.0% | 0.1% | 1.1% | 0.2% | 0.0% |

The split agrees with #1909's `sample` profile (pair update 27% and 32%, basis insert 11% and 7%), now as a count the bench host and CI can read.

## 3. The pair update's counts

| Row | Updates | Pairs inserted | lcms | Divisibility tests | Coprimality tests | lcms per update |
|---|--:|--:|--:|--:|--:|--:|
| AIR chain 1 | 1,412 | 9,230 | 8,444,922 | 8,833,230 | 1,975,510 | 5,981 |
| AIR chain 2 | 2,822 | 18,786 | 34,691,051 | 36,942,077 | 7,926,394 | 12,293 |
| Katsura-11 | 539 | 4,465 | 3,462,963 | 3,543,450 | 170,707 | 6,425 |
| planted MQ-16 | 1,302 | 17,864 | 59,402,894 | 63,056,149 | 1,275,875 | 45,624 |

The update forms more lcms on planted MQ-16 than on either chain, yet costs 1.1% of that call against a third of a chain call. The count is not what differs: each lcm and test is 16 exponents wide on MQ-16 and 314 or 612 wide on the chain. On chain 2 the update forms about 1,850 lcms per pair it inserts, 4.1 times chain 1's 915, and its share holds at a third while the call grows sevenfold. This is #1936's case: one lcm per (new, old) pair per update, and support-mask and degree tests ahead of the full-width ones.

## 4. The control

Stages off, three interleaved pairs per row, call time:

| Row | This build (s) | Parent (s) | Ratio |
|---|--:|--:|--:|
| AIR chain 1 | 2.063 | 2.073 | 0.995 |
| AIR chain 2 | 14.556 | 14.732 | 0.988 |
| Katsura-11 | 4.135 | 4.134 | 1.000 |
| planted MQ-16 | 13.372 | 13.340 | 1.002 |

Every basis hash is identical between the two builds and across repetitions. The always-on counts cost nothing measurable. The gate asked for the switch-off call within 1.01× of today, and every row meets it.
