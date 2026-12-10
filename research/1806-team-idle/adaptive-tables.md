## 1. The call

Thread-seconds are wall seconds times the workers. Busy is what the marks did not count
as idle; CPU is the process CPU clock over the same thread-seconds, which also counts
the waits that spin.

| Row | Workers | Call s | Thread-s | Busy | Idle | Busy share | CPU share | (busy + spin) / CPU |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-4x12-s1@babybear | 32 | 30.86 | 987.52 | 162.37 | 825.15 | 0.16 | 0.20 | 1.00 |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 20.97 | 670.94 | 576.83 | 94.11 | 0.86 | 0.88 | 1.01 |
| mq-dense-20-s20@gf31 | 32 | 21.87 | 699.96 | 463.48 | 236.48 | 0.66 | 0.66 | 1.01 |
| mq-dense-20-s20@m31 | 32 | 13.13 | 420.29 | 193.08 | 227.21 | 0.46 | 0.46 | 1.01 |
| mq-full-13-s0@goldilocks | 32 | 6.45 | 206.49 | 168.58 | 37.90 | 0.82 | 0.83 | 1.01 |
| mq-full-14-s0@babybear | 32 | 19.15 | 612.67 | 427.11 | 185.56 | 0.70 | 0.73 | 1.01 |

## 2. Idle thread-seconds by cause

Share of the call's thread-seconds. Empty seats are thread-seconds no thread existed
to use; the rest are waits of threads that did.

| Row | Workers | Idle | Empty seats | Work | Barrier | Announcement | Final | Helpers | Join |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-4x12-s1@babybear | 32 | 84% | 77% | 2% | 0% | 2% | 2% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 14% | 6% | 4% | 2% | 1% | 1% | 0% | 0% |
| mq-dense-20-s20@gf31 | 32 | 34% | 32% | 1% | 0% | 1% | 0% | 0% | 0% |
| mq-dense-20-s20@m31 | 32 | 54% | 52% | 1% | 0% | 0% | 1% | 0% | 0% |
| mq-full-13-s0@goldilocks | 32 | 18% | 9% | 4% | 3% | 0% | 2% | 0% | 0% |
| mq-full-14-s0@babybear | 32 | 30% | 21% | 5% | 1% | 0% | 3% | 0% | 0% |

## 3. The stages

Per stage: wall seconds and share of the call; the share of its thread-seconds that
were busy; its idle thread-seconds and their largest cause; the one-thread seconds,
the wall for which the seats beside the calling thread had nothing to do; and the
idle-seat seconds, the wall for which those seats did no work whatever the cause.
Stages under a thousandth of the call are left out.

**bilinear-4x12-s1@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.04 | 0% | 0.03 | 1.15 | empty seats (100%) | 0.04 | 0.04 |
| select | 1.02 | 3% | 0.03 | 31.73 | empty seats (100%) | 1.02 | 1.02 |
| insert | 8.88 | 29% | 0.03 | 275.34 | empty seats (100%) | 8.88 | 8.88 |
| symbolic_rest | 0.26 | 1% | 0.03 | 8.17 | work (94%) | 0.26 | 0.26 |
| symbolic_scan | 0.19 | 1% | 0.65 | 2.15 | work (98%) | 0.07 | 0.07 |
| symbolic_merge | 0.05 | 0% | 0.03 | 1.66 | work (100%) | 0.05 | 0.05 |
| symbolic_search | 0.27 | 1% | 0.03 | 8.22 | work (100%) | 0.27 | 0.27 |
| symbolic_order | 0.13 | 0% | 0.12 | 3.59 | empty seats (100%) | 0.12 | 0.12 |
| setup | 0.74 | 2% | 0.03 | 22.99 | empty seats (100%) | 0.74 | 0.74 |
| phase_a | 2.37 | 8% | 0.98 | 1.46 | barrier (72%) | 0.01 | 0.05 |
| cascade | 1.43 | 5% | 0.08 | 41.99 | announcement (51%) | 0.13 | 1.35 |
| promoted | 0.59 | 2% | 0.03 | 18.14 | empty seats (100%) | 0.59 | 0.59 |
| prereduce | 1.55 | 5% | 0.98 | 0.89 | join (100%) | 0.00 | 0.03 |
| serial_pass | 12.75 | 41% | 0.03 | 395.19 | empty seats (100%) | 12.75 | 12.75 |
| settle | 0.31 | 1% | 0.03 | 9.61 | empty seats (100%) | 0.31 | 0.31 |
| interreduction_rest | 0.05 | 0% | 0.03 | 1.63 | empty seats (100%) | 0.05 | 0.05 |
| interreduction_sweep | 0.20 | 1% | 0.95 | 0.35 | empty seats (98%) | 0.01 | 0.01 |

**gamba-minrank_d_3_p_2_q_8_r_2-15, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.04 | 0% | 0.03 | 1.38 | empty seats (100%) | 0.04 | 0.04 |
| insert | 0.19 | 1% | 0.03 | 6.04 | empty seats (100%) | 0.19 | 0.19 |
| symbolic_rest | 0.51 | 2% | 0.03 | 15.78 | work (97%) | 0.51 | 0.51 |
| symbolic_scan | 0.82 | 4% | 0.54 | 12.25 | work (97%) | 0.38 | 0.40 |
| symbolic_search | 0.03 | 0% | 0.03 | 1.01 | work (100%) | 0.03 | 0.03 |
| symbolic_order | 0.11 | 1% | 0.53 | 1.57 | empty seats (100%) | 0.05 | 0.05 |
| setup | 0.13 | 1% | 0.03 | 4.05 | empty seats (100%) | 0.13 | 0.13 |
| phase_a | 15.45 | 74% | 0.97 | 16.19 | barrier (74%) | 0.14 | 0.52 |
| cascade | 1.95 | 9% | 0.74 | 16.58 | final (50%) | 0.05 | 0.53 |
| settle | 0.30 | 1% | 0.03 | 9.15 | empty seats (100%) | 0.30 | 0.30 |
| interreduction_rest | 0.24 | 1% | 0.03 | 7.54 | empty seats (100%) | 0.24 | 0.24 |
| interreduction_sweep | 1.13 | 5% | 0.97 | 0.91 | empty seats (98%) | 0.03 | 0.03 |

**mq-dense-20-s20@gf31, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.36 | 2% | 0.03 | 11.13 | empty seats (100%) | 0.36 | 0.36 |
| insert | 6.34 | 29% | 0.03 | 196.40 | empty seats (100%) | 6.34 | 6.34 |
| symbolic_rest | 0.13 | 1% | 0.03 | 3.88 | work (95%) | 0.13 | 0.13 |
| symbolic_scan | 0.09 | 0% | 0.77 | 0.65 | work (98%) | 0.02 | 0.02 |
| setup | 0.12 | 1% | 0.03 | 3.79 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 12.14 | 55% | 1.00 | 0.45 | barrier (73%) | 0.00 | 0.01 |
| cascade | 2.29 | 10% | 0.90 | 7.29 | announcement (75%) | 0.01 | 0.24 |
| serial_pass | 0.02 | 0% | 0.03 | 0.74 | empty seats (100%) | 0.02 | 0.02 |
| settle | 0.32 | 1% | 0.03 | 9.98 | empty seats (100%) | 0.32 | 0.32 |

**mq-dense-20-s20@m31, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.01 | 0% | 0.03 | 0.43 | empty seats (100%) | 0.01 | 0.01 |
| select | 0.35 | 3% | 0.03 | 11.00 | empty seats (100%) | 0.35 | 0.35 |
| insert | 5.63 | 43% | 0.03 | 174.39 | empty seats (100%) | 5.63 | 5.63 |
| symbolic_rest | 0.10 | 1% | 0.03 | 3.05 | work (94%) | 0.10 | 0.10 |
| symbolic_scan | 0.09 | 1% | 0.69 | 0.90 | work (98%) | 0.03 | 0.03 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.53 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.02 | 0% | 0.34 | 0.33 | empty seats (99%) | 0.01 | 0.01 |
| setup | 0.56 | 4% | 0.03 | 17.39 | empty seats (100%) | 0.56 | 0.56 |
| phase_a | 5.22 | 40% | 1.00 | 0.46 | barrier (79%) | 0.00 | 0.01 |
| cascade | 0.65 | 5% | 0.83 | 3.48 | final (91%) | 0.01 | 0.11 |
| serial_pass | 0.05 | 0% | 0.03 | 1.54 | empty seats (100%) | 0.05 | 0.05 |
| settle | 0.42 | 3% | 0.03 | 12.91 | empty seats (100%) | 0.42 | 0.42 |

**mq-full-13-s0@goldilocks, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.01 | 0% | 0.03 | 0.34 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 2% | 0.03 | 3.62 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.16 | 3% | 0.03 | 5.11 | work (93%) | 0.16 | 0.16 |
| symbolic_scan | 0.24 | 4% | 0.60 | 3.06 | work (97%) | 0.10 | 0.10 |
| symbolic_merge | 0.01 | 0% | 0.03 | 0.44 | work (100%) | 0.01 | 0.01 |
| symbolic_fix | 0.01 | 0% | 0.06 | 0.28 | work (99%) | 0.01 | 0.01 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.59 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 1% | 0.31 | 0.94 | empty seats (100%) | 0.03 | 0.03 |
| setup | 0.11 | 2% | 0.03 | 3.53 | empty seats (100%) | 0.11 | 0.11 |
| phase_a | 4.46 | 69% | 0.95 | 6.82 | barrier (82%) | 0.04 | 0.22 |
| cascade | 0.66 | 10% | 0.77 | 4.81 | final (78%) | 0.02 | 0.16 |
| settle | 0.10 | 2% | 0.03 | 3.21 | empty seats (100%) | 0.10 | 0.10 |
| interreduction_rest | 0.14 | 2% | 0.03 | 4.45 | empty seats (100%) | 0.14 | 0.14 |
| interreduction_sweep | 0.34 | 5% | 0.96 | 0.44 | empty seats (98%) | 0.01 | 0.01 |

**mq-full-14-s0@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.03 | 0% | 0.03 | 0.99 | empty seats (100%) | 0.03 | 0.03 |
| insert | 0.47 | 2% | 0.03 | 14.53 | empty seats (100%) | 0.47 | 0.47 |
| symbolic_rest | 0.51 | 3% | 0.03 | 15.88 | work (97%) | 0.51 | 0.51 |
| symbolic_scan | 0.81 | 4% | 0.55 | 11.61 | work (97%) | 0.36 | 0.37 |
| symbolic_merge | 0.02 | 0% | 0.03 | 0.77 | work (100%) | 0.02 | 0.02 |
| symbolic_search | 0.04 | 0% | 0.03 | 1.32 | work (100%) | 0.04 | 0.04 |
| symbolic_order | 0.10 | 1% | 0.53 | 1.55 | empty seats (100%) | 0.05 | 0.05 |
| setup | 2.49 | 13% | 0.03 | 77.04 | empty seats (100%) | 2.49 | 2.49 |
| phase_a | 10.13 | 53% | 0.97 | 10.36 | barrier (66%) | 0.12 | 0.33 |
| cascade | 1.76 | 9% | 0.59 | 23.24 | final (88%) | 0.02 | 0.75 |
| settle | 0.50 | 3% | 0.03 | 15.43 | empty seats (100%) | 0.50 | 0.50 |
| interreduction_rest | 0.29 | 2% | 0.03 | 9.06 | empty seats (100%) | 0.29 | 0.29 |
| interreduction_sweep | 1.95 | 10% | 0.95 | 2.90 | empty seats (99%) | 0.09 | 0.09 |

## 4. The two largest terms

Seconds and share of the call, by one-thread seconds and by idle-seat seconds. A term
is a stage clock: `select` and `insert` are `bookkeeping`, the `symbolic_*` stages are
`symbolic`, and the two interreduction stages are `interreduction`.

| Row | Workers | All one-thread | First | Second | All idle-seat | First | Second |
|---|--:|--:|---|---|--:|---|---|
| bilinear-4x12-s1@babybear | 32 | 82% | serial_pass 12.75 (41%) | bookkeeping 9.91 (32%) | 86% | serial_pass 12.75 (41%) | bookkeeping 9.91 (32%) |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 10% | symbolic 1.01 (5%) | settle 0.30 (1%) | 14% | symbolic 1.02 (5%) | cascade 0.53 (3%) |
| mq-dense-20-s20@gf31 | 32 | 34% | bookkeeping 6.69 (31%) | settle 0.32 (1%) | 35% | bookkeeping 6.69 (31%) | settle 0.32 (1%) |
| mq-dense-20-s20@m31 | 32 | 55% | bookkeeping 5.98 (46%) | setup 0.56 (4%) | 56% | bookkeeping 5.98 (46%) | setup 0.56 (4%) |
| mq-full-13-s0@goldilocks | 32 | 14% | symbolic 0.33 (5%) | interreduction 0.16 (2%) | 19% | symbolic 0.34 (5%) | phase_a 0.22 (3%) |
| mq-full-14-s0@babybear | 32 | 26% | setup 2.49 (13%) | symbolic 1.01 (5%) | 31% | setup 2.49 (13%) | symbolic 1.02 (5%) |

Terms whose one-thread seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-4x12-s1@babybear, mq-dense-20-s20@gf31, mq-dense-20-s20@m31
- `serial_pass`: bilinear-4x12-s1@babybear

Terms whose idle-seat seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-4x12-s1@babybear, mq-dense-20-s20@gf31, mq-dense-20-s20@m31
- `serial_pass`: bilinear-4x12-s1@babybear
