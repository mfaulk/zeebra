## 1. The call

Thread-seconds are wall seconds times the workers. Busy is what the marks did not count
as idle; CPU is the process CPU clock over the same thread-seconds, which also counts
the waits that spin.

| Row | Workers | Call s | Thread-s | Busy | Idle | Busy share | CPU share | (busy + spin) / CPU |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-7x7-s1@babybear | 8 | 62.62 | 500.93 | 190.21 | 310.71 | 0.38 | 0.49 | 1.01 |
| bilinear-7x7-s1@babybear | 16 | 57.41 | 918.55 | 214.05 | 704.51 | 0.23 | 0.37 | 1.00 |
| bilinear-7x7-s1@babybear | 32 | 56.43 | 1805.90 | 236.53 | 1569.37 | 0.13 | 0.27 | 1.01 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 2.32 | 18.56 | 16.46 | 2.10 | 0.89 | 0.90 | 1.00 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 1.26 | 20.14 | 15.75 | 4.38 | 0.78 | 0.82 | 0.99 |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 0.90 | 28.66 | 16.82 | 11.84 | 0.59 | 0.68 | 0.98 |
| mq-full-13-s0@babybear | 8 | 8.68 | 69.48 | 58.54 | 10.94 | 0.84 | 0.85 | 1.01 |
| mq-full-13-s0@babybear | 16 | 5.49 | 87.82 | 67.19 | 20.64 | 0.77 | 0.79 | 1.00 |
| mq-full-13-s0@babybear | 32 | 3.84 | 122.89 | 71.94 | 50.95 | 0.59 | 0.65 | 0.99 |

## 2. Idle thread-seconds by cause

Share of the call's thread-seconds. Empty seats are thread-seconds no thread existed
to use; the rest are waits of threads that did.

| Row | Workers | Idle | Empty seats | Work | Barrier | Announcement | Final | Helpers | Join |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-7x7-s1@babybear | 8 | 62% | 50% | 1% | 0% | 4% | 7% | 0% | 0% |
| bilinear-7x7-s1@babybear | 16 | 77% | 62% | 1% | 0% | 6% | 8% | 0% | 0% |
| bilinear-7x7-s1@babybear | 32 | 87% | 72% | 1% | 0% | 7% | 7% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 11% | 5% | 3% | 1% | 1% | 1% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 22% | 10% | 7% | 2% | 0% | 3% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 41% | 19% | 11% | 4% | 1% | 7% | 0% | 0% |
| mq-full-13-s0@babybear | 8 | 16% | 11% | 2% | 1% | 0% | 1% | 0% | 0% |
| mq-full-13-s0@babybear | 16 | 23% | 16% | 4% | 1% | 0% | 3% | 0% | 0% |
| mq-full-13-s0@babybear | 32 | 41% | 26% | 7% | 2% | 0% | 6% | 0% | 0% |

## 3. The stages

Per stage: wall seconds and share of the call; the share of its thread-seconds that
were busy; its idle thread-seconds and their largest cause; the one-thread seconds,
the wall for which the seats beside the calling thread had nothing to do; and the
idle-seat seconds, the wall for which those seats did no work whatever the cause.
Stages under a thousandth of the call are left out.

**bilinear-7x7-s1@babybear, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 1.16 | 2% | 0.12 | 8.09 | empty seats (100%) | 1.16 | 1.16 |
| insert | 13.39 | 21% | 0.12 | 93.70 | empty seats (100%) | 13.39 | 13.39 |
| symbolic_rest | 0.21 | 0% | 0.12 | 1.48 | work (97%) | 0.21 | 0.21 |
| symbolic_scan | 0.55 | 1% | 0.90 | 0.43 | work (89%) | 0.05 | 0.06 |
| symbolic_search | 0.13 | 0% | 0.12 | 0.94 | work (100%) | 0.13 | 0.13 |
| setup | 0.91 | 1% | 0.12 | 6.40 | empty seats (100%) | 0.91 | 0.91 |
| phase_a | 7.89 | 13% | 0.99 | 0.42 | barrier (57%) | 0.03 | 0.06 |
| cascade | 9.22 | 15% | 0.25 | 55.52 | final (59%) | 0.07 | 7.93 |
| prereduce | 6.75 | 11% | 1.00 | 0.11 | join (100%) | 0.00 | 0.02 |
| serial_pass | 19.26 | 31% | 0.12 | 134.81 | empty seats (100%) | 19.26 | 19.26 |
| settle | 1.01 | 2% | 0.12 | 7.04 | empty seats (100%) | 1.01 | 1.01 |
| interreduction_rest | 0.09 | 0% | 0.12 | 0.62 | empty seats (100%) | 0.09 | 0.09 |
| interreduction_sweep | 1.89 | 3% | 0.98 | 0.26 | empty seats (88%) | 0.03 | 0.04 |

**bilinear-7x7-s1@babybear, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 1.19 | 2% | 0.06 | 17.81 | empty seats (100%) | 1.19 | 1.19 |
| insert | 13.95 | 24% | 0.06 | 209.25 | empty seats (100%) | 13.95 | 13.95 |
| symbolic_rest | 0.25 | 0% | 0.06 | 3.74 | work (97%) | 0.25 | 0.25 |
| symbolic_scan | 0.32 | 1% | 0.83 | 0.84 | work (94%) | 0.05 | 0.06 |
| symbolic_search | 0.13 | 0% | 0.06 | 2.02 | work (100%) | 0.13 | 0.13 |
| symbolic_order | 0.06 | 0% | 0.33 | 0.66 | empty seats (100%) | 0.04 | 0.04 |
| setup | 0.86 | 2% | 0.06 | 12.95 | empty seats (100%) | 0.86 | 0.86 |
| phase_a | 4.55 | 8% | 0.99 | 0.94 | barrier (51%) | 0.03 | 0.06 |
| cascade | 9.27 | 16% | 0.13 | 128.64 | final (56%) | 0.15 | 8.58 |
| prereduce | 4.01 | 7% | 0.99 | 0.36 | join (100%) | 0.00 | 0.02 |
| serial_pass | 20.57 | 36% | 0.06 | 308.61 | empty seats (100%) | 20.57 | 20.57 |
| settle | 1.03 | 2% | 0.06 | 15.39 | empty seats (100%) | 1.03 | 1.03 |
| interreduction_rest | 0.09 | 0% | 0.06 | 1.29 | empty seats (100%) | 0.09 | 0.09 |
| interreduction_sweep | 1.04 | 2% | 0.97 | 0.54 | empty seats (95%) | 0.03 | 0.04 |

**bilinear-7x7-s1@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 1.16 | 2% | 0.03 | 36.11 | empty seats (100%) | 1.16 | 1.16 |
| insert | 13.84 | 25% | 0.03 | 429.06 | empty seats (100%) | 13.84 | 13.84 |
| symbolic_rest | 0.24 | 0% | 0.03 | 7.58 | work (94%) | 0.24 | 0.24 |
| symbolic_scan | 0.24 | 0% | 0.74 | 2.03 | work (97%) | 0.06 | 0.07 |
| symbolic_search | 0.13 | 0% | 0.03 | 4.15 | work (100%) | 0.13 | 0.13 |
| symbolic_order | 0.06 | 0% | 0.23 | 1.51 | empty seats (100%) | 0.05 | 0.05 |
| setup | 0.79 | 1% | 0.03 | 24.37 | empty seats (100%) | 0.79 | 0.79 |
| phase_a | 2.70 | 5% | 0.97 | 2.48 | empty seats (54%) | 0.04 | 0.08 |
| cascade | 9.03 | 16% | 0.07 | 267.67 | final (50%) | 0.30 | 8.63 |
| prereduce | 2.14 | 4% | 0.99 | 0.62 | join (100%) | 0.00 | 0.02 |
| serial_pass | 24.41 | 43% | 0.03 | 756.73 | empty seats (100%) | 24.41 | 24.41 |
| settle | 0.99 | 2% | 0.03 | 30.68 | empty seats (100%) | 0.99 | 0.99 |
| interreduction_rest | 0.08 | 0% | 0.03 | 2.56 | empty seats (100%) | 0.08 | 0.08 |
| interreduction_sweep | 0.50 | 1% | 0.97 | 0.55 | empty seats (98%) | 0.02 | 0.02 |

**gamba-minrank_d_3_p_2_q_7_r_2-15, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.00 | 0% | 0.12 | 0.03 | empty seats (100%) | 0.00 | 0.00 |
| select | 0.01 | 0% | 0.12 | 0.05 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.02 | 1% | 0.12 | 0.14 | empty seats (100%) | 0.02 | 0.02 |
| symbolic_rest | 0.05 | 2% | 0.12 | 0.38 | work (93%) | 0.05 | 0.05 |
| symbolic_scan | 0.15 | 6% | 0.85 | 0.17 | work (87%) | 0.02 | 0.02 |
| symbolic_merge | 0.00 | 0% | 0.13 | 0.03 | work (100%) | 0.00 | 0.00 |
| symbolic_fix | 0.00 | 0% | 0.21 | 0.02 | work (96%) | 0.00 | 0.00 |
| symbolic_search | 0.01 | 0% | 0.12 | 0.05 | work (100%) | 0.01 | 0.01 |
| symbolic_order | 0.02 | 1% | 0.42 | 0.07 | empty seats (99%) | 0.01 | 0.01 |
| setup | 0.01 | 0% | 0.12 | 0.05 | empty seats (100%) | 0.01 | 0.01 |
| phase_a | 1.63 | 70% | 0.98 | 0.25 | barrier (82%) | 0.01 | 0.04 |
| cascade | 0.22 | 9% | 0.81 | 0.33 | final (52%) | 0.00 | 0.05 |
| serial_pass | 0.00 | 0% | 0.12 | 0.02 | empty seats (100%) | 0.00 | 0.00 |
| settle | 0.02 | 1% | 0.12 | 0.15 | empty seats (100%) | 0.02 | 0.02 |
| interreduction_rest | 0.04 | 2% | 0.12 | 0.30 | empty seats (100%) | 0.04 | 0.04 |
| interreduction_sweep | 0.14 | 6% | 0.95 | 0.05 | empty seats (92%) | 0.01 | 0.01 |

**gamba-minrank_d_3_p_2_q_7_r_2-15, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.00 | 0% | 0.06 | 0.04 | empty seats (100%) | 0.00 | 0.00 |
| select | 0.01 | 1% | 0.06 | 0.11 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.02 | 2% | 0.06 | 0.29 | empty seats (100%) | 0.02 | 0.02 |
| symbolic_rest | 0.06 | 5% | 0.06 | 0.88 | work (91%) | 0.06 | 0.06 |
| symbolic_scan | 0.09 | 7% | 0.75 | 0.34 | work (94%) | 0.02 | 0.02 |
| symbolic_merge | 0.00 | 0% | 0.06 | 0.06 | work (100%) | 0.00 | 0.00 |
| symbolic_fix | 0.00 | 0% | 0.12 | 0.05 | work (98%) | 0.00 | 0.00 |
| symbolic_search | 0.01 | 0% | 0.06 | 0.09 | work (100%) | 0.01 | 0.01 |
| symbolic_order | 0.02 | 1% | 0.28 | 0.18 | empty seats (99%) | 0.01 | 0.01 |
| setup | 0.01 | 1% | 0.06 | 0.13 | empty seats (100%) | 0.01 | 0.01 |
| phase_a | 0.79 | 63% | 0.96 | 0.54 | barrier (66%) | 0.01 | 0.04 |
| cascade | 0.13 | 10% | 0.67 | 0.67 | final (87%) | 0.00 | 0.04 |
| serial_pass | 0.00 | 0% | 0.06 | 0.04 | empty seats (100%) | 0.00 | 0.00 |
| settle | 0.02 | 1% | 0.06 | 0.26 | empty seats (100%) | 0.02 | 0.02 |
| interreduction_rest | 0.04 | 3% | 0.06 | 0.65 | empty seats (100%) | 0.04 | 0.04 |
| interreduction_sweep | 0.07 | 5% | 0.95 | 0.05 | empty seats (96%) | 0.00 | 0.00 |

**gamba-minrank_d_3_p_2_q_7_r_2-15, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.00 | 1% | 0.03 | 0.15 | empty seats (100%) | 0.00 | 0.00 |
| select | 0.01 | 1% | 0.03 | 0.26 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.02 | 3% | 0.03 | 0.72 | empty seats (100%) | 0.02 | 0.02 |
| symbolic_rest | 0.07 | 8% | 0.03 | 2.10 | work (83%) | 0.07 | 0.07 |
| symbolic_scan | 0.08 | 9% | 0.63 | 0.92 | work (97%) | 0.03 | 0.03 |
| symbolic_merge | 0.01 | 1% | 0.03 | 0.17 | work (100%) | 0.01 | 0.01 |
| symbolic_fix | 0.01 | 1% | 0.06 | 0.15 | work (99%) | 0.00 | 0.00 |
| symbolic_search | 0.01 | 1% | 0.03 | 0.19 | work (100%) | 0.01 | 0.01 |
| symbolic_order | 0.02 | 2% | 0.13 | 0.60 | empty seats (100%) | 0.02 | 0.02 |
| setup | 0.01 | 1% | 0.03 | 0.22 | empty seats (100%) | 0.01 | 0.01 |
| phase_a | 0.44 | 49% | 0.89 | 1.59 | barrier (63%) | 0.02 | 0.05 |
| cascade | 0.12 | 14% | 0.37 | 2.49 | final (75%) | 0.01 | 0.08 |
| serial_pass | 0.00 | 0% | 0.03 | 0.10 | empty seats (100%) | 0.00 | 0.00 |
| settle | 0.02 | 3% | 0.03 | 0.74 | empty seats (100%) | 0.02 | 0.02 |
| interreduction_rest | 0.04 | 5% | 0.03 | 1.34 | empty seats (100%) | 0.04 | 0.04 |
| interreduction_sweep | 0.04 | 4% | 0.91 | 0.11 | empty seats (98%) | 0.00 | 0.00 |

**mq-full-13-s0@babybear, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.01 | 0% | 0.12 | 0.08 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 1% | 0.12 | 0.82 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.10 | 1% | 0.12 | 0.71 | work (96%) | 0.10 | 0.10 |
| symbolic_scan | 0.46 | 5% | 0.86 | 0.53 | work (88%) | 0.07 | 0.08 |
| symbolic_search | 0.02 | 0% | 0.12 | 0.13 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 0% | 0.54 | 0.13 | empty seats (99%) | 0.02 | 0.02 |
| setup | 0.68 | 8% | 0.12 | 4.76 | empty seats (100%) | 0.68 | 0.68 |
| phase_a | 5.40 | 62% | 0.99 | 0.45 | barrier (96%) | 0.00 | 0.06 |
| cascade | 0.50 | 6% | 0.71 | 1.17 | final (79%) | 0.00 | 0.17 |
| settle | 0.18 | 2% | 0.12 | 1.26 | empty seats (100%) | 0.18 | 0.18 |
| interreduction_rest | 0.08 | 1% | 0.12 | 0.56 | empty seats (100%) | 0.08 | 0.08 |
| interreduction_sweep | 1.07 | 12% | 0.98 | 0.20 | empty seats (92%) | 0.03 | 0.03 |

**mq-full-13-s0@babybear, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.01 | 0% | 0.06 | 0.17 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.11 | 2% | 0.06 | 1.71 | empty seats (100%) | 0.11 | 0.11 |
| symbolic_rest | 0.13 | 2% | 0.06 | 1.88 | work (95%) | 0.13 | 0.13 |
| symbolic_scan | 0.26 | 5% | 0.79 | 0.89 | work (93%) | 0.06 | 0.06 |
| symbolic_merge | 0.01 | 0% | 0.06 | 0.15 | work (100%) | 0.01 | 0.01 |
| symbolic_search | 0.02 | 0% | 0.06 | 0.26 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.03 | 1% | 0.42 | 0.32 | empty seats (99%) | 0.02 | 0.02 |
| setup | 0.48 | 9% | 0.06 | 7.25 | empty seats (100%) | 0.48 | 0.48 |
| phase_a | 3.34 | 61% | 0.98 | 1.32 | barrier (80%) | 0.02 | 0.09 |
| cascade | 0.34 | 6% | 0.53 | 2.60 | final (96%) | 0.00 | 0.17 |
| serial_pass | 0.01 | 0% | 0.06 | 0.09 | empty seats (100%) | 0.01 | 0.01 |
| settle | 0.16 | 3% | 0.06 | 2.41 | empty seats (100%) | 0.16 | 0.16 |
| interreduction_rest | 0.08 | 1% | 0.06 | 1.21 | empty seats (100%) | 0.08 | 0.08 |
| interreduction_sweep | 0.49 | 9% | 0.96 | 0.29 | empty seats (96%) | 0.02 | 0.02 |

**mq-full-13-s0@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.01 | 0% | 0.03 | 0.16 | empty seats (100%) | 0.01 | 0.01 |
| select | 0.01 | 0% | 0.03 | 0.34 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 3% | 0.03 | 3.58 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.15 | 4% | 0.03 | 4.81 | work (92%) | 0.15 | 0.16 |
| symbolic_scan | 0.25 | 6% | 0.64 | 2.86 | work (97%) | 0.09 | 0.09 |
| symbolic_merge | 0.01 | 0% | 0.03 | 0.43 | work (100%) | 0.01 | 0.01 |
| symbolic_fix | 0.01 | 0% | 0.09 | 0.17 | work (99%) | 0.01 | 0.01 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.55 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 1% | 0.29 | 0.87 | empty seats (100%) | 0.03 | 0.03 |
| setup | 0.55 | 14% | 0.03 | 17.07 | empty seats (100%) | 0.55 | 0.55 |
| phase_a | 1.79 | 47% | 0.93 | 3.84 | barrier (70%) | 0.04 | 0.12 |
| cascade | 0.35 | 9% | 0.32 | 7.70 | final (96%) | 0.01 | 0.25 |
| serial_pass | 0.01 | 0% | 0.03 | 0.20 | empty seats (100%) | 0.01 | 0.01 |
| settle | 0.16 | 4% | 0.03 | 4.88 | empty seats (100%) | 0.16 | 0.16 |
| interreduction_rest | 0.10 | 3% | 0.03 | 3.09 | empty seats (100%) | 0.10 | 0.10 |
| interreduction_sweep | 0.27 | 7% | 0.96 | 0.39 | empty seats (98%) | 0.01 | 0.01 |

## 4. The two largest terms

Seconds and share of the call, by one-thread seconds and by idle-seat seconds. A term
is a stage clock: `select` and `insert` are `bookkeeping`, the `symbolic_*` stages are
`symbolic`, and the two interreduction stages are `interreduction`.

| Row | Workers | All one-thread | First | Second | All idle-seat | First | Second |
|---|--:|--:|---|---|--:|---|---|
| bilinear-7x7-s1@babybear | 8 | 58% | serial_pass 19.26 (31%) | bookkeeping 14.54 (23%) | 71% | serial_pass 19.26 (31%) | bookkeeping 14.54 (23%) |
| bilinear-7x7-s1@babybear | 16 | 67% | serial_pass 20.57 (36%) | bookkeeping 15.14 (26%) | 82% | serial_pass 20.57 (36%) | bookkeeping 15.14 (26%) |
| bilinear-7x7-s1@babybear | 32 | 75% | serial_pass 24.41 (43%) | bookkeeping 15.01 (27%) | 90% | serial_pass 24.41 (43%) | bookkeeping 15.01 (27%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 8 | 10% | symbolic 0.10 (4%) | interreduction 0.05 (2%) | 13% | symbolic 0.10 (4%) | interreduction 0.05 (2%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 16 | 18% | symbolic 0.11 (8%) | interreduction 0.05 (4%) | 23% | symbolic 0.11 (8%) | interreduction 0.05 (4%) |
| gamba-minrank_d_3_p_2_q_7_r_2-15 | 32 | 31% | symbolic 0.13 (15%) | interreduction 0.05 (5%) | 43% | symbolic 0.13 (15%) | cascade 0.08 (9%) |
| mq-full-13-s0@babybear | 8 | 15% | setup 0.68 (8%) | symbolic 0.22 (2%) | 18% | setup 0.68 (8%) | symbolic 0.23 (3%) |
| mq-full-13-s0@babybear | 16 | 21% | setup 0.48 (9%) | symbolic 0.23 (4%) | 25% | setup 0.48 (9%) | symbolic 0.24 (4%) |
| mq-full-13-s0@babybear | 32 | 34% | setup 0.55 (14%) | symbolic 0.31 (8%) | 43% | setup 0.55 (14%) | symbolic 0.31 (8%) |

Terms whose one-thread seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-7x7-s1@babybear
- `serial_pass`: bilinear-7x7-s1@babybear

Terms whose idle-seat seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-7x7-s1@babybear
- `serial_pass`: bilinear-7x7-s1@babybear
