## 1. The call

Thread-seconds are wall seconds times the workers. Busy is what the marks did not count
as idle; CPU is the process CPU clock over the same thread-seconds, which also counts
the waits that spin.

| Row | Workers | Call s | Thread-s | Busy | Idle | Busy share | CPU share | (busy + spin) / CPU |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-4x12-s1@babybear | 8 | 41.10 | 328.84 | 136.47 | 192.37 | 0.42 | 0.43 | 1.01 |
| bilinear-4x12-s1@babybear | 16 | 30.88 | 494.04 | 129.63 | 364.41 | 0.26 | 0.29 | 1.01 |
| bilinear-4x12-s1@babybear | 32 | 30.23 | 967.43 | 162.75 | 804.68 | 0.17 | 0.20 | 1.01 |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 64.15 | 513.22 | 497.83 | 15.38 | 0.97 | 0.96 | 1.02 |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | 33.13 | 530.08 | 493.77 | 36.30 | 0.93 | 0.93 | 1.01 |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 19.75 | 632.12 | 540.86 | 91.27 | 0.86 | 0.86 | 1.01 |
| mq-dense-20-s20@gf31 | 8 | 57.60 | 460.77 | 412.59 | 48.18 | 0.90 | 0.88 | 1.02 |
| mq-dense-20-s20@gf31 | 16 | 31.78 | 508.54 | 409.46 | 99.08 | 0.81 | 0.80 | 1.01 |
| mq-dense-20-s20@gf31 | 32 | 21.11 | 675.48 | 449.75 | 225.73 | 0.67 | 0.68 | 1.01 |
| mq-dense-20-s20@m31 | 8 | 28.54 | 228.33 | 174.89 | 53.44 | 0.77 | 0.76 | 1.02 |
| mq-dense-20-s20@m31 | 16 | 16.56 | 265.02 | 161.39 | 103.63 | 0.61 | 0.61 | 1.01 |
| mq-dense-20-s20@m31 | 32 | 12.91 | 413.27 | 186.64 | 226.64 | 0.45 | 0.46 | 1.01 |
| mq-full-13-s0@goldilocks | 8 | 18.66 | 149.27 | 142.22 | 7.05 | 0.95 | 0.94 | 1.02 |
| mq-full-13-s0@goldilocks | 16 | 9.65 | 154.43 | 139.13 | 15.30 | 0.90 | 0.90 | 1.01 |
| mq-full-13-s0@goldilocks | 32 | 6.33 | 202.54 | 163.77 | 38.77 | 0.81 | 0.83 | 1.01 |
| mq-full-14-s0@babybear | 8 | 56.73 | 453.82 | 413.77 | 40.04 | 0.91 | 0.90 | 1.02 |
| mq-full-14-s0@babybear | 16 | 28.26 | 452.18 | 369.93 | 82.25 | 0.82 | 0.83 | 1.01 |
| mq-full-14-s0@babybear | 32 | 19.63 | 628.02 | 436.91 | 191.11 | 0.70 | 0.73 | 1.01 |

## 2. Idle thread-seconds by cause

Share of the call's thread-seconds. Empty seats are thread-seconds no thread existed
to use; the rest are waits of threads that did.

| Row | Workers | Idle | Empty seats | Work | Barrier | Announcement | Final | Helpers | Join |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| bilinear-4x12-s1@babybear | 8 | 58% | 55% | 1% | 0% | 1% | 1% | 0% | 0% |
| bilinear-4x12-s1@babybear | 16 | 74% | 69% | 2% | 0% | 2% | 2% | 0% | 0% |
| bilinear-4x12-s1@babybear | 32 | 83% | 77% | 2% | 0% | 2% | 2% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 3% | 1% | 1% | 1% | 0% | 0% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | 7% | 3% | 2% | 1% | 0% | 0% | 0% | 0% |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 14% | 6% | 5% | 2% | 0% | 1% | 0% | 0% |
| mq-dense-20-s20@gf31 | 8 | 10% | 10% | 0% | 0% | 0% | 0% | 0% | 0% |
| mq-dense-20-s20@gf31 | 16 | 19% | 18% | 0% | 0% | 1% | 0% | 0% | 0% |
| mq-dense-20-s20@gf31 | 32 | 33% | 31% | 1% | 0% | 2% | 0% | 0% | 0% |
| mq-dense-20-s20@m31 | 8 | 23% | 23% | 0% | 0% | 0% | 0% | 0% | 0% |
| mq-dense-20-s20@m31 | 16 | 39% | 38% | 1% | 0% | 0% | 0% | 0% | 0% |
| mq-dense-20-s20@m31 | 32 | 55% | 53% | 1% | 0% | 0% | 1% | 0% | 0% |
| mq-full-13-s0@goldilocks | 8 | 5% | 3% | 1% | 1% | 0% | 0% | 0% | 0% |
| mq-full-13-s0@goldilocks | 16 | 10% | 5% | 2% | 2% | 0% | 1% | 0% | 0% |
| mq-full-13-s0@goldilocks | 32 | 19% | 9% | 5% | 3% | 0% | 2% | 0% | 0% |
| mq-full-14-s0@babybear | 8 | 9% | 7% | 1% | 0% | 0% | 1% | 0% | 0% |
| mq-full-14-s0@babybear | 16 | 18% | 14% | 2% | 1% | 0% | 1% | 0% | 0% |
| mq-full-14-s0@babybear | 32 | 30% | 20% | 5% | 1% | 0% | 3% | 0% | 0% |

## 3. The stages

Per stage: wall seconds and share of the call; the share of its thread-seconds that
were busy; its idle thread-seconds and their largest cause; the one-thread seconds,
the wall for which the seats beside the calling thread had nothing to do; and the
idle-seat seconds, the wall for which those seats did no work whatever the cause.
Stages under a thousandth of the call are left out.

**bilinear-4x12-s1@babybear, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 1.05 | 3% | 0.12 | 7.38 | empty seats (100%) | 1.05 | 1.05 |
| insert | 8.89 | 22% | 0.12 | 62.22 | empty seats (100%) | 8.89 | 8.89 |
| symbolic_rest | 0.17 | 0% | 0.12 | 1.20 | work (96%) | 0.17 | 0.17 |
| symbolic_scan | 0.40 | 1% | 0.88 | 0.40 | work (91%) | 0.05 | 0.06 |
| symbolic_search | 0.26 | 1% | 0.12 | 1.85 | work (100%) | 0.26 | 0.26 |
| symbolic_order | 0.15 | 0% | 0.36 | 0.77 | empty seats (100%) | 0.11 | 0.11 |
| setup | 0.94 | 2% | 0.12 | 6.59 | empty seats (100%) | 0.94 | 0.94 |
| phase_a | 7.13 | 17% | 1.00 | 0.25 | barrier (82%) | 0.01 | 0.04 |
| cascade | 1.34 | 3% | 0.28 | 7.77 | final (51%) | 0.03 | 1.11 |
| promoted | 0.50 | 1% | 0.12 | 3.48 | empty seats (100%) | 0.50 | 0.50 |
| prereduce | 5.16 | 13% | 1.00 | 0.12 | join (100%) | 0.00 | 0.02 |
| serial_pass | 13.87 | 34% | 0.12 | 97.12 | empty seats (100%) | 13.87 | 13.87 |
| settle | 0.33 | 1% | 0.12 | 2.28 | empty seats (100%) | 0.33 | 0.33 |
| interreduction_sweep | 0.80 | 2% | 0.97 | 0.19 | empty seats (89%) | 0.02 | 0.03 |

**bilinear-4x12-s1@babybear, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.99 | 3% | 0.06 | 14.83 | empty seats (100%) | 0.99 | 0.99 |
| insert | 8.01 | 26% | 0.06 | 120.20 | empty seats (100%) | 8.01 | 8.01 |
| symbolic_rest | 0.21 | 1% | 0.06 | 3.11 | work (96%) | 0.21 | 0.21 |
| symbolic_scan | 0.22 | 1% | 0.82 | 0.65 | work (93%) | 0.04 | 0.04 |
| symbolic_merge | 0.04 | 0% | 0.06 | 0.61 | work (100%) | 0.04 | 0.04 |
| symbolic_search | 0.25 | 1% | 0.06 | 3.76 | work (100%) | 0.25 | 0.25 |
| symbolic_order | 0.13 | 0% | 0.20 | 1.63 | empty seats (100%) | 0.11 | 0.11 |
| setup | 0.87 | 3% | 0.06 | 13.01 | empty seats (100%) | 0.87 | 0.87 |
| phase_a | 3.53 | 11% | 0.99 | 0.82 | barrier (82%) | 0.01 | 0.05 |
| cascade | 1.28 | 4% | 0.14 | 17.56 | announcement (49%) | 0.07 | 1.17 |
| promoted | 0.50 | 2% | 0.06 | 7.46 | empty seats (100%) | 0.50 | 0.50 |
| prereduce | 2.44 | 8% | 0.99 | 0.35 | join (100%) | 0.00 | 0.02 |
| serial_pass | 11.59 | 38% | 0.06 | 173.84 | empty seats (100%) | 11.59 | 11.59 |
| settle | 0.33 | 1% | 0.06 | 4.99 | empty seats (100%) | 0.33 | 0.33 |
| interreduction_rest | 0.05 | 0% | 0.06 | 0.75 | empty seats (100%) | 0.05 | 0.05 |
| interreduction_sweep | 0.40 | 1% | 0.96 | 0.24 | empty seats (93%) | 0.01 | 0.02 |

**bilinear-4x12-s1@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.04 | 0% | 0.03 | 1.17 | empty seats (100%) | 0.04 | 0.04 |
| select | 1.02 | 3% | 0.03 | 31.76 | empty seats (100%) | 1.02 | 1.02 |
| insert | 8.39 | 28% | 0.03 | 259.95 | empty seats (100%) | 8.39 | 8.39 |
| symbolic_rest | 0.27 | 1% | 0.03 | 8.28 | work (94%) | 0.27 | 0.27 |
| symbolic_scan | 0.19 | 1% | 0.66 | 2.12 | work (98%) | 0.07 | 0.07 |
| symbolic_merge | 0.05 | 0% | 0.03 | 1.68 | work (100%) | 0.05 | 0.05 |
| symbolic_search | 0.27 | 1% | 0.03 | 8.32 | work (100%) | 0.27 | 0.27 |
| symbolic_order | 0.13 | 0% | 0.12 | 3.65 | empty seats (100%) | 0.12 | 0.12 |
| setup | 0.76 | 3% | 0.03 | 23.47 | empty seats (100%) | 0.76 | 0.76 |
| phase_a | 2.36 | 8% | 0.98 | 1.65 | barrier (74%) | 0.01 | 0.05 |
| cascade | 1.39 | 5% | 0.08 | 41.09 | announcement (51%) | 0.13 | 1.33 |
| promoted | 0.59 | 2% | 0.03 | 18.34 | empty seats (100%) | 0.59 | 0.59 |
| prereduce | 1.57 | 5% | 0.98 | 0.96 | join (100%) | 0.00 | 0.03 |
| serial_pass | 12.57 | 42% | 0.03 | 389.55 | empty seats (100%) | 12.57 | 12.57 |
| settle | 0.32 | 1% | 0.03 | 9.87 | empty seats (100%) | 0.32 | 0.32 |
| interreduction_rest | 0.05 | 0% | 0.03 | 1.59 | empty seats (100%) | 0.05 | 0.05 |
| interreduction_sweep | 0.24 | 1% | 0.95 | 0.40 | empty seats (98%) | 0.01 | 0.01 |

**gamba-minrank_d_3_p_2_q_8_r_2-15, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| insert | 0.19 | 0% | 0.12 | 1.34 | empty seats (100%) | 0.19 | 0.19 |
| symbolic_rest | 0.22 | 0% | 0.12 | 1.56 | work (98%) | 0.22 | 0.22 |
| symbolic_scan | 1.52 | 2% | 0.88 | 1.52 | work (80%) | 0.17 | 0.22 |
| symbolic_order | 0.18 | 0% | 0.81 | 0.27 | empty seats (98%) | 0.04 | 0.04 |
| setup | 0.12 | 0% | 0.12 | 0.83 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 52.33 | 82% | 0.99 | 3.61 | barrier (95%) | 0.02 | 0.52 |
| cascade | 5.24 | 8% | 0.95 | 1.90 | announcement (58%) | 0.03 | 0.27 |
| settle | 0.24 | 0% | 0.12 | 1.69 | empty seats (100%) | 0.24 | 0.24 |
| interreduction_rest | 0.20 | 0% | 0.12 | 1.37 | empty seats (100%) | 0.20 | 0.20 |
| interreduction_sweep | 3.80 | 6% | 0.98 | 0.57 | empty seats (96%) | 0.08 | 0.08 |

**gamba-minrank_d_3_p_2_q_8_r_2-15, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.04 | 0% | 0.06 | 0.65 | empty seats (100%) | 0.04 | 0.04 |
| insert | 0.19 | 1% | 0.06 | 2.87 | empty seats (100%) | 0.19 | 0.19 |
| symbolic_rest | 0.39 | 1% | 0.06 | 5.86 | work (98%) | 0.39 | 0.39 |
| symbolic_scan | 0.97 | 3% | 0.76 | 3.70 | work (93%) | 0.23 | 0.25 |
| symbolic_order | 0.11 | 0% | 0.67 | 0.59 | empty seats (100%) | 0.04 | 0.04 |
| setup | 0.12 | 0% | 0.06 | 1.81 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 26.15 | 79% | 0.98 | 8.79 | barrier (84%) | 0.09 | 0.59 |
| cascade | 2.71 | 8% | 0.92 | 3.34 | final (59%) | 0.04 | 0.22 |
| settle | 0.26 | 1% | 0.06 | 3.91 | empty seats (100%) | 0.26 | 0.26 |
| interreduction_rest | 0.21 | 1% | 0.06 | 3.08 | empty seats (100%) | 0.21 | 0.21 |
| interreduction_sweep | 1.90 | 6% | 0.98 | 0.67 | empty seats (97%) | 0.04 | 0.04 |

**gamba-minrank_d_3_p_2_q_8_r_2-15, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.02 | 0% | 0.03 | 0.73 | empty seats (100%) | 0.02 | 0.02 |
| select | 0.04 | 0% | 0.03 | 1.36 | empty seats (100%) | 0.04 | 0.04 |
| insert | 0.19 | 1% | 0.03 | 5.93 | empty seats (100%) | 0.19 | 0.19 |
| symbolic_rest | 0.51 | 3% | 0.03 | 15.66 | work (97%) | 0.51 | 0.51 |
| symbolic_scan | 0.97 | 5% | 0.47 | 16.34 | work (98%) | 0.51 | 0.53 |
| symbolic_search | 0.03 | 0% | 0.03 | 1.01 | work (100%) | 0.03 | 0.03 |
| symbolic_order | 0.11 | 1% | 0.55 | 1.54 | empty seats (100%) | 0.05 | 0.05 |
| setup | 0.13 | 1% | 0.03 | 4.05 | empty seats (100%) | 0.13 | 0.13 |
| phase_a | 14.40 | 73% | 0.97 | 15.24 | barrier (73%) | 0.13 | 0.49 |
| cascade | 1.66 | 8% | 0.80 | 10.52 | final (68%) | 0.04 | 0.34 |
| settle | 0.31 | 2% | 0.03 | 9.57 | empty seats (100%) | 0.31 | 0.31 |
| interreduction_rest | 0.23 | 1% | 0.03 | 7.19 | empty seats (100%) | 0.23 | 0.23 |
| interreduction_sweep | 1.11 | 6% | 0.98 | 0.89 | empty seats (98%) | 0.03 | 0.03 |

**mq-dense-20-s20@gf31, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.33 | 1% | 0.12 | 2.30 | empty seats (100%) | 0.33 | 0.33 |
| insert | 5.62 | 10% | 0.12 | 39.32 | empty seats (100%) | 5.62 | 5.62 |
| symbolic_rest | 0.09 | 0% | 0.12 | 0.63 | work (94%) | 0.09 | 0.09 |
| symbolic_scan | 0.22 | 0% | 0.88 | 0.21 | work (89%) | 0.03 | 0.03 |
| setup | 0.11 | 0% | 0.12 | 0.79 | empty seats (100%) | 0.11 | 0.11 |
| phase_a | 43.12 | 75% | 1.00 | 0.04 | barrier (80%) | 0.00 | 0.01 |
| cascade | 7.69 | 13% | 0.97 | 2.11 | announcement (91%) | 0.00 | 0.30 |
| settle | 0.32 | 1% | 0.12 | 2.27 | empty seats (100%) | 0.32 | 0.32 |

**mq-dense-20-s20@gf31, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.32 | 1% | 0.06 | 4.83 | empty seats (100%) | 0.32 | 0.32 |
| insert | 5.43 | 17% | 0.06 | 81.44 | empty seats (100%) | 5.43 | 5.43 |
| symbolic_rest | 0.10 | 0% | 0.06 | 1.55 | work (97%) | 0.10 | 0.10 |
| symbolic_scan | 0.13 | 0% | 0.85 | 0.29 | work (95%) | 0.02 | 0.02 |
| setup | 0.11 | 0% | 0.06 | 1.67 | empty seats (100%) | 0.11 | 0.11 |
| phase_a | 21.41 | 67% | 1.00 | 0.19 | barrier (87%) | 0.00 | 0.01 |
| cascade | 3.88 | 12% | 0.95 | 3.27 | announcement (83%) | 0.00 | 0.22 |
| settle | 0.32 | 1% | 0.06 | 4.74 | empty seats (100%) | 0.32 | 0.32 |

**mq-dense-20-s20@gf31, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.38 | 2% | 0.03 | 11.67 | empty seats (100%) | 0.38 | 0.38 |
| insert | 5.82 | 28% | 0.03 | 180.39 | empty seats (100%) | 5.82 | 5.82 |
| symbolic_rest | 0.12 | 1% | 0.03 | 3.83 | work (95%) | 0.12 | 0.12 |
| symbolic_scan | 0.08 | 0% | 0.79 | 0.57 | work (98%) | 0.02 | 0.02 |
| setup | 0.12 | 1% | 0.03 | 3.83 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 11.81 | 56% | 1.00 | 0.39 | barrier (77%) | 0.00 | 0.01 |
| cascade | 2.34 | 11% | 0.84 | 12.04 | announcement (89%) | 0.00 | 0.39 |
| serial_pass | 0.03 | 0% | 0.03 | 0.84 | empty seats (100%) | 0.03 | 0.03 |
| settle | 0.32 | 2% | 0.03 | 10.04 | empty seats (100%) | 0.32 | 0.32 |

**mq-dense-20-s20@m31, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.36 | 1% | 0.12 | 2.54 | empty seats (100%) | 0.36 | 0.36 |
| insert | 5.93 | 21% | 0.12 | 41.50 | empty seats (100%) | 5.93 | 5.93 |
| symbolic_rest | 0.07 | 0% | 0.12 | 0.50 | work (96%) | 0.07 | 0.07 |
| symbolic_scan | 0.22 | 1% | 0.87 | 0.23 | work (92%) | 0.03 | 0.03 |
| setup | 0.56 | 2% | 0.12 | 3.89 | empty seats (100%) | 0.56 | 0.56 |
| phase_a | 18.85 | 66% | 1.00 | 0.08 | barrier (84%) | 0.00 | 0.01 |
| cascade | 2.02 | 7% | 0.93 | 1.08 | announcement (50%) | 0.01 | 0.15 |
| serial_pass | 0.05 | 0% | 0.12 | 0.32 | empty seats (100%) | 0.05 | 0.05 |
| settle | 0.42 | 1% | 0.12 | 2.91 | empty seats (100%) | 0.42 | 0.42 |

**mq-dense-20-s20@m31, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.32 | 2% | 0.06 | 4.76 | empty seats (100%) | 0.32 | 0.32 |
| insert | 5.36 | 32% | 0.06 | 80.46 | empty seats (100%) | 5.36 | 5.36 |
| symbolic_rest | 0.08 | 1% | 0.06 | 1.24 | work (96%) | 0.08 | 0.08 |
| symbolic_scan | 0.12 | 1% | 0.83 | 0.32 | work (95%) | 0.02 | 0.02 |
| symbolic_search | 0.02 | 0% | 0.06 | 0.25 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.02 | 0% | 0.43 | 0.17 | empty seats (98%) | 0.01 | 0.01 |
| setup | 0.53 | 3% | 0.06 | 7.93 | empty seats (100%) | 0.53 | 0.53 |
| phase_a | 8.66 | 52% | 1.00 | 0.18 | barrier (83%) | 0.00 | 0.01 |
| cascade | 0.97 | 6% | 0.93 | 1.15 | final (84%) | 0.01 | 0.08 |
| serial_pass | 0.04 | 0% | 0.06 | 0.63 | empty seats (100%) | 0.04 | 0.04 |
| settle | 0.41 | 3% | 0.06 | 6.22 | empty seats (100%) | 0.41 | 0.41 |

**mq-dense-20-s20@m31, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| other | 0.01 | 0% | 0.03 | 0.41 | empty seats (100%) | 0.01 | 0.01 |
| select | 0.34 | 3% | 0.03 | 10.39 | empty seats (100%) | 0.34 | 0.34 |
| insert | 5.66 | 44% | 0.03 | 175.34 | empty seats (100%) | 5.66 | 5.66 |
| symbolic_rest | 0.10 | 1% | 0.03 | 3.12 | work (95%) | 0.10 | 0.10 |
| symbolic_scan | 0.08 | 1% | 0.73 | 0.69 | work (98%) | 0.02 | 0.02 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.54 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.02 | 0% | 0.32 | 0.34 | empty seats (100%) | 0.01 | 0.01 |
| setup | 0.53 | 4% | 0.03 | 16.36 | empty seats (100%) | 0.53 | 0.53 |
| phase_a | 5.02 | 39% | 1.00 | 0.47 | barrier (75%) | 0.00 | 0.02 |
| cascade | 0.65 | 5% | 0.83 | 3.61 | final (87%) | 0.01 | 0.12 |
| serial_pass | 0.05 | 0% | 0.03 | 1.48 | empty seats (100%) | 0.05 | 0.05 |
| settle | 0.42 | 3% | 0.03 | 13.10 | empty seats (100%) | 0.42 | 0.42 |

**mq-full-13-s0@goldilocks, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| insert | 0.12 | 1% | 0.12 | 0.81 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.09 | 0% | 0.12 | 0.63 | work (96%) | 0.09 | 0.09 |
| symbolic_scan | 0.41 | 2% | 0.88 | 0.41 | work (82%) | 0.05 | 0.06 |
| symbolic_order | 0.06 | 0% | 0.71 | 0.14 | empty seats (99%) | 0.02 | 0.02 |
| setup | 0.12 | 1% | 0.12 | 0.82 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 14.73 | 79% | 0.99 | 1.42 | barrier (99%) | 0.00 | 0.20 |
| cascade | 1.75 | 9% | 0.96 | 0.54 | final (64%) | 0.02 | 0.08 |
| settle | 0.12 | 1% | 0.12 | 0.82 | empty seats (100%) | 0.12 | 0.12 |
| interreduction_rest | 0.14 | 1% | 0.12 | 0.95 | empty seats (100%) | 0.14 | 0.14 |
| interreduction_sweep | 1.09 | 6% | 0.98 | 0.21 | empty seats (95%) | 0.03 | 0.03 |

**mq-full-13-s0@goldilocks, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.01 | 0% | 0.06 | 0.16 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 1% | 0.06 | 1.73 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.12 | 1% | 0.06 | 1.82 | work (95%) | 0.12 | 0.12 |
| symbolic_scan | 0.25 | 3% | 0.80 | 0.80 | work (95%) | 0.05 | 0.05 |
| symbolic_search | 0.02 | 0% | 0.06 | 0.27 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 0% | 0.47 | 0.32 | empty seats (99%) | 0.02 | 0.02 |
| setup | 0.11 | 1% | 0.06 | 1.61 | empty seats (100%) | 0.11 | 0.11 |
| phase_a | 7.27 | 75% | 0.98 | 2.75 | barrier (90%) | 0.02 | 0.18 |
| cascade | 0.92 | 10% | 0.89 | 1.63 | final (68%) | 0.01 | 0.11 |
| settle | 0.11 | 1% | 0.06 | 1.65 | empty seats (100%) | 0.11 | 0.11 |
| interreduction_rest | 0.13 | 1% | 0.06 | 1.98 | empty seats (100%) | 0.13 | 0.13 |
| interreduction_sweep | 0.54 | 6% | 0.97 | 0.29 | empty seats (98%) | 0.02 | 0.02 |

**mq-full-13-s0@goldilocks, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.01 | 0% | 0.03 | 0.34 | empty seats (100%) | 0.01 | 0.01 |
| insert | 0.12 | 2% | 0.03 | 3.61 | empty seats (100%) | 0.12 | 0.12 |
| symbolic_rest | 0.17 | 3% | 0.03 | 5.16 | work (93%) | 0.17 | 0.17 |
| symbolic_scan | 0.28 | 4% | 0.62 | 3.37 | work (98%) | 0.11 | 0.11 |
| symbolic_merge | 0.01 | 0% | 0.03 | 0.43 | work (100%) | 0.01 | 0.01 |
| symbolic_fix | 0.01 | 0% | 0.06 | 0.28 | work (98%) | 0.01 | 0.01 |
| symbolic_search | 0.02 | 0% | 0.03 | 0.58 | work (100%) | 0.02 | 0.02 |
| symbolic_order | 0.04 | 1% | 0.32 | 0.93 | empty seats (100%) | 0.03 | 0.03 |
| setup | 0.12 | 2% | 0.03 | 3.61 | empty seats (100%) | 0.12 | 0.12 |
| phase_a | 4.32 | 68% | 0.95 | 6.76 | barrier (81%) | 0.04 | 0.22 |
| cascade | 0.65 | 10% | 0.74 | 5.38 | final (80%) | 0.02 | 0.17 |
| settle | 0.10 | 2% | 0.03 | 3.25 | empty seats (100%) | 0.10 | 0.10 |
| interreduction_rest | 0.14 | 2% | 0.03 | 4.40 | empty seats (100%) | 0.14 | 0.14 |
| interreduction_sweep | 0.33 | 5% | 0.96 | 0.43 | empty seats (97%) | 0.01 | 0.01 |

**mq-full-14-s0@babybear, 8 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| insert | 0.46 | 1% | 0.12 | 3.25 | empty seats (100%) | 0.46 | 0.46 |
| symbolic_rest | 0.27 | 0% | 0.12 | 1.91 | work (98%) | 0.27 | 0.27 |
| symbolic_scan | 1.69 | 3% | 0.86 | 1.85 | work (85%) | 0.23 | 0.26 |
| symbolic_order | 0.20 | 0% | 0.83 | 0.28 | empty seats (99%) | 0.04 | 0.04 |
| setup | 2.94 | 5% | 0.12 | 20.57 | empty seats (100%) | 2.94 | 2.94 |
| phase_a | 39.79 | 70% | 0.99 | 1.76 | barrier (99%) | 0.00 | 0.25 |
| cascade | 3.88 | 7% | 0.89 | 3.47 | final (82%) | 0.02 | 0.50 |
| settle | 0.52 | 1% | 0.12 | 3.62 | empty seats (100%) | 0.52 | 0.52 |
| interreduction_rest | 0.29 | 1% | 0.12 | 2.00 | empty seats (100%) | 0.29 | 0.29 |
| interreduction_sweep | 6.59 | 12% | 0.99 | 0.62 | empty seats (95%) | 0.08 | 0.09 |

**mq-full-14-s0@babybear, 16 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.03 | 0% | 0.06 | 0.46 | empty seats (100%) | 0.03 | 0.03 |
| insert | 0.46 | 2% | 0.06 | 6.94 | empty seats (100%) | 0.46 | 0.46 |
| symbolic_rest | 0.41 | 1% | 0.06 | 6.21 | work (98%) | 0.41 | 0.41 |
| symbolic_scan | 0.97 | 3% | 0.77 | 3.56 | work (94%) | 0.22 | 0.24 |
| symbolic_search | 0.04 | 0% | 0.06 | 0.62 | work (100%) | 0.04 | 0.04 |
| symbolic_order | 0.12 | 0% | 0.67 | 0.63 | empty seats (99%) | 0.04 | 0.04 |
| setup | 2.68 | 9% | 0.06 | 40.21 | empty seats (100%) | 2.68 | 2.68 |
| phase_a | 17.35 | 61% | 0.99 | 2.87 | barrier (79%) | 0.04 | 0.19 |
| cascade | 2.11 | 7% | 0.78 | 7.61 | final (89%) | 0.02 | 0.51 |
| settle | 0.49 | 2% | 0.06 | 7.36 | empty seats (100%) | 0.49 | 0.49 |
| interreduction_rest | 0.27 | 1% | 0.06 | 4.02 | empty seats (100%) | 0.27 | 0.27 |
| interreduction_sweep | 3.29 | 12% | 0.98 | 1.20 | empty seats (94%) | 0.08 | 0.08 |

**mq-full-14-s0@babybear, 32 workers**

| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |
|---|--:|--:|--:|--:|---|--:|--:|
| select | 0.03 | 0% | 0.03 | 0.99 | empty seats (100%) | 0.03 | 0.03 |
| insert | 0.54 | 3% | 0.03 | 16.73 | empty seats (100%) | 0.54 | 0.54 |
| symbolic_rest | 0.53 | 3% | 0.03 | 16.48 | work (97%) | 0.53 | 0.53 |
| symbolic_scan | 0.91 | 5% | 0.52 | 13.93 | work (97%) | 0.44 | 0.45 |
| symbolic_merge | 0.02 | 0% | 0.03 | 0.75 | work (100%) | 0.02 | 0.02 |
| symbolic_search | 0.04 | 0% | 0.03 | 1.37 | work (100%) | 0.04 | 0.04 |
| symbolic_order | 0.11 | 1% | 0.53 | 1.62 | empty seats (100%) | 0.05 | 0.05 |
| setup | 2.46 | 13% | 0.03 | 76.24 | empty seats (100%) | 2.46 | 2.46 |
| phase_a | 10.49 | 53% | 0.97 | 11.54 | barrier (67%) | 0.12 | 0.37 |
| cascade | 1.78 | 9% | 0.58 | 23.70 | final (86%) | 0.02 | 0.76 |
| settle | 0.49 | 2% | 0.03 | 15.21 | empty seats (100%) | 0.49 | 0.49 |
| interreduction_rest | 0.30 | 2% | 0.03 | 9.31 | empty seats (100%) | 0.30 | 0.30 |
| interreduction_sweep | 1.89 | 10% | 0.96 | 2.36 | empty seats (97%) | 0.07 | 0.08 |

## 4. The two largest terms

Seconds and share of the call, by one-thread seconds and by idle-seat seconds. A term
is a stage clock: `select` and `insert` are `bookkeeping`, the `symbolic_*` stages are
`symbolic`, and the two interreduction stages are `interreduction`.

| Row | Workers | All one-thread | First | Second | All idle-seat | First | Second |
|---|--:|--:|---|---|--:|---|---|
| bilinear-4x12-s1@babybear | 8 | 64% | serial_pass 13.87 (34%) | bookkeeping 9.94 (24%) | 67% | serial_pass 13.87 (34%) | bookkeeping 9.94 (24%) |
| bilinear-4x12-s1@babybear | 16 | 75% | serial_pass 11.59 (38%) | bookkeeping 9.00 (29%) | 79% | serial_pass 11.59 (38%) | bookkeeping 9.00 (29%) |
| bilinear-4x12-s1@babybear | 32 | 82% | serial_pass 12.57 (42%) | bookkeeping 9.41 (31%) | 86% | serial_pass 12.57 (42%) | bookkeeping 9.41 (31%) |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 2% | symbolic 0.47 (1%) | interreduction 0.27 (0%) | 3% | symbolic 0.52 (1%) | phase_a 0.52 (1%) |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | 5% | symbolic 0.71 (2%) | settle 0.26 (1%) | 7% | symbolic 0.73 (2%) | phase_a 0.59 (2%) |
| gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 11% | symbolic 1.13 (6%) | settle 0.31 (2%) | 15% | symbolic 1.14 (6%) | phase_a 0.49 (2%) |
| mq-dense-20-s20@gf31 | 8 | 11% | bookkeeping 5.95 (10%) | settle 0.32 (1%) | 12% | bookkeeping 5.95 (10%) | settle 0.32 (1%) |
| mq-dense-20-s20@gf31 | 16 | 20% | bookkeeping 5.75 (18%) | settle 0.32 (1%) | 21% | bookkeeping 5.75 (18%) | settle 0.32 (1%) |
| mq-dense-20-s20@gf31 | 32 | 33% | bookkeeping 6.20 (29%) | settle 0.32 (2%) | 34% | bookkeeping 6.20 (29%) | cascade 0.39 (2%) |
| mq-dense-20-s20@m31 | 8 | 26% | bookkeeping 6.29 (22%) | setup 0.56 (2%) | 27% | bookkeeping 6.29 (22%) | setup 0.56 (2%) |
| mq-dense-20-s20@m31 | 16 | 41% | bookkeeping 5.68 (34%) | setup 0.53 (3%) | 42% | bookkeeping 5.68 (34%) | setup 0.53 (3%) |
| mq-dense-20-s20@m31 | 32 | 56% | bookkeeping 5.99 (46%) | setup 0.53 (4%) | 57% | bookkeeping 5.99 (46%) | setup 0.53 (4%) |
| mq-full-13-s0@goldilocks | 8 | 4% | symbolic 0.18 (1%) | interreduction 0.16 (1%) | 5% | phase_a 0.20 (1%) | symbolic 0.19 (1%) |
| mq-full-13-s0@goldilocks | 16 | 8% | symbolic 0.22 (2%) | interreduction 0.15 (2%) | 11% | symbolic 0.23 (2%) | phase_a 0.18 (2%) |
| mq-full-13-s0@goldilocks | 32 | 14% | symbolic 0.34 (5%) | interreduction 0.16 (2%) | 20% | symbolic 0.35 (5%) | phase_a 0.22 (3%) |
| mq-full-14-s0@babybear | 8 | 9% | setup 2.94 (5%) | symbolic 0.59 (1%) | 10% | setup 2.94 (5%) | symbolic 0.63 (1%) |
| mq-full-14-s0@babybear | 16 | 17% | setup 2.68 (9%) | symbolic 0.74 (3%) | 19% | setup 2.68 (9%) | symbolic 0.76 (3%) |
| mq-full-14-s0@babybear | 32 | 26% | setup 2.46 (13%) | symbolic 1.10 (6%) | 31% | setup 2.46 (13%) | symbolic 1.12 (6%) |

Terms whose one-thread seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-4x12-s1@babybear, mq-dense-20-s20@gf31, mq-dense-20-s20@m31
- `serial_pass`: bilinear-4x12-s1@babybear

Terms whose idle-seat seconds are at least 20% of a 32-worker call, and the rows they hold it on:

- `bookkeeping`: bilinear-4x12-s1@babybear, mq-dense-20-s20@gf31, mq-dense-20-s20@m31
- `serial_pass`: bilinear-4x12-s1@babybear
