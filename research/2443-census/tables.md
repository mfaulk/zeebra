## Calls

| Row | Workers | Arm | Attempts (clean) | Call (s), median | CPU (s) | Peak RSS (GiB) | Digests | Cascade wall (s) | Computing |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| babybear/bilinear-4x12-s8014 | 8 | `bb-base` | 4 (2) | 17.40 | 112.31 | 1.19 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 8 | `bb-census` | 4 (2) | 17.46 | 112.67 | 1.19 | `cb899664f389` | 4.58 | 2.50 |
| babybear/bilinear-4x12-s8014 | 8 | `bb-idle` | 4 (2) | 17.58 | 113.41 | 1.19 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 8 | `bb-plain` | 4 (3) | 17.52 | 112.93 | 1.19 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 8 | `bb-sleep` | 4 (2) | 17.96 | 89.12 | 1.19 | `cb899664f389` | 5.07 | 2.32 |
| babybear/bilinear-4x12-s8014 | 32 | `bb-base` | 4 (3) | 11.67 | 236.87 | 1.27 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 32 | `bb-census` | 4 (3) | 11.76 | 237.83 | 1.26 | `cb899664f389` | 4.68 | 2.87 |
| babybear/bilinear-4x12-s8014 | 32 | `bb-idle` | 4 (3) | 11.77 | 236.73 | 1.28 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 32 | `bb-plain` | 4 (3) | 11.72 | 238.76 | 1.28 | `cb899664f389` | – | – |
| babybear/bilinear-4x12-s8014 | 32 | `bb-sleep` | 4 (3) | 12.06 | 116.80 | 1.28 | `cb899664f389` | 5.10 | 2.83 |
| babybear/bilinear-8x8-s1 | 32 | `b8-census` | 1 (1) | 817.15 | 23,509.98 | 27.47 | `b7363eeebc66` | 524.38 | 3.09 |
| babybear/bilinear-8x8-s1 | 32 | `b8-plain` | 1 (1) | 817.31 | 23,563.35 | 27.77 | `b7363eeebc66` | – | – |
| babybear/bilinear-8x8-s1 | 32 | `b8-sleep` | 1 (1) | 817.11 | 9,108.19 | 27.54 | `b7363eeebc66` | 524.77 | 3.15 |
| goldilocks/bilinear-4x12-s1 | 8 | `gl-census` | 4 (3) | 49.13 | 369.68 | 1.33 | `13922870c9db` | 12.16 | 2.66 |
| goldilocks/bilinear-4x12-s1 | 8 | `gl-plain` | 4 (4) | 49.13 | 369.66 | 1.33 | `13922870c9db` | – | – |
| goldilocks/bilinear-4x12-s1 | 32 | `gl-census` | 4 (3) | 24.10 | 641.65 | 1.39 | `13922870c9db` | 11.56 | 3.00 |
| goldilocks/bilinear-4x12-s1 | 32 | `gl-plain` | 4 (3) | 24.10 | 643.57 | 1.40 | `13922870c9db` | – | – |
| goldilocks/bilinear-8x8-s1 | 32 | `g8-census` | 1 (1) | 2,671.54 | 82,587.20 | 31.91 | `91fbdf8d176d` | 1,846.37 | 3.17 |

## Paired call ratios

| Row | Workers | Ratio | Pairs | Median | Range |
|---|--:|---|--:|--:|---|
| babybear/bilinear-4x12-s8014 | 8 | `census` ÷ `plain` | 2 | 0.997 | [0.997, 0.998] |
| babybear/bilinear-4x12-s8014 | 8 | `idle` ÷ `plain` | 2 | 1.004 | [1.000, 1.009] |
| babybear/bilinear-4x12-s8014 | 8 | `plain` ÷ `base` | 2 | 1.006 | [1.005, 1.007] |
| babybear/bilinear-4x12-s8014 | 8 | `sleep` ÷ `census` | 2 | 1.028 | [1.027, 1.029] |
| babybear/bilinear-4x12-s8014 | 8 | `sleep` ÷ `plain` | 2 | 1.026 | [1.024, 1.027] |
| babybear/bilinear-4x12-s8014 | 32 | `census` ÷ `plain` | 3 | 1.004 | [0.997, 1.008] |
| babybear/bilinear-4x12-s8014 | 32 | `idle` ÷ `plain` | 3 | 1.004 | [1.001, 1.007] |
| babybear/bilinear-4x12-s8014 | 32 | `plain` ÷ `base` | 3 | 1.005 | [1.004, 1.005] |
| babybear/bilinear-4x12-s8014 | 32 | `sleep` ÷ `census` | 3 | 1.030 | [1.022, 1.031] |
| babybear/bilinear-4x12-s8014 | 32 | `sleep` ÷ `plain` | 3 | 1.028 | [1.026, 1.039] |
| babybear/bilinear-8x8-s1 | 32 | `census` ÷ `plain` | 1 | 1.000 | [1.000, 1.000] |
| babybear/bilinear-8x8-s1 | 32 | `sleep` ÷ `census` | 1 | 1.000 | [1.000, 1.000] |
| babybear/bilinear-8x8-s1 | 32 | `sleep` ÷ `plain` | 1 | 1.000 | [1.000, 1.000] |
| goldilocks/bilinear-4x12-s1 | 8 | `census` ÷ `plain` | 3 | 1.000 | [1.000, 1.000] |
| goldilocks/bilinear-4x12-s1 | 32 | `census` ÷ `plain` | 2 | 1.000 | [0.999, 1.002] |

### babybear/bilinear-4x12-s8014, 8 workers, `bb-idle`, repetition 0 (flagged: rest load 7.83 >= 4; rest load 7.83 >= 4; excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.81 | 38.3% | 54.20 | 7.96 | 0.00 | 0.01 |
| cascade | 4.65 | 26.2% | 11.65 | 2.51 | 25.48 | 0.01 |
| insert | 2.08 | 11.7% | 11.28 | 5.42 | 0.00 | 0.76 |
| select | 1.04 | 5.9% | 1.04 | 1.00 | 0.00 | 1.04 |
| setup | 0.91 | 5.1% | 0.91 | 1.00 | 0.00 | 0.91 |
| interreduction_sweep | 0.77 | 4.4% | 6.01 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.7% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.37 | 2.1% | 2.65 | 7.25 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.15 | 0.8% | 0.41 | 2.82 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.76 s, busy 89.18 thread-s, spinning 25.52 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 0 (flagged: bench foreign busy 12.4%; bench foreign busy 12.4%; excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30))

- Call 19.27 s, CPU 111.89 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.13 s (26.6% of the call), 174,678 events, tally 0.01 s.
- **Computing: 2.46 of 8 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 7.96.
- Bound: 1.58 s of cascade wall if the same compute seconds ran on every worker, **3.25×** on the cascade and 1.23× on the call.
- Before a claim's first wait: 7.96 thread-s of compute, **63.1% of all compute**; 17,467 claims, 73.2% never waited, and the first wait was for the frontier in 1,597 and for an earlier row in 3,088.
- Waits: spinning 0.06 thread-s, yielding 28.29 thread-s (69.1% of the pass); 99.1% of the wall had a row no worker held, and 99.5% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.13 | 0.3% |
| compute | 12.61 | 30.8% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 10.23 | 25.0% |
| final_spin | 0.05 | 0.1% |
| final_yield | 17.93 | 43.7% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.1% | 96.2% |
| 1 | 2.73 | 53.3% | 98.4% |
| 2 | 0.75 | 14.6% | 99.7% |
| 3 | 0.37 | 7.2% | 99.9% |
| 4 | 0.32 | 6.3% | 99.9% |
| 5 | 0.42 | 8.2% | 100.0% |
| 6 | 0.11 | 2.2% | 100.0% |
| 7 | 0.11 | 2.2% | 100.0% |
| 8 | 0.30 | 5.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.08 | 2.61 | 3.07× | 0.31 | 0.12 | 0.00 | 455, 1,609 | 99.4% | 59.3% |
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 3.48 | 2.42 | 3.31× | 8.44 | 10.97 | 0.00 | 4,628, 11,981 | 100.0% | 62.4% |
| 5 | 10,323 | 21,314 | 45 | 5.18 | 0.12 | 3.06 | 2.62× | 0.08 | 0.51 | 0.00 | 1,341, 2,752 | 99.3% | 73.5% |
| 6 | 1,507 | 38,443 | 65 | 0.47 | 0.41 | 2.27 | 3.53× | 0.12 | 2.24 | 0.01 | 1,356, 2,727 | 99.5% | 60.5% |
| 7 | 1,086 | 102,223 | 100 | 0.40 | 0.17 | 3.37 | 2.37× | 0.08 | 0.67 | 0.01 | 1,222, 2,399 | 98.6% | 79.1% |
| 8 | 845 | 109,072 | 72 | 0.29 | 0.17 | 2.05 | 3.90× | 0.04 | 0.94 | 0.02 | 446, 2,385 | 96.3% | 48.5% |
| 9 | 739 | 67,518 | 97 | 0.22 | 0.34 | 2.40 | 3.34× | 1.02 | 0.84 | 0.05 | 894, 1,862 | 94.2% | 63.7% |
| 10 | 423 | 60,687 | 126 | 0.19 | 0.12 | 3.18 | 2.51× | 0.06 | 0.52 | 0.01 | 326, 1,593 | 97.3% | 71.4% |
| 11 | 459 | 38,584 | 105 | 0.15 | 0.15 | 2.06 | 3.88× | 0.04 | 0.82 | 0.01 | 336, 1,526 | 98.3% | 58.1% |
| 12 | 326 | 37,958 | 81 | 0.08 | 0.07 | 3.15 | 2.54× | 0.02 | 0.33 | 0.01 | 246, 1,192 | 96.8% | 60.3% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.46, median 1.55, most 1.82.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 0 (flagged: bench foreign busy 12.4%; bench foreign busy 12.4%; excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 7.47 | 38.8% | 59.38 | 7.94 | 0.00 | 0.01 |
| cascade | 5.13 | 26.6% | 12.62 | 2.46 | 28.35 | 0.01 |
| insert | 2.28 | 11.8% | 12.59 | 5.53 | 0.00 | 0.79 |
| select | 1.03 | 5.4% | 1.03 | 1.00 | 0.00 | 1.03 |
| interreduction_sweep | 0.88 | 4.6% | 6.86 | 7.76 | 0.00 | 0.03 |
| setup | 0.88 | 4.6% | 0.88 | 1.00 | 0.00 | 0.88 |
| serial_pass | 0.49 | 2.5% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_scan | 0.43 | 2.2% | 2.62 | 6.07 | 0.04 | 0.11 |
| symbolic_search | 0.26 | 1.4% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.8% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.15 | 0.8% | 0.39 | 2.71 | 0.00 | 0.11 |

8 workers; wall 19.27 s, busy 97.40 thread-s, spinning 28.41 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 0 (flagged: bench foreign busy 12.4%; bench foreign busy 12.4%; excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30))

- Call 19.55 s, CPU 89.62 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.20 s (26.6% of the call), 150,696 events, tally 0.00 s.
- **Computing: 2.36 of 8 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 7.96.
- Bound: 1.54 s of cascade wall if the same compute seconds ran on every worker, **3.38×** on the cascade and 1.23× on the call.
- Before a claim's first wait: 7.53 thread-s of compute, **61.2% of all compute**; 17,467 claims, 73.1% never waited, and the first wait was for the frontier in 2,207 and for an earlier row in 2,483.
- Waits: spinning 0.06 thread-s, yielding 29.21 thread-s (70.3% of the pass); 98.9% of the wall had a row no worker held, and 99.3% of the waits inside a claim and 0.5% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.17 | 0.4% |
| compute | 12.31 | 29.6% |
| announcement_spin | 0.03 | 0.1% |
| announcement_yield | 10.17 | 24.4% |
| final_spin | 0.03 | 0.1% |
| final_yield | 18.88 | 45.4% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.04 | 0.8% | 84.4% |
| 1 | 3.00 | 57.7% | 98.4% |
| 2 | 0.71 | 13.6% | 99.7% |
| 3 | 0.41 | 7.8% | 99.9% |
| 4 | 0.23 | 4.4% | 99.9% |
| 5 | 0.12 | 2.4% | 99.9% |
| 6 | 0.13 | 2.6% | 100.0% |
| 7 | 0.18 | 3.5% | 100.0% |
| 8 | 0.38 | 7.3% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.08 | 2.61 | 3.07× | 0.31 | 0.13 | 0.00 | 392, 543 | 99.0% | 58.9% |
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 3.38 | 2.37 | 3.38× | 7.82 | 11.21 | 0.00 | 4,336, 8,470 | 100.0% | 59.9% |
| 5 | 10,323 | 21,314 | 45 | 5.34 | 0.15 | 2.43 | 3.29× | 0.21 | 0.64 | 0.00 | 1,629, 2,484 | 99.1% | 71.7% |
| 6 | 1,507 | 38,443 | 65 | 0.49 | 0.43 | 2.12 | 3.78× | 0.20 | 2.33 | 0.01 | 1,583, 2,630 | 99.4% | 59.7% |
| 7 | 1,086 | 102,223 | 100 | 0.39 | 0.19 | 2.92 | 2.74× | 0.17 | 0.77 | 0.01 | 1,304, 2,181 | 98.4% | 77.7% |
| 8 | 845 | 109,072 | 72 | 0.29 | 0.18 | 1.94 | 4.13× | 0.05 | 1.00 | 0.02 | 445, 909 | 96.0% | 46.1% |
| 9 | 739 | 67,518 | 97 | 0.23 | 0.38 | 2.28 | 3.51× | 1.18 | 0.93 | 0.06 | 960, 1,493 | 93.9% | 63.0% |
| 10 | 423 | 60,687 | 126 | 0.19 | 0.13 | 3.02 | 2.65× | 0.06 | 0.60 | 0.01 | 287, 637 | 96.9% | 71.0% |
| 11 | 459 | 38,584 | 105 | 0.15 | 0.16 | 1.96 | 4.08× | 0.07 | 0.92 | 0.01 | 332, 732 | 98.3% | 56.7% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.08 | 3.02 | 2.65× | 0.04 | 0.36 | 0.01 | 218, 455 | 96.5% | 62.5% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.52, median 1.53, most 1.58.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 0 (flagged: bench foreign busy 12.4%; bench foreign busy 12.4%; excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 7.65 | 39.2% | 60.82 | 7.95 | 0.00 | 0.01 |
| cascade | 5.21 | 26.6% | 12.31 | 2.36 | 29.27 | 0.01 |
| insert | 2.28 | 11.7% | 12.66 | 5.55 | 0.00 | 0.79 |
| select | 1.02 | 5.2% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.90 | 4.6% | 0.90 | 1.00 | 0.00 | 0.90 |
| interreduction_sweep | 0.88 | 4.5% | 6.88 | 7.77 | 0.00 | 0.03 |
| serial_pass | 0.48 | 2.5% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.44 | 2.2% | 2.65 | 6.06 | 0.04 | 0.12 |
| symbolic_search | 0.27 | 1.4% | 0.27 | 1.00 | 0.00 | 0.27 |
| symbolic_rest | 0.16 | 0.8% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.15 | 0.7% | 0.40 | 2.74 | 0.00 | 0.11 |

8 workers; wall 19.55 s, busy 98.66 thread-s, spinning 29.33 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-idle`, repetition 0 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.70 | 39.8% | 13.56 | 2.88 | 136.46 | 0.02 |
| phase_a | 2.35 | 19.9% | 73.03 | 31.07 | 0.00 | 0.01 |
| insert | 1.32 | 11.2% | 13.96 | 10.56 | 0.00 | 0.91 |
| select | 1.03 | 8.7% | 1.03 | 1.00 | 0.00 | 1.03 |
| setup | 0.74 | 6.2% | 0.74 | 1.00 | 0.00 | 0.74 |
| serial_pass | 0.48 | 4.1% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_rest | 0.27 | 2.3% | 0.26 | 0.98 | 0.00 | 0.27 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| interreduction_sweep | 0.21 | 1.8% | 6.27 | 30.10 | 0.00 | 0.01 |
| symbolic_scan | 0.18 | 1.5% | 3.59 | 19.73 | 0.05 | 0.07 |
| symbolic_order | 0.13 | 1.1% | 0.48 | 3.79 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| other | 0.04 | 0.3% | 0.04 | 1.00 | 0.00 | 0.04 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| symbolic_fix | 0.03 | 0.3% | 0.07 | 2.45 | 0.01 | 0.03 |

32 workers; wall 11.82 s, busy 113.85 thread-s, spinning 136.53 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30))

- Call 12.01 s, CPU 236.88 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.80 s (40.0% of the call), 591,891 events, tally 0.02 s.
- **Computing: 2.88 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.25.
- Bound: 0.43 s of cascade wall if the same compute seconds ran on every worker, **11.12×** on the cascade and 1.57× on the call.
- Before a claim's first wait: 7.01 thread-s of compute, **50.7% of all compute**; 18,340 claims, 68.4% never waited, and the first wait was for the frontier in 2,050 and for an earlier row in 3,747.
- Waits: spinning 0.45 thread-s, yielding 138.94 thread-s (90.8% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.19 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 3.12 | 2.0% |
| compute | 13.81 | 9.0% |
| announcement_spin | 0.11 | 0.1% |
| announcement_yield | 55.50 | 36.2% |
| final_spin | 0.30 | 0.2% |
| final_yield | 80.33 | 52.3% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.02 | 0.4% | 94.2% |
| 1 | 2.97 | 61.8% | 92.9% |
| 2 | 0.66 | 13.7% | 98.7% |
| 3 | 0.37 | 7.6% | 99.3% |
| 4 | 0.19 | 4.0% | 99.4% |
| 5 | 0.08 | 1.6% | 97.8% |
| 6 | 0.08 | 1.7% | 98.6% |
| 7 | 0.06 | 1.3% | 99.5% |
| 8 | 0.03 | 0.7% | 98.6% |
| 9 | 0.04 | 0.9% | 89.1% |
| 10 | 0.03 | 0.6% | 99.3% |
| 11 | 0.02 | 0.3% | 98.9% |
| 12 | 0.02 | 0.4% | 99.6% |
| 13 | 0.03 | 0.6% | 99.6% |
| 14 | 0.03 | 0.7% | 99.8% |
| 15 | 0.02 | 0.5% | 99.2% |
| 16 | 0.02 | 0.3% | 99.8% |
| 17 | 0.01 | 0.2% | 99.2% |
| 18 | 0.01 | 0.2% | 99.6% |
| 19 | 0.01 | 0.1% | 99.6% |
| 20 | 0.01 | 0.1% | 99.5% |
| 21 | 0.00 | 0.1% | 99.4% |
| 22 | 0.01 | 0.1% | 99.7% |
| 23 | 0.01 | 0.1% | 99.8% |
| 24 | 0.01 | 0.1% | 99.7% |
| 25 | 0.00 | 0.1% | 99.8% |
| 26 | 0.01 | 0.1% | 99.8% |
| 27 | 0.01 | 0.2% | 99.9% |
| 28 | 0.01 | 0.2% | 100.0% |
| 29 | 0.00 | 0.0% | 100.0% |
| 30 | 0.01 | 0.2% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.04 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 3.14 | 10.18× | 1.57 | 0.47 | 0.22 | 1,510, 6,517 | 77.7% | 47.6% |
| 4 | 3,215 | 18,832 | 1,249 | 0.12 | 3.19 | 2.65 | 12.08× | 45.38 | 47.85 | 0.41 | 21,315, 53,167 | 99.2% | 53.1% |
| 5 | 10,323 | 21,314 | 45 | 1.48 | 0.11 | 4.53 | 7.06× | 0.37 | 2.50 | 0.06 | 6,853, 13,263 | 96.1% | 66.6% |
| 6 | 1,507 | 38,443 | 65 | 0.14 | 0.38 | 2.70 | 11.84× | 0.47 | 10.53 | 0.13 | 6,891, 13,691 | 97.6% | 48.4% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.14 | 4.59 | 6.97× | 0.33 | 3.01 | 0.36 | 5,702, 11,629 | 64.5% | 69.0% |
| 8 | 845 | 109,072 | 72 | 0.09 | 0.17 | 2.43 | 13.16× | 0.28 | 4.30 | 0.32 | 2,087, 8,901 | 90.9% | 20.6% |
| 9 | 739 | 67,518 | 97 | 0.08 | 0.32 | 2.97 | 10.78× | 5.77 | 2.10 | 1.22 | 4,377, 8,227 | 73.2% | 54.4% |
| 10 | 423 | 60,687 | 126 | 0.18 | 0.15 | 4.70 | 6.81× | 0.36 | 3.77 | 0.08 | 4,012, 7,570 | 96.3% | 47.8% |
| 11 | 459 | 38,584 | 105 | 0.05 | 0.14 | 2.43 | 13.16× | 0.54 | 3.50 | 0.14 | 1,258, 4,748 | 95.2% | 33.1% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.10 | 4.41 | 7.26× | 0.27 | 2.54 | 0.06 | 2,827, 5,845 | 96.4% | 14.8% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.38, median 0.43, most 0.48.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.81 | 40.0% | 13.92 | 2.89 | 139.38 | 0.02 |
| phase_a | 2.37 | 19.8% | 73.40 | 30.91 | 0.01 | 0.02 |
| insert | 1.32 | 11.0% | 13.88 | 10.51 | 0.00 | 0.91 |
| select | 1.05 | 8.7% | 1.05 | 1.00 | 0.00 | 1.05 |
| setup | 0.74 | 6.1% | 0.74 | 1.00 | 0.00 | 0.74 |
| serial_pass | 0.51 | 4.2% | 0.51 | 1.00 | 0.00 | 0.51 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.26 | 2.2% | 0.25 | 0.98 | 0.00 | 0.26 |
| symbolic_scan | 0.22 | 1.8% | 3.90 | 18.06 | 0.06 | 0.10 |
| interreduction_sweep | 0.21 | 1.7% | 6.35 | 30.23 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.49 | 3.77 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| symbolic_fix | 0.03 | 0.3% | 0.08 | 2.48 | 0.01 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 12.01 s, busy 114.93 thread-s, spinning 139.47 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 0 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30))

- Call 12.43 s, CPU 118.73 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.22 s (42.0% of the call), 519,389 events, tally 0.02 s.
- **Computing: 2.64 of 32 workers on average** (median 1, 90% of the wall at or under 5); inside a claim 31.24.
- Bound: 0.43 s of cascade wall if the same compute seconds ran on every worker, **12.10×** on the cascade and 1.63× on the call.
- Before a claim's first wait: 6.95 thread-s of compute, **50.3% of all compute**; 18,344 claims, 68.3% never waited, and the first wait was for the frontier in 3,033 and for an earlier row in 2,787.
- Waits: spinning 0.33 thread-s, yielding 152.52 thread-s (91.6% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.2% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.19 | 0.1% |
| taking | 0.09 | 0.1% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 3.51 | 2.1% |
| compute | 13.81 | 8.3% |
| announcement_spin | 0.15 | 0.1% |
| announcement_yield | 61.98 | 37.1% |
| final_spin | 0.18 | 0.1% |
| final_yield | 87.03 | 52.1% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.05 | 0.9% | 60.5% |
| 1 | 3.28 | 62.8% | 93.5% |
| 2 | 0.66 | 12.7% | 98.4% |
| 3 | 0.44 | 8.4% | 98.9% |
| 4 | 0.19 | 3.6% | 99.3% |
| 5 | 0.11 | 2.1% | 99.2% |
| 6 | 0.08 | 1.5% | 99.7% |
| 7 | 0.07 | 1.3% | 99.8% |
| 8 | 0.03 | 0.6% | 99.1% |
| 9 | 0.04 | 0.7% | 87.9% |
| 10 | 0.03 | 0.6% | 97.9% |
| 11 | 0.04 | 0.8% | 99.8% |
| 12 | 0.03 | 0.7% | 99.6% |
| 13 | 0.03 | 0.6% | 99.5% |
| 14 | 0.02 | 0.5% | 99.2% |
| 15 | 0.01 | 0.2% | 98.5% |
| 16 | 0.01 | 0.1% | 99.9% |
| 17 | 0.01 | 0.2% | 99.9% |
| 18 | 0.01 | 0.1% | 99.9% |
| 19 | 0.01 | 0.1% | 99.9% |
| 20 | 0.01 | 0.1% | 99.7% |
| 21 | 0.00 | 0.0% | 99.9% |
| 22 | 0.00 | 0.1% | 100.0% |
| 23 | 0.01 | 0.1% | 100.0% |
| 24 | 0.01 | 0.1% | 99.9% |
| 25 | 0.00 | 0.1% | 100.0% |
| 26 | 0.00 | 0.0% | 99.9% |
| 27 | 0.00 | 0.1% | 100.0% |
| 28 | 0.00 | 0.1% | 100.0% |
| 29 | 0.01 | 0.2% | 100.0% |
| 30 | 0.01 | 0.2% | 100.0% |
| 31 | 0.00 | 0.0% | 100.0% |
| 32 | 0.04 | 0.7% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.09 | 2.54 | 12.58× | 1.97 | 0.55 | 0.21 | 1,346, 2,189 | 81.4% | 47.0% |
| 4 | 3,215 | 18,832 | 1,249 | 0.12 | 3.41 | 2.49 | 12.86× | 48.63 | 51.59 | 0.42 | 20,057, 39,412 | 99.2% | 52.8% |
| 5 | 10,323 | 21,314 | 45 | 1.51 | 0.14 | 3.50 | 9.15× | 0.97 | 2.85 | 0.08 | 7,251, 10,660 | 96.0% | 67.5% |
| 6 | 1,507 | 38,443 | 65 | 0.14 | 0.42 | 2.56 | 12.52× | 0.87 | 11.26 | 0.16 | 7,505, 11,562 | 97.4% | 46.3% |
| 7 | 1,086 | 102,223 | 100 | 0.12 | 0.16 | 3.85 | 8.31× | 0.88 | 3.33 | 0.40 | 6,126, 9,450 | 68.8% | 69.3% |
| 8 | 845 | 109,072 | 72 | 0.09 | 0.18 | 2.18 | 14.66× | 0.38 | 4.73 | 0.32 | 1,719, 3,639 | 91.4% | 21.5% |
| 9 | 739 | 67,518 | 97 | 0.08 | 0.33 | 2.72 | 11.75× | 5.97 | 2.23 | 1.30 | 4,164, 7,255 | 72.7% | 51.8% |
| 10 | 423 | 60,687 | 126 | 0.17 | 0.17 | 4.18 | 7.65× | 0.75 | 3.98 | 0.12 | 4,286, 5,672 | 95.5% | 49.3% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.16 | 2.11 | 15.20× | 0.67 | 3.83 | 0.19 | 1,214, 2,564 | 93.7% | 30.4% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.12 | 3.85 | 8.32× | 0.44 | 2.79 | 0.09 | 3,333, 4,471 | 95.1% | 15.2% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.37, median 0.43, most 0.49.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 0 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T00:50:23 to 2026-12-27T00:58:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 5.23 | 42.0% | 13.89 | 2.66 | 152.86 | 0.02 |
| phase_a | 2.39 | 19.2% | 73.99 | 30.95 | 0.00 | 0.01 |
| insert | 1.33 | 10.7% | 14.04 | 10.55 | 0.00 | 0.92 |
| select | 1.03 | 8.3% | 1.03 | 1.00 | 0.00 | 1.03 |
| setup | 0.74 | 6.0% | 0.74 | 1.00 | 0.00 | 0.74 |
| serial_pass | 0.50 | 4.0% | 0.50 | 1.00 | 0.00 | 0.50 |
| symbolic_rest | 0.26 | 2.1% | 0.26 | 0.98 | 0.00 | 0.26 |
| symbolic_search | 0.26 | 2.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| interreduction_sweep | 0.21 | 1.6% | 6.19 | 30.18 | 0.00 | 0.01 |
| symbolic_scan | 0.19 | 1.5% | 3.64 | 18.94 | 0.06 | 0.08 |
| symbolic_order | 0.13 | 1.0% | 0.48 | 3.76 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| other | 0.04 | 0.3% | 0.04 | 1.00 | 0.00 | 0.04 |
| symbolic_fix | 0.03 | 0.3% | 0.08 | 2.46 | 0.02 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 12.43 s, busy 115.24 thread-s, spinning 152.93 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 0 (flagged: rest load 5.60 >= 4; 27 compiler process(es); rest load 5.60 >= 4; 27 compiler process(es))

- Call 49.85 s, CPU 372.65 s, digest `13922870c9db`; 15 ranked batches, cascade wall 12.27 s (24.6% of the call), 198,816 events, tally 0.01 s.
- **Computing: 2.68 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.97.
- Bound: 4.11 s of cascade wall if the same compute seconds ran on every worker, **2.98×** on the cascade and 1.20× on the call.
- Before a claim's first wait: 21.15 thread-s of compute, **64.3% of all compute**; 22,484 claims, 67.2% never waited, and the first wait was for the frontier in 1,857 and for an earlier row in 5,524.
- Waits: spinning 0.06 thread-s, yielding 65.10 thread-s (66.4% of the pass); 99.4% of the wall had a row no worker held, and 99.7% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.06 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.22 | 0.2% |
| compute | 32.88 | 33.5% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 11.74 | 12.0% |
| final_spin | 0.05 | 0.0% |
| final_yield | 53.15 | 54.2% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 84.2% |
| 1 | 7.02 | 57.2% | 98.9% |
| 2 | 1.58 | 12.8% | 99.9% |
| 3 | 0.87 | 7.1% | 99.9% |
| 4 | 0.26 | 2.1% | 100.0% |
| 5 | 0.26 | 2.1% | 99.9% |
| 6 | 0.11 | 0.9% | 100.0% |
| 7 | 0.27 | 2.2% | 100.0% |
| 8 | 1.90 | 15.5% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 4 | 3,215 | 18,832 | 1,249 | 1.69 | 8.94 | 2.68 | 2.98× | 8.87 | 38.63 | 0.00 | 7,316, 15,011 | 100.0% | 63.4% |
| 5 | 10,323 | 21,314 | 45 | 22.11 | 0.28 | 3.05 | 2.63× | 0.07 | 1.29 | 0.01 | 994, 2,185 | 99.1% | 72.4% |
| 6 | 1,507 | 38,443 | 65 | 1.95 | 0.83 | 2.17 | 3.69× | 0.08 | 4.77 | 0.01 | 1,145, 2,390 | 99.5% | 58.2% |
| 7 | 1,086 | 102,223 | 100 | 1.62 | 0.28 | 3.47 | 2.31× | 0.06 | 1.17 | 0.01 | 782, 1,831 | 98.6% | 79.7% |
| 8 | 845 | 109,072 | 72 | 1.21 | 0.32 | 2.23 | 3.59× | 0.00 | 1.80 | 0.01 | 949, 2,066 | 98.8% | 54.3% |
| 9 | 739 | 67,518 | 97 | 1.08 | 0.77 | 2.29 | 3.49× | 2.34 | 1.89 | 0.13 | 740, 1,582 | 93.8% | 61.7% |
| 10 | 423 | 60,687 | 126 | 0.76 | 0.23 | 3.47 | 2.31× | 0.08 | 0.97 | 0.00 | 676, 1,555 | 99.4% | 76.6% |
| 11 | 459 | 38,584 | 105 | 0.75 | 0.33 | 2.05 | 3.91× | 0.07 | 1.86 | 0.00 | 624, 1,564 | 99.7% | 58.7% |
| 12 | 326 | 37,958 | 81 | 0.31 | 0.15 | 3.40 | 2.36× | 0.03 | 0.65 | 0.00 | 570, 1,276 | 99.4% | 64.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 4.09, median 4.11, most 4.14.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 0 (flagged: rest load 5.60 >= 4; 27 compiler process(es); rest load 5.60 >= 4; 27 compiler process(es)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 31.77 | 63.7% | 253.88 | 7.99 | 0.00 | 0.01 |
| cascade | 12.27 | 24.6% | 32.89 | 2.68 | 65.16 | 0.01 |
| insert | 2.14 | 4.3% | 11.54 | 5.39 | 0.00 | 0.78 |
| select | 1.05 | 2.1% | 1.05 | 1.00 | 0.00 | 1.05 |
| interreduction_sweep | 0.90 | 1.8% | 7.00 | 7.77 | 0.00 | 0.03 |
| serial_pass | 0.41 | 0.8% | 0.41 | 1.00 | 0.00 | 0.41 |
| symbolic_scan | 0.41 | 0.8% | 2.73 | 6.74 | 0.05 | 0.07 |
| symbolic_search | 0.27 | 0.5% | 0.27 | 1.00 | 0.00 | 0.27 |
| setup | 0.22 | 0.4% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_rest | 0.17 | 0.3% | 0.17 | 0.99 | 0.00 | 0.17 |
| symbolic_order | 0.15 | 0.3% | 0.40 | 2.76 | 0.00 | 0.11 |

8 workers; wall 49.85 s, busy 310.69 thread-s, spinning 65.22 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 0

- Call 24.09 s, CPU 639.80 s, digest `13922870c9db`; 15 ranked batches, cascade wall 11.56 s (48.0% of the call), 720,799 events, tally 0.03 s.
- **Computing: 3.03 of 32 workers on average** (median 1, 90% of the wall at or under 10); inside a claim 31.56.
- Bound: 1.09 s of cascade wall if the same compute seconds ran on every worker, **10.57×** on the cascade and 1.77× on the call.
- Before a claim's first wait: 19.59 thread-s of compute, **56.0% of all compute**; 22,484 claims, 59.8% never waited, and the first wait was for the frontier in 4,045 and for an earlier row in 4,988.
- Waits: spinning 0.39 thread-s, yielding 333.99 thread-s (90.4% of the pass); 96.9% of the wall had a row no worker held, and 98.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.28 | 0.1% |
| taking | 0.10 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 4.49 | 1.2% |
| compute | 34.99 | 9.5% |
| announcement_spin | 0.12 | 0.0% |
| announcement_yield | 128.98 | 34.9% |
| final_spin | 0.23 | 0.1% |
| final_yield | 200.52 | 54.2% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 76.6% |
| 1 | 7.47 | 64.7% | 95.4% |
| 2 | 1.37 | 11.8% | 99.6% |
| 3 | 0.77 | 6.7% | 99.7% |
| 4 | 0.30 | 2.6% | 99.8% |
| 5 | 0.21 | 1.8% | 99.7% |
| 6 | 0.06 | 0.5% | 99.8% |
| 7 | 0.06 | 0.5% | 99.7% |
| 8 | 0.07 | 0.6% | 99.9% |
| 9 | 0.07 | 0.6% | 92.9% |
| 10 | 0.14 | 1.2% | 99.9% |
| 11 | 0.20 | 1.7% | 100.0% |
| 12 | 0.22 | 1.9% | 100.0% |
| 13 | 0.17 | 1.5% | 100.0% |
| 14 | 0.11 | 0.9% | 100.0% |
| 15 | 0.05 | 0.4% | 99.9% |
| 16 | 0.02 | 0.1% | 99.7% |
| 17 | 0.01 | 0.1% | 99.6% |
| 18 | 0.01 | 0.1% | 99.6% |
| 19 | 0.01 | 0.1% | 99.6% |
| 20 | 0.01 | 0.1% | 99.6% |
| 21 | 0.01 | 0.1% | 99.6% |
| 22 | 0.00 | 0.0% | 99.3% |
| 23 | 0.01 | 0.1% | 99.6% |
| 24 | 0.01 | 0.1% | 99.7% |
| 25 | 0.01 | 0.1% | 99.8% |
| 26 | 0.01 | 0.1% | 99.8% |
| 27 | 0.01 | 0.1% | 99.8% |
| 28 | 0.04 | 0.3% | 100.0% |
| 29 | 0.01 | 0.1% | 99.8% |
| 30 | 0.01 | 0.1% | 99.8% |
| 31 | 0.02 | 0.2% | 100.0% |
| 32 | 0.10 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 8.64 | 2.92 | 10.94× | 111.93 | 139.30 | 0.02 | 34,613, 62,701 | 100.0% | 57.4% |
| 5 | 10,323 | 21,314 | 45 | 5.80 | 0.24 | 4.03 | 7.94× | 0.63 | 5.97 | 0.17 | 6,671, 12,851 | 95.3% | 64.5% |
| 6 | 1,507 | 38,443 | 65 | 0.51 | 0.76 | 2.52 | 12.71× | 0.31 | 21.94 | 0.24 | 7,258, 13,473 | 97.8% | 47.4% |
| 7 | 1,086 | 102,223 | 100 | 0.43 | 0.24 | 4.90 | 6.53× | 0.59 | 5.07 | 0.68 | 5,548, 11,033 | 59.1% | 71.0% |
| 8 | 845 | 109,072 | 72 | 0.31 | 0.30 | 2.49 | 12.86× | 0.17 | 8.43 | 0.24 | 5,794, 11,563 | 94.6% | 30.0% |
| 9 | 739 | 67,518 | 97 | 0.24 | 0.65 | 2.94 | 10.88× | 12.23 | 3.57 | 2.76 | 3,883, 8,080 | 70.5% | 54.5% |
| 10 | 423 | 60,687 | 126 | 0.18 | 0.19 | 4.83 | 6.63× | 0.58 | 4.49 | 0.10 | 4,204, 7,925 | 96.6% | 49.0% |
| 11 | 459 | 38,584 | 105 | 0.17 | 0.30 | 2.33 | 13.71× | 0.41 | 8.33 | 0.08 | 3,625, 7,440 | 98.3% | 54.5% |
| 12 | 326 | 37,958 | 81 | 0.08 | 0.12 | 4.31 | 7.42× | 0.33 | 2.99 | 0.06 | 2,605, 5,906 | 96.7% | 15.1% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.03, median 1.10, most 1.16.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 11.57 | 48.0% | 35.09 | 3.03 | 334.37 | 0.02 |
| phase_a | 8.23 | 34.2% | 261.40 | 31.77 | 0.00 | 0.01 |
| insert | 1.32 | 5.5% | 14.03 | 10.65 | 0.00 | 0.90 |
| select | 1.01 | 4.2% | 1.01 | 1.00 | 0.00 | 1.01 |
| serial_pass | 0.44 | 1.8% | 0.44 | 1.00 | 0.00 | 0.44 |
| symbolic_scan | 0.28 | 1.2% | 4.06 | 14.54 | 0.06 | 0.16 |
| symbolic_search | 0.26 | 1.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.24 | 1.0% | 0.24 | 0.97 | 0.00 | 0.24 |
| interreduction_sweep | 0.23 | 0.9% | 6.87 | 30.32 | 0.00 | 0.01 |
| setup | 0.22 | 0.9% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_order | 0.13 | 0.5% | 0.47 | 3.62 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.2% | 0.05 | 1.00 | 0.00 | 0.05 |

32 workers; wall 24.09 s, busy 324.32 thread-s, spinning 334.46 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-idle`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.79 | 38.4% | 54.11 | 7.96 | 0.00 | 0.01 |
| cascade | 4.58 | 25.9% | 11.49 | 2.51 | 25.11 | 0.01 |
| insert | 2.11 | 12.0% | 11.41 | 5.39 | 0.00 | 0.78 |
| select | 1.02 | 5.8% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.89 | 5.0% | 0.89 | 1.00 | 0.00 | 0.89 |
| interreduction_sweep | 0.78 | 4.4% | 6.03 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.7% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.36 | 2.1% | 2.65 | 7.27 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.15 | 0.9% | 0.15 | 0.99 | 0.00 | 0.15 |
| symbolic_order | 0.14 | 0.8% | 0.40 | 2.81 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.67 s, busy 89.00 thread-s, spinning 25.15 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 1

- Call 17.47 s, CPU 112.81 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.59 s (26.3% of the call), 168,022 events, tally 0.00 s.
- **Computing: 2.51 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.96.
- Bound: 1.44 s of cascade wall if the same compute seconds ran on every worker, **3.19×** on the cascade and 1.22× on the call.
- Before a claim's first wait: 6.98 thread-s of compute, **60.6% of all compute**; 17,467 claims, 73.8% never waited, and the first wait was for the frontier in 1,122 and for an earlier row in 3,449.
- Waits: spinning 0.05 thread-s, yielding 25.12 thread-s (68.6% of the pass); 99.0% of the wall had a row no worker held, and 99.4% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.13 | 0.3% |
| compute | 11.51 | 31.3% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 7.89 | 21.5% |
| final_spin | 0.05 | 0.1% |
| final_yield | 17.11 | 46.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 74.8% |
| 1 | 2.60 | 56.7% | 98.3% |
| 2 | 0.68 | 14.7% | 99.9% |
| 3 | 0.30 | 6.6% | 99.9% |
| 4 | 0.22 | 4.8% | 100.0% |
| 5 | 0.07 | 1.5% | 99.7% |
| 6 | 0.13 | 2.9% | 100.0% |
| 7 | 0.10 | 2.1% | 100.0% |
| 8 | 0.50 | 10.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.07 | 3.18 | 2.52× | 0.20 | 0.12 | 0.00 | 415, 1,750 | 99.2% | 60.7% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.07 | 2.48 | 3.23× | 6.57 | 10.37 | 0.00 | 3,865, 10,648 | 100.0% | 59.1% |
| 5 | 10,323 | 21,314 | 45 | 4.66 | 0.11 | 3.18 | 2.52× | 0.02 | 0.50 | 0.00 | 1,181, 2,510 | 99.2% | 72.9% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.38 | 2.25 | 3.55× | 0.04 | 2.14 | 0.01 | 1,204, 2,657 | 99.5% | 59.8% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.15 | 3.34 | 2.40× | 0.04 | 0.67 | 0.01 | 1,122, 2,443 | 98.4% | 77.7% |
| 8 | 845 | 109,072 | 72 | 0.26 | 0.16 | 2.01 | 3.98× | 0.00 | 0.93 | 0.02 | 489, 2,677 | 96.0% | 46.5% |
| 9 | 739 | 67,518 | 97 | 0.20 | 0.31 | 2.36 | 3.39× | 0.91 | 0.80 | 0.05 | 910, 1,960 | 93.8% | 62.0% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.11 | 3.18 | 2.52× | 0.03 | 0.51 | 0.01 | 379, 1,827 | 97.1% | 69.5% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.14 | 2.04 | 3.92× | 0.03 | 0.79 | 0.01 | 397, 1,736 | 98.3% | 56.9% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.07 | 3.10 | 2.58× | 0.02 | 0.32 | 0.01 | 301, 1,371 | 96.6% | 59.8% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.41, median 1.44, most 1.47.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.67 | 38.2% | 53.09 | 7.96 | 0.00 | 0.01 |
| cascade | 4.59 | 26.3% | 11.52 | 2.51 | 25.17 | 0.01 |
| insert | 2.06 | 11.8% | 11.24 | 5.45 | 0.00 | 0.74 |
| select | 1.01 | 5.8% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.86 | 4.9% | 0.86 | 1.00 | 0.00 | 0.86 |
| interreduction_sweep | 0.78 | 4.4% | 6.04 | 7.78 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.8% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.36 | 2.1% | 2.63 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.15 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.15 | 0.8% | 0.41 | 2.80 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.47 s, busy 87.81 thread-s, spinning 25.22 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 1

- Call 17.95 s, CPU 89.03 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.07 s (28.2% of the call), 148,290 events, tally 0.00 s.
- **Computing: 2.32 of 8 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 7.95.
- Bound: 1.47 s of cascade wall if the same compute seconds ran on every worker, **3.45×** on the cascade and 1.25× on the call.
- Before a claim's first wait: 6.94 thread-s of compute, **59.1% of all compute**; 17,467 claims, 73.1% never waited, and the first wait was for the frontier in 2,073 and for an earlier row in 2,618.
- Waits: spinning 0.06 thread-s, yielding 28.66 thread-s (70.9% of the pass); 98.8% of the wall had a row no worker held, and 99.3% of the waits inside a claim and 0.3% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.17 | 0.4% |
| compute | 11.75 | 29.0% |
| announcement_spin | 0.02 | 0.1% |
| announcement_yield | 9.50 | 23.4% |
| final_spin | 0.03 | 0.1% |
| final_yield | 18.99 | 46.9% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.04 | 0.7% | 84.8% |
| 1 | 3.01 | 59.3% | 98.3% |
| 2 | 0.71 | 14.0% | 99.8% |
| 3 | 0.39 | 7.7% | 99.9% |
| 4 | 0.16 | 3.2% | 99.9% |
| 5 | 0.09 | 1.8% | 99.9% |
| 6 | 0.11 | 2.1% | 100.0% |
| 7 | 0.10 | 1.9% | 100.0% |
| 8 | 0.47 | 9.2% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.09 | 2.60 | 3.07× | 0.32 | 0.14 | 0.00 | 421, 573 | 98.9% | 58.7% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.29 | 2.33 | 3.43× | 7.32 | 11.34 | 0.00 | 4,050, 8,306 | 100.0% | 57.6% |
| 5 | 10,323 | 21,314 | 45 | 4.64 | 0.15 | 2.46 | 3.26× | 0.18 | 0.66 | 0.00 | 1,471, 2,338 | 99.2% | 69.4% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.43 | 2.06 | 3.88× | 0.18 | 2.36 | 0.01 | 1,488, 2,703 | 99.3% | 58.2% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.19 | 2.79 | 2.87× | 0.18 | 0.80 | 0.01 | 1,358, 2,061 | 98.2% | 75.7% |
| 8 | 845 | 109,072 | 72 | 0.25 | 0.18 | 1.86 | 4.30× | 0.04 | 1.05 | 0.02 | 443, 964 | 95.6% | 44.5% |
| 9 | 739 | 67,518 | 97 | 0.19 | 0.35 | 2.20 | 3.64× | 1.07 | 0.86 | 0.06 | 897, 1,547 | 93.9% | 60.8% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.13 | 2.96 | 2.70× | 0.05 | 0.57 | 0.01 | 272, 677 | 96.6% | 68.4% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.15 | 1.93 | 4.15× | 0.06 | 0.87 | 0.01 | 346, 739 | 97.9% | 55.6% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.08 | 2.86 | 2.80× | 0.03 | 0.36 | 0.01 | 258, 465 | 95.6% | 58.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.44, median 1.47, most 1.50.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.65 | 37.0% | 52.96 | 7.97 | 0.00 | 0.01 |
| cascade | 5.07 | 28.2% | 11.76 | 2.32 | 28.72 | 0.01 |
| insert | 2.07 | 11.6% | 11.29 | 5.45 | 0.00 | 0.75 |
| select | 1.00 | 5.6% | 1.00 | 1.00 | 0.00 | 1.00 |
| setup | 0.90 | 5.0% | 0.90 | 1.00 | 0.00 | 0.90 |
| interreduction_sweep | 0.78 | 4.3% | 6.03 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.47 | 2.6% | 0.47 | 1.00 | 0.00 | 0.47 |
| symbolic_scan | 0.36 | 2.0% | 2.62 | 7.23 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.15 | 0.9% | 0.15 | 0.99 | 0.00 | 0.15 |
| symbolic_order | 0.15 | 0.8% | 0.41 | 2.83 | 0.00 | 0.11 |

8 workers; wall 17.95 s, busy 87.98 thread-s, spinning 28.76 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-idle`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.69 | 39.8% | 13.45 | 2.87 | 136.01 | 0.02 |
| phase_a | 2.23 | 19.0% | 69.91 | 31.34 | 0.00 | 0.01 |
| insert | 1.31 | 11.2% | 13.80 | 10.51 | 0.00 | 0.91 |
| select | 1.01 | 8.6% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.75 | 6.4% | 0.75 | 1.00 | 0.00 | 0.75 |
| serial_pass | 0.49 | 4.1% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_scan | 0.28 | 2.4% | 4.15 | 14.68 | 0.06 | 0.16 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.09 | 30.28 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.49 | 3.74 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.4% | 0.10 | 2.39 | 0.02 | 0.04 |
| interreduction_rest | 0.04 | 0.3% | 0.04 | 1.00 | 0.00 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.76 s, busy 110.85 thread-s, spinning 136.10 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 1

- Call 11.78 s, CPU 237.83 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.68 s (39.7% of the call), 593,121 events, tally 0.02 s.
- **Computing: 2.89 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.24.
- Bound: 0.42 s of cascade wall if the same compute seconds ran on every worker, **11.08×** on the cascade and 1.57× on the call.
- Before a claim's first wait: 6.79 thread-s of compute, **50.3% of all compute**; 18,340 claims, 68.4% never waited, and the first wait was for the frontier in 1,996 and for an earlier row in 3,796.
- Waits: spinning 0.45 thread-s, yielding 135.25 thread-s (90.8% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.18 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 3.06 | 2.0% |
| compute | 13.50 | 9.0% |
| announcement_spin | 0.11 | 0.1% |
| announcement_yield | 53.56 | 35.8% |
| final_spin | 0.31 | 0.2% |
| final_yield | 78.62 | 52.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.1% | 64.1% |
| 1 | 2.91 | 62.3% | 92.9% |
| 2 | 0.65 | 14.0% | 98.7% |
| 3 | 0.34 | 7.4% | 99.1% |
| 4 | 0.19 | 4.1% | 99.4% |
| 5 | 0.08 | 1.7% | 98.0% |
| 6 | 0.07 | 1.4% | 99.6% |
| 7 | 0.05 | 1.1% | 99.8% |
| 8 | 0.04 | 0.8% | 99.7% |
| 9 | 0.04 | 0.8% | 88.2% |
| 10 | 0.02 | 0.5% | 99.1% |
| 11 | 0.01 | 0.3% | 91.3% |
| 12 | 0.02 | 0.5% | 98.4% |
| 13 | 0.03 | 0.6% | 99.4% |
| 14 | 0.03 | 0.7% | 99.8% |
| 15 | 0.03 | 0.6% | 99.1% |
| 16 | 0.02 | 0.4% | 99.7% |
| 17 | 0.01 | 0.3% | 99.5% |
| 18 | 0.00 | 0.1% | 99.1% |
| 19 | 0.01 | 0.2% | 99.5% |
| 20 | 0.00 | 0.1% | 98.8% |
| 21 | 0.00 | 0.1% | 99.1% |
| 22 | 0.00 | 0.1% | 99.3% |
| 23 | 0.01 | 0.1% | 99.7% |
| 24 | 0.01 | 0.1% | 99.7% |
| 25 | 0.00 | 0.1% | 99.8% |
| 26 | 0.01 | 0.1% | 99.8% |
| 27 | 0.01 | 0.1% | 99.9% |
| 28 | 0.01 | 0.2% | 99.9% |
| 29 | 0.00 | 0.0% | 100.0% |
| 30 | 0.01 | 0.2% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.04 | 0.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 2.85 | 11.25× | 1.72 | 0.47 | 0.20 | 1,538, 6,547 | 80.0% | 47.3% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.12 | 2.63 | 12.16× | 44.15 | 46.96 | 0.40 | 21,821, 53,302 | 99.2% | 52.4% |
| 5 | 10,323 | 21,314 | 45 | 1.40 | 0.10 | 5.05 | 6.34× | 0.18 | 2.46 | 0.06 | 6,840, 13,494 | 95.8% | 65.6% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.37 | 2.76 | 11.58× | 0.41 | 10.20 | 0.13 | 7,078, 13,542 | 97.5% | 47.7% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.13 | 4.63 | 6.91× | 0.31 | 2.96 | 0.35 | 5,782, 11,629 | 64.9% | 67.9% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.16 | 2.46 | 12.98× | 0.21 | 4.22 | 0.32 | 2,091, 9,370 | 90.2% | 20.8% |
| 9 | 739 | 67,518 | 97 | 0.07 | 0.29 | 3.07 | 10.42× | 5.22 | 2.02 | 1.20 | 4,242, 8,406 | 72.2% | 54.1% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.16 | 4.69 | 6.82× | 0.41 | 3.73 | 0.09 | 3,963, 7,602 | 96.2% | 48.7% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.14 | 2.42 | 13.23× | 0.56 | 3.31 | 0.15 | 1,424, 4,787 | 94.7% | 33.8% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.10 | 4.34 | 7.37× | 0.27 | 2.55 | 0.06 | 2,899, 5,799 | 96.4% | 15.2% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.37, median 0.42, most 0.46.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.68 | 39.8% | 13.60 | 2.91 | 135.69 | 0.02 |
| phase_a | 2.22 | 18.9% | 69.54 | 31.28 | 0.01 | 0.01 |
| insert | 1.32 | 11.2% | 13.95 | 10.55 | 0.00 | 0.91 |
| select | 1.02 | 8.6% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.75 | 6.4% | 0.75 | 1.00 | 0.00 | 0.75 |
| serial_pass | 0.52 | 4.4% | 0.52 | 1.00 | 0.00 | 0.52 |
| symbolic_scan | 0.27 | 2.3% | 4.12 | 15.11 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.09 | 30.10 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.49 | 3.71 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.3% | 0.09 | 2.27 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.78 s, busy 110.77 thread-s, spinning 135.78 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 1

- Call 12.14 s, CPU 116.80 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.14 s (42.4% of the call), 516,351 events, tally 0.02 s.
- **Computing: 2.97 of 32 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 31.25.
- Bound: 0.48 s of cascade wall if the same compute seconds ran on every worker, **10.76×** on the cascade and 1.62× on the call.
- Before a claim's first wait: 8.06 thread-s of compute, **52.7% of all compute**; 18,344 claims, 68.3% never waited, and the first wait was for the frontier in 3,178 and for an earlier row in 2,638.
- Waits: spinning 0.32 thread-s, yielding 148.51 thread-s (90.6% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.1% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.17 | 0.1% |
| taking | 0.06 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 3.44 | 2.1% |
| compute | 15.29 | 9.3% |
| announcement_spin | 0.15 | 0.1% |
| announcement_yield | 61.69 | 37.5% |
| final_spin | 0.17 | 0.1% |
| final_yield | 83.38 | 50.7% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.05 | 0.9% | 61.7% |
| 1 | 3.15 | 61.4% | 93.4% |
| 2 | 0.63 | 12.2% | 98.3% |
| 3 | 0.35 | 6.9% | 99.0% |
| 4 | 0.25 | 4.8% | 99.4% |
| 5 | 0.10 | 1.9% | 98.8% |
| 6 | 0.05 | 0.9% | 99.5% |
| 7 | 0.07 | 1.3% | 99.7% |
| 8 | 0.10 | 1.9% | 99.7% |
| 9 | 0.06 | 1.3% | 93.3% |
| 10 | 0.04 | 0.7% | 99.7% |
| 11 | 0.03 | 0.6% | 98.2% |
| 12 | 0.05 | 0.9% | 99.9% |
| 13 | 0.03 | 0.6% | 97.3% |
| 14 | 0.02 | 0.5% | 98.0% |
| 15 | 0.02 | 0.3% | 99.2% |
| 16 | 0.02 | 0.3% | 100.0% |
| 17 | 0.00 | 0.1% | 99.9% |
| 18 | 0.00 | 0.1% | 100.0% |
| 19 | 0.01 | 0.2% | 100.0% |
| 20 | 0.01 | 0.1% | 99.9% |
| 21 | 0.01 | 0.1% | 99.9% |
| 22 | 0.00 | 0.1% | 100.0% |
| 23 | 0.00 | 0.0% | 100.0% |
| 24 | 0.00 | 0.1% | 100.0% |
| 25 | 0.00 | 0.1% | 100.0% |
| 26 | 0.00 | 0.1% | 99.9% |
| 27 | 0.01 | 0.2% | 100.0% |
| 28 | 0.00 | 0.1% | 100.0% |
| 29 | 0.00 | 0.0% | 100.0% |
| 30 | 0.00 | 0.0% | 100.0% |
| 31 | 0.02 | 0.4% | 100.0% |
| 32 | 0.06 | 1.1% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.09 | 2.44 | 13.14× | 2.02 | 0.52 | 0.20 | 1,337, 2,194 | 82.6% | 48.3% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.28 | 2.62 | 12.20× | 47.85 | 48.03 | 0.42 | 19,282, 38,899 | 99.2% | 55.2% |
| 5 | 10,323 | 21,314 | 45 | 1.41 | 0.15 | 3.14 | 10.18× | 1.20 | 3.03 | 0.08 | 6,875, 10,107 | 96.3% | 67.5% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.43 | 3.14 | 10.20× | 1.11 | 11.08 | 0.16 | 7,558, 11,193 | 97.5% | 49.3% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.18 | 4.88 | 6.55× | 0.86 | 3.59 | 0.39 | 6,390, 9,722 | 72.1% | 75.0% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.18 | 2.27 | 14.10× | 0.40 | 4.50 | 0.33 | 1,688, 3,489 | 90.5% | 22.6% |
| 9 | 739 | 67,518 | 97 | 0.06 | 0.32 | 2.71 | 11.79× | 5.82 | 2.26 | 1.28 | 4,385, 7,392 | 73.1% | 52.8% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.21 | 7.34 | 4.36× | 0.86 | 4.20 | 0.11 | 4,119, 6,046 | 96.4% | 52.4% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.14 | 2.24 | 14.27× | 0.62 | 3.51 | 0.16 | 1,276, 2,574 | 94.9% | 32.0% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.12 | 4.43 | 7.22× | 0.52 | 2.76 | 0.09 | 3,056, 4,497 | 95.4% | 14.4% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.42, median 0.48, most 0.54.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 5.15 | 42.4% | 15.34 | 2.98 | 148.84 | 0.02 |
| phase_a | 2.24 | 18.4% | 69.85 | 31.21 | 0.00 | 0.01 |
| insert | 1.31 | 10.8% | 13.78 | 10.52 | 0.00 | 0.90 |
| select | 0.99 | 8.1% | 0.99 | 1.00 | 0.00 | 0.99 |
| setup | 0.73 | 6.0% | 0.73 | 1.00 | 0.00 | 0.73 |
| serial_pass | 0.49 | 4.1% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_rest | 0.27 | 2.2% | 0.26 | 0.98 | 0.00 | 0.27 |
| symbolic_search | 0.26 | 2.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_scan | 0.22 | 1.8% | 3.86 | 17.24 | 0.07 | 0.10 |
| interreduction_sweep | 0.20 | 1.7% | 6.14 | 30.20 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.52 | 3.97 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.03 | 0.3% | 0.09 | 2.48 | 0.02 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 12.14 s, busy 112.43 thread-s, spinning 148.92 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 1

- Call 49.13 s, CPU 369.68 s, digest `13922870c9db`; 15 ranked batches, cascade wall 12.14 s (24.7% of the call), 198,658 events, tally 0.00 s.
- **Computing: 2.66 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.97.
- Bound: 4.04 s of cascade wall if the same compute seconds ran on every worker, **3.00×** on the cascade and 1.20× on the call.
- Before a claim's first wait: 20.66 thread-s of compute, **63.8% of all compute**; 22,484 claims, 66.8% never waited, and the first wait was for the frontier in 1,867 and for an earlier row in 5,589.
- Waits: spinning 0.06 thread-s, yielding 64.63 thread-s (66.6% of the pass); 99.4% of the wall had a row no worker held, and 99.7% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.06 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.21 | 0.2% |
| compute | 32.36 | 33.3% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 11.57 | 11.9% |
| final_spin | 0.05 | 0.0% |
| final_yield | 52.84 | 54.4% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 84.8% |
| 1 | 6.96 | 57.3% | 99.0% |
| 2 | 1.57 | 12.9% | 99.9% |
| 3 | 0.86 | 7.1% | 99.9% |
| 4 | 0.26 | 2.1% | 100.0% |
| 5 | 0.26 | 2.1% | 99.9% |
| 6 | 0.11 | 0.9% | 100.0% |
| 7 | 0.33 | 2.7% | 100.0% |
| 8 | 1.79 | 14.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.08 | 0.12 | 6.01 | 1.33× | 0.10 | 0.14 | 0.00 | 821, 1,795 | 99.9% | 84.0% |
| 4 | 3,215 | 18,832 | 1,249 | 1.69 | 8.90 | 2.66 | 3.01× | 8.89 | 38.65 | 0.00 | 7,187, 15,021 | 100.0% | 62.8% |
| 5 | 10,323 | 21,314 | 45 | 22.08 | 0.28 | 3.04 | 2.63× | 0.07 | 1.29 | 0.01 | 1,051, 2,188 | 99.1% | 72.4% |
| 6 | 1,507 | 38,443 | 65 | 1.95 | 0.83 | 2.17 | 3.69× | 0.08 | 4.77 | 0.01 | 1,132, 2,396 | 99.5% | 58.2% |
| 7 | 1,086 | 102,223 | 100 | 1.61 | 0.28 | 3.48 | 2.30× | 0.06 | 1.17 | 0.01 | 807, 1,822 | 98.6% | 79.8% |
| 8 | 845 | 109,072 | 72 | 1.21 | 0.31 | 2.21 | 3.62× | 0.00 | 1.77 | 0.01 | 877, 2,052 | 98.8% | 54.0% |
| 9 | 739 | 67,518 | 97 | 0.95 | 0.70 | 2.31 | 3.47× | 2.16 | 1.69 | 0.12 | 748, 1,526 | 93.4% | 61.4% |
| 10 | 423 | 60,687 | 126 | 0.71 | 0.23 | 3.45 | 2.32× | 0.08 | 0.95 | 0.00 | 694, 1,579 | 99.4% | 76.4% |
| 11 | 459 | 38,584 | 105 | 0.63 | 0.32 | 2.06 | 3.89× | 0.07 | 1.82 | 0.00 | 684, 1,569 | 99.6% | 59.0% |
| 12 | 326 | 37,958 | 81 | 0.29 | 0.15 | 3.37 | 2.38× | 0.03 | 0.64 | 0.00 | 551, 1,275 | 99.4% | 64.3% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 4.02, median 4.03, most 4.11.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 1: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 31.39 | 63.9% | 250.74 | 7.99 | 0.00 | 0.01 |
| cascade | 12.14 | 24.7% | 32.37 | 2.67 | 64.69 | 0.01 |
| insert | 2.08 | 4.2% | 11.35 | 5.45 | 0.00 | 0.75 |
| select | 1.01 | 2.0% | 1.01 | 1.00 | 0.00 | 1.01 |
| interreduction_sweep | 0.86 | 1.8% | 6.70 | 7.77 | 0.00 | 0.03 |
| serial_pass | 0.41 | 0.8% | 0.41 | 1.00 | 0.00 | 0.41 |
| symbolic_scan | 0.36 | 0.7% | 2.65 | 7.25 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 0.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| setup | 0.21 | 0.4% | 0.21 | 1.00 | 0.00 | 0.21 |
| symbolic_rest | 0.16 | 0.3% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.3% | 0.41 | 2.80 | 0.00 | 0.11 |

8 workers; wall 49.13 s, busy 306.37 thread-s, spinning 64.73 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 1 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30))

- Call 24.10 s, CPU 644.09 s, digest `13922870c9db`; 15 ranked batches, cascade wall 11.61 s (48.2% of the call), 718,354 events, tally 0.03 s.
- **Computing: 2.97 of 32 workers on average** (median 1, 90% of the wall at or under 9); inside a claim 31.57.
- Bound: 1.08 s of cascade wall if the same compute seconds ran on every worker, **10.79×** on the cascade and 1.78× on the call.
- Before a claim's first wait: 19.06 thread-s of compute, **55.4% of all compute**; 22,484 claims, 59.8% never waited, and the first wait was for the frontier in 4,134 and for an earlier row in 4,898.
- Waits: spinning 0.39 thread-s, yielding 336.11 thread-s (90.6% of the pass); 96.9% of the wall had a row no worker held, and 98.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.28 | 0.1% |
| taking | 0.08 | 0.0% |
| idle_spin | 0.05 | 0.0% |
| idle_yield | 4.47 | 1.2% |
| compute | 34.42 | 9.3% |
| announcement_spin | 0.11 | 0.0% |
| announcement_yield | 130.22 | 35.1% |
| final_spin | 0.23 | 0.1% |
| final_yield | 201.42 | 54.3% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.1% | 88.4% |
| 1 | 7.52 | 64.8% | 95.4% |
| 2 | 1.36 | 11.8% | 99.6% |
| 3 | 0.79 | 6.8% | 99.7% |
| 4 | 0.29 | 2.5% | 99.8% |
| 5 | 0.22 | 1.9% | 99.8% |
| 6 | 0.06 | 0.5% | 99.8% |
| 7 | 0.05 | 0.4% | 99.8% |
| 8 | 0.07 | 0.6% | 99.8% |
| 9 | 0.09 | 0.8% | 94.1% |
| 10 | 0.18 | 1.5% | 100.0% |
| 11 | 0.22 | 1.9% | 100.0% |
| 12 | 0.25 | 2.1% | 100.0% |
| 13 | 0.17 | 1.4% | 100.0% |
| 14 | 0.06 | 0.5% | 99.9% |
| 15 | 0.02 | 0.1% | 99.8% |
| 16 | 0.02 | 0.2% | 99.8% |
| 17 | 0.01 | 0.1% | 99.6% |
| 18 | 0.01 | 0.1% | 99.7% |
| 19 | 0.01 | 0.1% | 99.7% |
| 20 | 0.02 | 0.2% | 99.8% |
| 21 | 0.00 | 0.0% | 99.4% |
| 22 | 0.01 | 0.0% | 99.3% |
| 23 | 0.00 | 0.0% | 99.2% |
| 24 | 0.01 | 0.1% | 99.6% |
| 25 | 0.01 | 0.0% | 99.3% |
| 26 | 0.01 | 0.0% | 99.5% |
| 27 | 0.01 | 0.1% | 99.6% |
| 28 | 0.04 | 0.4% | 100.0% |
| 29 | 0.01 | 0.1% | 99.9% |
| 30 | 0.01 | 0.1% | 99.8% |
| 31 | 0.02 | 0.1% | 100.0% |
| 32 | 0.09 | 0.7% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.12 | 6.45 | 4.96× | 2.40 | 0.60 | 0.01 | 5,490, 9,613 | 99.4% | 67.6% |
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 8.68 | 2.88 | 11.12× | 112.39 | 140.43 | 0.03 | 34,206, 63,206 | 100.0% | 56.7% |
| 5 | 10,323 | 21,314 | 45 | 5.77 | 0.25 | 3.99 | 8.03× | 0.90 | 5.95 | 0.17 | 6,551, 12,558 | 95.3% | 66.4% |
| 6 | 1,507 | 38,443 | 65 | 0.51 | 0.77 | 2.51 | 12.76× | 0.51 | 21.98 | 0.25 | 6,866, 13,264 | 97.8% | 48.0% |
| 7 | 1,086 | 102,223 | 100 | 0.42 | 0.22 | 4.55 | 7.03× | 0.33 | 5.04 | 0.67 | 5,327, 11,409 | 56.7% | 69.4% |
| 8 | 845 | 109,072 | 72 | 0.31 | 0.30 | 2.57 | 12.43× | 0.25 | 8.29 | 0.23 | 5,595, 11,246 | 94.7% | 30.2% |
| 9 | 739 | 67,518 | 97 | 0.24 | 0.64 | 2.71 | 11.82× | 12.17 | 3.57 | 2.75 | 3,942, 8,293 | 70.3% | 51.7% |
| 10 | 423 | 60,687 | 126 | 0.18 | 0.19 | 4.75 | 6.73× | 0.55 | 4.47 | 0.10 | 3,404, 7,720 | 96.5% | 49.5% |
| 11 | 459 | 38,584 | 105 | 0.17 | 0.30 | 2.38 | 13.45× | 0.41 | 8.28 | 0.08 | 3,351, 7,358 | 98.2% | 56.3% |
| 12 | 326 | 37,958 | 81 | 0.08 | 0.12 | 4.46 | 7.17× | 0.17 | 2.98 | 0.06 | 2,951, 5,924 | 96.6% | 15.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.01, median 1.07, most 1.13.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 1 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 11.61 | 48.2% | 34.50 | 2.97 | 336.49 | 0.02 |
| phase_a | 8.20 | 34.0% | 260.30 | 31.76 | 0.00 | 0.01 |
| insert | 1.32 | 5.5% | 13.95 | 10.59 | 0.00 | 0.91 |
| select | 1.02 | 4.2% | 1.02 | 1.00 | 0.00 | 1.02 |
| serial_pass | 0.44 | 1.8% | 0.44 | 1.00 | 0.00 | 0.44 |
| symbolic_scan | 0.27 | 1.1% | 4.11 | 15.12 | 0.07 | 0.15 |
| symbolic_search | 0.26 | 1.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.24 | 1.0% | 0.24 | 0.97 | 0.00 | 0.24 |
| interreduction_sweep | 0.23 | 0.9% | 6.92 | 30.41 | 0.00 | 0.01 |
| setup | 0.22 | 0.9% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_order | 0.13 | 0.5% | 0.48 | 3.69 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.2% | 0.05 | 1.00 | 0.00 | 0.05 |

32 workers; wall 24.10 s, busy 322.65 thread-s, spinning 336.58 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-idle`, repetition 2 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.77 | 38.5% | 53.90 | 7.96 | 0.00 | 0.01 |
| cascade | 4.57 | 26.0% | 11.46 | 2.51 | 25.07 | 0.01 |
| insert | 2.09 | 11.9% | 11.38 | 5.45 | 0.00 | 0.75 |
| select | 1.02 | 5.8% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.88 | 5.0% | 0.88 | 1.00 | 0.00 | 0.88 |
| interreduction_sweep | 0.78 | 4.4% | 6.03 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.47 | 2.7% | 0.47 | 1.00 | 0.00 | 0.47 |
| symbolic_scan | 0.36 | 2.0% | 2.61 | 7.25 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.15 | 0.8% | 0.41 | 2.82 | 0.00 | 0.11 |

8 workers; wall 17.59 s, busy 88.68 thread-s, spinning 25.11 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 2 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30))

- Call 17.52 s, CPU 113.02 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.60 s (26.2% of the call), 167,881 events, tally 0.01 s.
- **Computing: 2.51 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.96.
- Bound: 1.44 s of cascade wall if the same compute seconds ran on every worker, **3.19×** on the cascade and 1.22× on the call.
- Before a claim's first wait: 6.98 thread-s of compute, **60.6% of all compute**; 17,467 claims, 73.8% never waited, and the first wait was for the frontier in 1,105 and for an earlier row in 3,463.
- Waits: spinning 0.05 thread-s, yielding 25.13 thread-s (68.5% of the pass); 99.0% of the wall had a row no worker held, and 99.4% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.13 | 0.3% |
| compute | 11.52 | 31.3% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 7.92 | 21.5% |
| final_spin | 0.05 | 0.1% |
| final_yield | 17.09 | 46.5% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 89.8% |
| 1 | 2.60 | 56.7% | 98.3% |
| 2 | 0.68 | 14.9% | 99.9% |
| 3 | 0.30 | 6.6% | 99.9% |
| 4 | 0.22 | 4.8% | 100.0% |
| 5 | 0.06 | 1.3% | 99.8% |
| 6 | 0.13 | 2.8% | 99.9% |
| 7 | 0.10 | 2.2% | 100.0% |
| 8 | 0.50 | 10.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.07 | 3.18 | 2.51× | 0.20 | 0.12 | 0.00 | 415, 1,755 | 99.2% | 60.7% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.07 | 2.48 | 3.23× | 6.60 | 10.36 | 0.00 | 4,042, 10,638 | 100.0% | 59.1% |
| 5 | 10,323 | 21,314 | 45 | 4.65 | 0.11 | 3.18 | 2.51× | 0.02 | 0.50 | 0.00 | 1,093, 2,500 | 99.2% | 72.9% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.38 | 2.26 | 3.55× | 0.04 | 2.13 | 0.01 | 1,098, 2,652 | 99.5% | 59.8% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.15 | 3.33 | 2.40× | 0.04 | 0.66 | 0.01 | 1,100, 2,452 | 98.5% | 77.6% |
| 8 | 845 | 109,072 | 72 | 0.25 | 0.16 | 2.01 | 3.97× | 0.00 | 0.93 | 0.02 | 458, 2,682 | 96.0% | 46.4% |
| 9 | 739 | 67,518 | 97 | 0.20 | 0.31 | 2.37 | 3.38× | 0.90 | 0.79 | 0.05 | 928, 1,960 | 93.8% | 62.1% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.11 | 3.19 | 2.50× | 0.03 | 0.51 | 0.01 | 360, 1,827 | 97.1% | 69.6% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.14 | 2.05 | 3.91× | 0.03 | 0.79 | 0.01 | 412, 1,733 | 98.2% | 57.1% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.07 | 3.10 | 2.58× | 0.02 | 0.33 | 0.01 | 300, 1,372 | 96.7% | 59.8% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.43, median 1.43, most 1.47.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 2 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.65 | 38.0% | 53.06 | 7.97 | 0.00 | 0.01 |
| cascade | 4.60 | 26.2% | 11.52 | 2.51 | 25.18 | 0.01 |
| insert | 2.10 | 12.0% | 11.47 | 5.47 | 0.00 | 0.75 |
| select | 1.01 | 5.7% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.91 | 5.2% | 0.91 | 1.00 | 0.00 | 0.91 |
| interreduction_sweep | 0.78 | 4.4% | 6.03 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.7% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.36 | 2.1% | 2.61 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.8% | 0.41 | 2.84 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.52 s, busy 88.02 thread-s, spinning 25.23 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 2 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30))

- Call 17.95 s, CPU 89.12 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.07 s (28.3% of the call), 148,984 events, tally 0.00 s.
- **Computing: 2.32 of 8 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 7.95.
- Bound: 1.47 s of cascade wall if the same compute seconds ran on every worker, **3.45×** on the cascade and 1.25× on the call.
- Before a claim's first wait: 6.96 thread-s of compute, **59.2% of all compute**; 17,467 claims, 73.2% never waited, and the first wait was for the frontier in 2,104 and for an earlier row in 2,579.
- Waits: spinning 0.06 thread-s, yielding 28.68 thread-s (70.9% of the pass); 98.9% of the wall had a row no worker held, and 99.3% of the waits inside a claim and 0.3% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.17 | 0.4% |
| compute | 11.76 | 29.0% |
| announcement_spin | 0.03 | 0.1% |
| announcement_yield | 9.52 | 23.5% |
| final_spin | 0.03 | 0.1% |
| final_yield | 19.00 | 46.9% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.04 | 0.8% | 86.6% |
| 1 | 3.01 | 59.4% | 98.3% |
| 2 | 0.71 | 13.9% | 99.9% |
| 3 | 0.39 | 7.6% | 99.9% |
| 4 | 0.17 | 3.3% | 100.0% |
| 5 | 0.09 | 1.8% | 99.9% |
| 6 | 0.10 | 2.1% | 100.0% |
| 7 | 0.09 | 1.7% | 100.0% |
| 8 | 0.48 | 9.4% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.09 | 2.61 | 3.07× | 0.32 | 0.14 | 0.00 | 392, 579 | 98.9% | 58.5% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.30 | 2.34 | 3.43× | 7.33 | 11.34 | 0.01 | 4,029, 8,303 | 99.9% | 57.8% |
| 5 | 10,323 | 21,314 | 45 | 4.67 | 0.16 | 2.43 | 3.30× | 0.19 | 0.66 | 0.00 | 1,613, 2,394 | 99.3% | 69.6% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.43 | 2.07 | 3.87× | 0.18 | 2.36 | 0.01 | 1,528, 2,598 | 99.4% | 58.4% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.19 | 2.79 | 2.87× | 0.18 | 0.80 | 0.01 | 1,346, 2,178 | 98.2% | 76.0% |
| 8 | 845 | 109,072 | 72 | 0.25 | 0.18 | 1.87 | 4.27× | 0.03 | 1.05 | 0.02 | 388, 938 | 95.6% | 44.6% |
| 9 | 739 | 67,518 | 97 | 0.20 | 0.35 | 2.20 | 3.63× | 1.07 | 0.86 | 0.06 | 871, 1,581 | 93.9% | 60.8% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.13 | 2.95 | 2.71× | 0.05 | 0.57 | 0.01 | 318, 653 | 96.6% | 68.0% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.15 | 1.92 | 4.17× | 0.06 | 0.87 | 0.01 | 390, 716 | 97.9% | 55.4% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.08 | 2.86 | 2.80× | 0.03 | 0.36 | 0.01 | 232, 471 | 95.7% | 59.2% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.45, median 1.47, most 1.49.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 2 (flagged: excluded: another session ran on the bench CPUs (2026-12-27T01:09:00 to 2026-12-27T01:11:30)): stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.67 | 37.2% | 53.06 | 7.95 | 0.00 | 0.01 |
| cascade | 5.07 | 28.3% | 11.77 | 2.32 | 28.74 | 0.01 |
| insert | 2.07 | 11.5% | 11.29 | 5.45 | 0.00 | 0.74 |
| select | 0.99 | 5.5% | 0.99 | 1.00 | 0.00 | 0.99 |
| setup | 0.89 | 5.0% | 0.89 | 1.00 | 0.00 | 0.89 |
| interreduction_sweep | 0.78 | 4.3% | 6.04 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.47 | 2.6% | 0.47 | 1.00 | 0.00 | 0.47 |
| symbolic_scan | 0.36 | 2.0% | 2.61 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.4% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.15 | 0.9% | 0.15 | 0.99 | 0.00 | 0.15 |
| symbolic_order | 0.14 | 0.8% | 0.40 | 2.83 | 0.00 | 0.11 |

8 workers; wall 17.95 s, busy 88.06 thread-s, spinning 28.79 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-idle`, repetition 2: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.69 | 39.9% | 13.42 | 2.86 | 136.23 | 0.02 |
| phase_a | 2.21 | 18.8% | 69.16 | 31.29 | 0.00 | 0.01 |
| insert | 1.33 | 11.3% | 13.79 | 10.34 | 0.00 | 0.93 |
| select | 1.01 | 8.6% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.74 | 6.3% | 0.74 | 1.00 | 0.00 | 0.74 |
| serial_pass | 0.49 | 4.2% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_scan | 0.28 | 2.4% | 4.22 | 15.06 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.21 | 1.8% | 6.25 | 29.96 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.45 | 3.54 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.3% | 0.10 | 2.41 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.77 s, busy 110.27 thread-s, spinning 136.32 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 2

- Call 11.76 s, CPU 238.40 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.68 s (39.8% of the call), 592,904 events, tally 0.02 s.
- **Computing: 2.86 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.24.
- Bound: 0.42 s of cascade wall if the same compute seconds ran on every worker, **11.18×** on the cascade and 1.57× on the call.
- Before a claim's first wait: 6.71 thread-s of compute, **50.1% of all compute**; 18,340 claims, 68.4% never waited, and the first wait was for the frontier in 2,007 and for an earlier row in 3,794.
- Waits: spinning 0.46 thread-s, yielding 135.58 thread-s (90.8% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.19 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.05 | 0.0% |
| idle_yield | 3.05 | 2.0% |
| compute | 13.40 | 9.0% |
| announcement_spin | 0.11 | 0.1% |
| announcement_yield | 53.73 | 35.9% |
| final_spin | 0.31 | 0.2% |
| final_yield | 78.80 | 52.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.1% | 67.8% |
| 1 | 2.92 | 62.4% | 93.0% |
| 2 | 0.65 | 13.8% | 98.6% |
| 3 | 0.36 | 7.6% | 99.1% |
| 4 | 0.19 | 4.0% | 99.5% |
| 5 | 0.08 | 1.6% | 98.8% |
| 6 | 0.07 | 1.5% | 99.0% |
| 7 | 0.07 | 1.4% | 99.8% |
| 8 | 0.03 | 0.7% | 99.5% |
| 9 | 0.03 | 0.7% | 87.0% |
| 10 | 0.02 | 0.5% | 98.8% |
| 11 | 0.01 | 0.2% | 89.6% |
| 12 | 0.02 | 0.4% | 98.8% |
| 13 | 0.04 | 0.8% | 99.8% |
| 14 | 0.03 | 0.6% | 99.8% |
| 15 | 0.02 | 0.5% | 99.7% |
| 16 | 0.02 | 0.4% | 99.7% |
| 17 | 0.01 | 0.2% | 99.5% |
| 18 | 0.01 | 0.1% | 99.0% |
| 19 | 0.01 | 0.2% | 99.6% |
| 20 | 0.01 | 0.1% | 99.6% |
| 21 | 0.00 | 0.0% | 98.4% |
| 22 | 0.00 | 0.1% | 99.2% |
| 23 | 0.00 | 0.1% | 99.6% |
| 24 | 0.00 | 0.1% | 99.7% |
| 25 | 0.00 | 0.0% | 99.4% |
| 26 | 0.01 | 0.1% | 99.9% |
| 27 | 0.01 | 0.2% | 100.0% |
| 28 | 0.01 | 0.2% | 99.9% |
| 29 | 0.00 | 0.1% | 100.0% |
| 30 | 0.01 | 0.2% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.04 | 0.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 3.08 | 10.40× | 1.54 | 0.48 | 0.22 | 1,557, 6,665 | 78.0% | 47.1% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.12 | 2.62 | 12.20× | 44.38 | 46.97 | 0.40 | 21,608, 53,750 | 99.2% | 52.3% |
| 5 | 10,323 | 21,314 | 45 | 1.42 | 0.11 | 4.56 | 7.01× | 0.33 | 2.43 | 0.06 | 6,658, 12,969 | 96.0% | 67.4% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.37 | 2.72 | 11.76× | 0.23 | 10.35 | 0.14 | 6,769, 13,844 | 97.5% | 47.4% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.14 | 4.49 | 7.13× | 0.46 | 2.97 | 0.35 | 5,431, 11,517 | 66.4% | 69.1% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.16 | 2.44 | 13.13× | 0.19 | 4.25 | 0.30 | 2,207, 9,450 | 90.9% | 19.5% |
| 9 | 739 | 67,518 | 97 | 0.06 | 0.30 | 2.96 | 10.82× | 5.32 | 2.01 | 1.20 | 4,046, 8,484 | 72.1% | 53.1% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.15 | 4.68 | 6.84× | 0.37 | 3.75 | 0.09 | 4,169, 7,721 | 96.2% | 48.1% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.14 | 2.43 | 13.19× | 0.53 | 3.33 | 0.14 | 1,295, 4,865 | 94.9% | 33.2% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.10 | 4.40 | 7.27× | 0.28 | 2.54 | 0.06 | 3,016, 5,864 | 96.4% | 14.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.37, median 0.42, most 0.46.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 2: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.69 | 39.9% | 13.51 | 2.88 | 136.04 | 0.02 |
| phase_a | 2.23 | 18.9% | 69.70 | 31.29 | 0.00 | 0.01 |
| insert | 1.31 | 11.1% | 13.88 | 10.60 | 0.00 | 0.90 |
| select | 1.02 | 8.6% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.75 | 6.4% | 0.75 | 1.00 | 0.00 | 0.75 |
| serial_pass | 0.51 | 4.3% | 0.51 | 1.00 | 0.00 | 0.51 |
| symbolic_scan | 0.28 | 2.3% | 4.14 | 15.03 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.08 | 30.29 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.49 | 3.78 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.3% | 0.10 | 2.47 | 0.01 | 0.04 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.76 s, busy 110.78 thread-s, spinning 136.12 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 2

- Call 12.03 s, CPU 115.98 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.09 s (42.3% of the call), 515,903 events, tally 0.02 s.
- **Computing: 2.83 of 32 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 31.25.
- Bound: 0.45 s of cascade wall if the same compute seconds ran on every worker, **11.32×** on the cascade and 1.63× on the call.
- Before a claim's first wait: 7.52 thread-s of compute, **52.3% of all compute**; 18,344 claims, 68.3% never waited, and the first wait was for the frontier in 3,133 and for an earlier row in 2,684.
- Waits: spinning 0.32 thread-s, yielding 147.70 thread-s (91.0% of the pass); 95.1% of the wall had a row no worker held, and 97.2% of the waits inside a claim and 0.1% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.16 | 0.1% |
| taking | 0.08 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 3.41 | 2.1% |
| compute | 14.39 | 8.8% |
| announcement_spin | 0.14 | 0.1% |
| announcement_yield | 61.14 | 37.6% |
| final_spin | 0.17 | 0.1% |
| final_yield | 83.16 | 51.1% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.05 | 0.9% | 60.2% |
| 1 | 3.15 | 61.8% | 93.4% |
| 2 | 0.62 | 12.3% | 98.3% |
| 3 | 0.37 | 7.3% | 98.8% |
| 4 | 0.23 | 4.5% | 99.5% |
| 5 | 0.10 | 1.9% | 99.7% |
| 6 | 0.06 | 1.1% | 99.8% |
| 7 | 0.08 | 1.5% | 99.5% |
| 8 | 0.07 | 1.3% | 98.7% |
| 9 | 0.05 | 1.0% | 91.2% |
| 10 | 0.03 | 0.6% | 99.7% |
| 11 | 0.03 | 0.6% | 98.2% |
| 12 | 0.05 | 1.0% | 100.0% |
| 13 | 0.04 | 0.8% | 99.9% |
| 14 | 0.03 | 0.6% | 99.5% |
| 15 | 0.01 | 0.3% | 99.8% |
| 16 | 0.01 | 0.3% | 99.9% |
| 17 | 0.01 | 0.1% | 99.7% |
| 18 | 0.01 | 0.1% | 99.9% |
| 19 | 0.01 | 0.1% | 100.0% |
| 20 | 0.00 | 0.1% | 99.9% |
| 21 | 0.00 | 0.1% | 100.0% |
| 22 | 0.01 | 0.1% | 100.0% |
| 23 | 0.01 | 0.1% | 100.0% |
| 24 | 0.01 | 0.2% | 100.0% |
| 25 | 0.00 | 0.1% | 100.0% |
| 26 | 0.01 | 0.1% | 100.0% |
| 27 | 0.01 | 0.1% | 100.0% |
| 28 | 0.00 | 0.0% | 100.0% |
| 29 | 0.00 | 0.0% | 100.0% |
| 30 | 0.02 | 0.3% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.03 | 0.6% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.09 | 2.60 | 12.33× | 1.92 | 0.52 | 0.21 | 1,314, 2,296 | 81.1% | 46.5% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.27 | 2.63 | 12.18× | 47.49 | 48.12 | 0.41 | 19,377, 38,715 | 99.2% | 55.3% |
| 5 | 10,323 | 21,314 | 45 | 1.39 | 0.15 | 3.29 | 9.74× | 1.12 | 3.02 | 0.09 | 7,236, 10,202 | 96.0% | 65.8% |
| 6 | 1,507 | 38,443 | 65 | 0.14 | 0.42 | 2.49 | 12.83× | 1.04 | 11.10 | 0.16 | 7,179, 11,445 | 97.4% | 47.5% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.17 | 4.32 | 7.40× | 0.93 | 3.46 | 0.39 | 5,976, 9,351 | 70.6% | 72.4% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.17 | 2.28 | 14.04× | 0.38 | 4.44 | 0.32 | 1,742, 3,554 | 91.3% | 20.8% |
| 9 | 739 | 67,518 | 97 | 0.06 | 0.33 | 3.15 | 10.15× | 5.89 | 2.33 | 1.24 | 4,312, 7,335 | 74.2% | 53.3% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.18 | 5.14 | 6.22× | 0.80 | 4.02 | 0.11 | 4,143, 6,011 | 95.9% | 48.8% |
| 11 | 459 | 38,584 | 105 | 0.05 | 0.15 | 2.35 | 13.59× | 0.67 | 3.53 | 0.17 | 1,211, 2,595 | 94.0% | 33.0% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.12 | 4.01 | 7.98× | 0.46 | 2.69 | 0.08 | 2,933, 4,569 | 95.2% | 14.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.38, median 0.46, most 0.53.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 2: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 5.09 | 42.3% | 14.46 | 2.84 | 148.02 | 0.01 |
| phase_a | 2.22 | 18.4% | 69.24 | 31.20 | 0.00 | 0.01 |
| insert | 1.30 | 10.8% | 13.83 | 10.63 | 0.00 | 0.89 |
| select | 0.99 | 8.2% | 0.99 | 1.00 | 0.00 | 0.99 |
| setup | 0.74 | 6.1% | 0.74 | 1.00 | 0.00 | 0.74 |
| serial_pass | 0.49 | 4.1% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_rest | 0.27 | 2.2% | 0.26 | 0.98 | 0.00 | 0.27 |
| symbolic_search | 0.26 | 2.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| interreduction_sweep | 0.20 | 1.7% | 6.08 | 30.31 | 0.00 | 0.01 |
| symbolic_scan | 0.20 | 1.6% | 3.81 | 19.46 | 0.05 | 0.08 |
| symbolic_order | 0.13 | 1.1% | 0.47 | 3.61 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| symbolic_fix | 0.03 | 0.3% | 0.08 | 2.49 | 0.01 | 0.03 |
| other | 0.03 | 0.2% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 12.03 s, busy 110.80 thread-s, spinning 148.09 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 2

- Call 49.13 s, CPU 369.68 s, digest `13922870c9db`; 15 ranked batches, cascade wall 12.16 s (24.7% of the call), 198,783 events, tally 0.00 s.
- **Computing: 2.66 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.97.
- Bound: 4.05 s of cascade wall if the same compute seconds ran on every worker, **3.00×** on the cascade and 1.20× on the call.
- Before a claim's first wait: 20.72 thread-s of compute, **63.9% of all compute**; 22,484 claims, 67.0% never waited, and the first wait was for the frontier in 1,861 and for an earlier row in 5,564.
- Waits: spinning 0.06 thread-s, yielding 64.71 thread-s (66.6% of the pass); 99.4% of the wall had a row no worker held, and 99.7% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.06 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.21 | 0.2% |
| compute | 32.39 | 33.3% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 11.57 | 11.9% |
| final_spin | 0.05 | 0.0% |
| final_yield | 52.92 | 54.4% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 89.8% |
| 1 | 6.96 | 57.3% | 99.0% |
| 2 | 1.57 | 12.9% | 99.9% |
| 3 | 0.86 | 7.1% | 99.9% |
| 4 | 0.25 | 2.1% | 100.0% |
| 5 | 0.27 | 2.2% | 99.9% |
| 6 | 0.14 | 1.1% | 100.0% |
| 7 | 0.31 | 2.5% | 100.0% |
| 8 | 1.80 | 14.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.08 | 0.12 | 6.01 | 1.33× | 0.10 | 0.14 | 0.00 | 785, 1,825 | 99.9% | 84.0% |
| 4 | 3,215 | 18,832 | 1,249 | 1.69 | 8.92 | 2.66 | 3.01× | 8.89 | 38.73 | 0.00 | 7,311, 15,126 | 100.0% | 63.0% |
| 5 | 10,323 | 21,314 | 45 | 22.07 | 0.28 | 3.04 | 2.63× | 0.08 | 1.29 | 0.01 | 948, 2,187 | 99.1% | 72.4% |
| 6 | 1,507 | 38,443 | 65 | 1.95 | 0.83 | 2.17 | 3.69× | 0.08 | 4.76 | 0.01 | 1,016, 2,389 | 99.5% | 58.3% |
| 7 | 1,086 | 102,223 | 100 | 1.61 | 0.28 | 3.47 | 2.30× | 0.06 | 1.17 | 0.01 | 795, 1,822 | 98.6% | 79.7% |
| 8 | 845 | 109,072 | 72 | 1.21 | 0.31 | 2.21 | 3.62× | 0.00 | 1.77 | 0.01 | 924, 2,054 | 98.8% | 54.0% |
| 9 | 739 | 67,518 | 97 | 0.95 | 0.71 | 2.31 | 3.47× | 2.16 | 1.69 | 0.12 | 688, 1,514 | 93.4% | 61.3% |
| 10 | 423 | 60,687 | 126 | 0.71 | 0.23 | 3.45 | 2.32× | 0.08 | 0.95 | 0.00 | 695, 1,591 | 99.4% | 76.4% |
| 11 | 459 | 38,584 | 105 | 0.63 | 0.32 | 2.05 | 3.89× | 0.07 | 1.82 | 0.00 | 688, 1,572 | 99.6% | 58.9% |
| 12 | 326 | 37,958 | 81 | 0.29 | 0.15 | 3.37 | 2.38× | 0.03 | 0.64 | 0.00 | 561, 1,277 | 99.4% | 64.2% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 4.01, median 4.04, most 4.11.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 2: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 31.38 | 63.9% | 250.68 | 7.99 | 0.00 | 0.01 |
| cascade | 12.16 | 24.7% | 32.40 | 2.67 | 64.77 | 0.01 |
| insert | 2.07 | 4.2% | 11.31 | 5.46 | 0.00 | 0.74 |
| select | 1.00 | 2.0% | 1.00 | 1.00 | 0.00 | 1.00 |
| interreduction_sweep | 0.86 | 1.8% | 6.72 | 7.77 | 0.00 | 0.03 |
| serial_pass | 0.41 | 0.8% | 0.41 | 1.00 | 0.00 | 0.41 |
| symbolic_scan | 0.36 | 0.7% | 2.64 | 7.25 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 0.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| setup | 0.22 | 0.4% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_rest | 0.16 | 0.3% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.3% | 0.41 | 2.81 | 0.00 | 0.11 |

8 workers; wall 49.13 s, busy 306.33 thread-s, spinning 64.81 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 2

- Call 24.12 s, CPU 641.65 s, digest `13922870c9db`; 15 ranked batches, cascade wall 11.51 s (47.7% of the call), 716,492 events, tally 0.03 s.
- **Computing: 2.98 of 32 workers on average** (median 1, 90% of the wall at or under 9); inside a claim 31.56.
- Bound: 1.07 s of cascade wall if the same compute seconds ran on every worker, **10.73×** on the cascade and 1.76× on the call.
- Before a claim's first wait: 19.00 thread-s of compute, **55.3% of all compute**; 22,484 claims, 59.8% never waited, and the first wait was for the frontier in 4,099 and for an earlier row in 4,929.
- Waits: spinning 0.38 thread-s, yielding 333.19 thread-s (90.6% of the pass); 96.9% of the wall had a row no worker held, and 98.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.28 | 0.1% |
| taking | 0.09 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 4.49 | 1.2% |
| compute | 34.35 | 9.3% |
| announcement_spin | 0.12 | 0.0% |
| announcement_yield | 129.35 | 35.1% |
| final_spin | 0.23 | 0.1% |
| final_yield | 199.36 | 54.1% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 81.2% |
| 1 | 7.49 | 65.0% | 95.4% |
| 2 | 1.36 | 11.8% | 99.7% |
| 3 | 0.77 | 6.7% | 99.7% |
| 4 | 0.30 | 2.6% | 99.8% |
| 5 | 0.22 | 1.9% | 99.7% |
| 6 | 0.06 | 0.5% | 99.8% |
| 7 | 0.05 | 0.4% | 99.7% |
| 8 | 0.08 | 0.7% | 99.9% |
| 9 | 0.09 | 0.8% | 94.1% |
| 10 | 0.15 | 1.3% | 99.9% |
| 11 | 0.16 | 1.4% | 100.0% |
| 12 | 0.17 | 1.5% | 100.0% |
| 13 | 0.16 | 1.4% | 100.0% |
| 14 | 0.13 | 1.2% | 100.0% |
| 15 | 0.05 | 0.4% | 99.9% |
| 16 | 0.02 | 0.2% | 99.8% |
| 17 | 0.01 | 0.1% | 99.6% |
| 18 | 0.01 | 0.1% | 99.7% |
| 19 | 0.01 | 0.1% | 99.8% |
| 20 | 0.01 | 0.1% | 99.7% |
| 21 | 0.01 | 0.1% | 99.6% |
| 22 | 0.01 | 0.1% | 99.6% |
| 23 | 0.00 | 0.0% | 99.1% |
| 24 | 0.01 | 0.1% | 99.6% |
| 25 | 0.00 | 0.0% | 99.3% |
| 26 | 0.01 | 0.1% | 99.8% |
| 27 | 0.01 | 0.1% | 99.9% |
| 28 | 0.05 | 0.4% | 100.0% |
| 29 | 0.01 | 0.1% | 99.9% |
| 30 | 0.01 | 0.1% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.09 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 8.60 | 2.88 | 11.10× | 111.99 | 138.50 | 0.02 | 33,099, 62,813 | 100.0% | 56.8% |
| 5 | 10,323 | 21,314 | 45 | 5.87 | 0.25 | 3.98 | 8.04× | 0.85 | 5.90 | 0.17 | 6,887, 12,495 | 95.4% | 65.6% |
| 6 | 1,507 | 38,443 | 65 | 0.52 | 0.77 | 2.51 | 12.73× | 0.58 | 21.85 | 0.24 | 6,924, 13,566 | 97.9% | 47.3% |
| 7 | 1,086 | 102,223 | 100 | 0.42 | 0.23 | 4.67 | 6.85× | 0.50 | 5.06 | 0.68 | 5,476, 11,273 | 58.3% | 69.7% |
| 8 | 845 | 109,072 | 72 | 0.31 | 0.30 | 2.62 | 12.21× | 0.24 | 8.31 | 0.24 | 5,346, 11,261 | 94.7% | 29.9% |
| 9 | 739 | 67,518 | 97 | 0.25 | 0.64 | 2.75 | 11.63× | 12.26 | 3.57 | 2.75 | 4,364, 8,271 | 70.5% | 52.6% |
| 10 | 423 | 60,687 | 126 | 0.19 | 0.19 | 4.69 | 6.82× | 0.55 | 4.47 | 0.09 | 3,891, 7,723 | 96.5% | 48.9% |
| 11 | 459 | 38,584 | 105 | 0.17 | 0.30 | 2.37 | 13.50× | 0.41 | 8.28 | 0.08 | 3,663, 7,379 | 98.2% | 55.8% |
| 12 | 326 | 37,958 | 81 | 0.08 | 0.12 | 4.50 | 7.12× | 0.31 | 3.00 | 0.06 | 2,864, 5,857 | 96.6% | 14.5% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.00, median 1.07, most 1.14.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 2: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 11.52 | 47.8% | 34.44 | 2.99 | 333.57 | 0.02 |
| phase_a | 8.32 | 34.5% | 264.27 | 31.78 | 0.00 | 0.01 |
| insert | 1.32 | 5.5% | 14.08 | 10.66 | 0.00 | 0.91 |
| select | 1.01 | 4.2% | 1.01 | 1.00 | 0.00 | 1.01 |
| serial_pass | 0.43 | 1.8% | 0.43 | 1.00 | 0.00 | 0.43 |
| symbolic_scan | 0.27 | 1.1% | 4.03 | 14.96 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 1.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.24 | 1.0% | 0.24 | 0.97 | 0.00 | 0.24 |
| interreduction_sweep | 0.23 | 0.9% | 6.92 | 30.27 | 0.00 | 0.01 |
| setup | 0.23 | 0.9% | 0.23 | 1.00 | 0.00 | 0.23 |
| symbolic_order | 0.13 | 0.5% | 0.46 | 3.60 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.2% | 0.05 | 1.00 | 0.00 | 0.05 |

32 workers; wall 24.12 s, busy 326.59 thread-s, spinning 333.65 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0

- Call 817.15 s, CPU 23,509.98 s, digest `b7363eeebc66`; 16 ranked batches, cascade wall 524.38 s (64.2% of the call), 1,853,386 events, tally 0.07 s.
- **Computing: 3.09 of 32 workers on average** (median 1, 90% of the wall at or under 2); inside a claim 31.73.
- Bound: 50.71 s of cascade wall if the same compute seconds ran on every worker, **10.34×** on the cascade and 2.38× on the call.
- Before a claim's first wait: 1,003.85 thread-s of compute, **61.9% of all compute**; 30,142 claims, 47.9% never waited, and the first wait was for the frontier in 6,116 and for an earlier row in 9,579.
- Waits: spinning 1.45 thread-s, yielding 15,151.89 thread-s (90.3% of the pass); 98.3% of the wall had a row no worker held, and 99.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 3.94 | 0.0% |
| taking | 0.06 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 137.62 | 0.8% |
| compute | 1,622.78 | 9.7% |
| announcement_spin | 0.37 | 0.0% |
| announcement_yield | 5,830.90 | 34.7% |
| final_spin | 1.04 | 0.0% |
| final_yield | 9,183.37 | 54.7% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.0% | 88.4% |
| 1 | 380.36 | 72.5% | 97.9% |
| 2 | 100.27 | 19.1% | 99.0% |
| 3 | 3.18 | 0.6% | 99.8% |
| 4 | 1.25 | 0.2% | 99.9% |
| 5 | 1.19 | 0.2% | 98.9% |
| 6 | 0.93 | 0.2% | 99.5% |
| 7 | 0.89 | 0.2% | 99.7% |
| 8 | 0.89 | 0.2% | 99.5% |
| 9 | 0.82 | 0.2% | 99.3% |
| 10 | 0.59 | 0.1% | 99.2% |
| 11 | 0.68 | 0.1% | 99.7% |
| 12 | 0.49 | 0.1% | 99.8% |
| 13 | 0.55 | 0.1% | 99.9% |
| 14 | 0.39 | 0.1% | 99.1% |
| 15 | 0.40 | 0.1% | 98.9% |
| 16 | 0.44 | 0.1% | 99.2% |
| 17 | 0.35 | 0.1% | 99.1% |
| 18 | 0.35 | 0.1% | 98.0% |
| 19 | 0.33 | 0.1% | 99.8% |
| 20 | 0.39 | 0.1% | 97.8% |
| 21 | 0.41 | 0.1% | 99.6% |
| 22 | 0.43 | 0.1% | 99.9% |
| 23 | 0.62 | 0.1% | 97.2% |
| 24 | 0.30 | 0.1% | 98.3% |
| 25 | 0.25 | 0.0% | 99.9% |
| 26 | 0.19 | 0.0% | 99.8% |
| 27 | 0.22 | 0.0% | 99.8% |
| 28 | 0.26 | 0.1% | 99.7% |
| 29 | 0.31 | 0.1% | 99.9% |
| 30 | 0.44 | 0.1% | 99.4% |
| 31 | 0.47 | 0.1% | 99.3% |
| 32 | 25.73 | 4.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 6 | 8,886 | 83,100 | 776 | 1.53 | 6.70 | 4.01 | 7.98× | 17.02 | 170.19 | 0.45 | 23,264, 118,101 | 99.5% | 65.5% |
| 7 | 16,076 | 98,910 | 0 | 6.32 | 197.36 | 1.63 | 19.65× | 5,285.55 | 618.30 | 88.45 | 13,953, 36,357 | 97.1% | 25.8% |
| 8 | 19,284 | 182,828 | 1,254 | 32.34 | 261.49 | 2.54 | 12.62× | 406.87 | 7,250.92 | 44.77 | 63,142, 134,420 | 98.8% | 54.9% |
| 9 | 29,832 | 214,899 | 0 | 82.51 | 47.86 | 11.68 | 2.74× | 97.96 | 873.54 | 1.26 | 11,698, 39,018 | 99.8% | 89.5% |
| 10 | 4,368 | 63,587 | 0 | 19.15 | 8.66 | 4.81 | 6.66× | 1.20 | 234.13 | 0.16 | 18,764, 45,708 | 99.9% | 75.8% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 48.27, median 50.39, most 53.19.

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 524.39 | 64.2% | 1,622.85 | 3.09 | 15,153.33 | 0.13 |
| phase_a | 153.47 | 18.8% | 4,871.06 | 31.74 | 0.01 | 0.52 |
| insert | 63.23 | 7.7% | 1,418.69 | 22.44 | 0.00 | 19.28 |
| select | 18.81 | 2.3% | 18.81 | 1.00 | 0.00 | 18.81 |
| interreduction_sweep | 17.64 | 2.2% | 551.16 | 31.25 | 0.00 | 0.42 |
| serial_pass | 14.49 | 1.8% | 14.49 | 1.00 | 0.00 | 14.49 |
| setup | 13.61 | 1.7% | 13.61 | 1.00 | 0.00 | 13.61 |
| symbolic_scan | 5.91 | 0.7% | 89.49 | 15.15 | 1.47 | 3.16 |
| symbolic_rest | 2.44 | 0.3% | 2.43 | 0.99 | 0.00 | 2.44 |

32 workers; wall 817.15 s, busy 8,614.30 thread-s, spinning 15,154.86 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-8x8-s1, 32 workers, `b8-sleep`, repetition 0

- Call 817.11 s, CPU 9,108.19 s, digest `b7363eeebc66`; 16 ranked batches, cascade wall 524.77 s (64.2% of the call), 1,504,625 events, tally 0.05 s.
- **Computing: 3.15 of 32 workers on average** (median 1, 90% of the wall at or under 2); inside a claim 31.73.
- Bound: 51.69 s of cascade wall if the same compute seconds ran on every worker, **10.15×** on the cascade and 2.38× on the call.
- Before a claim's first wait: 1,035.79 thread-s of compute, **62.6% of all compute**; 30,142 claims, 47.7% never waited, and the first wait was for the frontier in 6,908 and for an earlier row in 8,867.
- Waits: spinning 1.03 thread-s, yielding 15,133.78 thread-s (90.1% of the pass); 98.3% of the wall had a row no worker held, and 99.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 3.74 | 0.0% |
| taking | 0.06 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 136.77 | 0.8% |
| compute | 1,654.11 | 9.9% |
| announcement_spin | 0.42 | 0.0% |
| announcement_yield | 5,844.42 | 34.8% |
| final_spin | 0.61 | 0.0% |
| final_yield | 9,152.59 | 54.5% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.03 | 0.0% | 72.8% |
| 1 | 379.80 | 72.4% | 97.9% |
| 2 | 97.96 | 18.7% | 99.0% |
| 3 | 3.41 | 0.6% | 99.9% |
| 4 | 1.56 | 0.3% | 99.5% |
| 5 | 1.43 | 0.3% | 99.8% |
| 6 | 1.22 | 0.2% | 99.9% |
| 7 | 1.04 | 0.2% | 99.9% |
| 8 | 0.99 | 0.2% | 99.8% |
| 9 | 0.96 | 0.2% | 98.8% |
| 10 | 0.72 | 0.1% | 99.4% |
| 11 | 0.75 | 0.1% | 99.2% |
| 12 | 0.60 | 0.1% | 99.6% |
| 13 | 0.60 | 0.1% | 99.7% |
| 14 | 0.50 | 0.1% | 99.2% |
| 15 | 0.57 | 0.1% | 99.7% |
| 16 | 0.64 | 0.1% | 99.8% |
| 17 | 0.45 | 0.1% | 99.9% |
| 18 | 0.61 | 0.1% | 98.9% |
| 19 | 0.45 | 0.1% | 99.6% |
| 20 | 0.38 | 0.1% | 99.8% |
| 21 | 0.45 | 0.1% | 98.8% |
| 22 | 0.51 | 0.1% | 99.9% |
| 23 | 0.52 | 0.1% | 99.8% |
| 24 | 0.73 | 0.1% | 99.9% |
| 25 | 0.25 | 0.0% | 99.9% |
| 26 | 0.35 | 0.1% | 99.0% |
| 27 | 0.32 | 0.1% | 100.0% |
| 28 | 0.39 | 0.1% | 99.9% |
| 29 | 0.48 | 0.1% | 99.9% |
| 30 | 0.43 | 0.1% | 100.0% |
| 31 | 0.63 | 0.1% | 99.2% |
| 32 | 25.03 | 4.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 6 | 8,886 | 83,100 | 776 | 1.53 | 7.16 | 4.54 | 7.05× | 21.14 | 174.88 | 0.49 | 23,180, 55,918 | 99.5% | 72.5% |
| 7 | 16,076 | 98,910 | 0 | 6.27 | 196.97 | 1.62 | 19.77× | 5,278.89 | 615.87 | 87.74 | 13,858, 28,042 | 97.1% | 25.9% |
| 8 | 19,284 | 182,828 | 1,254 | 32.39 | 261.26 | 2.58 | 12.42× | 411.94 | 7,229.10 | 44.41 | 50,924, 116,787 | 98.8% | 55.4% |
| 9 | 29,832 | 214,899 | 0 | 82.99 | 47.93 | 11.75 | 2.72× | 99.93 | 869.20 | 1.50 | 13,498, 31,147 | 99.8% | 89.4% |
| 10 | 4,368 | 63,587 | 0 | 19.76 | 8.85 | 6.10 | 5.25× | 5.93 | 223.25 | 0.14 | 23,712, 45,465 | 99.9% | 81.9% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 48.58, median 51.88, most 53.97.

### babybear/bilinear-8x8-s1, 32 workers, `b8-sleep`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 524.78 | 64.2% | 1,654.14 | 3.15 | 15,134.82 | 0.13 |
| phase_a | 154.30 | 18.9% | 4,898.72 | 31.75 | 0.01 | 0.52 |
| insert | 62.54 | 7.7% | 1,395.25 | 22.31 | 0.00 | 19.33 |
| select | 18.79 | 2.3% | 18.79 | 1.00 | 0.00 | 18.79 |
| interreduction_sweep | 17.61 | 2.2% | 549.31 | 31.20 | 0.00 | 0.44 |
| serial_pass | 14.27 | 1.7% | 14.27 | 1.00 | 0.00 | 14.27 |
| setup | 13.04 | 1.6% | 13.04 | 1.00 | 0.00 | 13.04 |
| symbolic_scan | 6.07 | 0.7% | 90.57 | 14.92 | 1.53 | 3.30 |
| symbolic_rest | 2.38 | 0.3% | 2.37 | 0.99 | 0.00 | 2.38 |

32 workers; wall 817.11 s, busy 8,648.38 thread-s, spinning 15,136.41 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-8x8-s1, 32 workers, `g8-census`, repetition 0

- Call 2,671.54 s, CPU 82,587.20 s, digest `91fbdf8d176d`; 16 ranked batches, cascade wall 1,846.37 s (69.1% of the call), 3,902,188 events, tally 0.14 s.
- **Computing: 3.17 of 32 workers on average** (median 1, 90% of the wall at or under 2); inside a claim 31.95.
- Bound: 183.17 s of cascade wall if the same compute seconds ran on every worker, **10.08×** on the cascade and 2.65× on the call.
- Before a claim's first wait: 3,850.62 thread-s of compute, **65.7% of all compute**; 91,053 claims, 50.8% never waited, and the first wait was for the frontier in 18,345 and for an earlier row in 26,459.
- Waits: spinning 2.09 thread-s, yielding 53,214.11 thread-s (90.1% of the pass); 99.7% of the wall had a row no worker held, and 99.8% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 5.88 | 0.0% |
| taking | 0.12 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 91.85 | 0.2% |
| compute | 5,861.49 | 9.9% |
| announcement_spin | 0.79 | 0.0% |
| announcement_yield | 13,947.84 | 23.6% |
| final_spin | 1.26 | 0.0% |
| final_yield | 39,174.43 | 66.3% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.04 | 0.0% | 96.6% |
| 1 | 1,222.78 | 66.2% | 99.5% |
| 2 | 461.34 | 25.0% | 99.9% |
| 3 | 6.11 | 0.3% | 99.9% |
| 4 | 3.54 | 0.2% | 99.7% |
| 5 | 9.63 | 0.5% | 99.8% |
| 6 | 3.51 | 0.2% | 99.8% |
| 7 | 22.67 | 1.2% | 97.9% |
| 8 | 1.54 | 0.1% | 98.4% |
| 9 | 1.57 | 0.1% | 99.1% |
| 10 | 1.06 | 0.1% | 99.8% |
| 11 | 0.91 | 0.0% | 100.0% |
| 12 | 0.89 | 0.0% | 99.8% |
| 13 | 0.97 | 0.1% | 100.0% |
| 14 | 1.04 | 0.1% | 99.6% |
| 15 | 0.80 | 0.0% | 99.9% |
| 16 | 0.87 | 0.0% | 100.0% |
| 17 | 0.92 | 0.0% | 99.1% |
| 18 | 0.55 | 0.0% | 95.7% |
| 19 | 0.67 | 0.0% | 98.7% |
| 20 | 0.84 | 0.0% | 99.4% |
| 21 | 0.53 | 0.0% | 99.6% |
| 22 | 0.51 | 0.0% | 99.3% |
| 23 | 0.58 | 0.0% | 100.0% |
| 24 | 0.76 | 0.0% | 100.0% |
| 25 | 0.82 | 0.0% | 99.2% |
| 26 | 0.66 | 0.0% | 99.8% |
| 27 | 0.59 | 0.0% | 100.0% |
| 28 | 0.72 | 0.0% | 99.8% |
| 29 | 0.66 | 0.0% | 100.0% |
| 30 | 0.82 | 0.0% | 100.0% |
| 31 | 0.85 | 0.0% | 100.0% |
| 32 | 96.62 | 5.2% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 7 | 16,076 | 98,910 | 0 | 37.96 | 568.23 | 1.91 | 16.75× | 13,034.58 | 4,026.53 | 34.96 | 63,921, 135,865 | 99.6% | 29.7% |
| 8 | 19,284 | 182,828 | 1,254 | 175.92 | 1,071.81 | 2.37 | 13.48× | 765.03 | 30,931.06 | 54.08 | 213,266, 373,091 | 99.7% | 57.8% |
| 9 | 29,832 | 214,899 | 0 | 413.43 | 170.31 | 11.81 | 2.71× | 74.60 | 3,362.92 | 1.24 | 65,621, 114,596 | 100.0% | 93.3% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 179.83, median 182.88, most 187.35.

### goldilocks/bilinear-8x8-s1, 32 workers, `g8-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 1,846.37 | 69.1% | 5,861.64 | 3.17 | 53,216.18 | 0.19 |
| phase_a | 689.96 | 25.8% | 22,023.41 | 31.92 | 0.00 | 0.59 |
| insert | 62.49 | 2.3% | 1,419.03 | 22.71 | 0.00 | 18.53 |
| interreduction_sweep | 21.89 | 0.8% | 686.35 | 31.35 | 0.00 | 0.45 |
| select | 19.14 | 0.7% | 19.14 | 1.00 | 0.00 | 19.14 |
| serial_pass | 14.07 | 0.5% | 14.07 | 1.00 | 0.00 | 14.07 |
| setup | 6.12 | 0.2% | 6.12 | 1.00 | 0.00 | 6.12 |
| symbolic_scan | 5.79 | 0.2% | 87.17 | 15.05 | 1.49 | 3.12 |

32 workers; wall 2,671.54 s, busy 30,131.14 thread-s, spinning 53,217.74 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-idle`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.67 | 38.1% | 53.17 | 7.97 | 0.00 | 0.01 |
| cascade | 4.60 | 26.3% | 11.47 | 2.50 | 25.24 | 0.01 |
| insert | 2.06 | 11.8% | 11.20 | 5.43 | 0.00 | 0.74 |
| select | 1.00 | 5.7% | 1.00 | 1.00 | 0.00 | 1.00 |
| setup | 0.91 | 5.2% | 0.91 | 1.00 | 0.00 | 0.91 |
| interreduction_sweep | 0.77 | 4.4% | 6.02 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.47 | 2.7% | 0.47 | 1.00 | 0.00 | 0.47 |
| symbolic_scan | 0.36 | 2.1% | 2.62 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.15 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.8% | 0.40 | 2.80 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.49 s, busy 87.80 thread-s, spinning 25.28 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 0

- Call 17.45 s, CPU 112.54 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.57 s (26.2% of the call), 169,318 events, tally 0.00 s.
- **Computing: 2.50 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.96.
- Bound: 1.43 s of cascade wall if the same compute seconds ran on every worker, **3.20×** on the cascade and 1.22× on the call.
- Before a claim's first wait: 6.92 thread-s of compute, **60.6% of all compute**; 17,467 claims, 73.8% never waited, and the first wait was for the frontier in 1,127 and for an earlier row in 3,454.
- Waits: spinning 0.05 thread-s, yielding 25.01 thread-s (68.6% of the pass); 99.0% of the wall had a row no worker held, and 99.4% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.13 | 0.3% |
| compute | 11.43 | 31.3% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 7.84 | 21.5% |
| final_spin | 0.05 | 0.1% |
| final_yield | 17.04 | 46.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 93.9% |
| 1 | 2.59 | 56.7% | 98.3% |
| 2 | 0.68 | 14.8% | 99.9% |
| 3 | 0.30 | 6.5% | 99.9% |
| 4 | 0.22 | 4.8% | 100.0% |
| 5 | 0.06 | 1.3% | 99.7% |
| 6 | 0.13 | 2.8% | 100.0% |
| 7 | 0.11 | 2.5% | 100.0% |
| 8 | 0.48 | 10.5% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.07 | 3.18 | 2.52× | 0.20 | 0.12 | 0.00 | 436, 1,760 | 99.2% | 60.8% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.05 | 2.47 | 3.24× | 6.53 | 10.31 | 0.00 | 4,027, 10,876 | 100.0% | 59.0% |
| 5 | 10,323 | 21,314 | 45 | 4.65 | 0.11 | 3.18 | 2.52× | 0.02 | 0.50 | 0.00 | 1,140, 2,497 | 99.2% | 72.9% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.38 | 2.26 | 3.54× | 0.04 | 2.13 | 0.01 | 1,227, 2,662 | 99.5% | 59.8% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.15 | 3.33 | 2.40× | 0.04 | 0.67 | 0.01 | 1,116, 2,450 | 98.5% | 77.6% |
| 8 | 845 | 109,072 | 72 | 0.25 | 0.16 | 2.01 | 3.98× | 0.00 | 0.93 | 0.02 | 489, 2,676 | 96.0% | 46.5% |
| 9 | 739 | 67,518 | 97 | 0.19 | 0.31 | 2.37 | 3.38× | 0.90 | 0.79 | 0.05 | 1,001, 1,954 | 93.8% | 62.2% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.11 | 3.18 | 2.52× | 0.03 | 0.51 | 0.01 | 407, 1,821 | 97.1% | 69.6% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.14 | 2.04 | 3.92× | 0.03 | 0.79 | 0.01 | 394, 1,736 | 98.3% | 57.0% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.07 | 3.10 | 2.58× | 0.02 | 0.32 | 0.01 | 304, 1,372 | 96.7% | 59.7% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.41, median 1.43, most 1.45.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.65 | 38.1% | 53.03 | 7.97 | 0.00 | 0.01 |
| cascade | 4.57 | 26.2% | 11.44 | 2.50 | 25.06 | 0.01 |
| insert | 2.06 | 11.8% | 11.17 | 5.43 | 0.00 | 0.74 |
| select | 1.03 | 5.9% | 1.03 | 1.00 | 0.00 | 1.03 |
| setup | 0.88 | 5.0% | 0.88 | 1.00 | 0.00 | 0.88 |
| interreduction_sweep | 0.78 | 4.4% | 6.03 | 7.77 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.7% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.37 | 2.1% | 2.65 | 7.22 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.15 | 0.9% | 0.15 | 0.99 | 0.00 | 0.15 |
| symbolic_order | 0.15 | 0.8% | 0.40 | 2.79 | 0.00 | 0.11 |

8 workers; wall 17.45 s, busy 87.64 thread-s, spinning 25.11 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 0

- Call 17.96 s, CPU 89.21 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.07 s (28.2% of the call), 148,400 events, tally 0.00 s.
- **Computing: 2.32 of 8 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 7.95.
- Bound: 1.47 s of cascade wall if the same compute seconds ran on every worker, **3.45×** on the cascade and 1.25× on the call.
- Before a claim's first wait: 6.97 thread-s of compute, **59.2% of all compute**; 17,467 claims, 73.2% never waited, and the first wait was for the frontier in 2,040 and for an earlier row in 2,641.
- Waits: spinning 0.06 thread-s, yielding 28.69 thread-s (70.9% of the pass); 98.9% of the wall had a row no worker held, and 99.3% of the waits inside a claim and 0.4% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.03 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.17 | 0.4% |
| compute | 11.78 | 29.0% |
| announcement_spin | 0.02 | 0.1% |
| announcement_yield | 9.50 | 23.4% |
| final_spin | 0.03 | 0.1% |
| final_yield | 19.02 | 46.9% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.04 | 0.7% | 85.6% |
| 1 | 3.01 | 59.3% | 98.3% |
| 2 | 0.70 | 13.9% | 99.8% |
| 3 | 0.40 | 7.8% | 99.9% |
| 4 | 0.16 | 3.2% | 99.9% |
| 5 | 0.09 | 1.8% | 99.9% |
| 6 | 0.11 | 2.1% | 100.0% |
| 7 | 0.08 | 1.6% | 100.0% |
| 8 | 0.48 | 9.4% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.08 | 2.66 | 3.01× | 0.31 | 0.14 | 0.00 | 381, 572 | 98.7% | 58.8% |
| 4 | 3,215 | 18,832 | 1,249 | 0.37 | 3.30 | 2.34 | 3.42× | 7.33 | 11.39 | 0.01 | 3,920, 8,329 | 99.9% | 57.8% |
| 5 | 10,323 | 21,314 | 45 | 4.68 | 0.15 | 2.43 | 3.30× | 0.19 | 0.66 | 0.00 | 1,616, 2,390 | 99.2% | 69.6% |
| 6 | 1,507 | 38,443 | 65 | 0.43 | 0.43 | 2.06 | 3.88× | 0.19 | 2.36 | 0.01 | 1,583, 2,615 | 99.3% | 58.2% |
| 7 | 1,086 | 102,223 | 100 | 0.35 | 0.19 | 2.78 | 2.88× | 0.18 | 0.80 | 0.01 | 1,347, 2,123 | 98.1% | 75.9% |
| 8 | 845 | 109,072 | 72 | 0.25 | 0.18 | 1.88 | 4.26× | 0.04 | 1.03 | 0.02 | 408, 941 | 95.5% | 44.8% |
| 9 | 739 | 67,518 | 97 | 0.19 | 0.34 | 2.21 | 3.62× | 1.05 | 0.86 | 0.06 | 799, 1,607 | 93.9% | 61.0% |
| 10 | 423 | 60,687 | 126 | 0.15 | 0.13 | 2.98 | 2.69× | 0.05 | 0.57 | 0.01 | 298, 662 | 96.7% | 68.2% |
| 11 | 459 | 38,584 | 105 | 0.13 | 0.15 | 1.93 | 4.13× | 0.05 | 0.87 | 0.01 | 344, 727 | 97.9% | 55.4% |
| 12 | 326 | 37,958 | 81 | 0.06 | 0.08 | 2.84 | 2.82× | 0.04 | 0.36 | 0.01 | 225, 474 | 95.7% | 59.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.46, median 1.47, most 1.50.

### babybear/bilinear-4x12-s8014, 8 workers, `bb-sleep`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 6.67 | 37.1% | 53.19 | 7.97 | 0.00 | 0.01 |
| cascade | 5.07 | 28.2% | 11.79 | 2.32 | 28.75 | 0.01 |
| insert | 2.07 | 11.5% | 11.24 | 5.42 | 0.00 | 0.75 |
| select | 1.01 | 5.6% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.87 | 4.8% | 0.87 | 1.00 | 0.00 | 0.87 |
| interreduction_sweep | 0.78 | 4.3% | 6.04 | 7.76 | 0.00 | 0.02 |
| serial_pass | 0.48 | 2.7% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.36 | 2.0% | 2.62 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 1.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.16 | 0.9% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.8% | 0.41 | 2.85 | 0.00 | 0.11 |
| other | 0.04 | 0.2% | 0.04 | 1.00 | 0.00 | 0.04 |

8 workers; wall 17.96 s, busy 88.17 thread-s, spinning 28.79 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-idle`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.70 | 40.0% | 13.50 | 2.87 | 136.30 | 0.02 |
| phase_a | 2.23 | 19.0% | 69.58 | 31.17 | 0.01 | 0.01 |
| insert | 1.31 | 11.1% | 13.78 | 10.55 | 0.00 | 0.90 |
| select | 1.01 | 8.6% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.75 | 6.4% | 0.75 | 1.00 | 0.00 | 0.75 |
| serial_pass | 0.48 | 4.1% | 0.48 | 1.00 | 0.00 | 0.48 |
| symbolic_scan | 0.27 | 2.3% | 4.13 | 15.13 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.08 | 30.33 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.46 | 3.61 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.4% | 0.09 | 2.14 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.74 s, busy 110.49 thread-s, spinning 136.39 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0

- Call 11.70 s, CPU 237.57 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.66 s (39.8% of the call), 590,353 events, tally 0.02 s.
- **Computing: 2.87 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.23.
- Bound: 0.42 s of cascade wall if the same compute seconds ran on every worker, **11.14×** on the cascade and 1.57× on the call.
- Before a claim's first wait: 6.71 thread-s of compute, **50.2% of all compute**; 18,344 claims, 68.4% never waited, and the first wait was for the frontier in 2,011 and for an earlier row in 3,791.
- Waits: spinning 0.45 thread-s, yielding 134.71 thread-s (90.8% of the pass); 95.0% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.18 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 3.09 | 2.1% |
| compute | 13.37 | 9.0% |
| announcement_spin | 0.10 | 0.1% |
| announcement_yield | 53.11 | 35.7% |
| final_spin | 0.31 | 0.2% |
| final_yield | 78.51 | 52.8% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.1% | 70.5% |
| 1 | 2.91 | 62.4% | 92.9% |
| 2 | 0.65 | 13.9% | 98.6% |
| 3 | 0.33 | 7.1% | 99.2% |
| 4 | 0.20 | 4.3% | 99.2% |
| 5 | 0.08 | 1.7% | 99.1% |
| 6 | 0.08 | 1.6% | 99.1% |
| 7 | 0.05 | 1.0% | 99.8% |
| 8 | 0.04 | 0.8% | 99.0% |
| 9 | 0.04 | 0.8% | 87.5% |
| 10 | 0.03 | 0.5% | 98.9% |
| 11 | 0.01 | 0.2% | 99.0% |
| 12 | 0.02 | 0.5% | 89.4% |
| 13 | 0.03 | 0.7% | 99.7% |
| 14 | 0.03 | 0.7% | 99.8% |
| 15 | 0.03 | 0.6% | 99.6% |
| 16 | 0.02 | 0.5% | 99.8% |
| 17 | 0.01 | 0.2% | 98.6% |
| 18 | 0.00 | 0.1% | 98.8% |
| 19 | 0.01 | 0.1% | 99.2% |
| 20 | 0.00 | 0.1% | 98.8% |
| 21 | 0.00 | 0.0% | 98.2% |
| 22 | 0.00 | 0.0% | 98.9% |
| 23 | 0.00 | 0.0% | 98.8% |
| 24 | 0.01 | 0.1% | 99.8% |
| 25 | 0.00 | 0.1% | 99.5% |
| 26 | 0.00 | 0.1% | 99.7% |
| 27 | 0.01 | 0.1% | 99.7% |
| 28 | 0.01 | 0.1% | 99.9% |
| 29 | 0.01 | 0.2% | 99.9% |
| 30 | 0.01 | 0.2% | 100.0% |
| 31 | 0.01 | 0.1% | 100.0% |
| 32 | 0.04 | 0.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 3.01 | 10.64× | 1.58 | 0.46 | 0.22 | 1,477, 5,946 | 77.7% | 47.7% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.10 | 2.63 | 12.15× | 43.96 | 46.56 | 0.40 | 21,580, 53,750 | 99.2% | 52.5% |
| 5 | 10,323 | 21,314 | 45 | 1.38 | 0.11 | 4.75 | 6.74× | 0.35 | 2.44 | 0.06 | 6,623, 13,131 | 96.0% | 67.7% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.37 | 2.74 | 11.68× | 0.22 | 10.38 | 0.14 | 7,121, 13,836 | 97.5% | 47.3% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.14 | 4.45 | 7.19× | 0.34 | 3.02 | 0.36 | 5,590, 11,626 | 65.4% | 68.0% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.16 | 2.47 | 12.96× | 0.20 | 4.30 | 0.30 | 2,153, 9,042 | 91.4% | 20.9% |
| 9 | 739 | 67,518 | 97 | 0.06 | 0.30 | 2.95 | 10.86× | 5.31 | 2.01 | 1.20 | 3,972, 8,557 | 72.2% | 52.3% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.15 | 4.57 | 7.01× | 0.40 | 3.74 | 0.09 | 4,274, 7,817 | 96.2% | 48.9% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.13 | 2.48 | 12.91× | 0.47 | 3.32 | 0.15 | 1,273, 5,333 | 93.4% | 32.5% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.10 | 4.47 | 7.16× | 0.15 | 2.54 | 0.06 | 2,798, 5,739 | 96.2% | 15.1% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.36, median 0.42, most 0.47.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.66 | 39.8% | 13.47 | 2.89 | 135.16 | 0.02 |
| phase_a | 2.20 | 18.8% | 68.89 | 31.34 | 0.00 | 0.01 |
| insert | 1.31 | 11.2% | 13.82 | 10.54 | 0.00 | 0.90 |
| select | 1.02 | 8.7% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.73 | 6.3% | 0.73 | 1.00 | 0.00 | 0.73 |
| serial_pass | 0.51 | 4.4% | 0.51 | 1.00 | 0.00 | 0.51 |
| symbolic_scan | 0.28 | 2.4% | 4.18 | 15.02 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.24 | 2.1% | 0.24 | 0.97 | 0.00 | 0.24 |
| interreduction_sweep | 0.20 | 1.7% | 6.11 | 30.19 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.47 | 3.69 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.3% | 0.09 | 2.30 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.70 s, busy 109.92 thread-s, spinning 135.24 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 0

- Call 12.06 s, CPU 117.35 s, digest `cb899664f389`; 15 ranked batches, cascade wall 5.10 s (42.3% of the call), 516,540 events, tally 0.02 s.
- **Computing: 2.80 of 32 workers on average** (median 1, 90% of the wall at or under 7); inside a claim 31.24.
- Bound: 0.45 s of cascade wall if the same compute seconds ran on every worker, **11.42×** on the cascade and 1.63× on the call.
- Before a claim's first wait: 7.55 thread-s of compute, **52.8% of all compute**; 18,344 claims, 68.3% never waited, and the first wait was for the frontier in 3,167 and for an earlier row in 2,656.
- Waits: spinning 0.33 thread-s, yielding 148.06 thread-s (91.1% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.1% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.16 | 0.1% |
| taking | 0.07 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 3.45 | 2.1% |
| compute | 14.28 | 8.8% |
| announcement_spin | 0.15 | 0.1% |
| announcement_yield | 61.29 | 37.6% |
| final_spin | 0.18 | 0.1% |
| final_yield | 83.32 | 51.1% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.05 | 0.9% | 61.9% |
| 1 | 3.17 | 62.2% | 93.3% |
| 2 | 0.62 | 12.2% | 98.3% |
| 3 | 0.36 | 7.0% | 99.0% |
| 4 | 0.23 | 4.5% | 99.3% |
| 5 | 0.11 | 2.1% | 99.7% |
| 6 | 0.06 | 1.1% | 99.6% |
| 7 | 0.07 | 1.3% | 99.6% |
| 8 | 0.07 | 1.3% | 99.8% |
| 9 | 0.06 | 1.1% | 92.0% |
| 10 | 0.04 | 0.8% | 99.5% |
| 11 | 0.04 | 0.8% | 99.9% |
| 12 | 0.05 | 1.0% | 100.0% |
| 13 | 0.03 | 0.7% | 99.1% |
| 14 | 0.02 | 0.4% | 99.9% |
| 15 | 0.02 | 0.3% | 99.4% |
| 16 | 0.01 | 0.2% | 100.0% |
| 17 | 0.01 | 0.1% | 99.5% |
| 18 | 0.01 | 0.1% | 99.9% |
| 19 | 0.01 | 0.1% | 100.0% |
| 20 | 0.00 | 0.0% | 100.0% |
| 21 | 0.00 | 0.0% | 99.7% |
| 22 | 0.00 | 0.1% | 100.0% |
| 23 | 0.00 | 0.0% | 99.8% |
| 24 | 0.01 | 0.2% | 100.0% |
| 25 | 0.00 | 0.1% | 100.0% |
| 26 | 0.00 | 0.0% | 100.0% |
| 27 | 0.00 | 0.1% | 100.0% |
| 28 | 0.00 | 0.0% | 100.0% |
| 29 | 0.01 | 0.2% | 100.0% |
| 30 | 0.00 | 0.1% | 100.0% |
| 31 | 0.01 | 0.2% | 100.0% |
| 32 | 0.04 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.09 | 2.51 | 12.75× | 2.00 | 0.57 | 0.21 | 1,294, 2,178 | 82.3% | 46.3% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.27 | 2.62 | 12.20× | 47.63 | 47.92 | 0.43 | 19,155, 38,984 | 99.2% | 55.1% |
| 5 | 10,323 | 21,314 | 45 | 1.42 | 0.16 | 3.04 | 10.51× | 1.29 | 3.05 | 0.09 | 7,493, 10,524 | 96.3% | 66.0% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.43 | 3.01 | 10.64× | 1.09 | 11.14 | 0.16 | 7,182, 11,042 | 97.5% | 52.4% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.17 | 4.54 | 7.05× | 0.88 | 3.41 | 0.40 | 6,235, 9,169 | 70.2% | 72.8% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.18 | 2.26 | 14.17× | 0.37 | 4.54 | 0.32 | 1,638, 3,536 | 91.3% | 20.2% |
| 9 | 739 | 67,518 | 97 | 0.06 | 0.33 | 2.95 | 10.84× | 5.89 | 2.35 | 1.28 | 4,091, 7,222 | 73.6% | 56.4% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.17 | 4.05 | 7.91× | 0.69 | 4.06 | 0.11 | 4,504, 6,223 | 95.5% | 49.3% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.15 | 2.22 | 14.42× | 0.62 | 3.57 | 0.17 | 1,227, 2,613 | 94.6% | 30.2% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.12 | 3.83 | 8.35× | 0.38 | 2.80 | 0.08 | 2,944, 5,117 | 95.0% | 15.3% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.38, median 0.45, most 0.51.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-sleep`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 5.10 | 42.3% | 14.35 | 2.81 | 148.39 | 0.02 |
| phase_a | 2.24 | 18.6% | 70.05 | 31.30 | 0.00 | 0.01 |
| insert | 1.31 | 10.8% | 13.90 | 10.65 | 0.00 | 0.90 |
| select | 1.01 | 8.4% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.72 | 5.9% | 0.72 | 1.00 | 0.00 | 0.72 |
| serial_pass | 0.49 | 4.0% | 0.49 | 1.00 | 0.00 | 0.49 |
| symbolic_rest | 0.27 | 2.3% | 0.27 | 0.98 | 0.00 | 0.27 |
| symbolic_search | 0.26 | 2.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| interreduction_sweep | 0.20 | 1.7% | 6.13 | 30.23 | 0.00 | 0.01 |
| symbolic_scan | 0.19 | 1.6% | 3.68 | 19.56 | 0.05 | 0.07 |
| symbolic_order | 0.13 | 1.1% | 0.47 | 3.69 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| symbolic_fix | 0.03 | 0.3% | 0.08 | 2.57 | 0.01 | 0.03 |

32 workers; wall 12.06 s, busy 111.51 thread-s, spinning 148.45 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 0

- Call 49.13 s, CPU 369.59 s, digest `13922870c9db`; 15 ranked batches, cascade wall 12.16 s (24.8% of the call), 198,507 events, tally 0.01 s.
- **Computing: 2.67 of 8 workers on average** (median 1, 90% of the wall at or under 8); inside a claim 7.97.
- Bound: 4.07 s of cascade wall if the same compute seconds ran on every worker, **2.99×** on the cascade and 1.20× on the call.
- Before a claim's first wait: 20.83 thread-s of compute, **64.0% of all compute**; 22,484 claims, 66.8% never waited, and the first wait was for the frontier in 1,888 and for an earlier row in 5,575.
- Waits: spinning 0.06 thread-s, yielding 64.63 thread-s (66.5% of the pass); 99.4% of the wall had a row no worker held, and 99.7% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.06 | 0.1% |
| taking | 0.01 | 0.0% |
| idle_spin | 0.00 | 0.0% |
| idle_yield | 0.21 | 0.2% |
| compute | 32.53 | 33.4% |
| announcement_spin | 0.01 | 0.0% |
| announcement_yield | 11.58 | 11.9% |
| final_spin | 0.05 | 0.0% |
| final_yield | 52.83 | 54.3% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.00 | 0.0% | 72.1% |
| 1 | 6.96 | 57.2% | 99.0% |
| 2 | 1.57 | 12.9% | 99.9% |
| 3 | 0.87 | 7.1% | 99.9% |
| 4 | 0.25 | 2.1% | 100.0% |
| 5 | 0.26 | 2.1% | 99.9% |
| 6 | 0.11 | 0.9% | 100.0% |
| 7 | 0.28 | 2.3% | 100.0% |
| 8 | 1.86 | 15.3% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.08 | 0.12 | 6.02 | 1.33× | 0.10 | 0.14 | 0.00 | 819, 1,834 | 99.9% | 84.3% |
| 4 | 3,215 | 18,832 | 1,249 | 1.69 | 8.92 | 2.67 | 2.99× | 8.90 | 38.63 | 0.00 | 7,180, 14,998 | 100.0% | 63.1% |
| 5 | 10,323 | 21,314 | 45 | 22.07 | 0.28 | 3.04 | 2.63× | 0.07 | 1.29 | 0.01 | 1,008, 2,191 | 99.1% | 72.4% |
| 6 | 1,507 | 38,443 | 65 | 1.94 | 0.83 | 2.16 | 3.70× | 0.08 | 4.76 | 0.01 | 1,021, 2,395 | 99.5% | 58.2% |
| 7 | 1,086 | 102,223 | 100 | 1.61 | 0.28 | 3.47 | 2.30× | 0.06 | 1.17 | 0.01 | 814, 1,831 | 98.6% | 79.7% |
| 8 | 845 | 109,072 | 72 | 1.20 | 0.31 | 2.21 | 3.62× | 0.00 | 1.77 | 0.01 | 923, 2,065 | 98.8% | 53.9% |
| 9 | 739 | 67,518 | 97 | 0.94 | 0.71 | 2.30 | 3.47× | 2.16 | 1.69 | 0.12 | 696, 1,552 | 93.4% | 61.3% |
| 10 | 423 | 60,687 | 126 | 0.70 | 0.23 | 3.45 | 2.32× | 0.08 | 0.95 | 0.00 | 679, 1,587 | 99.4% | 76.4% |
| 11 | 459 | 38,584 | 105 | 0.63 | 0.32 | 2.05 | 3.90× | 0.07 | 1.83 | 0.00 | 697, 1,573 | 99.6% | 58.8% |
| 12 | 326 | 37,958 | 81 | 0.29 | 0.15 | 3.36 | 2.38× | 0.03 | 0.64 | 0.00 | 564, 1,271 | 99.4% | 64.2% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 4.02, median 4.07, most 4.10.

### goldilocks/bilinear-4x12-s1, 8 workers, `gl-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| phase_a | 31.36 | 63.8% | 250.54 | 7.99 | 0.00 | 0.01 |
| cascade | 12.16 | 24.8% | 32.54 | 2.68 | 64.68 | 0.01 |
| insert | 2.08 | 4.2% | 11.32 | 5.45 | 0.00 | 0.75 |
| select | 1.02 | 2.1% | 1.02 | 1.00 | 0.00 | 1.02 |
| interreduction_sweep | 0.86 | 1.8% | 6.70 | 7.77 | 0.00 | 0.03 |
| serial_pass | 0.41 | 0.8% | 0.41 | 1.00 | 0.00 | 0.41 |
| symbolic_scan | 0.36 | 0.7% | 2.64 | 7.24 | 0.04 | 0.03 |
| symbolic_search | 0.26 | 0.5% | 0.26 | 1.00 | 0.00 | 0.26 |
| setup | 0.22 | 0.4% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_rest | 0.16 | 0.3% | 0.16 | 0.99 | 0.00 | 0.16 |
| symbolic_order | 0.14 | 0.3% | 0.40 | 2.81 | 0.00 | 0.11 |

8 workers; wall 49.13 s, busy 306.32 thread-s, spinning 64.73 thread-s. Stages under 0.2% of the wall are left out.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 0

- Call 24.10 s, CPU 644.71 s, digest `13922870c9db`; 15 ranked batches, cascade wall 11.62 s (48.2% of the call), 715,243 events, tally 0.03 s.
- **Computing: 3.00 of 32 workers on average** (median 1, 90% of the wall at or under 9); inside a claim 31.56.
- Bound: 1.09 s of cascade wall if the same compute seconds ran on every worker, **10.68×** on the cascade and 1.78× on the call.
- Before a claim's first wait: 19.43 thread-s of compute, **55.8% of all compute**; 22,484 claims, 59.9% never waited, and the first wait was for the frontier in 4,118 and for an earlier row in 4,907.
- Waits: spinning 0.38 thread-s, yielding 336.19 thread-s (90.5% of the pass); 96.9% of the wall had a row no worker held, and 98.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.28 | 0.1% |
| taking | 0.09 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 4.50 | 1.2% |
| compute | 34.81 | 9.4% |
| announcement_spin | 0.11 | 0.0% |
| announcement_yield | 130.66 | 35.1% |
| final_spin | 0.23 | 0.1% |
| final_yield | 201.03 | 54.1% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.02 | 0.1% | 92.8% |
| 1 | 7.52 | 64.7% | 95.4% |
| 2 | 1.37 | 11.8% | 99.7% |
| 3 | 0.78 | 6.7% | 99.7% |
| 4 | 0.30 | 2.6% | 99.8% |
| 5 | 0.21 | 1.8% | 99.7% |
| 6 | 0.06 | 0.5% | 99.8% |
| 7 | 0.06 | 0.5% | 99.8% |
| 8 | 0.07 | 0.6% | 99.9% |
| 9 | 0.08 | 0.7% | 93.2% |
| 10 | 0.14 | 1.2% | 99.9% |
| 11 | 0.20 | 1.7% | 100.0% |
| 12 | 0.21 | 1.8% | 100.0% |
| 13 | 0.19 | 1.6% | 100.0% |
| 14 | 0.11 | 1.0% | 100.0% |
| 15 | 0.04 | 0.4% | 99.9% |
| 16 | 0.01 | 0.1% | 99.7% |
| 17 | 0.01 | 0.1% | 99.6% |
| 18 | 0.01 | 0.1% | 99.5% |
| 19 | 0.01 | 0.1% | 99.8% |
| 20 | 0.01 | 0.1% | 99.6% |
| 21 | 0.00 | 0.0% | 99.2% |
| 22 | 0.01 | 0.1% | 99.6% |
| 23 | 0.01 | 0.1% | 99.4% |
| 24 | 0.01 | 0.1% | 99.6% |
| 25 | 0.01 | 0.1% | 99.5% |
| 26 | 0.01 | 0.1% | 99.6% |
| 27 | 0.01 | 0.1% | 99.7% |
| 28 | 0.04 | 0.4% | 100.0% |
| 29 | 0.01 | 0.1% | 99.8% |
| 30 | 0.01 | 0.1% | 99.9% |
| 31 | 0.01 | 0.1% | 99.9% |
| 32 | 0.09 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.02 | 0.12 | 6.20 | 5.16× | 2.54 | 0.60 | 0.01 | 5,553, 9,270 | 99.3% | 67.5% |
| 4 | 3,215 | 18,832 | 1,249 | 0.43 | 8.69 | 2.93 | 10.94× | 112.49 | 140.07 | 0.03 | 33,885, 62,940 | 100.0% | 57.4% |
| 5 | 10,323 | 21,314 | 45 | 5.75 | 0.25 | 3.85 | 8.30× | 0.76 | 5.92 | 0.17 | 6,441, 12,177 | 95.2% | 65.1% |
| 6 | 1,507 | 38,443 | 65 | 0.51 | 0.78 | 2.55 | 12.53× | 0.75 | 21.89 | 0.24 | 7,226, 13,465 | 97.9% | 47.8% |
| 7 | 1,086 | 102,223 | 100 | 0.42 | 0.23 | 4.51 | 7.10× | 0.43 | 5.06 | 0.68 | 5,523, 11,404 | 57.6% | 69.9% |
| 8 | 845 | 109,072 | 72 | 0.31 | 0.30 | 2.52 | 12.68× | 0.11 | 8.34 | 0.23 | 5,356, 11,533 | 94.6% | 30.1% |
| 9 | 739 | 67,518 | 97 | 0.24 | 0.64 | 2.71 | 11.80× | 12.12 | 3.58 | 2.77 | 3,412, 8,321 | 70.2% | 52.2% |
| 10 | 423 | 60,687 | 126 | 0.19 | 0.19 | 4.69 | 6.83× | 0.57 | 4.40 | 0.10 | 3,711, 7,776 | 96.5% | 49.2% |
| 11 | 459 | 38,584 | 105 | 0.17 | 0.30 | 2.39 | 13.39× | 0.39 | 8.32 | 0.08 | 3,331, 7,389 | 98.2% | 56.0% |
| 12 | 326 | 37,958 | 81 | 0.08 | 0.12 | 4.27 | 7.49× | 0.37 | 3.00 | 0.07 | 2,737, 5,776 | 96.4% | 14.8% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 1.02, median 1.09, most 1.15.

### goldilocks/bilinear-4x12-s1, 32 workers, `gl-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 11.63 | 48.2% | 34.90 | 3.00 | 336.57 | 0.02 |
| phase_a | 8.19 | 34.0% | 260.27 | 31.79 | 0.00 | 0.01 |
| insert | 1.32 | 5.5% | 14.03 | 10.60 | 0.00 | 0.91 |
| select | 1.02 | 4.2% | 1.02 | 1.00 | 0.00 | 1.02 |
| serial_pass | 0.44 | 1.8% | 0.44 | 1.00 | 0.00 | 0.44 |
| symbolic_scan | 0.27 | 1.1% | 4.01 | 15.09 | 0.06 | 0.14 |
| symbolic_search | 0.26 | 1.1% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 1.0% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.23 | 0.9% | 6.88 | 30.34 | 0.00 | 0.01 |
| setup | 0.22 | 0.9% | 0.22 | 1.00 | 0.00 | 0.22 |
| symbolic_order | 0.13 | 0.5% | 0.48 | 3.76 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.2% | 0.05 | 1.00 | 0.00 | 0.05 |

32 workers; wall 24.10 s, busy 322.97 thread-s, spinning 336.65 thread-s. Stages under 0.2% of the wall are left out.

