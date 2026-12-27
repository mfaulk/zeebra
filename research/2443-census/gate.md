## Calls

| Row | Workers | Arm | Attempts (clean) | Call (s), median | CPU (s) | Peak RSS (GiB) | Digests | Cascade wall (s) | Computing |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|
| babybear/bilinear-4x12-s8014 | 32 | `bb-census` | 2 (2) | 11.83 | 240.74 | 1.28 | `cb899664f389` | 4.75 | 2.86 |
| babybear/bilinear-8x8-s1 | 32 | `b8-census` | 2 (2) | 819.24 | 23,630.59 | 27.54 | `b7363eeebc66` | 526.96 | 3.12 |

## Paired call ratios

| Row | Workers | Ratio | Pairs | Median | Range |
|---|--:|---|--:|--:|---|

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0

- Call 820.77 s, CPU 23,666.01 s, digest `b7363eeebc66`; 16 ranked batches, cascade wall 527.59 s (64.3% of the call), 1,820,844 events, tally 0.07 s.
- **Computing: 3.13 of 32 workers on average** (median 1, 90% of the wall at or under 2); inside a claim 31.73.
- Bound: 51.53 s of cascade wall if the same compute seconds ran on every worker, **10.24×** on the cascade and 2.38× on the call.
- Before a claim's first wait: 1,026.95 thread-s of compute, **62.3% of all compute**; 30,142 claims, 47.8% never waited, and the first wait was for the frontier in 6,229 and for an earlier row in 9,491.
- After a wait: 64.25 thread-s of compute followed a frontier wait and **557.68 thread-s a finished-row wait** (33.8% of all compute). Wall by what the computing workers had waited for: nothing 24.77 s, the frontier only 37.14 s, a finished row only **438.64 s**, both 27.04 s.
- Waits: spinning 1.43 thread-s, yielding 15,228.47 thread-s (90.2% of the pass); 98.3% of the wall had a row no worker held, and 99.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 3.91 | 0.0% |
| taking | 0.07 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 138.66 | 0.8% |
| compute | 1,648.88 | 9.8% |
| announcement_spin | 0.37 | 0.0% |
| announcement_yield | 5,864.06 | 34.7% |
| final_spin | 1.02 | 0.0% |
| final_yield | 9,225.74 | 54.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.0% | 90.7% |
| 1 | 382.86 | 72.6% | 97.9% |
| 2 | 100.23 | 19.0% | 99.0% |
| 3 | 3.15 | 0.6% | 99.9% |
| 4 | 1.28 | 0.2% | 99.9% |
| 5 | 1.16 | 0.2% | 99.9% |
| 6 | 0.92 | 0.2% | 99.9% |
| 7 | 0.93 | 0.2% | 99.8% |
| 8 | 0.85 | 0.2% | 99.9% |
| 9 | 0.82 | 0.2% | 99.8% |
| 10 | 0.63 | 0.1% | 99.9% |
| 11 | 0.63 | 0.1% | 99.6% |
| 12 | 0.47 | 0.1% | 99.9% |
| 13 | 0.55 | 0.1% | 99.7% |
| 14 | 0.40 | 0.1% | 98.8% |
| 15 | 0.44 | 0.1% | 99.6% |
| 16 | 0.42 | 0.1% | 97.8% |
| 17 | 0.33 | 0.1% | 99.5% |
| 18 | 0.35 | 0.1% | 99.9% |
| 19 | 0.34 | 0.1% | 98.2% |
| 20 | 0.32 | 0.1% | 97.2% |
| 21 | 0.45 | 0.1% | 98.4% |
| 22 | 0.39 | 0.1% | 99.9% |
| 23 | 0.51 | 0.1% | 99.3% |
| 24 | 0.49 | 0.1% | 99.2% |
| 25 | 0.55 | 0.1% | 99.9% |
| 26 | 0.19 | 0.0% | 99.2% |
| 27 | 0.21 | 0.0% | 99.8% |
| 28 | 0.22 | 0.0% | 99.9% |
| 29 | 0.27 | 0.1% | 99.9% |
| 30 | 0.36 | 0.1% | 99.9% |
| 31 | 0.65 | 0.1% | 99.7% |
| 32 | 26.19 | 5.0% | 99.9% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 6 | 8,886 | 83,100 | 776 | 1.49 | 6.63 | 4.03 | 7.94× | 16.15 | 168.86 | 0.43 | 27,201, 116,353 | 99.5% | 66.5% |
| 7 | 16,076 | 98,910 | 0 | 6.27 | 198.34 | 1.63 | 19.60× | 5,313.83 | 617.89 | 89.44 | 13,298, 34,475 | 97.1% | 25.9% |
| 8 | 19,284 | 182,828 | 1,254 | 32.04 | 263.27 | 2.57 | 12.43× | 411.79 | 7,287.75 | 45.06 | 60,855, 127,655 | 98.8% | 55.7% |
| 9 | 29,832 | 214,899 | 0 | 83.26 | 48.35 | 11.75 | 2.72× | 98.55 | 879.28 | 1.16 | 11,605, 37,509 | 99.8% | 89.6% |
| 10 | 4,368 | 63,587 | 0 | 20.12 | 8.74 | 4.75 | 6.74× | 1.94 | 235.97 | 0.18 | 19,431, 46,478 | 99.9% | 75.6% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 48.79, median 51.36, most 54.42.

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 527.59 | 64.3% | 1,648.95 | 3.13 | 15,229.88 | 0.13 |
| phase_a | 155.45 | 18.9% | 4,936.74 | 31.76 | 0.01 | 0.53 |
| insert | 63.87 | 7.8% | 1,414.32 | 22.14 | 0.00 | 20.06 |
| select | 18.60 | 2.3% | 18.60 | 1.00 | 0.00 | 18.60 |
| interreduction_sweep | 17.60 | 2.1% | 549.44 | 31.22 | 0.00 | 0.43 |
| serial_pass | 14.09 | 1.7% | 14.09 | 1.00 | 0.00 | 14.09 |
| setup | 12.03 | 1.5% | 12.03 | 1.00 | 0.00 | 12.03 |
| symbolic_scan | 5.92 | 0.7% | 88.98 | 15.02 | 1.51 | 3.20 |
| symbolic_rest | 2.46 | 0.3% | 2.44 | 0.99 | 0.00 | 2.46 |

32 workers; wall 820.77 s, busy 8,697.33 thread-s, spinning 15,231.45 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0

- Call 11.83 s, CPU 240.21 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.77 s (40.3% of the call), 586,815 events, tally 0.03 s.
- **Computing: 2.87 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.26.
- Bound: 0.43 s of cascade wall if the same compute seconds ran on every worker, **11.16×** on the cascade and 1.58× on the call.
- Before a claim's first wait: 6.85 thread-s of compute, **50.1% of all compute**; 18,344 claims, 68.4% never waited, and the first wait was for the frontier in 2,120 and for an earlier row in 3,679.
- After a wait: 0.30 thread-s of compute followed a frontier wait and **6.51 thread-s a finished-row wait** (47.7% of all compute). Wall by what the computing workers had waited for: nothing 0.11 s, the frontier only 0.21 s, a finished row only **4.38 s**, both 0.06 s.
- Waits: spinning 0.46 thread-s, yielding 137.97 thread-s (90.8% of the pass); 95.2% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.18 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.05 | 0.0% |
| idle_yield | 3.06 | 2.0% |
| compute | 13.66 | 9.0% |
| announcement_spin | 0.11 | 0.1% |
| announcement_yield | 54.68 | 35.9% |
| final_spin | 0.30 | 0.2% |
| final_yield | 80.23 | 52.6% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.1% | 84.4% |
| 1 | 2.95 | 61.9% | 93.0% |
| 2 | 0.67 | 14.0% | 98.5% |
| 3 | 0.36 | 7.6% | 99.2% |
| 4 | 0.19 | 4.0% | 99.5% |
| 5 | 0.09 | 1.8% | 98.5% |
| 6 | 0.07 | 1.5% | 99.2% |
| 7 | 0.06 | 1.3% | 99.8% |
| 8 | 0.03 | 0.6% | 98.0% |
| 9 | 0.03 | 0.7% | 86.7% |
| 10 | 0.02 | 0.5% | 98.9% |
| 11 | 0.02 | 0.5% | 99.6% |
| 12 | 0.03 | 0.6% | 99.7% |
| 13 | 0.03 | 0.7% | 99.8% |
| 14 | 0.04 | 0.8% | 99.6% |
| 15 | 0.02 | 0.4% | 98.2% |
| 16 | 0.01 | 0.2% | 99.1% |
| 17 | 0.01 | 0.2% | 95.9% |
| 18 | 0.01 | 0.2% | 99.3% |
| 19 | 0.00 | 0.1% | 99.1% |
| 20 | 0.00 | 0.0% | 98.3% |
| 21 | 0.00 | 0.0% | 98.8% |
| 22 | 0.00 | 0.1% | 99.6% |
| 23 | 0.01 | 0.1% | 99.8% |
| 24 | 0.01 | 0.1% | 99.9% |
| 25 | 0.00 | 0.1% | 99.7% |
| 26 | 0.01 | 0.1% | 100.0% |
| 27 | 0.01 | 0.1% | 99.9% |
| 28 | 0.01 | 0.1% | 100.0% |
| 29 | 0.00 | 0.0% | 100.0% |
| 30 | 0.02 | 0.4% | 100.0% |
| 31 | 0.00 | 0.1% | 100.0% |
| 32 | 0.04 | 0.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 3.17 | 10.10× | 1.59 | 0.48 | 0.23 | 1,649, 6,638 | 76.9% | 46.7% |
| 4 | 3,215 | 18,832 | 1,249 | 0.12 | 3.17 | 2.61 | 12.26× | 44.86 | 47.79 | 0.40 | 21,866, 52,130 | 99.2% | 52.1% |
| 5 | 10,323 | 21,314 | 45 | 1.44 | 0.12 | 4.60 | 6.95× | 0.39 | 2.62 | 0.06 | 6,724, 13,057 | 96.3% | 67.8% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.39 | 2.81 | 11.40× | 0.65 | 10.54 | 0.14 | 7,004, 13,220 | 97.7% | 48.4% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.14 | 4.51 | 7.09× | 0.25 | 3.11 | 0.36 | 5,822, 11,644 | 65.1% | 66.9% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.16 | 2.44 | 13.13× | 0.24 | 4.25 | 0.29 | 1,978, 8,756 | 91.2% | 20.6% |
| 9 | 739 | 67,518 | 97 | 0.07 | 0.30 | 2.99 | 10.72× | 5.34 | 2.03 | 1.20 | 4,331, 8,572 | 72.3% | 53.4% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.16 | 4.65 | 6.88× | 0.51 | 3.77 | 0.09 | 4,183, 7,758 | 96.2% | 48.5% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.13 | 2.52 | 12.70× | 0.47 | 3.31 | 0.14 | 1,375, 5,146 | 95.1% | 33.2% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.11 | 4.28 | 7.48× | 0.28 | 2.58 | 0.06 | 2,967, 5,854 | 96.4% | 14.9% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.39, median 0.43, most 0.46.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.77 | 40.3% | 13.77 | 2.89 | 138.42 | 0.02 |
| phase_a | 2.27 | 19.2% | 71.18 | 31.33 | 0.00 | 0.01 |
| insert | 1.32 | 11.2% | 14.07 | 10.64 | 0.00 | 0.91 |
| select | 1.01 | 8.6% | 1.01 | 1.00 | 0.00 | 1.01 |
| setup | 0.68 | 5.8% | 0.68 | 1.00 | 0.00 | 0.68 |
| serial_pass | 0.50 | 4.2% | 0.50 | 1.00 | 0.00 | 0.50 |
| symbolic_scan | 0.28 | 2.3% | 4.17 | 15.04 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.08 | 30.20 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.49 | 3.78 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.3% | 0.09 | 2.21 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.83 s, busy 112.66 thread-s, spinning 138.51 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0

- Call 817.72 s, CPU 23,595.17 s, digest `b7363eeebc66`; 16 ranked batches, cascade wall 526.32 s (64.4% of the call), 1,935,739 events, tally 0.08 s.
- **Computing: 3.11 of 32 workers on average** (median 1, 90% of the wall at or under 2); inside a claim 31.73.
- Bound: 51.17 s of cascade wall if the same compute seconds ran on every worker, **10.29×** on the cascade and 2.39× on the call.
- Before a claim's first wait: 1,017.19 thread-s of compute, **62.1% of all compute**; 30,142 claims, 47.9% never waited, and the first wait was for the frontier in 6,234 and for an earlier row in 9,477.
- After a wait: 64.36 thread-s of compute followed a frontier wait and **555.76 thread-s a finished-row wait** (33.9% of all compute). Wall by what the computing workers had waited for: nothing 24.79 s, the frontier only 37.32 s, a finished row only **437.24 s**, both 26.97 s.
- Tails: 440.73 thread-s of compute came after every row of its claim had announced (26.9% of all compute), and for **325.85 s of wall** (61.9%) every computing worker was in such a tail.
- Waits: spinning 1.45 thread-s, yielding 15,199.61 thread-s (90.3% of the pass); 98.3% of the wall had a row no worker held, and 99.1% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 3.94 | 0.0% |
| taking | 0.07 | 0.0% |
| idle_spin | 0.04 | 0.0% |
| idle_yield | 138.46 | 0.8% |
| compute | 1,637.31 | 9.7% |
| announcement_spin | 0.37 | 0.0% |
| announcement_yield | 5,855.35 | 34.8% |
| final_spin | 1.03 | 0.0% |
| final_yield | 9,205.81 | 54.7% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.0% | 86.5% |
| 1 | 382.12 | 72.6% | 97.9% |
| 2 | 99.84 | 19.0% | 99.0% |
| 3 | 3.13 | 0.6% | 99.7% |
| 4 | 1.35 | 0.3% | 98.7% |
| 5 | 1.21 | 0.2% | 99.3% |
| 6 | 1.00 | 0.2% | 99.9% |
| 7 | 0.91 | 0.2% | 99.8% |
| 8 | 0.87 | 0.2% | 99.9% |
| 9 | 0.86 | 0.2% | 99.6% |
| 10 | 0.59 | 0.1% | 99.7% |
| 11 | 0.63 | 0.1% | 97.7% |
| 12 | 0.50 | 0.1% | 98.4% |
| 13 | 0.55 | 0.1% | 99.7% |
| 14 | 0.39 | 0.1% | 99.6% |
| 15 | 0.40 | 0.1% | 99.0% |
| 16 | 0.45 | 0.1% | 98.7% |
| 17 | 0.43 | 0.1% | 99.5% |
| 18 | 0.40 | 0.1% | 99.9% |
| 19 | 0.35 | 0.1% | 99.9% |
| 20 | 0.38 | 0.1% | 99.6% |
| 21 | 0.44 | 0.1% | 99.9% |
| 22 | 0.48 | 0.1% | 99.9% |
| 23 | 0.54 | 0.1% | 99.9% |
| 24 | 0.31 | 0.1% | 98.5% |
| 25 | 0.25 | 0.0% | 99.0% |
| 26 | 0.21 | 0.0% | 98.6% |
| 27 | 0.22 | 0.0% | 99.8% |
| 28 | 0.30 | 0.1% | 99.9% |
| 29 | 0.34 | 0.1% | 99.9% |
| 30 | 0.48 | 0.1% | 99.8% |
| 31 | 0.48 | 0.1% | 99.5% |
| 32 | 25.92 | 4.9% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 6 | 8,886 | 83,100 | 776 | 1.57 | 6.61 | 3.94 | 8.13× | 16.07 | 168.99 | 0.44 | 24,664, 115,646 | 99.5% | 65.8% |
| 7 | 16,076 | 98,910 | 0 | 6.48 | 197.96 | 1.63 | 19.64× | 5,305.09 | 616.57 | 88.76 | 14,019, 36,931 | 97.1% | 25.8% |
| 8 | 19,284 | 182,828 | 1,254 | 32.57 | 262.55 | 2.56 | 12.51× | 411.25 | 7,271.59 | 44.96 | 60,331, 131,231 | 98.8% | 55.4% |
| 9 | 29,832 | 214,899 | 0 | 80.96 | 48.18 | 11.71 | 2.73× | 98.43 | 877.29 | 1.73 | 11,543, 37,616 | 99.8% | 89.6% |
| 10 | 4,368 | 63,587 | 0 | 21.55 | 8.73 | 4.77 | 6.71× | 2.69 | 234.99 | 0.12 | 21,085, 46,903 | 99.9% | 76.0% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 48.17, median 50.88, most 53.85.

### babybear/bilinear-8x8-s1, 32 workers, `b8-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 526.33 | 64.4% | 1,637.38 | 3.11 | 15,201.04 | 0.13 |
| phase_a | 154.18 | 18.9% | 4,896.95 | 31.76 | 0.01 | 0.52 |
| insert | 63.32 | 7.7% | 1,435.76 | 22.68 | 0.00 | 18.84 |
| select | 18.57 | 2.3% | 18.57 | 1.00 | 0.00 | 18.57 |
| interreduction_sweep | 17.70 | 2.2% | 552.99 | 31.24 | 0.00 | 0.42 |
| serial_pass | 13.72 | 1.7% | 13.72 | 1.00 | 0.00 | 13.72 |
| setup | 12.30 | 1.5% | 12.30 | 1.00 | 0.00 | 12.30 |
| symbolic_scan | 6.02 | 0.7% | 90.91 | 15.11 | 1.52 | 3.23 |
| symbolic_rest | 2.43 | 0.3% | 2.42 | 0.99 | 0.00 | 2.43 |

32 workers; wall 817.72 s, busy 8,672.79 thread-s, spinning 15,202.62 thread-s. Stages under 0.2% of the wall are left out.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0

- Call 11.83 s, CPU 241.27 s, digest `cb899664f389`; 15 ranked batches, cascade wall 4.74 s (40.0% of the call), 611,903 events, tally 0.03 s.
- **Computing: 2.85 of 32 workers on average** (median 1, 90% of the wall at or under 6); inside a claim 31.25.
- Bound: 0.42 s of cascade wall if the same compute seconds ran on every worker, **11.21×** on the cascade and 1.57× on the call.
- Before a claim's first wait: 6.76 thread-s of compute, **50.0% of all compute**; 18,344 claims, 68.4% never waited, and the first wait was for the frontier in 2,014 and for an earlier row in 3,785.
- After a wait: 0.31 thread-s of compute followed a frontier wait and **6.45 thread-s a finished-row wait** (47.7% of all compute). Wall by what the computing workers had waited for: nothing 0.10 s, the frontier only 0.22 s, a finished row only **4.35 s**, both 0.06 s.
- Tails: 4.29 thread-s of compute came after every row of its claim had announced (31.7% of all compute), and for **2.69 s of wall** (56.8%) every computing worker was in such a tail.
- Waits: spinning 0.46 thread-s, yielding 137.17 thread-s (90.9% of the pass); 95.1% of the wall had a row no worker held, and 97.3% of the waits inside a claim and 0.0% of the idle time fell in it.

| State | Thread-s | Share of the pass |
|---|--:|--:|
| out | 0.17 | 0.1% |
| taking | 0.11 | 0.1% |
| idle_spin | 0.05 | 0.0% |
| idle_yield | 3.08 | 2.0% |
| compute | 13.52 | 8.9% |
| announcement_spin | 0.11 | 0.1% |
| announcement_yield | 54.33 | 35.9% |
| final_spin | 0.30 | 0.2% |
| final_yield | 79.76 | 52.7% |

| Workers computing | Wall (s) | Share | Of it, with a row unheld |
|--:|--:|--:|--:|
| 0 | 0.01 | 0.1% | 51.2% |
| 1 | 2.95 | 62.2% | 93.0% |
| 2 | 0.65 | 13.7% | 98.4% |
| 3 | 0.36 | 7.6% | 98.9% |
| 4 | 0.19 | 4.0% | 99.8% |
| 5 | 0.08 | 1.7% | 99.3% |
| 6 | 0.08 | 1.6% | 99.7% |
| 7 | 0.06 | 1.2% | 99.7% |
| 8 | 0.04 | 0.8% | 98.9% |
| 9 | 0.03 | 0.6% | 85.7% |
| 10 | 0.03 | 0.5% | 99.7% |
| 11 | 0.02 | 0.5% | 98.6% |
| 12 | 0.03 | 0.6% | 99.7% |
| 13 | 0.04 | 0.8% | 99.0% |
| 14 | 0.03 | 0.7% | 99.5% |
| 15 | 0.02 | 0.4% | 99.6% |
| 16 | 0.01 | 0.2% | 92.6% |
| 17 | 0.01 | 0.2% | 99.6% |
| 18 | 0.01 | 0.2% | 99.3% |
| 19 | 0.00 | 0.1% | 98.8% |
| 20 | 0.00 | 0.0% | 98.3% |
| 21 | 0.00 | 0.1% | 98.7% |
| 22 | 0.01 | 0.1% | 99.7% |
| 23 | 0.00 | 0.0% | 99.4% |
| 24 | 0.00 | 0.1% | 99.6% |
| 25 | 0.00 | 0.1% | 99.8% |
| 26 | 0.01 | 0.2% | 99.9% |
| 27 | 0.01 | 0.3% | 100.0% |
| 28 | 0.01 | 0.2% | 100.0% |
| 29 | 0.00 | 0.0% | 99.9% |
| 30 | 0.01 | 0.1% | 100.0% |
| 31 | 0.01 | 0.2% | 100.0% |
| 32 | 0.04 | 0.8% | 100.0% |

| Batch | Targets | Columns | Promoted | Phase A (s) | Cascade (s) | Computing | Bound | Announcement (thread-s) | Final (thread-s) | Idle (thread-s) | Waits a, f | Row unheld | Prompt compute |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 3 | 1,070 | 8,825 | 6 | 0.01 | 0.08 | 3.11 | 10.30× | 1.60 | 0.48 | 0.22 | 1,552, 6,523 | 77.8% | 47.0% |
| 4 | 3,215 | 18,832 | 1,249 | 0.11 | 3.16 | 2.62 | 12.21× | 44.81 | 47.53 | 0.41 | 21,687, 53,114 | 99.2% | 52.2% |
| 5 | 10,323 | 21,314 | 45 | 1.41 | 0.11 | 4.37 | 7.32× | 0.51 | 2.46 | 0.08 | 6,711, 13,127 | 94.4% | 67.4% |
| 6 | 1,507 | 38,443 | 65 | 0.13 | 0.38 | 2.68 | 11.95× | 0.32 | 10.59 | 0.15 | 7,049, 13,864 | 97.4% | 48.1% |
| 7 | 1,086 | 102,223 | 100 | 0.11 | 0.14 | 4.35 | 7.35× | 0.33 | 3.10 | 0.36 | 6,119, 11,669 | 65.5% | 67.9% |
| 8 | 845 | 109,072 | 72 | 0.08 | 0.16 | 2.43 | 13.19× | 0.21 | 4.12 | 0.29 | 2,010, 8,593 | 91.0% | 20.5% |
| 9 | 739 | 67,518 | 97 | 0.07 | 0.30 | 2.99 | 10.70× | 5.28 | 2.09 | 1.20 | 4,117, 8,519 | 72.3% | 53.0% |
| 10 | 423 | 60,687 | 126 | 0.16 | 0.16 | 4.69 | 6.82× | 0.39 | 3.76 | 0.09 | 4,195, 7,717 | 96.2% | 48.2% |
| 11 | 459 | 38,584 | 105 | 0.04 | 0.13 | 2.48 | 12.88× | 0.48 | 3.31 | 0.14 | 1,478, 5,075 | 95.0% | 32.1% |
| 12 | 326 | 37,958 | 81 | 0.07 | 0.11 | 4.39 | 7.28× | 0.31 | 2.58 | 0.06 | 2,841, 5,738 | 96.5% | 14.4% |

Batches under 1% of the cascade wall are left out.

Compute seconds a seat, over the batches: least 0.39, median 0.42, most 0.46.

### babybear/bilinear-4x12-s8014, 32 workers, `bb-census`, repetition 0: stages

| Stage | Wall (s) | Share | Busy (thread-s) | Threads busy | Spinning waits (thread-s) | One thread (s) |
|---|--:|--:|--:|--:|--:|--:|
| cascade | 4.74 | 40.1% | 13.63 | 2.87 | 137.62 | 0.02 |
| phase_a | 2.25 | 19.0% | 70.34 | 31.24 | 0.01 | 0.01 |
| insert | 1.33 | 11.2% | 14.18 | 10.69 | 0.00 | 0.91 |
| select | 1.02 | 8.6% | 1.02 | 1.00 | 0.00 | 1.02 |
| setup | 0.71 | 6.0% | 0.71 | 1.00 | 0.00 | 0.71 |
| serial_pass | 0.51 | 4.3% | 0.51 | 1.00 | 0.00 | 0.51 |
| symbolic_scan | 0.28 | 2.4% | 4.16 | 14.80 | 0.06 | 0.15 |
| symbolic_search | 0.26 | 2.2% | 0.26 | 1.00 | 0.00 | 0.26 |
| symbolic_rest | 0.25 | 2.1% | 0.24 | 0.97 | 0.00 | 0.25 |
| interreduction_sweep | 0.20 | 1.7% | 6.08 | 30.26 | 0.00 | 0.01 |
| symbolic_order | 0.13 | 1.1% | 0.48 | 3.71 | 0.00 | 0.12 |
| symbolic_merge | 0.05 | 0.4% | 0.05 | 1.00 | 0.00 | 0.05 |
| symbolic_fix | 0.04 | 0.4% | 0.09 | 2.25 | 0.02 | 0.04 |
| other | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |
| interreduction_rest | 0.03 | 0.3% | 0.03 | 1.00 | 0.00 | 0.03 |

32 workers; wall 11.83 s, busy 111.81 thread-s, spinning 137.72 thread-s. Stages under 0.2% of the wall are left out.

