## Calls

| Row | Workers | Z0 call (s), median | `base` call (s), median | Attempts | `base` ÷ Z0 | `idle` ÷ `base` | `levels` ÷ `base` | Digests |
|---|--:|--:|--:|--:|--:|--:|--:|---|
| babybear/bilinear-4x12-s1 | 8 | 16.61 | 16.62 | 3 | 1.002 (2) | 0.990 (3) | 0.990 (3) | one |
| babybear/bilinear-4x12-s1 | 32 | 10.44 | 10.41 | 2 | 0.999 (1) | 0.989 (2) | 0.990 (2) | one |
| babybear/bilinear-4x12-s8014 | 8 | 16.60 | 16.59 | 3 | 0.999 (3) | 0.992 (3) | 0.991 (3) | one |
| babybear/bilinear-4x12-s8014 | 32 | 10.43 | 10.35 | 2 | 0.994 (2) | 0.992 (2) | 1.044 (1) | one |

## Engine clocks, `base` arm, mean (s)

| Row | Workers | `selection` | `criteria` | `pairs` | `pairs_team` | `elimination_setup` | `elimination_settle` | `extraction` | `update` |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| babybear/bilinear-4x12-s1 | 8 | 0.90 | 1.62 | 0.55 | 1.41 | 0.93 | 0.36 | 0.09 | 0.01 |
| babybear/bilinear-4x12-s1 | 32 | 0.91 | 0.93 | 0.47 | 0.60 | 0.78 | 0.38 | 0.09 | 0.01 |
| babybear/bilinear-4x12-s8014 | 8 | 0.89 | 1.63 | 0.55 | 1.41 | 0.92 | 0.37 | 0.09 | 0.01 |
| babybear/bilinear-4x12-s8014 | 32 | 0.90 | 0.93 | 0.47 | 0.59 | 0.76 | 0.38 | 0.09 | 0.01 |

## babybear/bilinear-4x12-s1 at 8 workers: 16.47 s a call, 3 attempts

| Stage | Wall (s) | Share of call | Computing, mean | None computing (s) | Exactly one computing (s) | of it the calling thread | One-thread share of call |
|---|--:|--:|--:|--:|--:|--:|--:|
| select | 1.01 | 6.1% | 1.00 | 0.00 | 1.01 | 1.01 | 6.1% |
| symbolic | 0.96 | 5.8% | 3.69 | 0.00 | 0.55 | 0.55 | 3.4% |
| setup | 0.79 | 4.8% | 1.00 | 0.00 | 0.79 | 0.79 | 4.8% |
| phase A | 6.67 | 40.5% | 7.96 | 0.00 | 0.01 | 0.00 | 0.0% |
| ranked pass | 3.55 | 21.5% | 4.25 | 0.00 | 1.04 | 0.13 | 6.3% |
| serial pass | 0.58 | 3.5% | 1.00 | 0.00 | 0.58 | 0.58 | 3.5% |
| insert | 2.07 | 12.6% | 5.47 | 0.00 | 0.68 | 0.66 | 4.1% |
| interreduction, rest | 0.03 | 0.2% | 1.00 | 0.00 | 0.03 | 0.03 | 0.2% |
| interreduction, sweep | 0.78 | 4.7% | 7.76 | 0.00 | 0.01 | 0.00 | 0.1% |
| other | 0.03 | 0.2% | 1.00 | 0.00 | 0.03 | 0.03 | 0.2% |
| **call** | 16.46 | | 5.56 | 0.01 | **4.74** | 3.79 | 28.8% |

Ranked pass, 3.55 s: computing threads 0 / 1 / 2 / 3–7 / all = 0.00 / 1.04 / 0.46 / 0.87 / 1.17 s. Compute 15.07 thread-s, in tails 4.58; tail-only wall 1.20 s. With one thread computing (1.04 s): it is in a tail for 1.01 s; the others' thread-s are frontier waits 0.58, finished-row waits 6.65 (behind a head that does not serve them 6.55), no row to take 0.02. Counters: batches 15.

## babybear/bilinear-4x12-s1 at 32 workers: 10.28 s a call, 3 attempts

| Stage | Wall (s) | Share of call | Computing, mean | None computing (s) | Exactly one computing (s) | of it the calling thread | One-thread share of call |
|---|--:|--:|--:|--:|--:|--:|--:|
| select | 1.03 | 10.0% | 1.00 | 0.00 | 1.03 | 1.03 | 10.0% |
| symbolic | 1.00 | 9.8% | 5.25 | 0.03 | 0.70 | 0.68 | 6.8% |
| setup | 0.66 | 6.4% | 1.00 | 0.00 | 0.66 | 0.66 | 6.4% |
| phase A | 2.25 | 21.9% | 31.23 | 0.00 | 0.01 | 0.00 | 0.1% |
| ranked pass | 3.12 | 30.4% | 5.82 | 0.02 | 1.34 | 0.05 | 13.0% |
| serial pass | 0.60 | 5.8% | 1.00 | 0.00 | 0.60 | 0.60 | 5.8% |
| insert | 1.32 | 12.8% | 10.68 | 0.01 | 0.74 | 0.72 | 7.1% |
| interreduction, rest | 0.03 | 0.3% | 1.00 | 0.00 | 0.03 | 0.03 | 0.3% |
| interreduction, sweep | 0.20 | 2.0% | 30.29 | 0.00 | 0.00 | 0.00 | 0.0% |
| other | 0.03 | 0.3% | 1.00 | 0.00 | 0.03 | 0.03 | 0.3% |
| **call** | 10.26 | | 11.36 | 0.06 | **5.14** | 3.80 | 49.9% |

Ranked pass, 3.12 s: computing threads 0 / 1 / 2 / 3–8 / 9–31 / all = 0.02 / 1.34 / 0.43 / 0.80 / 0.37 / 0.18 s. Compute 18.17 thread-s, in tails 5.26; tail-only wall 1.33 s. With one thread computing (1.34 s): it is in a tail for 1.30 s; the others' thread-s are frontier waits 6.95, finished-row waits 34.02 (behind a head that does not serve them 33.60), no row to take 0.28. Counters: batches 15.

## babybear/bilinear-4x12-s8014 at 8 workers: 16.46 s a call, 3 attempts

| Stage | Wall (s) | Share of call | Computing, mean | None computing (s) | Exactly one computing (s) | of it the calling thread | One-thread share of call |
|---|--:|--:|--:|--:|--:|--:|--:|
| select | 1.02 | 6.2% | 1.00 | 0.00 | 1.02 | 1.02 | 6.2% |
| symbolic | 0.96 | 5.8% | 3.69 | 0.00 | 0.56 | 0.55 | 3.4% |
| setup | 0.79 | 4.8% | 1.00 | 0.00 | 0.79 | 0.79 | 4.8% |
| phase A | 6.65 | 40.4% | 7.96 | 0.00 | 0.01 | 0.01 | 0.1% |
| ranked pass | 3.55 | 21.6% | 4.25 | 0.00 | 1.04 | 0.13 | 6.3% |
| serial pass | 0.57 | 3.5% | 1.00 | 0.00 | 0.57 | 0.57 | 3.5% |
| insert | 2.08 | 12.6% | 5.47 | 0.00 | 0.68 | 0.67 | 4.2% |
| interreduction, rest | 0.03 | 0.2% | 1.00 | 0.00 | 0.03 | 0.03 | 0.2% |
| interreduction, sweep | 0.78 | 4.7% | 7.76 | 0.00 | 0.01 | 0.00 | 0.1% |
| other | 0.03 | 0.2% | 1.00 | 0.00 | 0.03 | 0.03 | 0.2% |
| **call** | 16.45 | | 5.56 | 0.01 | **4.74** | 3.79 | 28.8% |

Ranked pass, 3.55 s: computing threads 0 / 1 / 2 / 3–7 / all = 0.00 / 1.04 / 0.46 / 0.87 / 1.17 s. Compute 15.08 thread-s, in tails 4.59; tail-only wall 1.21 s. With one thread computing (1.04 s): it is in a tail for 1.01 s; the others' thread-s are frontier waits 0.58, finished-row waits 6.65 (behind a head that does not serve them 6.55), no row to take 0.02. Counters: batches 15.

## babybear/bilinear-4x12-s8014 at 32 workers: 10.62 s a call, 2 attempts

| Stage | Wall (s) | Share of call | Computing, mean | None computing (s) | Exactly one computing (s) | of it the calling thread | One-thread share of call |
|---|--:|--:|--:|--:|--:|--:|--:|
| select | 1.05 | 9.9% | 1.00 | 0.00 | 1.05 | 1.05 | 9.9% |
| symbolic | 1.01 | 9.5% | 5.17 | 0.04 | 0.71 | 0.69 | 6.7% |
| setup | 0.68 | 6.4% | 1.00 | 0.00 | 0.68 | 0.68 | 6.4% |
| phase A | 2.26 | 21.3% | 31.24 | 0.00 | 0.01 | 0.00 | 0.1% |
| ranked pass | 3.16 | 29.8% | 5.74 | 0.02 | 1.34 | 0.04 | 12.6% |
| serial pass | 0.83 | 7.9% | 1.00 | 0.00 | 0.83 | 0.83 | 7.9% |
| insert | 1.32 | 12.5% | 10.57 | 0.01 | 0.74 | 0.72 | 7.0% |
| interreduction, rest | 0.03 | 0.3% | 1.00 | 0.00 | 0.03 | 0.03 | 0.3% |
| interreduction, sweep | 0.20 | 1.9% | 30.22 | 0.00 | 0.00 | 0.00 | 0.0% |
| other | 0.03 | 0.3% | 1.00 | 0.00 | 0.03 | 0.03 | 0.3% |
| **call** | 10.59 | | 11.02 | 0.07 | **5.44** | 4.10 | 51.2% |

Ranked pass, 3.16 s: computing threads 0 / 1 / 2 / 3–8 / 9–31 / all = 0.02 / 1.34 / 0.43 / 0.84 / 0.37 / 0.17 s. Compute 18.14 thread-s, in tails 5.23; tail-only wall 1.35 s. With one thread computing (1.34 s): it is in a tail for 1.30 s; the others' thread-s are frontier waits 6.91, finished-row waits 34.21 (behind a head that does not serve them 33.77), no row to take 0.29. Counters: batches 15.
