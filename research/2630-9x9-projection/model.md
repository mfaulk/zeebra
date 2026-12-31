## Factors: 0.12.0 batch wall / M44 ranked-cascade batch wall, bilinear 8x8 BabyBear, 32 workers

| 8x8 degree | factor |
|--:|--:|
| 7 | 1.053 |
| 8 | 1.128 |
| 9 | 0.321 |
| 10 | 0.542 |
| 11 | 0.962 |
| 12 | 0.758 |
| 13 | 0.940 |
| 14 | 1.021 |
| 15 | 0.967 |
| 16 | 0.991 |

## Model, s

| | M44 (7e10f19d) | shift | same |
|---|--:|--:|--:|
| prefix to end of degree 9 | 760 | 847 | 353 |
| degree 9 batch | 624 | 704 | 200 |
| degree 10 batch | 13,444 | 4,314 | 7,293 |
| degrees 11 on | 32,514 | 22,485 | 29,536 |
| call | 46,718 (13.0 h) | 27,645 (7.7 h) | 37,182 (10.3 h) |
| probe: measured prefix / model | | 1.00 | 2.40 |
| probe: measured degree 9 / model | | 1.01 | 3.55 |
| call, corrected by the probe | | 27,874 (7.7 h) | 131,436 (36.5 h) |

Probe: status stopped, prefix 848.6 s, degree 9 709.5 s, peak RSS 104.5 GiB (cgroup 104.7), heartbeat {'counts': {'basis_elements': 46997, 'batches': 9, 'degree': 10, 'pending': 138186012, 'targets': 130997}, 'elapsed_ns': 1500086206356, 'open_stage': 'elimination', 'open_stage_ns': 629998976498, 'published_ns': 870087230539}.

| probe degree | wall (s) |
|--:|--:|
| 2 | 0.0 |
| 3 | 0.0 |
| 4 | 0.1 |
| 5 | 0.3 |
| 6 | 2.1 |
| 7 | 14.5 |
| 8 | 122.0 |
| 9 | 709.5 |

## Peak at the degree-11 batch, GiB

M44 peak RSS 196.1, degree-10 live 71.1, the rest 125.0 over 493,237,228 pending pairs (272 B a pair, an upper bound). Degree-11 live 176.1 = degree 10 x 2.46 entries x 0.83 per-entry step x 1.22 tree. Pairs 493,237,228 to 880,494,065: peak **301-399 GiB**.

