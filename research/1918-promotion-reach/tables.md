Every share is of the serial pass's multiply-accumulates, and the share of a set of targets counts the promoted rows' with it. Rows are targets and promoted rows.

## The reached set, foreseen and shown (8 workers)

| Row | Batches given up | Rows (promoted) | Pass products | Reached rows, share | Foreseen rows, share | Foreseen ⊇ reached | Escaped | Over-reach | A build keeps | Before the first promoted element |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|
| 5x5 | 4 | 633 (67) | 7,524,805 | 218, 39.1% | 218, 39.1% | yes | 0 | 0 | 60.9% | 5.9% |
| 6x6 | 5 | 2,465 (230) | 413,974,702 | 767, 39.3% | 767, 39.3% | yes | 0 | 0 | 60.7% | 5.9% |
| 7x7 | 6 | 9,802 (787) | 25,247,359,929 | 2,741, 38.3% | 2,741, 38.3% | yes | 0 | 0 | 61.7% | 6.4% |
| 4x12 | 11 | 11,846 (1,934) | 18,166,051,491 | 5,115, 90.1% | 5,115, 90.1% | yes | 0 | 0 | 9.9% | 6.6% |

## Whether a row ends as the cascade left it

| Row | Targets | Unreached | Unreached that differ | Reached | Reached that differ | Their rows and the promoted, share | Frontier | Frontier misses | Replay mismatches |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 5x5 | 566 | 415 | 0 | 151 | 86 | 21.4% | 151 | 0 | 0 |
| 6x6 | 2,235 | 1,698 | 0 | 537 | 303 | 20.2% | 537 | 0 | 0 |
| 7x7 | 9,015 | 7,061 | 0 | 1,954 | 1,202 | 20.9% | 1,954 | 0 | 0 |
| 4x12 | 9,912 | 6,731 | 0 | 3,181 | 2,278 | 85.1% | 3,181 | 0 | 0 |

## Promotion depth

| Row | Batches by depth | Largest batch: degree, share of the pass | Its rows (promoted) | Its depth | Promoted by trigger: unreached target / reached target / promoted row | Pass products in batches of depth 1 / 2 / more |
|---|---|---|--:|--:|---|---|
| 5x5 | 1: 1, 3: 1, 4: 1, 8: 1 | 7, 89.3% | 367 (22) | 1 | 22 / 0 / 0 | 89.3% / 0.0% / 10.7% |
| 6x6 | 1: 1, 5: 1, 7: 2, 10: 1 | 8, 92.2% | 1,398 (84) | 1 | 84 / 0 / 0 | 92.2% / 0.0% / 7.8% |
| 7x7 | 2: 1, 4: 1, 7: 1, 10: 1, 12: 1, 14: 1 | 9, 93.7% | 5,357 (324) | 2 | 294 / 0 / 30 | 0.0% / 93.7% / 6.3% |
| 4x12 | 1: 4, 2: 3, 3: 1, 6: 1, 9: 1, 13: 1 | 6, 73.7% | 4,464 (1,249) | 13 | 233 / 910 / 106 | 10.8% / 13.2% / 76.0% |

## The same counts at other worker counts

| Row | Workers read | Batch records equal to the 8-worker run, team apart |
|---|---|---|
| 5x5 | 2, 4, 8 | yes |
| 6x6 | 2, 4, 8 | yes |
| 7x7 | 4, 8 | yes |
| 4x12 | 4, 8 | yes |

## 5x5, batch by batch

| Batch | Degree | Targets | Promoted (elements) | Pass products | Depth | Triggers | Reached targets, share | Foreseen targets | Foreseen promoted, right | Escaped | Over-reach | Changed targets, share | Unreached that differ | Frontier, misses | Prefix targets, share |
|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 3 | 25 | 10 (10) | 20,821 | 8 | 1 / 5 / 4 | 19, 96.7% | 19 | 10, 8 | 0 | 0 | 19, 96.7% | 0 | 19, 0 | 6, 3.3% |
| 3 | 4 | 51 | 14 (14) | 108,675 | 4 | 5 / 9 / 0 | 21, 80.2% | 21 | 14, 5 | 0 | 0 | 21, 80.2% | 0 | 21, 0 | 30, 19.8% |
| 4 | 5 | 145 | 21 (21) | 672,007 | 3 | 9 / 12 / 0 | 25, 46.7% | 25 | 21, 9 | 0 | 0 | 25, 46.7% | 0 | 25, 0 | 120, 53.3% |
| 6 | 7 | 345 | 22 (11) | 6,723,302 | 1 | 22 / 0 / 0 | 86, 37.5% | 86 | 22, 22 | 0 | 0 | 21, 17.6% | 0 | 86, 0 | 24, 0.9% |

Waves of its largest batch, degree 7:

| Wave | Promoted rows (elements) | Reached targets | Share of the batch |
|--:|--:|--:|--:|
| 1 | 22 (11) | 86 | 37.5% |

## 6x6, batch by batch

| Batch | Degree | Targets | Promoted (elements) | Pass products | Depth | Triggers | Reached targets, share | Foreseen targets | Foreseen promoted, right | Escaped | Over-reach | Changed targets, share | Unreached that differ | Frontier, misses | Prefix targets, share |
|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 3 | 36 | 15 (15) | 70,670 | 10 | 1 / 8 / 6 | 29, 97.5% | 29 | 15, 12 | 0 | 0 | 29, 97.5% | 0 | 29, 0 | 7, 2.5% |
| 3 | 4 | 83 | 23 (23) | 547,738 | 5 | 6 / 15 / 2 | 41, 82.2% | 41 | 23, 17 | 0 | 0 | 41, 82.2% | 0 | 41, 0 | 42, 17.8% |
| 4 | 5 | 270 | 43 (43) | 5,597,284 | 7 | 12 / 16 / 15 | 65, 46.7% | 65 | 43, 39 | 0 | 0 | 65, 46.7% | 0 | 65, 0 | 205, 53.3% |
| 5 | 6 | 532 | 65 (65) | 26,040,673 | 7 | 28 / 26 / 11 | 84, 41.7% | 84 | 65, 62 | 0 | 0 | 84, 41.7% | 0 | 84, 0 | 448, 58.3% |
| 7 | 8 | 1,314 | 84 (42) | 381,718,337 | 1 | 84 / 0 / 0 | 318, 38.9% | 318 | 84, 84 | 0 | 0 | 84, 18.2% | 0 | 318, 0 | 136, 1.6% |

Waves of its largest batch, degree 8:

| Wave | Promoted rows (elements) | Reached targets | Share of the batch |
|--:|--:|--:|--:|
| 1 | 84 (42) | 318 | 38.9% |

## 7x7, batch by batch

| Batch | Degree | Targets | Promoted (elements) | Pass products | Depth | Triggers | Reached targets, share | Foreseen targets | Foreseen promoted, right | Escaped | Over-reach | Changed targets, share | Unreached that differ | Frontier, misses | Prefix targets, share |
|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 3 | 49 | 21 (21) | 200,196 | 14 | 1 / 11 / 9 | 41, 98.1% | 41 | 21, 17 | 0 | 0 | 41, 98.1% | 0 | 41, 0 | 8, 1.9% |
| 3 | 4 | 127 | 42 (42) | 2,455,100 | 7 | 7 / 27 / 8 | 71, 85.5% | 71 | 42, 27 | 0 | 0 | 71, 85.5% | 0 | 71, 0 | 56, 14.5% |
| 4 | 5 | 462 | 78 (78) | 35,088,072 | 12 | 14 / 18 / 46 | 140, 48.5% | 140 | 78, 78 | 0 | 0 | 140, 48.5% | 0 | 140, 0 | 322, 51.5% |
| 5 | 6 | 1,013 | 128 (122) | 233,193,761 | 10 | 34 / 14 / 80 | 224, 40.8% | 224 | 128, 128 | 0 | 0 | 224, 40.8% | 0 | 224, 0 | 789, 59.2% |
| 6 | 7 | 2,331 | 194 (180) | 1,321,800,569 | 4 | 98 / 56 / 40 | 294, 30.3% | 294 | 194, 194 | 0 | 0 | 294, 30.3% | 0 | 294, 0 | 2,037, 69.7% |
| 8 | 9 | 5,033 | 324 (162) | 23,654,622,231 | 2 | 294 / 0 / 30 | 1,184, 38.7% | 1,184 | 324, 324 | 0 | 0 | 432, 20.1% | 0 | 1,184, 0 | 650, 2.3% |

Waves of its largest batch, degree 9:

| Wave | Promoted rows (elements) | Reached targets | Share of the batch |
|--:|--:|--:|--:|
| 1 | 294 (132) | 0 | 12.4% |
| 2 | 30 (30) | 1,184 | 26.3% |

## 4x12, batch by batch

| Batch | Degree | Targets | Promoted (elements) | Pass products | Depth | Triggers | Reached targets, share | Foreseen targets | Foreseen promoted, right | Escaped | Over-reach | Changed targets, share | Unreached that differ | Frontier, misses | Prefix targets, share |
|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | 3 | 48 | 18 (18) | 143,201 | 9 | 1 / 9 / 8 | 23, 49.6% | 23 | 18, 6 | 0 | 0 | 23, 49.6% | 0 | 23, 0 | 25, 50.4% |
| 3 | 4 | 194 | 15 (15) | 6,317,090 | 6 | 4 / 5 / 6 | 24, 2.8% | 24 | 15, 6 | 0 | 0 | 24, 2.8% | 0 | 24, 0 | 170, 97.2% |
| 4 | 5 | 1,070 | 6 (6) | 479,761,902 | 1 | 6 / 0 / 0 | 34, 0.1% | 34 | 6, 6 | 0 | 0 | 34, 0.1% | 0 | 34, 0 | 1,036, 99.9% |
| 5 | 6 | 3,215 | 1,249 (1,229) | 13,397,365,927 | 13 | 233 / 910 / 106 | 1,932, 95.2% | 1,932 | 1,249, 871 | 0 | 0 | 1,932, 95.2% | 0 | 1,932, 0 | 208, 0.6% |
| 7 | 8 | 1,507 | 65 (28) | 1,119,242,531 | 2 | 57 / 0 / 8 | 117, 68.3% | 117 | 65, 65 | 0 | 0 | 56, 47.1% | 0 | 117, 0 | 1,338, 30.1% |
| 8 | 9 | 1,086 | 100 (16) | 589,525,646 | 1 | 100 / 0 / 0 | 20, 72.5% | 20 | 100, 100 | 0 | 0 | 20, 72.5% | 0 | 20, 0 | 1,066, 27.5% |
| 9 | 10 | 845 | 72 (33) | 413,751,671 | 1 | 72 / 0 / 0 | 168, 81.6% | 168 | 72, 72 | 0 | 0 | 33, 71.4% | 0 | 168, 0 | 677, 18.4% |
| 10 | 11 | 739 | 97 (10) | 989,248,079 | 2 | 67 / 30 / 0 | 401, 98.3% | 401 | 97, 97 | 0 | 0 | 10, 37.1% | 0 | 401, 0 | 338, 1.7% |
| 11 | 12 | 423 | 126 (22) | 475,359,942 | 1 | 126 / 0 / 0 | 57, 93.4% | 57 | 126, 126 | 0 | 0 | 57, 93.4% | 0 | 57, 0 | 366, 6.6% |
| 12 | 13 | 459 | 105 (46) | 399,815,710 | 3 | 57 / 2 / 46 | 185, 96.4% | 185 | 105, 105 | 0 | 0 | 74, 92.3% | 0 | 185, 0 | 274, 3.6% |
| 13 | 14 | 326 | 81 (15) | 295,519,792 | 2 | 26 / 55 / 0 | 220, 99.4% | 220 | 81, 81 | 0 | 0 | 15, 93.1% | 0 | 220, 0 | 106, 0.6% |

Waves of its largest batch, degree 6:

| Wave | Promoted rows (elements) | Reached targets | Share of the batch |
|--:|--:|--:|--:|
| 1 | 53 (33) | 14 | 0.5% |
| 2 | 213 (213) | 2 | 2.9% |
| 3 | 39 (39) | 300 | 2.6% |
| 4 | 28 (28) | 0 | 0.6% |
| 5 | 246 (246) | 296 | 9.9% |
| 6 | 28 (28) | 0 | 1.0% |
| 7 | 246 (246) | 236 | 14.5% |
| 8 | 28 (28) | 0 | 1.4% |
| 9 | 212 (212) | 174 | 15.5% |
| 10 | 28 (28) | 0 | 1.7% |
| 11 | 92 (92) | 182 | 11.7% |
| 12 | 28 (28) | 0 | 2.0% |
| 13 | 8 (8) | 728 | 31.1% |
