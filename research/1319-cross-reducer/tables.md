# #1319 cross-reducer run test: 16 rows

Commit: 695f82a1. Counts only; one worker, serial cascade, no lanes.

## 1. In-run test (#1296) and cross-reducer test

| Row | In-run skipped | In-run net | Cross tests (passed) | Cross rows ruled | Cross skipped | Cross test cost | Cross net |
|---|---:|---:|---:|---:|---:|---:|---:|
| eco-12@m31 | 0.8% | 0.4% | 242 (0) | 0 of 1,013 zero | 0.0% | 0.6% | -0.6% |
| eco-12@w59 | 4.4% | 2.5% | 253 (0) | 0 of 1,013 zero | 0.0% | 0.6% | -0.6% |
| eco-13@m31 | 1.3% | 0.7% | 504 (0) | 0 of 2,036 zero | 0.0% | 0.3% | -0.3% |
| eco-13@w59 | 5.6% | 3.5% | 517 (0) | 0 of 2,036 zero | 0.0% | 0.3% | -0.3% |
| katsura-11@m31 | 57.5% | 44.4% | 27 (9) | 81 of 145 zero | 62.3% | 16.4% | 45.9% |
| katsura-11@w59 | 60.8% | 52.2% | 30 (12) | 87 of 145 zero | 65.6% | 10.3% | 55.2% |
| katsura-12@m31 | 65.2% | 54.8% | 50 (16) | 172 of 273 zero | 66.2% | 15.3% | 50.9% |
| katsura-12@w59 | 66.5% | 60.3% | 52 (18) | 176 of 273 zero | 67.5% | 8.8% | 58.7% |
| gen-chandrasekhar-h-11@p31 | 7.7% | -0.5% | 686 (17) | 136 of 1,981 zero | 9.2% | 9.9% | -0.7% |
| gen-chandrasekhar-h-11@p64 | 19.8% | 6.7% | 694 (17) | 136 of 1,981 zero | 9.2% | 7.8% | 1.4% |
| gen-chandrasekhar-h-12@p31 | 13.1% | 3.6% | 1,406 (47) | 376 of 4,017 zero | 14.0% | 10.3% | 3.7% |
| gen-chandrasekhar-h-12@p64 | 22.4% | 10.7% | 1,415 (47) | 376 of 4,017 zero | 14.0% | 7.4% | 6.6% |
| gen-chandrasekhar-h-13@p31 | 17.6% | 7.5% | 2,854 (117) | 936 of 8,100 zero | 18.8% | 11.0% | 7.8% |
| gen-chandrasekhar-h-13@p64 | 24.9% | 14.5% | 2,864 (117) | 936 of 8,100 zero | 18.8% | 7.2% | 11.6% |
| mq-random-11-s11@m31 | 9.0% | 6.9% | 178 (16) | 152 of 663 zero | 25.8% | 13.0% | 12.8% |
| mq-random-11-s11@w59 | 13.0% | 9.9% | 180 (17) | 154 of 663 zero | 26.1% | 9.8% | 16.3% |

## 2. Divergences: rows a passing cross-reducer test rules that the engine does not find zero

| Row | Rows ruled | Engine made an element | Engine found singular | Their products / zero products |
|---|---:|---:|---:|---:|
| eco-12@m31 | 0 | 0 | 0 | 0.0% |
| eco-12@w59 | 0 | 0 | 0 | 0.0% |
| eco-13@m31 | 0 | 0 | 0 | 0.0% |
| eco-13@w59 | 0 | 0 | 0 | 0.0% |
| katsura-11@m31 | 81 | 0 | 0 | 0.0% |
| katsura-11@w59 | 87 | 0 | 0 | 0.0% |
| katsura-12@m31 | 172 | 0 | 0 | 0.0% |
| katsura-12@w59 | 176 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-11@p31 | 136 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-11@p64 | 136 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-12@p31 | 376 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-12@p64 | 376 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-13@p31 | 936 | 0 | 0 | 0.0% |
| gen-chandrasekhar-h-13@p64 | 936 | 0 | 0 | 0.0% |
| mq-random-11-s11@m31 | 152 | 0 | 0 | 0.0% |
| mq-random-11-s11@w59 | 154 | 0 | 0 | 0.0% |

## 3. Decision rule (half of zero-row products, two families)

| Family | Rows meeting it (gross) | Rows meeting it (net of test cost) |
|---|---:|---:|
| Eco | 0 of 4 | 0 of 4 |
| Katsura | 4 of 4 | 3 of 4 |
| Chandrasekhar-H | 0 of 6 | 0 of 6 |
| MQ11 | 0 of 2 | 0 of 2 |
