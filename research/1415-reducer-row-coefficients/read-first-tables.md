### 1 worker, 5 rounds

| Row | Route | Main (s) | Off (s) | On (s) | Off ÷ main | On ÷ off | (range) | On ÷ main | Peak main | Peak off | Peak on | Cut | 1.5 × grobx at return | Peak on ÷ grobx |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-12@m31` | Signature | 0.99 | 1.00 | 0.98 | 1.012 | 0.973 | 0.960–0.990 | 0.977 | 58 | 58 | 46 | 20.6% | |  |
| `eco-13@m31` | Signature | 6.34 | 6.23 | 6.10 | 0.982 | 0.980 | 0.972–0.994 | 0.962 | 213 | 213 | 156 | 27.0% | 90 | 2.59 |
| `katsura-12@m31` | Signature | 1.49 | 1.48 | 1.45 | 1.000 | 0.982 | 0.950–1.026 | 0.964 | 112 | 112 | 76 | 31.9% | 82 | 1.39 |
| `katsura-13@m31` | Signature | 12.30 | 12.15 | 11.67 | 0.988 | 0.963 | 0.917–0.964 | 0.951 | 430 | 430 | 270 | 37.3% | |  |
| `gen-chandrasekhar-h-12@m31` | Signature | 3.15 | 3.12 | 3.11 | 0.989 | 0.998 | 0.978–1.063 | 0.981 | 187 | 187 | 155 | 17.3% | 160 | 1.45 |
| `gen-chandrasekhar-h-13@m31` | Signature | 15.95 | 15.94 | 15.53 | 0.996 | 0.983 | 0.967–1.005 | 0.976 | 643 | 643 | 525 | 18.3% | 549 | 1.44 |
| `mq-full-11-s0@m31` | Signature | 0.92 | 0.93 | 0.88 | 1.014 | 0.941 | 0.929–0.970 | 0.954 | 65 | 65 | 48 | 26.0% | |  |
| `mq-full-12-s0@m31` | Signature | 6.26 | 6.24 | 6.02 | 0.989 | 0.966 | 0.954–0.984 | 0.960 | 217 | 217 | 144 | 33.5% | |  |
| `noon-9@m31` | Signature | 0.89 | 0.92 | 0.88 | 1.034 | 0.950 | 0.936–0.962 | 0.982 | 130 | 130 | 105 | 19.8% | |  |
| `noon-10@m31` | Signature | 7.23 | 7.32 | 7.09 | 1.013 | 0.970 | 0.957–1.013 | 0.981 | 710 | 710 | 552 | 22.2% | |  |
| `eco-12@w59` | Signature | 1.32 | 1.33 | 1.38 | 1.012 | 1.031 | 1.024–1.076 | 1.044 | 61 | 61 | 41 | 32.2% | |  |
| `eco-13@w59` | Signature | 9.15 | 9.23 | 9.14 | 1.013 | 0.995 | 0.981–1.030 | 0.999 | 228 | 228 | 126 | 44.7% | 120 | 1.57 |
| `katsura-12@w59` | Signature | 2.51 | 2.56 | 2.59 | 1.016 | 1.011 | 1.004–1.020 | 1.033 | 113 | 113 | 54 | 52.3% | 108 | 0.75 |
| `katsura-13@w59` | Signature | 19.17 | 19.61 | 20.21 | 1.023 | 1.028 | 0.983–1.030 | 1.050 | 433 | 433 | 184 | 57.4% | |  |
| `gen-chandrasekhar-h-12@w59` | Signature | 3.91 | 3.92 | 4.01 | 1.001 | 1.024 | 1.017–1.033 | 1.027 | 200 | 200 | 134 | 33.1% | 220 | 0.91 |
| `gen-chandrasekhar-h-13@w59` | Signature | 20.14 | 20.59 | 21.12 | 1.010 | 1.023 | 1.008–1.051 | 1.052 | 674 | 674 | 448 | 33.6% | 760 | 0.88 |
| `mq-full-11-s0@w59` | Signature | 3.00 | 2.90 | 3.02 | 0.966 | 1.038 | 1.022–1.048 | 1.008 | 71 | 70 | 46 | 35.1% | |  |
| `mq-full-12-s0@w59` | Signature | 19.47 | 19.87 | 20.61 | 1.016 | 1.040 | 1.016–1.046 | 1.059 | 222 | 223 | 143 | 35.8% | |  |
| `noon-9@w59` | Signature | 0.94 | 0.92 | 0.88 | 0.973 | 0.963 | 0.900–0.982 | 0.938 | 130 | 131 | 105 | 19.4% | |  |
| `noon-10@w59` | Signature | 7.34 | 7.03 | 6.88 | 0.956 | 0.968 | 0.927–0.993 | 0.928 | 710 | 710 | 553 | 22.2% | |  |

### Gate

- Attempts: 300, all complete. One digest per row across both arms and worker counts: True.
- Route, batches, matrix extents and basis size equal across arms in every cell: True.
- Pairs slower than 1.02 (paired median): `noon-9@m31` at 1 (off ÷ main) 1.034, `eco-12@w59` at 1 (on ÷ off) 1.031, `eco-12@w59` at 1 (on ÷ main) 1.044, `katsura-12@w59` at 1 (on ÷ main) 1.033, `katsura-13@w59` at 1 (on ÷ off) 1.028, `katsura-13@w59` at 1 (off ÷ main) 1.023, `katsura-13@w59` at 1 (on ÷ main) 1.050, `gen-chandrasekhar-h-12@w59` at 1 (on ÷ off) 1.024, `gen-chandrasekhar-h-12@w59` at 1 (on ÷ main) 1.027, `gen-chandrasekhar-h-13@w59` at 1 (on ÷ off) 1.023, `gen-chandrasekhar-h-13@w59` at 1 (on ÷ main) 1.052, `mq-full-11-s0@w59` at 1 (on ÷ off) 1.038, `mq-full-12-s0@w59` at 1 (on ÷ off) 1.040, `mq-full-12-s0@w59` at 1 (on ÷ main) 1.059.
- Memory rows at m31 with the library peak down at least 20%: 2 of 3 (eco-13 27.0%, gen-chandrasekhar-h-13 18.3%, katsura-12 31.9%).
- Memory rows at w59 with the library peak down at least 20%: 3 of 3 (eco-13 44.7%, gen-chandrasekhar-h-13 33.6%, katsura-12 52.3%).
