## Features (probe arm; deterministic)

| Row | N | D | stable | c = cells + unit cols | c / D | Krylov degree m | closed | feature ms |
|---|---:|---:|---|---:|---:|---:|---|---:|
| `katsura-6` | 6 | 32 | True | 373 | 11.66 | 32 | True | 0.0 |
| `katsura-7` | 7 | 64 | True | 1,374 | 21.47 | 64 | True | 0.3 |
| `katsura-9` | 9 | 256 | True | 20,544 | 80.25 | 256 | True | 11.8 |
| `katsura-10` | 10 | 512 | True | 80,191 | 156.62 | 512 | True | 86.6 |
| `katsura-11` | 11 | 1,024 | True | 315,649 | 308.25 | 1,024 | True | 667.6 |
| `katsura-12` | 12 | 2,048 | True | 1,245,739 | 608.27 | 2,048 | True | 5228.4 |
| `cyclic-6` | 6 | 156 | False | 799 | 5.12 | 48 | True | 0.4 |
| `cyclic-7` | 7 | 924 | True | 18,216 | 19.71 | 203 | True | 11.8 |
| `pquad-9-1` | 9 | 512 | True | 64,898 | 126.75 | 512 | True | 78.7 |
| `pquad-10-1` | 10 | 1,024 | True | 258,820 | 252.75 | 1,024 | True | 913.4 |
| `pquad-11-1` | 11 | 2,048 | True | 947,762 | 462.77 | 2,048 | True | 3838.0 |
| `wd-4-6` | 4 | 1,296 | False | 1,512 | 1.17 | 1,296 | True | 11.8 |
| `wd-4-8` | 4 | 4,096 | False | 4,608 | 1.12 | 4,096 | True | 92.2 |
| `wdsq-4-6` | 4 | 2,592 | False | 3,456 | 1.33 | 2,592 | True | 47.6 |
| `wdcu-3-8` | 3 | 1,536 | False | 2,048 | 1.33 | 1,536 | True | 16.6 |
| `wdns-4-6` | 5 | 2,592 | False | 3,024 | 1.17 | 1,296 | True | 45.5 |
| `wdnr-4-6` | 5 | 2,592 | False | 3,024 | 1.17 | 1,296 | True | 35.5 |

## Conversion medians and regret (macOS, n = 3, ms)

| Row | adaptive route (fallback) | adaptive | wiedemann | classical | shape | conversion regret | task regret | shape ÷ best of W/C |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `katsura-6` | Classical (SmallQuotient, 0 att.) | 0.4 | 0.3 | 0.4 | 0.4 | 1.52 | 1.19 | 1.37 |
| `katsura-7` | Classical (SmallQuotient, 0 att.) | 1.2 | 0.7 | 1.0 | 1.1 | 1.66 | 1.31 | 1.45 |
| `katsura-9` | Classical (DenseOperator, 0 att.) | 19.8 | 20.8 | 18.7 | 22.7 | 1.06 | 1.05 | 1.21 |
| `katsura-10` | Classical (DenseOperator, 0 att.) | 120.0 | 147.1 | 121.3 | 145.3 | 0.99 | 0.99 | 1.20 |
| `katsura-11` | Classical (DenseOperator, 0 att.) | 881.2 | 1,101.8 | 872.3 | 1,076.6 | 1.01 | 1.01 | 1.23 |
| `katsura-12` | Classical (DenseOperator, 0 att.) | 6,922.2 | 8,551.0 | 6,931.6 | 8,560.6 | 1.00 | 1.00 | 1.24 |
| `cyclic-6` | Classical (NonCyclicProjection, 3 att.) | 3.5 | 3.5 | 2.2 | unsupported | 1.61 | 1.18 | - |
| `cyclic-7` | Classical (NonCyclicProjection, 3 att.) | 200.3 | 194.4 | 57.7 | unsupported | 3.47 | 1.67 | - |
| `pquad-9-1` | Wiedemann | 122.8 | 123.2 | 104.4 | 134.8 | 1.18 | 1.07 | 1.29 |
| `pquad-10-1` | Wiedemann | 899.5 | 907.4 | 646.5 | 788.5 | 1.39 | 1.21 | 1.22 |
| `pquad-11-1` | Wiedemann | 6,405.7 | 6,403.7 | 4,896.5 | 7,115.7 | 1.31 | 1.18 | 1.45 |
| `wd-4-6` | Wiedemann | 13.9 | 14.5 | 117.2 | 115.2 | 0.96 | 0.96 | 7.97 |
| `wd-4-8` | Wiedemann | 73.3 | 71.6 | 2,666.9 | 2,595.4 | 1.02 | 1.02 | 36.23 |
| `wdsq-4-6` | Wiedemann | 49.0 | 48.7 | 1,139.0 | 1,100.4 | 1.01 | 1.01 | 22.61 |
| `wdcu-3-8` | Wiedemann | 18.5 | 18.5 | 251.7 | 247.9 | 1.00 | 1.00 | 13.43 |
| `wdns-4-6` | Classical (NonCyclicProjection, 3 att.) | 537.4 | 530.5 | 472.8 | unsupported | 1.14 | 1.14 | - |
| `wdnr-4-6` | Classical (NonCyclicProjection, 3 att.) | 523.5 | 520.2 | 457.2 | unsupported | 1.15 | 1.15 | - |

## Operation counts (machine-independent) and laptop rates

Wiedemann success: (2D - 1) c transposed products + D c certificate products. Classical walk: R row operations of length D. Rates are the laptop's stage time per counted operation.

| Row | D | c | W ops = 3Dc | R | C ops = R D | W / C ops | operators built (C arm) | C operator ms | W operator ms | W scalar ns/op | C walk ns/op |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `katsura-6` | 32 | 373 | 3.58e+04 | 612 | 1.96e+04 | 1.83 | 6 | 0.2 | 0.1 | 2.07 | 4.08 |
| `katsura-7` | 64 | 1,374 | 2.64e+05 | 2,335 | 1.49e+05 | 1.77 | 7 | 0.6 | 0.1 | 1.34 | 1.89 |
| `katsura-9` | 256 | 20,544 | 1.58e+07 | 34,569 | 8.85e+06 | 1.78 | 9 | 6.3 | 0.8 | 1.14 | 1.22 |
| `katsura-10` | 512 | 80,191 | 1.23e+08 | 135,267 | 6.93e+07 | 1.78 | 10 | 39.2 | 2.8 | 1.11 | 1.10 |
| `katsura-11` | 1,024 | 315,649 | 9.7e+08 | 533,821 | 5.47e+08 | 1.77 | 11 | 266.6 | 11.6 | 1.10 | 1.06 |
| `katsura-12` | 2,048 | 1,245,739 | 7.65e+09 | 2,118,392 | 4.34e+09 | 1.76 | 12 | 2,115.3 | 43.5 | 1.10 | 1.08 |
| `cyclic-6` | 156 | 799 | 3.74e+05 | 1,629 | 2.54e+05 | 1.47 | 6 | 0.9 | 1.0 | - | 4.01 |
| `cyclic-7` | 924 | 18,216 | 5.05e+07 | 58,474 | 5.4e+07 | 0.93 | 7 | 6.4 | 8.5 | - | 0.90 |
| `pquad-9-1` | 512 | 64,898 | 9.97e+07 | 135,269 | 6.93e+07 | 1.44 | 9 | 21.2 | 2.6 | 1.15 | 1.12 |
| `pquad-10-1` | 1,024 | 258,820 | 7.95e+08 | 533,816 | 5.47e+08 | 1.45 | 10 | 89.6 | 8.8 | 1.11 | 0.99 |
| `pquad-11-1` | 2,048 | 947,762 | 5.82e+09 | 2,118,382 | 4.34e+09 | 1.34 | 11 | 504.6 | 33.7 | 1.08 | 1.00 |
| `wd-4-6` | 1,296 | 1,512 | 5.88e+06 | 139,540 | 1.81e+08 | 0.03 | 4 | 0.7 | 0.5 | 0.77 | 0.64 |
| `wd-4-8` | 4,096 | 4,608 | 5.66e+07 | 1,047,044 | 4.29e+09 | 0.01 | 4 | 1.0 | 0.7 | 0.68 | 0.62 |
| `wdsq-4-6` | 2,592 | 3,456 | 2.69e+07 | 704,494 | 1.83e+09 | 0.01 | 4 | 0.8 | 0.4 | 0.82 | 0.62 |
| `wdcu-3-8` | 1,536 | 2,048 | 9.44e+06 | 263,147 | 4.04e+08 | 0.02 | 3 | 0.4 | 0.2 | 0.81 | 0.62 |
| `wdns-4-6` | 2,592 | 3,024 | 2.35e+07 | 278,861 | 7.23e+08 | 0.03 | 5 | 1.1 | 1.1 | - | 0.65 |
| `wdnr-4-6` | 2,592 | 3,024 | 2.35e+07 | 278,860 | 7.23e+08 | 0.03 | 5 | 1.7 | 2.3 | - | 0.63 |

## Failed projections: discarded work and the one-projection certificate

| Row | D | m | attempts | discarded ms (adaptive) | share of adaptive | products now = 3(2D - 1) | with certificate = 2D - 1 + m | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `cyclic-6` | 156 | 48 | 3 | 1.2 | 36% | 933 | 359 | 0.38 |
| `cyclic-7` | 924 | 203 | 3 | 137.3 | 69% | 5,541 | 2,050 | 0.37 |
| `wdns-4-6` | 2,592 | 1,296 | 3 | 58.6 | 11% | 15,549 | 6,479 | 0.42 |
| `wdnr-4-6` | 2,592 | 1,296 | 3 | 58.0 | 11% | 15,549 | 6,479 | 0.42 |
