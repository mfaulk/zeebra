# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^20`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## KoalaBear — 4 B element, two-adicity 24, Karatsuba base case 48
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.1 | 0.1 | 0.8 | 1.00x | 0.15x |
| 32 | 62 | 0.5 | 0.5 | 1.5 | 1.00x | 0.36x |
| 64 | 126 | 2.2 | 1.8 | 2.9 | 1.26x | 0.60x |
| 128 | 254 | 8.6 | 5.2 | 5.8 | 1.67x | 0.89x |
| 256 | 510 | 34.5 | 15.3 | 12.0 | 2.25x | 1.27x |
| 512 | 1022 | 137.2 | 46.2 | 25.4 | 2.97x | 1.82x |
| 1024 | 2046 | 528.9 | 133.9 | 51.6 | 3.95x | 2.60x |
| 2048 | 4094 | 1966.5 | 367.8 | 99.2 | 5.35x | 3.71x |
| 4096 | 8190 | 7642.1 | 1085.1 | 203.5 | 7.04x | 5.33x |
| 8192 | 16382 | 30692.0 | 3046.3 | 410.8 | 10.08x | 7.42x |
| 16384 | 32766 | 123536.7 | 10004.9 | 948.3 | 12.35x | 10.55x |
| 32768 | 65534 | skipped | 29835.7 | 2142.2 | - | 13.93x |
| 65536 | 131070 | skipped | 89990.0 | 4958.0 | - | 18.15x |
| 131072 | 262142 | skipped | 270739.2 | 10685.3 | - | 25.34x |
| 262144 | 524286 | skipped | 813741.7 | 22886.0 | - | 35.56x |
| 524288 | 1048574 | skipped | 2449390.3 | 50779.5 | - | 48.24x |
| 1048576 | 2097150 | skipped | 7351582.5 | 107163.9 | - | 68.60x |

**Karatsuba-vs-transform crossing is in (254, 510] product degree.** Rounded up to a power of two as #124 rounds: **512**.
