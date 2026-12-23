# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^20`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## KoalaBear — 4 B element, two-adicity 24, Karatsuba base case 48
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.1 | 0.1 | 0.7 | 1.00x | 0.18x |
| 32 | 62 | 0.4 | 0.4 | 1.2 | 1.00x | 0.33x |
| 64 | 126 | 1.8 | 1.4 | 1.7 | 1.30x | 0.82x |
| 128 | 254 | 7.0 | 4.1 | 2.6 | 1.69x | 1.57x |
| 256 | 510 | 27.6 | 12.3 | 5.0 | 2.24x | 2.47x |
| 512 | 1022 | 110.0 | 37.1 | 10.0 | 2.97x | 3.69x |
| 1024 | 2046 | 468.0 | 112.5 | 20.0 | 4.16x | 5.61x |
| 2048 | 4094 | 1811.8 | 356.7 | 41.1 | 5.08x | 8.68x |
| 4096 | 8190 | 7750.7 | 1102.2 | 91.4 | 7.03x | 12.06x |
| 8192 | 16382 | 30641.7 | 3215.8 | 182.2 | 9.53x | 17.64x |
| 16384 | 32766 | 123202.2 | 9982.8 | 397.0 | 12.34x | 25.14x |
| 32768 | 65534 | skipped | 29467.5 | 728.1 | - | 40.47x |
| 65536 | 131070 | skipped | 89792.5 | 1591.5 | - | 56.42x |
| 131072 | 262142 | skipped | 269833.8 | 3565.5 | - | 75.68x |
| 262144 | 524286 | skipped | 813249.1 | 7263.6 | - | 111.96x |
| 524288 | 1048574 | skipped | 2446637.2 | 15141.1 | - | 161.59x |
| 1048576 | 2097150 | skipped | 7316894.0 | 31763.1 | - | 230.36x |

**Karatsuba-vs-transform crossing is in (126, 254] product degree.** Rounded up to a power of two as #124 rounds: **256**.
