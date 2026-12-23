# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^20`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## KoalaBear — 4 B element, two-adicity 24, Karatsuba base case 48
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.1 | 0.1 | 0.7 | 1.00x | 0.18x |
| 32 | 62 | 0.5 | 0.5 | 1.2 | 1.00x | 0.39x |
| 64 | 126 | 1.8 | 1.4 | 2.3 | 1.30x | 0.60x |
| 128 | 254 | 7.0 | 4.1 | 4.7 | 1.69x | 0.88x |
| 256 | 510 | 30.8 | 12.6 | 9.8 | 2.44x | 1.29x |
| 512 | 1022 | 116.0 | 37.1 | 20.0 | 3.12x | 1.85x |
| 1024 | 2046 | 476.5 | 117.9 | 43.2 | 4.04x | 2.73x |
| 2048 | 4094 | 1768.9 | 335.3 | 90.7 | 5.27x | 3.70x |
| 4096 | 8190 | 7415.4 | 1084.8 | 190.5 | 6.84x | 5.69x |
| 8192 | 16382 | 30432.9 | 3188.0 | 428.8 | 9.55x | 7.43x |
| 16384 | 32766 | 123072.5 | 9864.4 | 884.8 | 12.48x | 11.15x |
| 32768 | 65534 | skipped | 29857.6 | 2154.5 | - | 13.86x |
| 65536 | 131070 | skipped | 90000.2 | 4755.0 | - | 18.93x |
| 131072 | 262142 | skipped | 268916.0 | 10497.1 | - | 25.62x |
| 262144 | 524286 | skipped | 810693.5 | 22850.2 | - | 35.48x |
| 524288 | 1048574 | skipped | 2442579.7 | 49351.0 | - | 49.49x |
| 1048576 | 2097150 | skipped | 7300684.9 | 106360.9 | - | 68.64x |

**Karatsuba-vs-transform crossing is in (254, 510] product degree.** Rounded up to a power of two as #124 rounds: **512**.
