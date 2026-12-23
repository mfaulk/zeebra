# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^20`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## KoalaBear — 4 B element, two-adicity 24, Karatsuba base case 48
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.1 | 0.1 | 0.7 | 1.00x | 0.19x |
| 32 | 62 | 0.4 | 0.4 | 1.2 | 1.00x | 0.36x |
| 64 | 126 | 1.8 | 1.4 | 1.5 | 1.24x | 0.92x |
| 128 | 254 | 6.9 | 4.1 | 2.5 | 1.68x | 1.62x |
| 256 | 510 | 27.6 | 12.3 | 5.0 | 2.24x | 2.49x |
| 512 | 1022 | 110.0 | 37.0 | 9.7 | 2.97x | 3.83x |
| 1024 | 2046 | 439.6 | 111.5 | 19.9 | 3.94x | 5.60x |
| 2048 | 4094 | 1886.7 | 362.2 | 40.8 | 5.21x | 8.87x |
| 4096 | 8190 | 7681.2 | 1095.3 | 88.1 | 7.01x | 12.44x |
| 8192 | 16382 | 30360.9 | 3076.8 | 183.2 | 9.87x | 16.79x |
| 16384 | 32766 | 122872.2 | 9937.1 | 402.9 | 12.36x | 24.67x |
| 32768 | 65534 | skipped | 29556.0 | 731.2 | - | 40.42x |
| 65536 | 131070 | skipped | 89790.4 | 1638.2 | - | 54.81x |
| 131072 | 262142 | skipped | 270840.5 | 3493.2 | - | 77.53x |
| 262144 | 524286 | skipped | 813754.6 | 7351.8 | - | 110.69x |
| 524288 | 1048574 | skipped | 2445755.8 | 15040.6 | - | 162.61x |
| 1048576 | 2097150 | skipped | 7328082.0 | 31892.9 | - | 229.77x |

**Karatsuba-vs-transform crossing is in (126, 254] product degree.** Rounded up to a power of two as #124 rounds: **256**.
