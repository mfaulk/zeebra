# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^12`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## Goldilocks — 8 B element, two-adicity 32, Karatsuba base case 16
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.2 | 0.2 | 1.0 | 1.00x | 0.16x |
| 32 | 62 | 0.7 | 0.6 | 1.8 | 1.14x | 0.33x |
| 64 | 126 | 2.6 | 1.6 | 3.1 | 1.59x | 0.53x |
| 128 | 254 | 10.1 | 4.8 | 6.0 | 2.11x | 0.79x |
| 256 | 510 | 40.4 | 14.5 | 12.8 | 2.78x | 1.14x |
| 512 | 1022 | 169.8 | 45.8 | 26.4 | 3.71x | 1.73x |
| 1024 | 2046 | 701.2 | 146.1 | 61.5 | 4.80x | 2.38x |
| 2048 | 4094 | 2859.8 | 439.7 | 132.8 | 6.50x | 3.31x |
| 4096 | 8190 | 11423.0 | 1326.4 | 282.5 | 8.61x | 4.69x |

**Karatsuba-vs-transform crossing is in (254, 510] product degree.** Rounded up to a power of two as #124 rounds: **512**.
