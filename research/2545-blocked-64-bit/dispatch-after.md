# Multiplication dispatch: schoolbook, Karatsuba, transform (#185)

ISA: not x86_64; the x86-64-v3 floor does not apply

Operand lengths `2^4..=2^12`; schoolbook skipped above length 16384. Minimum of up to 7 interleaved repetitions.

## Goldilocks — 8 B element, two-adicity 32, Karatsuba base case 16
| operand len | product deg | schoolbook us | dense us | ntt us | school/dense | dense/ntt |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.2 | 0.2 | 1.0 | 1.00x | 0.17x |
| 32 | 62 | 0.7 | 0.6 | 1.7 | 1.14x | 0.34x |
| 64 | 126 | 2.5 | 1.6 | 2.9 | 1.56x | 0.57x |
| 128 | 254 | 10.1 | 4.8 | 5.4 | 2.09x | 0.89x |
| 256 | 510 | 40.5 | 14.6 | 10.9 | 2.77x | 1.34x |
| 512 | 1022 | 164.1 | 48.0 | 22.3 | 3.42x | 2.15x |
| 1024 | 2046 | 700.7 | 142.9 | 50.1 | 4.90x | 2.85x |
| 2048 | 4094 | 2849.9 | 439.4 | 105.2 | 6.49x | 4.18x |
| 4096 | 8190 | 11397.0 | 1324.5 | 219.8 | 8.60x | 6.03x |

**Karatsuba-vs-transform crossing is in (254, 510] product degree.** Rounded up to a power of two as #124 rounds: **512**.
