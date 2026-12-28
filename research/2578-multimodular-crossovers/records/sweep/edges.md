
## mersenne31 — 4 B element, two-adicity 1
| operand len | product deg | dense us | crt us | dense/crt |
|---:|---:|---:|---:|---:|
| 1793 | 3584 | 173.4 | 152.7 | 1.14x |
| 1920 | 3838 | 171.7 | 155.4 | 1.10x |
| 2049 | 4096 | 188.6 | 148.8 | 1.27x |
| 2177 | 4352 | 191.5 | 268.5 | 0.71x |
| 2305 | 4608 | 209.6 | 255.4 | 0.82x |
| 2433 | 4864 | 223.8 | 252.6 | 0.89x |
| 2561 | 5120 | 246.1 | 243.0 | 1.01x |

**Karatsuba-vs-CRT crossing is in (4864, 5120] product degree.**

## 2^64-59 — 8 B element, two-adicity 2
| operand len | product deg | dense us | crt us | dense/crt |
|---:|---:|---:|---:|---:|
| 641 | 1280 | 91.0 | 100.3 | 0.91x |
| 705 | 1408 | 100.7 | 95.0 | 1.06x |
| 737 | 1472 | 113.1 | 96.0 | 1.18x |
| 768 | 1534 | 117.8 | 96.7 | 1.22x |
| 769 | 1536 | 121.5 | 94.4 | 1.29x |
| 833 | 1664 | 135.0 | 96.2 | 1.40x |

**Karatsuba-vs-CRT crossing is in (1280, 1408] product degree.**

## 2^31-1-u64 — 8 B element, two-adicity 1
| operand len | product deg | dense us | crt us | dense/crt |
|---:|---:|---:|---:|---:|
| 641 | 1280 | 51.8 | 53.0 | 0.98x |
| 705 | 1408 | 57.9 | 53.5 | 1.08x |
| 737 | 1472 | 63.3 | 54.0 | 1.17x |
| 768 | 1534 | 65.4 | 54.3 | 1.20x |
| 769 | 1536 | 87.3 | 54.0 | 1.62x |
| 833 | 1664 | 72.9 | 55.2 | 1.32x |

**Karatsuba-vs-CRT crossing is in (1280, 1408] product degree.**
