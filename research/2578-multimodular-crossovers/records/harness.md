zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 3, cap: 4s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| m31 | dense | divrem | 4096 | 1 | 0.777 | 0.405 | 1.390 | 1.92 | 0.56 |
| m31 | dense | divrem | 8192 | 1 | 1.638 | 0.853 | 3.003 | 1.92 | 0.55 |
| m31 | dense | divrem | 16384 | 1 | 3.429 | 1.799 | 6.540 | 1.91 | 0.52 |
| m31 | dense | divrem | 65536 | 1 | 14.714 | 8.328 | 31.415 | 1.77 | 0.47 |
| m31 | dense | divrem | 262144 | 1 | 62.390 | 39.322 | 145.981 | 1.59 | 0.43 |
| m31 | dense | mulfft | 4096 | 1 | 0.246 | 0.127 | 0.218 | 1.94 | 1.13 |
| m31 | dense | mulfft | 8192 | 1 | 0.519 | 0.258 | 0.472 | 2.01 | 1.10 |
| m31 | dense | mulfft | 16384 | 1 | 1.050 | 0.548 | 1.027 | 1.92 | 1.02 |
| m31 | dense | mulfft | 65536 | 1 | 4.422 | 2.572 | 5.421 | 1.72 | 0.82 |
| m31 | dense | mulfft | 262144 | 1 | 19.720 | 11.958 | 23.845 | 1.65 | 0.83 |
| p64m59 | dense | divrem | 4096 | 1 | 1.418 | 0.670 | 2.160 | 2.12 | 0.66 |
| p64m59 | dense | divrem | 8192 | 1 | 2.908 | 1.470 | 4.546 | 1.98 | 0.64 |
| p64m59 | dense | divrem | 16384 | 1 | 6.022 | 3.127 | 9.678 | 1.93 | 0.62 |
| p64m59 | dense | divrem | 65536 | 1 | 25.113 | 13.929 | 44.315 | 1.80 | 0.57 |
| p64m59 | dense | divrem | 262144 | 1 | 107.937 | 64.780 | 202.393 | 1.67 | 0.53 |
| p64m59 | dense | mulfft | 4096 | 1 | 0.442 | 0.226 | 0.539 | 1.95 | 0.82 |
| p64m59 | dense | mulfft | 8192 | 1 | 0.908 | 0.465 | 1.115 | 1.95 | 0.81 |
| p64m59 | dense | mulfft | 16384 | 1 | 1.899 | 1.018 | 2.389 | 1.87 | 0.79 |
| p64m59 | dense | mulfft | 65536 | 1 | 7.740 | 4.604 | 11.399 | 1.68 | 0.68 |
| p64m59 | dense | mulfft | 262144 | 1 | 34.654 | 21.113 | 49.228 | 1.64 | 0.70 |
