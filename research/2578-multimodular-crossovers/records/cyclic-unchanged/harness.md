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
| m31 | dense | divrem | 4096 | 1 | 1.089 | 0.405 | 1.418 | 2.69 | 0.77 |
| m31 | dense | divrem | 8192 | 1 | 2.262 | 0.872 | 3.052 | 2.59 | 0.74 |
| m31 | dense | divrem | 16384 | 1 | 4.763 | 1.904 | 6.635 | 2.50 | 0.72 |
| m31 | dense | divrem | 65536 | 1 | 16.036 | 8.496 | 31.908 | 1.89 | 0.50 |
| m31 | dense | mulfft | 4096 | 1 | 0.251 | 0.127 | 0.222 | 1.99 | 1.13 |
| m31 | dense | mulfft | 8192 | 1 | 0.524 | 0.259 | 0.471 | 2.02 | 1.11 |
| m31 | dense | mulfft | 16384 | 1 | 1.057 | 0.547 | 1.048 | 1.93 | 1.01 |
| m31 | dense | mulfft | 65536 | 1 | 4.476 | 2.591 | 5.483 | 1.73 | 0.82 |
| m31 | dense | mul | 4096 | 1 | 0.254 | 0.126 | 0.223 | 2.01 | 1.14 |
| m31 | dense | mul | 8192 | 1 | 0.517 | 0.259 | 0.472 | 2.00 | 1.09 |
| m31 | dense | mul | 16384 | 1 | 1.065 | 0.566 | 1.046 | 1.88 | 1.02 |
| m31 | dense | mul | 65536 | 1 | 4.485 | 2.602 | 5.518 | 1.72 | 0.81 |
| p64m59 | dense | divrem | 4096 | 1 | 1.608 | 0.683 | 2.198 | 2.36 | 0.73 |
| p64m59 | dense | divrem | 8192 | 1 | 3.139 | 1.501 | 4.618 | 2.09 | 0.68 |
| p64m59 | dense | divrem | 16384 | 1 | 6.302 | 3.193 | 9.830 | 1.97 | 0.64 |
| p64m59 | dense | divrem | 65536 | 1 | 26.029 | 14.471 | 45.136 | 1.80 | 0.58 |
| p64m59 | dense | mulfft | 4096 | 1 | 0.452 | 0.226 | 0.537 | 2.00 | 0.84 |
| p64m59 | dense | mulfft | 8192 | 1 | 0.926 | 0.481 | 1.119 | 1.92 | 0.83 |
| p64m59 | dense | mulfft | 16384 | 1 | 1.927 | 1.048 | 2.390 | 1.84 | 0.81 |
| p64m59 | dense | mulfft | 65536 | 1 | 7.916 | 4.629 | 11.640 | 1.71 | 0.68 |
| p64m59 | dense | mul | 4096 | 1 | 0.447 | 0.227 | 0.542 | 1.97 | 0.82 |
| p64m59 | dense | mul | 8192 | 1 | 0.919 | 0.467 | 1.125 | 1.97 | 0.82 |
| p64m59 | dense | mul | 16384 | 1 | 1.927 | 1.016 | 2.388 | 1.90 | 0.81 |
| p64m59 | dense | mul | 65536 | 1 | 7.920 | 4.653 | 11.560 | 1.70 | 0.69 |
