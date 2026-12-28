zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 4s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| p64m59 | dense | mulfft | 16384 | 1 | 2.061 | 1.130 | 2.532 | 1.82 | 0.81 |
| p64m59 | dense | mulfft | 32768 | 1 | 4.141 | 2.380 | 5.373 | 1.74 | 0.77 |
| p64m59 | dense | mulfft | 65536 | 1 | 8.739 | 5.033 | 12.365 | 1.74 | 0.71 |
| p64m59 | dense | mulfft | 131072 | 1 | 18.124 | 10.622 | 25.788 | 1.71 | 0.70 |
| p64m59 | dense | mulfft | 262144 | 1 | 41.612 | 23.834 | 53.928 | 1.75 | 0.77 |
| p64m59 | dense | divrem | 16384 | 1 | 7.109 | 3.486 | 10.856 | 2.04 | 0.65 |
| p64m59 | dense | divrem | 32768 | 1 | 14.423 | 7.276 | 22.459 | 1.98 | 0.64 |
| p64m59 | dense | divrem | 65536 | 1 | 28.884 | 15.302 | 47.912 | 1.89 | 0.60 |
| p64m59 | dense | divrem | 131072 | 1 | 59.896 | 33.741 | 102.398 | 1.78 | 0.58 |
| p64m59 | dense | divrem | 262144 | 1 | 122.860 | 71.356 | 216.921 | 1.72 | 0.57 |
| m31 | dense | mulfft | 16384 | 1 | 1.142 | 0.628 | 1.168 | 1.82 | 0.98 |
| m31 | dense | mulfft | 32768 | 1 | 2.393 | 1.349 | 2.463 | 1.77 | 0.97 |
| m31 | dense | mulfft | 65536 | 1 | 4.857 | 2.860 | 6.052 | 1.70 | 0.80 |
| m31 | dense | mulfft | 131072 | 1 | 10.926 | 6.133 | 13.177 | 1.78 | 0.83 |
| m31 | dense | mulfft | 262144 | 1 | 22.573 | 13.635 | 26.559 | 1.66 | 0.85 |
| m31 | dense | divrem | 16384 | 1 | 9.571 | 2.053 | 6.988 | 4.66 | 1.37 |
| m31 | dense | divrem | 32768 | 1 | 12.267 | 4.329 | 15.297 | 2.83 | 0.80 |
| m31 | dense | divrem | 65536 | 1 | 20.844 | 9.126 | 34.149 | 2.28 | 0.61 |
| m31 | dense | divrem | 131072 | 1 | 38.212 | 19.742 | 72.679 | 1.94 | 0.53 |
| m31 | dense | divrem | 262144 | 1 | 74.415 | 43.382 | 159.077 | 1.72 | 0.47 |
| goldilocks | dense | mulfft | 16384 | 1 | 0.929 | 1.127 | 2.474 | 0.82 | 0.38 |
| goldilocks | dense | mulfft | 32768 | 1 | 1.998 | 2.371 | 5.244 | 0.84 | 0.38 |
| goldilocks | dense | mulfft | 65536 | 1 | 4.150 | 4.973 | 12.284 | 0.83 | 0.34 |
| goldilocks | dense | mulfft | 131072 | 1 | 8.920 | 10.687 | 24.972 | 0.83 | 0.36 |
| goldilocks | dense | mulfft | 262144 | 1 | 19.285 | 23.116 | 52.777 | 0.83 | 0.37 |
| goldilocks | dense | divrem | 16384 | 1 | 2.602 | 3.438 | 10.236 | 0.76 | 0.25 |
| goldilocks | dense | divrem | 32768 | 1 | 5.204 | 7.197 | 22.239 | 0.72 | 0.23 |
| goldilocks | dense | divrem | 65536 | 1 | 10.707 | 15.224 | 47.786 | 0.70 | 0.22 |
| goldilocks | dense | divrem | 131072 | 1 | 21.804 | 33.585 | 103.461 | 0.65 | 0.21 |
| goldilocks | dense | divrem | 262144 | 1 | 46.447 | 70.376 | 210.288 | 0.66 | 0.22 |
zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 4s a call, threads: 4

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| p64m59 | dense | mulfft | 16384 | 4 | 1.090 | 0.376 | 0.932 | 2.90 | 1.17 |
| p64m59 | dense | mulfft | 32768 | 4 | 2.094 | 0.777 | 1.842 | 2.70 | 1.14 |
| p64m59 | dense | mulfft | 65536 | 4 | 4.309 | 1.635 | 4.222 | 2.64 | 1.02 |
| p64m59 | dense | mulfft | 131072 | 4 | 9.053 | 3.433 | 8.830 | 2.64 | 1.03 |
| p64m59 | dense | mulfft | 262144 | 4 | 19.711 | 7.491 | 17.560 | 2.63 | 1.12 |
| p64m59 | dense | divrem | 16384 | 4 | 13.310 | 5.089 | 16.781 | 2.62 | 0.79 |
| p64m59 | dense | divrem | 32768 | 4 | 23.497 | 8.782 | 36.343 | 2.68 | 0.65 |
| p64m59 | dense | divrem | 65536 | 4 | 37.788 | 15.636 | 63.542 | 2.42 | 0.59 |
| p64m59 | dense | divrem | 131072 | 4 | 77.311 | 37.685 | 123.711 | 2.05 | 0.62 |
| p64m59 | dense | divrem | 262144 | 4 | 137.685 | 52.408 | 211.687 | 2.63 | 0.65 |
| m31 | dense | mulfft | 16384 | 4 | 1.763 | 0.833 | 1.194 | 2.12 | 1.48 |
| m31 | dense | mulfft | 32768 | 4 | 2.694 | 1.746 | 2.753 | 1.54 | 0.98 |
| m31 | dense | mulfft | 65536 | 4 | 6.318 | 3.841 | 6.278 | 1.65 | 1.01 |
| m31 | dense | mulfft | 131072 | 4 | 12.991 | 7.988 | 12.991 | 1.63 | 1.00 |
| m31 | dense | mulfft | 262144 | 4 | 22.073 | 11.972 | 28.759 | 1.84 | 0.77 |
| m31 | dense | divrem | 16384 | 4 | 15.865 | 3.127 | 7.724 | 5.07 | 2.05 |
| m31 | dense | divrem | 32768 | 4 | 11.687 | 4.187 | 17.506 | 2.79 | 0.67 |
| m31 | dense | divrem | 65536 | 4 | 13.724 | 5.158 | 36.438 | 2.66 | 0.38 |
| m31 | dense | divrem | 131072 | 4 | 22.050 | 10.495 | 75.544 | 2.10 | 0.29 |
| m31 | dense | divrem | 262144 | 4 | 39.424 | 23.210 | 163.790 | 1.70 | 0.24 |
| goldilocks | dense | mulfft | 16384 | 4 | 0.495 | 0.370 | 1.084 | 1.34 | 0.46 |
| goldilocks | dense | mulfft | 32768 | 4 | 0.905 | 0.765 | 1.781 | 1.18 | 0.51 |
| goldilocks | dense | mulfft | 65536 | 4 | 1.515 | 1.603 | 4.223 | 0.94 | 0.36 |
| goldilocks | dense | mulfft | 131072 | 4 | 3.212 | 3.454 | 9.568 | 0.93 | 0.34 |
| goldilocks | dense | mulfft | 262144 | 4 | 6.365 | 7.594 | 17.666 | 0.84 | 0.36 |
| goldilocks | dense | divrem | 16384 | 4 | 2.102 | 1.500 | 4.833 | 1.40 | 0.43 |
| goldilocks | dense | divrem | 32768 | 4 | 3.696 | 2.788 | 9.352 | 1.33 | 0.40 |
| goldilocks | dense | divrem | 65536 | 4 | 6.163 | 5.513 | 19.231 | 1.12 | 0.32 |
| goldilocks | dense | divrem | 131072 | 4 | 10.633 | 11.491 | 40.029 | 0.93 | 0.27 |
| goldilocks | dense | divrem | 262144 | 4 | 21.352 | 24.397 | 84.239 | 0.88 | 0.25 |
