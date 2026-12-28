zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 16384 | 1 | 0.977 | 1.107 | 2.456 | 0.88 | 0.40 |
| goldilocks | dense | mulfft | 65536 | 1 | 4.346 | 5.027 | 12.413 | 0.86 | 0.35 |
| goldilocks | dense | divrem | 16384 | 1 | 8.038 | 3.443 | 10.018 | 2.33 | 0.80 |
| goldilocks | dense | divrem | 65536 | 1 | 34.660 | 14.910 | 46.005 | 2.32 | 0.75 |
| koalabear | dense | mulfft | 16384 | 1 | 0.403 | 0.297 | 1.080 | 1.36 | 0.37 |
| koalabear | dense | mulfft | 65536 | 1 | 1.652 | 1.343 | 5.668 | 1.23 | 0.29 |
| koalabear | dense | divrem | 16384 | 1 | 3.040 | 1.088 | 6.740 | 2.79 | 0.45 |
| koalabear | dense | divrem | 65536 | 1 | 12.858 | 4.666 | 32.529 | 2.76 | 0.40 |
zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 2

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 16384 | 2 | 0.678 | 0.718 | 1.554 | 0.94 | 0.44 |
| goldilocks | dense | mulfft | 65536 | 2 | 2.558 | 3.166 | 7.700 | 0.81 | 0.33 |
| goldilocks | dense | divrem | 16384 | 2 | 6.030 | 2.404 | 7.216 | 2.51 | 0.84 |
| goldilocks | dense | divrem | 65536 | 2 | 21.762 | 10.003 | 31.367 | 2.18 | 0.69 |
| koalabear | dense | mulfft | 16384 | 2 | 0.338 | 0.228 | 1.108 | 1.48 | 0.30 |
| koalabear | dense | mulfft | 65536 | 2 | 1.196 | 0.980 | 5.668 | 1.22 | 0.21 |
| koalabear | dense | divrem | 16384 | 2 | 2.871 | 0.966 | 6.726 | 2.97 | 0.43 |
| koalabear | dense | divrem | 65536 | 2 | 10.014 | 3.594 | 32.543 | 2.79 | 0.31 |
zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 4

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 16384 | 4 | 0.568 | 0.372 | 0.897 | 1.53 | 0.63 |
| goldilocks | dense | mulfft | 65536 | 4 | 1.738 | 1.611 | 4.230 | 1.08 | 0.41 |
| goldilocks | dense | divrem | 16384 | 4 | 5.575 | 1.503 | 4.888 | 3.71 | 1.14 |
| goldilocks | dense | divrem | 65536 | 4 | 17.180 | 5.532 | 19.253 | 3.11 | 0.89 |
| koalabear | dense | mulfft | 16384 | 4 | 0.350 | 0.238 | 1.073 | 1.47 | 0.33 |
| koalabear | dense | mulfft | 65536 | 4 | 1.060 | 0.971 | 5.650 | 1.09 | 0.19 |
| koalabear | dense | divrem | 16384 | 4 | 2.943 | 0.995 | 6.734 | 2.96 | 0.44 |
| koalabear | dense | divrem | 65536 | 4 | 9.512 | 3.728 | 32.727 | 2.55 | 0.29 |
zeebra binary: <head>
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 8

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 16384 | 8 | 0.574 | 0.356 | 0.838 | 1.61 | 0.68 |
| goldilocks | dense | mulfft | 65536 | 8 | 1.563 | 1.525 | 3.721 | 1.02 | 0.42 |
| goldilocks | dense | divrem | 16384 | 8 | 5.638 | 1.524 | 4.833 | 3.70 | 1.17 |
| goldilocks | dense | divrem | 65536 | 8 | 15.758 | 5.425 | 18.575 | 2.90 | 0.85 |
| koalabear | dense | mulfft | 16384 | 8 | 0.362 | 0.242 | 1.092 | 1.50 | 0.33 |
| koalabear | dense | mulfft | 65536 | 8 | 1.154 | 0.979 | 5.596 | 1.18 | 0.21 |
| koalabear | dense | divrem | 16384 | 8 | 2.942 | 1.072 | 6.759 | 2.75 | 0.44 |
| koalabear | dense | divrem | 65536 | 8 | 10.114 | 3.833 | 32.213 | 2.64 | 0.31 |
