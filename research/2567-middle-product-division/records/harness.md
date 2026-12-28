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
| goldilocks | dense | mulfft | 1024 | 1 | 0.053 | 0.053 | 0.130 | 0.99 | 0.41 |
| goldilocks | dense | mulfft | 4096 | 1 | 0.229 | 0.242 | 0.543 | 0.95 | 0.42 |
| goldilocks | dense | mulfft | 16384 | 1 | 0.963 | 1.064 | 2.369 | 0.90 | 0.41 |
| goldilocks | dense | mulfft | 32768 | 1 | 2.044 | 2.278 | 5.034 | 0.90 | 0.41 |
| goldilocks | dense | mulfft | 65536 | 1 | 4.258 | 4.764 | 11.725 | 0.89 | 0.36 |
| goldilocks | dense | mulfft | 131072 | 1 | 9.112 | 10.199 | 24.175 | 0.89 | 0.38 |
| goldilocks | dense | mulfft | 262144 | 1 | 19.020 | 22.066 | 50.772 | 0.86 | 0.37 |
| goldilocks | dense | divrem | 1024 | 1 | 0.143 | 0.153 | 0.509 | 0.93 | 0.28 |
| goldilocks | dense | divrem | 4096 | 1 | 0.591 | 0.736 | 2.215 | 0.80 | 0.27 |
| goldilocks | dense | divrem | 16384 | 1 | 2.673 | 3.314 | 9.850 | 0.81 | 0.27 |
| goldilocks | dense | divrem | 32768 | 1 | 5.338 | 6.941 | 20.606 | 0.77 | 0.26 |
| goldilocks | dense | divrem | 65536 | 1 | 10.821 | 14.665 | 45.142 | 0.74 | 0.24 |
| goldilocks | dense | divrem | 131072 | 1 | 22.473 | 30.964 | 95.543 | 0.73 | 0.24 |
| goldilocks | dense | divrem | 262144 | 1 | 47.659 | 67.590 | 204.985 | 0.71 | 0.23 |
| koalabear | dense | mulfft | 1024 | 1 | 0.022 | 0.030 | 0.051 | 0.73 | 0.42 |
| koalabear | dense | mulfft | 4096 | 1 | 0.098 | 0.064 | 0.226 | 1.54 | 0.43 |
| koalabear | dense | mulfft | 16384 | 1 | 0.397 | 0.289 | 1.057 | 1.37 | 0.38 |
| koalabear | dense | mulfft | 32768 | 1 | 0.747 | 0.607 | 2.257 | 1.23 | 0.33 |
| koalabear | dense | mulfft | 65536 | 1 | 1.630 | 1.310 | 5.590 | 1.24 | 0.29 |
| koalabear | dense | mulfft | 131072 | 1 | 3.433 | 2.827 | 11.641 | 1.21 | 0.29 |
| koalabear | dense | mulfft | 262144 | 1 | 7.191 | 6.119 | 24.236 | 1.18 | 0.30 |
| koalabear | dense | divrem | 1024 | 1 | 0.068 | 0.103 | 0.320 | 0.66 | 0.21 |
| koalabear | dense | divrem | 4096 | 1 | 0.265 | 0.264 | 1.464 | 1.00 | 0.18 |
| koalabear | dense | divrem | 16384 | 1 | 1.069 | 1.067 | 6.639 | 1.00 | 0.16 |
| koalabear | dense | divrem | 32768 | 1 | 2.319 | 2.178 | 14.267 | 1.06 | 0.16 |
| koalabear | dense | divrem | 65536 | 1 | 4.408 | 4.565 | 32.315 | 0.97 | 0.14 |
| koalabear | dense | divrem | 131072 | 1 | 8.801 | 9.668 | 69.517 | 0.91 | 0.13 |
| koalabear | dense | divrem | 262144 | 1 | 18.558 | 21.110 | 148.295 | 0.88 | 0.13 |
| p64m59 | dense | mulfft | 1024 | 1 | 0.189 | 0.058 | 0.131 | 3.25 | 1.44 |
| p64m59 | dense | mulfft | 4096 | 1 | 0.939 | 0.237 | 0.554 | 3.96 | 1.70 |
| p64m59 | dense | mulfft | 16384 | 1 | 4.090 | 1.068 | 2.393 | 3.83 | 1.71 |
| p64m59 | dense | mulfft | 32768 | 1 | 8.534 | 2.295 | 5.002 | 3.72 | 1.71 |
| p64m59 | dense | mulfft | 65536 | 1 | 17.792 | 4.809 | 11.694 | 3.70 | 1.52 |
| p64m59 | dense | mulfft | 131072 | 1 | 37.973 | 10.167 | 24.106 | 3.73 | 1.58 |
| p64m59 | dense | mulfft | 262144 | 1 | 78.971 | 21.973 | 51.788 | 3.59 | 1.52 |
| p64m59 | dense | divrem | 1024 | 1 | 0.541 | 0.152 | 0.504 | 3.55 | 1.07 |
| p64m59 | dense | divrem | 4096 | 1 | 2.752 | 0.725 | 2.220 | 3.80 | 1.24 |
| p64m59 | dense | divrem | 16384 | 1 | 12.181 | 3.314 | 9.985 | 3.68 | 1.22 |
| p64m59 | dense | divrem | 32768 | 1 | 25.202 | 6.947 | 20.977 | 3.63 | 1.20 |
| p64m59 | dense | divrem | 65536 | 1 | 52.474 | 14.699 | 45.070 | 3.57 | 1.16 |
| p64m59 | dense | divrem | 131072 | 1 | 108.570 | 32.024 | 97.415 | 3.39 | 1.11 |
| p64m59 | dense | divrem | 262144 | 1 | 229.137 | 67.592 | 205.956 | 3.39 | 1.11 |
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
| goldilocks | dense | mulfft | 1024 | 4 | 0.046 | 0.052 | 0.084 | 0.89 | 0.55 |
| goldilocks | dense | mulfft | 4096 | 4 | 0.233 | 0.095 | 0.221 | 2.46 | 1.05 |
| goldilocks | dense | mulfft | 16384 | 4 | 0.553 | 0.365 | 0.866 | 1.52 | 0.64 |
| goldilocks | dense | mulfft | 32768 | 4 | 0.942 | 0.761 | 1.749 | 1.24 | 0.54 |
| goldilocks | dense | mulfft | 65536 | 4 | 1.714 | 1.586 | 4.048 | 1.08 | 0.42 |
| goldilocks | dense | mulfft | 131072 | 4 | 3.449 | 3.370 | 8.394 | 1.02 | 0.41 |
| goldilocks | dense | mulfft | 262144 | 4 | 7.133 | 7.418 | 17.451 | 0.96 | 0.41 |
| goldilocks | dense | divrem | 1024 | 4 | 0.140 | 0.151 | 0.488 | 0.93 | 0.29 |
| goldilocks | dense | divrem | 4096 | 4 | 0.584 | 0.470 | 1.341 | 1.24 | 0.44 |
| goldilocks | dense | divrem | 16384 | 4 | 2.164 | 1.486 | 4.828 | 1.46 | 0.45 |
| goldilocks | dense | divrem | 32768 | 4 | 3.665 | 2.747 | 9.115 | 1.33 | 0.40 |
| goldilocks | dense | divrem | 65536 | 4 | 6.363 | 5.431 | 19.033 | 1.17 | 0.33 |
| goldilocks | dense | divrem | 131072 | 4 | 11.544 | 11.192 | 39.542 | 1.03 | 0.29 |
| goldilocks | dense | divrem | 262144 | 4 | 22.225 | 23.463 | 82.555 | 0.95 | 0.27 |
| koalabear | dense | mulfft | 1024 | 4 | 0.024 | 0.029 | 0.051 | 0.81 | 0.47 |
| koalabear | dense | mulfft | 4096 | 4 | 0.098 | 0.061 | 0.226 | 1.61 | 0.43 |
| koalabear | dense | mulfft | 16384 | 4 | 0.350 | 0.229 | 1.048 | 1.53 | 0.33 |
| koalabear | dense | mulfft | 32768 | 4 | 0.574 | 0.440 | 2.188 | 1.30 | 0.26 |
| koalabear | dense | mulfft | 65536 | 4 | 0.993 | 0.919 | 5.525 | 1.08 | 0.18 |
| koalabear | dense | mulfft | 131072 | 4 | 1.812 | 1.982 | 11.528 | 0.91 | 0.16 |
| koalabear | dense | mulfft | 262144 | 4 | 3.626 | 4.369 | 24.706 | 0.83 | 0.15 |
| koalabear | dense | divrem | 1024 | 4 | 0.068 | 0.093 | 0.320 | 0.73 | 0.21 |
| koalabear | dense | divrem | 4096 | 4 | 0.266 | 0.282 | 1.456 | 0.94 | 0.18 |
| koalabear | dense | divrem | 16384 | 4 | 1.086 | 0.963 | 6.665 | 1.13 | 0.16 |
| koalabear | dense | divrem | 32768 | 4 | 2.096 | 1.675 | 14.202 | 1.25 | 0.15 |
| koalabear | dense | divrem | 65536 | 4 | 3.688 | 3.342 | 31.815 | 1.10 | 0.12 |
| koalabear | dense | divrem | 131072 | 4 | 6.529 | 7.109 | 69.282 | 0.92 | 0.09 |
| koalabear | dense | divrem | 262144 | 4 | 12.663 | 15.237 | 148.662 | 0.83 | 0.09 |
| p64m59 | dense | mulfft | 1024 | 4 | 0.190 | 0.053 | 0.087 | 3.58 | 2.19 |
| p64m59 | dense | mulfft | 4096 | 4 | 0.476 | 0.096 | 0.228 | 4.98 | 2.09 |
| p64m59 | dense | mulfft | 16384 | 4 | 1.855 | 0.367 | 0.860 | 5.06 | 2.16 |
| p64m59 | dense | mulfft | 32768 | 4 | 3.849 | 0.762 | 1.734 | 5.05 | 2.22 |
| p64m59 | dense | mulfft | 65536 | 4 | 8.159 | 1.575 | 4.006 | 5.18 | 2.04 |
| p64m59 | dense | mulfft | 131072 | 4 | 17.234 | 3.353 | 8.291 | 5.14 | 2.08 |
| p64m59 | dense | mulfft | 262144 | 4 | 36.551 | 7.445 | 17.274 | 4.91 | 2.12 |
| p64m59 | dense | divrem | 1024 | 4 | 0.543 | 0.153 | 0.460 | 3.55 | 1.18 |
| p64m59 | dense | divrem | 4096 | 4 | 1.897 | 0.462 | 1.367 | 4.10 | 1.39 |
| p64m59 | dense | divrem | 16384 | 4 | 6.438 | 1.475 | 4.736 | 4.37 | 1.36 |
| p64m59 | dense | divrem | 32768 | 4 | 12.594 | 2.777 | 9.251 | 4.53 | 1.36 |
| p64m59 | dense | divrem | 65536 | 4 | 25.570 | 5.502 | 19.058 | 4.65 | 1.34 |
| p64m59 | dense | divrem | 131072 | 4 | 52.580 | 11.136 | 39.473 | 4.72 | 1.33 |
| p64m59 | dense | divrem | 262144 | 4 | 111.093 | 24.767 | 84.263 | 4.49 | 1.32 |
