zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| babybear | dense | mulfft | 16383 | 1 | 0.437 | 0.258 | 0.937 | 1.70 | 0.47 |
| babybear | dense | mulfft | 16384 | 1 | 0.829 | 0.303 | 1.129 | 2.73 | 0.73 |
| babybear | dense | mulfft | 65535 | 1 | 1.838 | 1.150 | 4.589 | 1.60 | 0.40 |
| babybear | dense | mulfft | 65536 | 1 | 3.831 | 1.409 | 5.921 | 2.72 | 0.65 |
| babybear | dense | mulfft | 262143 | 1 | 8.175 | 5.402 | 21.419 | 1.51 | 0.38 |
| babybear | dense | mulfft | 262144 | 1 | 17.791 | 6.918 | 27.141 | 2.57 | 0.66 |
| m31 | dense | mulfft | 16383 | 1 | 4.474 | 0.546 | 0.935 | 8.19 | 4.79 |
| m31 | dense | mulfft | 16384 | 1 | 7.028 | 0.634 | 1.139 | 11.08 | 6.17 |
| m31 | dense | mulfft | 65535 | 1 | 15.724 | 2.452 | 4.596 | 6.41 | 3.42 |
| m31 | dense | mulfft | 65536 | 1 | 32.288 | 2.883 | 5.944 | 11.20 | 5.43 |
| m31 | dense | mulfft | 262143 | 1 | 74.279 | 11.339 | 21.881 | 6.55 | 3.39 |
| m31 | dense | mulfft | 262144 | 1 | 164.485 | 15.912 | 27.018 | 10.34 | 6.09 |
| goldilocks | dense | mulfft | 16383 | 1 | 1.474 | 1.008 | 2.260 | 1.46 | 0.65 |
| goldilocks | dense | mulfft | 16384 | 1 | 3.366 | 1.138 | 2.556 | 2.96 | 1.32 |
| goldilocks | dense | mulfft | 65535 | 1 | 7.387 | 4.410 | 10.131 | 1.67 | 0.73 |
| goldilocks | dense | mulfft | 65536 | 1 | 15.787 | 5.085 | 12.504 | 3.10 | 1.26 |
| goldilocks | dense | mulfft | 262143 | 1 | 34.871 | 19.768 | 46.070 | 1.76 | 0.76 |
| goldilocks | dense | mulfft | 262144 | 1 | 76.772 | 23.632 | 53.458 | 3.25 | 1.44 |
| p64m59 | dense | mulfft | 16383 | 1 | 5.162 | 1.015 | 2.273 | 5.09 | 2.27 |
| p64m59 | dense | mulfft | 16384 | 1 | 10.873 | 1.150 | 2.536 | 9.45 | 4.29 |
| p64m59 | dense | mulfft | 65535 | 1 | 25.416 | 4.465 | 10.180 | 5.69 | 2.50 |
| p64m59 | dense | mulfft | 65536 | 1 | 51.509 | 5.170 | 12.490 | 9.96 | 4.12 |
| p64m59 | dense | mulfft | 262143 | 1 | 119.491 | 21.453 | 49.093 | 5.57 | 2.43 |
| p64m59 | dense | mulfft | 262144 | 1 | 250.691 | 26.281 | 58.675 | 9.54 | 4.27 |
