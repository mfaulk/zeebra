zeebra binary: <target>/release/examples/univariate_primitives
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
| koalabear | dense | mulfft | 16384 | 1 | 0.822 | 0.300 | 1.112 | 2.74 | 0.74 |
| koalabear | dense | mulfft | 65536 | 1 | 3.690 | 1.382 | 5.851 | 2.67 | 0.63 |
| koalabear | dense | divrem | 16384 | 1 | 4.353 | 1.111 | 6.957 | 3.92 | 0.63 |
| koalabear | dense | divrem | 65536 | 1 | 18.025 | 4.917 | 33.760 | 3.67 | 0.53 |
| koalabear | dense | gcd | 16384 | 1 | 34.133 | 23.701 | 27.105 | 1.44 | 1.26 |
| koalabear | dense | gcd | 65536 | 1 | 172.154 | 111.394 | 146.327 | 1.55 | 1.18 |
| goldilocks | dense | mulfft | 16384 | 1 | 3.476 | 1.136 | 2.554 | 3.06 | 1.36 |
| goldilocks | dense | mulfft | 65536 | 1 | 16.012 | 5.043 | 12.393 | 3.18 | 1.29 |
| goldilocks | dense | divrem | 16384 | 1 | 15.003 | 3.511 | 10.599 | 4.27 | 1.42 |
| goldilocks | dense | divrem | 65536 | 1 | 73.882 | 15.440 | 47.868 | 4.79 | 1.54 |
| goldilocks | dense | gcd | 16384 | 1 | 66.195 | 49.625 | 107.028 | 1.33 | 0.62 |
| goldilocks | dense | gcd | 65536 | 1 | 365.584 | 267.289 | 533.529 | 1.37 | 0.69 |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| koalabear | dense | interpolate | 16384 | 1 | 41.497 | 17.220 | — | 2.41 | — |
| koalabear | dense | interpolate | 65536 | 1 | 187.702 | 81.442 | — | 2.30 | — |
| goldilocks | dense | interpolate | 16384 | 1 | 54.303 | 33.340 | — | 1.63 | — |
| goldilocks | dense | interpolate | 65536 | 1 | 295.458 | 176.325 | — | 1.68 | — |
zeebra binary: <target>/release/examples/univariate_primitives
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
| koalabear | dense | mulfft | 16384 | 2 | 0.835 | 0.251 | 1.141 | 3.32 | 0.73 |
| koalabear | dense | mulfft | 65536 | 2 | 3.721 | 1.015 | 6.466 | 3.67 | 0.58 |
| koalabear | dense | divrem | 16384 | 2 | 4.491 | 1.044 | 7.865 | 4.30 | 0.57 |
| koalabear | dense | divrem | 65536 | 2 | 17.957 | 3.819 | 36.900 | 4.70 | 0.49 |
| koalabear | dense | gcd | 16384 | 2 | 34.405 | 23.677 | 27.460 | 1.45 | 1.25 |
| koalabear | dense | gcd | 65536 | 2 | 171.935 | 113.191 | 154.597 | 1.52 | 1.11 |
| goldilocks | dense | mulfft | 16384 | 2 | 3.420 | 0.744 | 1.676 | 4.60 | 2.04 |
| goldilocks | dense | mulfft | 65536 | 2 | 16.325 | 3.317 | 8.053 | 4.92 | 2.03 |
| goldilocks | dense | divrem | 16384 | 2 | 14.812 | 2.493 | 8.508 | 5.94 | 1.74 |
| goldilocks | dense | divrem | 65536 | 2 | 72.295 | 10.430 | 40.446 | 6.93 | 1.79 |
| goldilocks | dense | gcd | 16384 | 2 | 66.888 | 48.136 | 106.240 | 1.39 | 0.63 |
| goldilocks | dense | gcd | 65536 | 2 | 367.347 | 239.555 | 502.195 | 1.53 | 0.73 |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 2

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| koalabear | dense | interpolate | 16384 | 2 | 41.312 | 17.065 | — | 2.42 | — |
| koalabear | dense | interpolate | 65536 | 2 | 188.784 | 79.409 | — | 2.38 | — |
| goldilocks | dense | interpolate | 16384 | 2 | 54.595 | 31.163 | — | 1.75 | — |
| goldilocks | dense | interpolate | 65536 | 2 | 292.798 | 153.463 | — | 1.91 | — |
zeebra binary: <target>/release/examples/univariate_primitives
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
| koalabear | dense | mulfft | 16384 | 4 | 0.853 | 0.244 | 1.141 | 3.50 | 0.75 |
| koalabear | dense | mulfft | 65536 | 4 | 3.837 | 1.339 | 6.320 | 2.87 | 0.61 |
| koalabear | dense | divrem | 16384 | 4 | 4.527 | 1.159 | 7.701 | 3.90 | 0.59 |
| koalabear | dense | divrem | 65536 | 4 | 18.100 | 3.977 | 36.236 | 4.55 | 0.50 |
| koalabear | dense | gcd | 16384 | 4 | 33.857 | 23.297 | 28.664 | 1.45 | 1.18 |
| koalabear | dense | gcd | 65536 | 4 | 172.920 | 114.724 | 151.774 | 1.51 | 1.14 |
| goldilocks | dense | mulfft | 16384 | 4 | 3.360 | 0.552 | 1.559 | 6.09 | 2.16 |
| goldilocks | dense | mulfft | 65536 | 4 | 15.646 | 2.636 | 7.159 | 5.94 | 2.19 |
| goldilocks | dense | divrem | 16384 | 4 | 14.444 | 2.198 | 7.875 | 6.57 | 1.83 |
| goldilocks | dense | divrem | 65536 | 4 | 73.008 | 8.216 | 32.003 | 8.89 | 2.28 |
| goldilocks | dense | gcd | 16384 | 4 | 66.662 | 48.485 | 105.729 | 1.37 | 0.63 |
| goldilocks | dense | gcd | 65536 | 4 | 367.806 | 240.664 | 500.911 | 1.53 | 0.73 |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 4

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| koalabear | dense | interpolate | 16384 | 4 | 41.266 | 17.260 | — | 2.39 | — |
| koalabear | dense | interpolate | 65536 | 4 | 185.956 | 81.625 | — | 2.28 | — |
| goldilocks | dense | interpolate | 16384 | 4 | 53.836 | 31.562 | — | 1.71 | — |
| goldilocks | dense | interpolate | 65536 | 4 | 289.549 | 149.831 | — | 1.93 | — |
zeebra binary: <target>/release/examples/univariate_primitives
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
| koalabear | dense | mulfft | 16384 | 8 | 0.926 | 0.267 | 1.147 | 3.47 | 0.81 |
| koalabear | dense | mulfft | 65536 | 8 | 3.753 | 1.071 | 5.982 | 3.51 | 0.63 |
| koalabear | dense | divrem | 16384 | 8 | 4.408 | 1.172 | 7.104 | 3.76 | 0.62 |
| koalabear | dense | divrem | 65536 | 8 | 17.932 | 4.112 | 33.845 | 4.36 | 0.53 |
| koalabear | dense | gcd | 16384 | 8 | 34.582 | 23.483 | 27.652 | 1.47 | 1.25 |
| koalabear | dense | gcd | 65536 | 8 | 172.003 | 117.506 | 147.282 | 1.46 | 1.17 |
| goldilocks | dense | mulfft | 16384 | 8 | 3.484 | 0.548 | 1.521 | 6.35 | 2.29 |
| goldilocks | dense | mulfft | 65536 | 8 | 15.697 | 2.193 | 6.443 | 7.16 | 2.44 |
| goldilocks | dense | divrem | 16384 | 8 | 14.606 | 2.368 | 8.180 | 6.17 | 1.79 |
| goldilocks | dense | divrem | 65536 | 8 | 72.325 | 7.903 | 30.679 | 9.15 | 2.36 |
| goldilocks | dense | gcd | 16384 | 8 | 64.468 | 48.425 | 109.269 | 1.33 | 0.59 |
| goldilocks | dense | gcd | 65536 | 8 | 365.975 | 242.099 | 512.853 | 1.51 | 0.71 |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 2, cap: 2s a call, threads: 8

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| koalabear | dense | interpolate | 16384 | 8 | 41.265 | 17.804 | — | 2.32 | — |
| koalabear | dense | interpolate | 65536 | 8 | 186.804 | 80.680 | — | 2.32 | — |
| goldilocks | dense | interpolate | 16384 | 8 | 54.145 | 30.069 | — | 1.80 | — |
| goldilocks | dense | interpolate | 65536 | 8 | 294.592 | 140.368 | — | 2.10 | — |
