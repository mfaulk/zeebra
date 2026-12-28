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
| babybear | dense | ntt | 4096 | 1 | 0.010 | — | — | — | — |
| babybear | dense | ntt | 65536 | 1 | 0.180 | — | — | — | — |
| babybear | dense | ntt | 1048576 | 1 | 3.749 | — | — | — | — |
| koalabear | dense | ntt | 4096 | 1 | 0.010 | — | — | — | — |
| koalabear | dense | ntt | 65536 | 1 | 0.176 | — | — | — | — |
| koalabear | dense | ntt | 1048576 | 1 | 3.767 | — | — | — | — |
| goldilocks | dense | ntt | 4096 | 1 | 0.039 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 1 | 1.040 | — | — | — | — |
| goldilocks | dense | ntt | 1048576 | 1 | 24.901 | — | — | — | — |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 2

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| babybear | dense | ntt | 4096 | 2 | 0.048 | — | — | — | — |
| babybear | dense | ntt | 65536 | 2 | 0.269 | — | — | — | — |
| babybear | dense | ntt | 1048576 | 2 | 4.131 | — | — | — | — |
| koalabear | dense | ntt | 4096 | 2 | 0.055 | — | — | — | — |
| koalabear | dense | ntt | 65536 | 2 | 0.289 | — | — | — | — |
| koalabear | dense | ntt | 1048576 | 2 | 4.068 | — | — | — | — |
| goldilocks | dense | ntt | 4096 | 2 | 0.056 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 2 | 0.395 | — | — | — | — |
| goldilocks | dense | ntt | 1048576 | 2 | 6.759 | — | — | — | — |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 4

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| babybear | dense | ntt | 4096 | 4 | 0.084 | — | — | — | — |
| babybear | dense | ntt | 65536 | 4 | 0.212 | — | — | — | — |
| babybear | dense | ntt | 1048576 | 4 | 2.322 | — | — | — | — |
| koalabear | dense | ntt | 4096 | 4 | 0.084 | — | — | — | — |
| koalabear | dense | ntt | 65536 | 4 | 0.207 | — | — | — | — |
| koalabear | dense | ntt | 1048576 | 4 | 2.358 | — | — | — | — |
| goldilocks | dense | ntt | 4096 | 4 | 0.096 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 4 | 0.291 | — | — | — | — |
| goldilocks | dense | ntt | 1048576 | 4 | 3.824 | — | — | — | — |
zeebra binary: <target>/release/examples/univariate_primitives
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
ntl driver: ntl-primitives-driver contract 2
ntl driver: ntl 11.6.0
ntl driver: driver cflags: -O2 -std=c++17 -mcpu=native
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 8

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| babybear | dense | ntt | 4096 | 8 | 0.221 | — | — | — | — |
| babybear | dense | ntt | 65536 | 8 | 0.320 | — | — | — | — |
| babybear | dense | ntt | 1048576 | 8 | 2.063 | — | — | — | — |
| koalabear | dense | ntt | 4096 | 8 | 0.192 | — | — | — | — |
| koalabear | dense | ntt | 65536 | 8 | 0.286 | — | — | — | — |
| koalabear | dense | ntt | 1048576 | 8 | 2.048 | — | — | — | — |
| goldilocks | dense | ntt | 4096 | 8 | 0.200 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 8 | 0.371 | — | — | — | — |
| goldilocks | dense | ntt | 1048576 | 8 | 3.341 | — | — | — | — |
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
| babybear | dense | ntt | 16384 | 1 | 0.045 | — | — | — | — |
| babybear | dense | ntt | 24576 | 1 | 0.273 | — | — | — | — |
| babybear | dense | ntt | 32768 | 1 | 0.095 | — | — | — | — |
| babybear | dense | ntt | 40960 | 1 | 0.478 | — | — | — | — |
| babybear | dense | ntt | 49152 | 1 | 0.543 | — | — | — | — |
| babybear | dense | ntt | 65536 | 1 | 0.179 | — | — | — | — |
| babybear | dense | ntt | 81920 | 1 | 0.967 | — | — | — | — |
| babybear | dense | ntt | 98304 | 1 | 1.103 | — | — | — | — |
| babybear | dense | ntt | 131072 | 1 | 0.379 | — | — | — | — |
| goldilocks | dense | ntt | 16384 | 1 | 0.183 | — | — | — | — |
| goldilocks | dense | ntt | 24576 | 1 | 0.497 | — | — | — | — |
| goldilocks | dense | ntt | 32768 | 1 | 0.441 | — | — | — | — |
| goldilocks | dense | ntt | 40960 | 1 | 0.911 | — | — | — | — |
| goldilocks | dense | ntt | 49152 | 1 | 1.027 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 1 | 1.009 | — | — | — | — |
| goldilocks | dense | ntt | 81920 | 1 | 2.006 | — | — | — | — |
| goldilocks | dense | ntt | 98304 | 1 | 2.328 | — | — | — | — |
| goldilocks | dense | ntt | 131072 | 1 | 2.204 | — | — | — | — |
