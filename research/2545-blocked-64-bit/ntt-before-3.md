zeebra binary: /private/tmp/claude-501/-Users-mfaulk-projects-zeebra/dcb094a1-a454-40b5-9cc2-916ef097b0a4/scratchpad/up.before
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | ntt | 128 | 1 | 0.001 | — | — | — | — |
| goldilocks | dense | ntt | 256 | 1 | 0.002 | — | — | — | — |
| goldilocks | dense | ntt | 512 | 1 | 0.004 | — | — | — | — |
| goldilocks | dense | ntt | 1024 | 1 | 0.008 | — | — | — | — |
| goldilocks | dense | ntt | 2048 | 1 | 0.018 | — | — | — | — |
| goldilocks | dense | ntt | 4096 | 1 | 0.039 | — | — | — | — |
| goldilocks | dense | ntt | 8192 | 1 | 0.084 | — | — | — | — |
| goldilocks | dense | ntt | 16384 | 1 | 0.182 | — | — | — | — |
| goldilocks | dense | ntt | 32768 | 1 | 0.434 | — | — | — | — |
| goldilocks | dense | ntt | 65536 | 1 | 0.980 | — | — | — | — |
| goldilocks | dense | ntt | 131072 | 1 | 2.091 | — | — | — | — |
| goldilocks | dense | ntt | 262144 | 1 | 4.514 | — | — | — | — |
| goldilocks | dense | ntt | 524288 | 1 | 10.171 | — | — | — | — |
| goldilocks | dense | ntt | 1048576 | 1 | 22.653 | — | — | — | — |
