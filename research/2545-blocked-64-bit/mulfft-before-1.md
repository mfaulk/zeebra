zeebra binary: /private/tmp/claude-501/-Users-mfaulk-projects-zeebra/dcb094a1-a454-40b5-9cc2-916ef097b0a4/scratchpad/up.before
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 1024 | 1 | 0.134 | 0.060 | — | 2.26 | — |
| goldilocks | dense | mulfft | 4096 | 1 | 0.611 | 0.256 | — | 2.39 | — |
| goldilocks | dense | mulfft | 16384 | 1 | 3.235 | 1.110 | — | 2.92 | — |
| goldilocks | dense | mulfft | 65536 | 1 | 15.062 | 5.000 | — | 3.01 | — |
| goldilocks | dense | mulfft | 262144 | 1 | 73.469 | 22.734 | — | 3.23 | — |
| p64m59 | dense | mulfft | 1024 | 1 | 0.196 | 0.060 | — | 3.24 | — |
| p64m59 | dense | mulfft | 4096 | 1 | 2.023 | 0.262 | — | 7.73 | — |
| p64m59 | dense | mulfft | 16384 | 1 | 10.460 | 1.116 | — | 9.37 | — |
| p64m59 | dense | mulfft | 65536 | 1 | 47.998 | 4.903 | — | 9.79 | — |
| p64m59 | dense | mulfft | 262144 | 1 | 236.244 | 24.548 | — | 9.62 | — |
