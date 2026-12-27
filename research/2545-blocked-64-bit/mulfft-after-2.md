zeebra binary: /private/tmp/claude-501/-Users-mfaulk-projects-zeebra/dcb094a1-a454-40b5-9cc2-916ef097b0a4/scratchpad/up.after
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 1024 | 1 | 0.111 | 0.059 | — | 1.87 | — |
| goldilocks | dense | mulfft | 4096 | 1 | 0.496 | 0.254 | — | 1.95 | — |
| goldilocks | dense | mulfft | 16384 | 1 | 2.113 | 1.127 | — | 1.87 | — |
| goldilocks | dense | mulfft | 65536 | 1 | 9.278 | 4.897 | — | 1.89 | — |
| goldilocks | dense | mulfft | 262144 | 1 | 41.800 | 22.442 | — | 1.86 | — |
| p64m59 | dense | mulfft | 1024 | 1 | 0.193 | 0.059 | — | 3.26 | — |
| p64m59 | dense | mulfft | 4096 | 1 | 1.889 | 0.255 | — | 7.40 | — |
| p64m59 | dense | mulfft | 16384 | 1 | 8.044 | 1.112 | — | 7.24 | — |
| p64m59 | dense | mulfft | 65536 | 1 | 36.288 | 4.897 | — | 7.41 | — |
| p64m59 | dense | mulfft | 262144 | 1 | 160.306 | 24.458 | — | 6.55 | — |
