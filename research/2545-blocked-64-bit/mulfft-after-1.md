zeebra binary: /private/tmp/claude-501/-Users-mfaulk-projects-zeebra/dcb094a1-a454-40b5-9cc2-916ef097b0a4/scratchpad/up.after
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 1024 | 1 | 0.110 | 0.060 | — | 1.84 | — |
| goldilocks | dense | mulfft | 4096 | 1 | 0.497 | 0.258 | — | 1.93 | — |
| goldilocks | dense | mulfft | 16384 | 1 | 2.058 | 1.107 | — | 1.86 | — |
| goldilocks | dense | mulfft | 65536 | 1 | 9.226 | 4.894 | — | 1.89 | — |
| goldilocks | dense | mulfft | 262144 | 1 | 41.123 | 22.407 | — | 1.84 | — |
| p64m59 | dense | mulfft | 1024 | 1 | 0.193 | 0.060 | — | 3.22 | — |
| p64m59 | dense | mulfft | 4096 | 1 | 1.882 | 0.255 | — | 7.38 | — |
| p64m59 | dense | mulfft | 16384 | 1 | 8.158 | 1.108 | — | 7.36 | — |
| p64m59 | dense | mulfft | 65536 | 1 | 36.246 | 4.901 | — | 7.40 | — |
| p64m59 | dense | mulfft | 262144 | 1 | 160.352 | 24.423 | — | 6.57 | — |
