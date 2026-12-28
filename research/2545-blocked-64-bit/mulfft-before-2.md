zeebra binary: /private/tmp/claude-501/-Users-mfaulk-projects-zeebra/dcb094a1-a454-40b5-9cc2-916ef097b0a4/scratchpad/up.before
flint driver: flint-primitives-driver contract 2
flint driver: flint 3.6.0 (headers 3.6.0), gmp 6.3.0
flint driver: driver cflags: -O2 -std=gnu17 -mcpu=native
flint driver: flint threads: 1
affinity: unpinned
rounds: 3, cap: 2s a call, threads: 1

| field | structure | primitive | n | threads | Zeebra (ms) | FLINT (ms) | NTL (ms) | Zeebra / FLINT | Zeebra / NTL |
|---|---|---|--:|--:|--:|--:|--:|--:|--:|
| goldilocks | dense | mulfft | 1024 | 1 | 0.134 | 0.059 | — | 2.29 | — |
| goldilocks | dense | mulfft | 4096 | 1 | 0.608 | 0.259 | — | 2.35 | — |
| goldilocks | dense | mulfft | 16384 | 1 | 3.235 | 1.108 | — | 2.92 | — |
| goldilocks | dense | mulfft | 65536 | 1 | 14.964 | 4.901 | — | 3.05 | — |
| goldilocks | dense | mulfft | 262144 | 1 | 74.467 | 22.550 | — | 3.30 | — |
| p64m59 | dense | mulfft | 1024 | 1 | 0.192 | 0.059 | — | 3.27 | — |
| p64m59 | dense | mulfft | 4096 | 1 | 1.990 | 0.263 | — | 7.56 | — |
| p64m59 | dense | mulfft | 16384 | 1 | 10.647 | 1.113 | — | 9.57 | — |
| p64m59 | dense | mulfft | 65536 | 1 | 47.872 | 4.898 | — | 9.77 | — |
| p64m59 | dense | mulfft | 262144 | 1 | 234.549 | 25.092 | — | 9.35 | — |
