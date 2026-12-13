SHA-256 of splits.jsonl.gz is `ea19ef721e4bff3bff6473b17e18a29f54ff4a2e4eb860f3c25292f0160ee21f`.

## poseidon

Grevlex plus Classical conversion at D = 729 took 452.695 ms. Median conversion was 244.076 ms. Extraction took 9.936 ms (none).

| Prefix | Peak matrix | Column degree | Pair degree | Basis ms | Basis / reference | Status |
|---|---|---|---|---|---|---|
| grevlex | 3774 × 4020 | 12 | 12 | 209.503 | 0.4628× | complete |
| 2 | 3774 × 4020 | 12 | 12 | 6784.495 | 14.9869× | complete |
| 3 | 3774 × 4020 | 12 | 12 | 6736.555 | 14.8810× | complete |
| 4 | 3774 × 4020 | 12 | 12 | 6890.257 | 15.2205× | complete |

## mimc

Grevlex plus Wiedemann conversion at D = 2187 took 92.652 ms. Median conversion was 92.565 ms. Extraction took 474.584 ms (none).

| Prefix | Peak matrix | Column degree | Pair degree | Basis ms | Basis / reference | Status |
|---|---|---|---|---|---|---|
| grevlex | 0 × 0 | 0 | 0 | 0.076 | 0.0008× | complete |
| 1 | 20 × 41 | 9 | 3 | 0.142 | 0.0015× | complete |
| 2 | 165 × 309 | 27 | 3 | 0.333 | 0.0036× | complete |
| 3 | 2382 × 3542 | 81 | 3 | 5.932 | 0.0640× | complete |
| 4 | 8148 × 10235 | 243 | 3 | 20.335 | 0.2195× | complete |
| 5 | 4570 × 6750 | 729 | 3 | 19.673 | 0.2123× | complete |
| 6 | 2192 × 4379 | 2187 | 3 | 17.138 | 0.1850× | complete |

## Round orders

SHA-256 of rounds.jsonl.gz is `c63d1777acfc887161e33c7b3b6ef6d9637d4d1406b5e322fb8b26bd82c7fac4`.

| Model | Order | Peak | Column degree | Pair degree | Basis ms | Conversion ms | Extraction ms | Total ms |
|---|---|---|---|---|---|---|---|---|
| poseidon | grevlex | 3774 × 4020 | 12 | 12 | 207.138 | 242.371 | 9.907 | 460.915 |
| poseidon | rounds | 3774 × 4020 | 12 | 12 | 9401.598 | 281.288 | 9.905 | 9692.790 |
| mimc | grevlex | 0 × 0 | 0 | 0 | 0.083 | 91.825 | 478.143 | 571.069 |
| mimc | split 6 | 2192 × 4379 | 2187 | 3 | 18.031 | 0.000 | 477.115 | 495.224 |
| mimc | rounds | TooManyRows (8/8) | — | 3 | 31.060 (stop) | — | — | — |
| mimc | lex | TooManyRows (8/8) | — | 3 | 30.418 (stop) | — | — | — |
