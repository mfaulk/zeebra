## Scores (plan §6)

| Score | Arms | Regime geometric means (95%) | Verdict |
|---|---|---|---|
| Q1 | `zeebra-prob@1` ÷ `grobx@1` | R1: (2.227 (2.202–2.239), completed rows only); R2: 1.686 (1.679–1.689); R3: 1.471 (1.467–1.476); R4: — | missed: incomplete: gen-chandrasekhar-h-14@w59, gen-chandrasekhar-h-14@wide64, noon-10@wide64, noon-9@wide64; row median above 1.1: eco-12@wide64, eco-13@wide64, eco-14@w59, eco-14@wide64, gen-chandrasekhar-h-11@wide64, gen-chandrasekhar-h-12@wide64, gen-chandrasekhar-h-13@wide64, katsura-12@wide64, katsura-13@w59, katsura-13@wide64, mq-full-11-s0@wide64, mq-full-12-s0@wide64; R2: geometric mean 1.686 (upper 1.689) misses ≤ 1.00 / ≤ 1.05; R3: geometric mean 1.471 (upper 1.476) misses ≤ 1.00 / ≤ 1.05 |
| Q2a | `zeebra-exact@1` ÷ `grobx-certified@1` | R1: 0.500 (0.500–0.500); R2: 0.500 (0.500–0.500); R3: 0.500 (0.500–0.500); R4: 0.500 (0.500–0.500) | met; strict dominance |
| Q2b | `zeebra-exact@1` ÷ `grobx-gated@1` | R1: 0.895 (0.892–0.899); R2: 0.852 (0.850–0.856); R3: 0.733 (0.732–0.739); R4: 0.818 (0.810–0.824) | missed: row median above 1.1: noon-9@wide64 |
| Q3 | `zeebra-prob@16` ÷ `grobx@1` | R1: (1.384 (1.368–1.396), completed rows only); R2: 1.328 (1.323–1.333); R3: 1.122 (1.115–1.128); R4: — | missed (second condition failed: probabilistic ÷ exact at 16 workers > 0.87 on fewer than two families) |
| Q4a | `zeebra-exact@16` ÷ `grobx-certified@1` | R1: 0.500 (0.500–0.500); R2: 0.500 (0.500–0.500); R3: 0.500 (0.500–0.500); R4: 0.500 (0.500–0.500) | met; strict dominance |
| Q4b | `zeebra-exact@16` ÷ `grobx-gated@1` | R1: 0.431 (0.429–0.433); R2: 0.338 (0.337–0.340); R3: 0.146 (0.145–0.148); R4: 0.827 (0.819–0.833) | missed: row median above 1.1: noon-9@wide64 |
| P | `zeebra-point@1` ÷ `grobx-point@1` | — | not read (no attempts) |

### Q1: one worker, probabilistic

Whole-call failure bound: worst stated 2.33e-10; within the target.

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | 2.470 | 2.402–2.487 | 5/5 |
| `gen-chandrasekhar-h-12@wide64` | R1 | 2.268 | 2.239–2.293 | 5/4 |
| `gen-chandrasekhar-h-13@wide64` | R1 | 1.971 | 1.931–1.993 | 5/4 |
| `gen-chandrasekhar-h-14@w59` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@wide64` | R1 | incomplete | | |
| `katsura-12@wide64` | R2 | 1.970 | 1.929–1.974 | 5/5 |
| `katsura-13@w59` | R2 | 1.715 | 1.681–1.727 | 4/5 |
| `katsura-13@wide64` | R2 | 1.723 | 1.716–1.728 | 5/5 |
| `eco-12@wide64` | R2 | 1.720 | 1.707–1.727 | 5/5 |
| `eco-13@wide64` | R2 | 1.546 | 1.538–1.553 | 5/5 |
| `eco-14@w59` | R2 | 1.525 | 1.525–1.525 | 1/1 |
| `eco-14@wide64` | R2 | 1.540 | 1.540–1.540 | 1/1 |
| `mq-full-11-s0@wide64` | R3 | 1.607 | 1.598–1.616 | 5/5 |
| `mq-full-12-s0@wide64` | R3 | 1.347 | 1.343–1.349 | 5/5 |
| `noon-9@wide64` | R4 | incomplete | | |
| `noon-10@wide64` | R4 | incomplete | | |

### Q2a: one worker, exact; grobx-certified

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | < 0.5 (certified truncated) | | 4/0 |
| `gen-chandrasekhar-h-12@wide64` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@wide64` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-14@w59` | R1 | < 0.5 (certified truncated) | | 1/0 |
| `gen-chandrasekhar-h-14@wide64` | R1 | < 0.5 (certified truncated) | | 1/0 |
| `katsura-12@wide64` | R2 | < 0.5 (certified truncated) | | 4/0 |
| `katsura-13@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-14@w59` | R2 | < 0.5 (certified truncated) | | 1/0 |
| `eco-14@wide64` | R2 | < 0.5 (certified truncated) | | 1/0 |
| `mq-full-11-s0@wide64` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@wide64` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@wide64` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@wide64` | R4 | < 0.5 (certified truncated) | | 5/0 |

### Q2b: one worker, exact; grobx random tests off (modified)

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | 1.001 | 0.997–1.009 | 4/4 |
| `gen-chandrasekhar-h-12@wide64` | R1 | 0.938 | 0.931–0.941 | 5/5 |
| `gen-chandrasekhar-h-13@wide64` | R1 | 0.895 | 0.882–0.912 | 5/4 |
| `gen-chandrasekhar-h-14@w59` | R1 | 0.828 | 0.828–0.828 | 1/1 |
| `gen-chandrasekhar-h-14@wide64` | R1 | 0.825 | 0.825–0.825 | 1/1 |
| `katsura-12@wide64` | R2 | 0.702 | 0.701–0.704 | 4/4 |
| `katsura-13@w59` | R2 | 0.730 | 0.728–0.734 | 5/5 |
| `katsura-13@wide64` | R2 | 0.730 | 0.723–0.732 | 5/5 |
| `eco-12@wide64` | R2 | 1.044 | 1.041–1.082 | 5/5 |
| `eco-13@wide64` | R2 | 1.061 | 1.053–1.084 | 5/4 |
| `eco-14@w59` | R2 | 0.959 | 0.959–0.959 | 1/1 |
| `eco-14@wide64` | R2 | 0.965 | 0.965–0.965 | 1/1 |
| `mq-full-11-s0@wide64` | R3 | 0.742 | 0.739–0.749 | 5/5 |
| `mq-full-12-s0@wide64` | R3 | 0.725 | 0.724–0.733 | 5/5 |
| `noon-9@wide64` | R4 | 1.920 | 1.886–1.948 | 5/4 |
| `noon-10@wide64` | R4 | 0.348 | 0.346–0.350 | 5/5 |

### Q3: 16 workers, probabilistic

Whole-call failure bound: worst stated 2.33e-10; within the target.

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | 1.692 | 1.638–1.721 | 5/5 |
| `gen-chandrasekhar-h-12@wide64` | R1 | 1.355 | 1.342–1.379 | 5/4 |
| `gen-chandrasekhar-h-13@wide64` | R1 | 1.156 | 1.132–1.168 | 5/4 |
| `gen-chandrasekhar-h-14@w59` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@wide64` | R1 | incomplete | | |
| `katsura-12@wide64` | R2 | 1.544 | 1.538–1.582 | 5/5 |
| `katsura-13@w59` | R2 | 1.383 | 1.366–1.394 | 5/5 |
| `katsura-13@wide64` | R2 | 1.400 | 1.377–1.403 | 5/5 |
| `eco-12@wide64` | R2 | 1.300 | 1.287–1.307 | 4/5 |
| `eco-13@wide64` | R2 | 1.074 | 1.069–1.081 | 5/5 |
| `eco-14@w59` | R2 | 1.264 | 1.264–1.264 | 1/1 |
| `eco-14@wide64` | R2 | 1.274 | 1.274–1.274 | 1/1 |
| `mq-full-11-s0@wide64` | R3 | 1.202 | 1.192–1.214 | 5/5 |
| `mq-full-12-s0@wide64` | R3 | 1.047 | 1.042–1.051 | 5/5 |
| `noon-9@wide64` | R4 | incomplete | | |
| `noon-10@wide64` | R4 | incomplete | | |

Second condition (probabilistic ÷ exact at 16 workers ≤ 0.87 on 2 families): failed. app/chandrasekhar-h: —; eco: 1.511 (1.507–1.514); katsura: 6.296 (6.249–6.348); noon: —; wide/dense-mq: 4.135 (4.099–4.170)

### Q4a: 16 workers, exact; grobx-certified

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@wide64` | R1 | < 0.5 (certified truncated) | | 4/0 |
| `gen-chandrasekhar-h-13@wide64` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-14@w59` | R1 | < 0.5 (certified truncated) | | 1/0 |
| `gen-chandrasekhar-h-14@wide64` | R1 | < 0.5 (certified truncated) | | 1/0 |
| `katsura-12@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@wide64` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-14@w59` | R2 | < 0.5 (certified truncated) | | 1/0 |
| `eco-14@wide64` | R2 | < 0.5 (certified truncated) | | 1/0 |
| `mq-full-11-s0@wide64` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@wide64` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@wide64` | R4 | < 0.5 (certified truncated) | | 4/0 |
| `noon-10@wide64` | R4 | < 0.5 (certified truncated) | | 5/0 |

### Q4b: 16 workers, exact; grobx random tests off (modified)

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | 0.646 | 0.639–0.654 | 5/4 |
| `gen-chandrasekhar-h-12@wide64` | R1 | 0.489 | 0.484–0.492 | 4/5 |
| `gen-chandrasekhar-h-13@wide64` | R1 | 0.403 | 0.397–0.413 | 5/4 |
| `gen-chandrasekhar-h-14@w59` | R1 | 0.343 | 0.343–0.343 | 1/1 |
| `gen-chandrasekhar-h-14@wide64` | R1 | 0.340 | 0.340–0.340 | 1/1 |
| `katsura-12@wide64` | R2 | 0.214 | 0.213–0.215 | 5/4 |
| `katsura-13@w59` | R2 | 0.149 | 0.148–0.152 | 5/5 |
| `katsura-13@wide64` | R2 | 0.149 | 0.146–0.149 | 5/5 |
| `eco-12@wide64` | R2 | 0.821 | 0.815–0.847 | 5/5 |
| `eco-13@wide64` | R2 | 0.712 | 0.709–0.719 | 5/4 |
| `eco-14@w59` | R2 | 0.603 | 0.603–0.603 | 1/1 |
| `eco-14@wide64` | R2 | 0.607 | 0.607–0.607 | 1/1 |
| `mq-full-11-s0@wide64` | R3 | 0.173 | 0.169–0.175 | 5/5 |
| `mq-full-12-s0@wide64` | R3 | 0.124 | 0.124–0.125 | 5/5 |
| `noon-9@wide64` | R4 | 2.014 | 1.978–2.042 | 4/4 |
| `noon-10@wide64` | R4 | 0.339 | 0.337–0.344 | 5/5 |
