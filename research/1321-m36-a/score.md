## Scores (plan §6)

| Score | Arms | Regime geometric means (95%) | Verdict |
|---|---|---|---|
| Q1 | `zeebra-prob@1` ÷ `grobx@1` | R1: (3.312 (3.292–3.318), completed rows only); R2: (2.979 (2.972–2.984), completed rows only); R3: 2.801 (2.788–2.813); R4: — | missed: incomplete: eco-14@goldilocks, eco-14@m31, gen-chandrasekhar-h-13@goldilocks, gen-chandrasekhar-h-13@m31, gen-chandrasekhar-h-13@w59, gen-chandrasekhar-h-14@goldilocks, gen-chandrasekhar-h-14@m31, katsura-13@goldilocks, katsura-13@m31, noon-10@goldilocks, noon-10@m31, noon-10@w59, noon-9@goldilocks, noon-9@m31, noon-9@w59; row median above 1.1: eco-12@goldilocks, eco-12@m31, eco-12@w59, eco-13@goldilocks, eco-13@m31, eco-13@w59, gen-chandrasekhar-h-11@goldilocks, gen-chandrasekhar-h-11@m31, gen-chandrasekhar-h-11@w59, gen-chandrasekhar-h-12@goldilocks, gen-chandrasekhar-h-12@m31, gen-chandrasekhar-h-12@w59, katsura-12@goldilocks, katsura-12@m31, katsura-12@w59, mq-full-11-s0@goldilocks, mq-full-11-s0@m31, mq-full-11-s0@w59, mq-full-12-s0@goldilocks, mq-full-12-s0@m31, mq-full-12-s0@w59; R3: geometric mean 2.801 (upper 2.813) misses ≤ 1.00 / ≤ 1.05 |
| Q2a | `zeebra-exact@1` ÷ `grobx-certified@1` | R1: (0.500 (0.500–0.500), completed rows only); R2: (0.500 (0.500–0.500), completed rows only); R3: 0.500 (0.500–0.500); R4: 0.500 (0.500–0.500) | missed: incomplete: eco-14@goldilocks, gen-chandrasekhar-h-14@goldilocks, gen-chandrasekhar-h-14@m31 |
| Q2b | `zeebra-exact@1` ÷ `grobx-gated@1` | R1: (1.192 (1.189–1.199), completed rows only); R2: (1.253 (1.251–1.259), completed rows only); R3: 0.991 (0.989–0.993); R4: 0.935 (0.932–0.940) | missed: incomplete: eco-14@goldilocks, gen-chandrasekhar-h-14@goldilocks, gen-chandrasekhar-h-14@m31; row median above 1.1: eco-12@m31, eco-13@m31, eco-14@m31, gen-chandrasekhar-h-11@m31, gen-chandrasekhar-h-12@m31, gen-chandrasekhar-h-13@m31, katsura-12@m31, katsura-13@m31, mq-full-11-s0@m31, mq-full-12-s0@m31, noon-9@goldilocks, noon-9@m31, noon-9@w59 |
| Q3 | `zeebra-prob@16` ÷ `grobx@1` | R1: (2.149 (2.135–2.154), completed rows only); R2: (2.235 (2.229–2.239), completed rows only); R3: 2.123 (2.114–2.128); R4: — | missed (second condition failed: probabilistic ÷ exact at 16 workers > 0.87 on fewer than two families) |
| Q4a | `zeebra-exact@16` ÷ `grobx-certified@1` | R1: (0.500 (0.500–0.500), completed rows only); R2: (0.500 (0.500–0.500), completed rows only); R3: 0.500 (0.500–0.500); R4: 0.500 (0.500–0.500) | missed: incomplete: eco-14@goldilocks, gen-chandrasekhar-h-14@goldilocks, gen-chandrasekhar-h-14@m31 |
| Q4b | `zeebra-exact@16` ÷ `grobx-gated@1` | R1: (0.710 (0.708–0.712), completed rows only); R2: (0.615 (0.613–0.620), completed rows only); R3: 0.278 (0.277–0.279); R4: 0.947 (0.943–0.952) | missed: incomplete: eco-14@goldilocks, gen-chandrasekhar-h-14@goldilocks, gen-chandrasekhar-h-14@m31; row median above 1.1: eco-12@m31, eco-13@m31, eco-14@m31, gen-chandrasekhar-h-11@m31, gen-chandrasekhar-h-12@m31, gen-chandrasekhar-h-13@m31, katsura-12@m31, mq-full-11-s0@m31, noon-9@goldilocks, noon-9@m31, noon-9@w59 |
| P | `zeebra-point@1` ÷ `grobx-point@1` | — | not read (no attempts) |

### Q1: one worker, probabilistic

Whole-call failure bound: worst stated 2.33e-10; within the target.

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | 2.518 | 2.502–2.543 | 5/5 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | 2.585 | 2.576–2.599 | 5/5 |
| `gen-chandrasekhar-h-11@m31` | R1 | 6.242 | 6.177–6.283 | 5/5 |
| `gen-chandrasekhar-h-12@w59` | R1 | 2.272 | 2.252–2.274 | 5/5 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | 2.313 | 2.298–2.316 | 5/5 |
| `gen-chandrasekhar-h-12@m31` | R1 | 6.178 | 6.042–6.231 | 5/5 |
| `gen-chandrasekhar-h-13@w59` | R1 | incomplete | | |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-13@m31` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | 1.965 | 1.963–1.975 | 5/5 |
| `katsura-12@goldilocks` | R2 | 2.047 | 2.035–2.051 | 5/5 |
| `katsura-12@m31` | R2 | 9.240 | 9.195–9.255 | 5/5 |
| `katsura-13@goldilocks` | R2 | incomplete | | |
| `katsura-13@m31` | R2 | incomplete | | |
| `eco-12@w59` | R2 | 1.724 | 1.712–1.727 | 5/5 |
| `eco-12@goldilocks` | R2 | 1.765 | 1.744–1.782 | 5/5 |
| `eco-12@m31` | R2 | 6.878 | 6.720–6.961 | 5/5 |
| `eco-13@w59` | R2 | 1.546 | 1.532–1.551 | 5/5 |
| `eco-13@goldilocks` | R2 | 1.615 | 1.602–1.624 | 5/5 |
| `eco-13@m31` | R2 | 6.754 | 6.742–6.806 | 5/5 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | incomplete | | |
| `mq-full-11-s0@w59` | R3 | 1.626 | 1.624–1.655 | 5/5 |
| `mq-full-11-s0@goldilocks` | R3 | 1.721 | 1.719–1.735 | 5/5 |
| `mq-full-11-s0@m31` | R3 | 9.732 | 9.470–9.945 | 5/5 |
| `mq-full-12-s0@w59` | R3 | 1.356 | 1.351–1.357 | 5/5 |
| `mq-full-12-s0@goldilocks` | R3 | 1.403 | 1.402–1.408 | 5/5 |
| `mq-full-12-s0@m31` | R3 | 9.325 | 9.294–9.385 | 5/5 |
| `noon-9@w59` | R4 | incomplete | | |
| `noon-9@goldilocks` | R4 | incomplete | | |
| `noon-9@m31` | R4 | incomplete | | |
| `noon-10@w59` | R4 | incomplete | | |
| `noon-10@goldilocks` | R4 | incomplete | | |
| `noon-10@m31` | R4 | incomplete | | |

### Q2a: one worker, exact; grobx-certified

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-11@m31` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@w59` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@m31` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@w59` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@m31` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-12@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-12@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@goldilocks` | R2 | < 0.5 (certified truncated) | | 4/0 |
| `eco-12@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@w59` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@goldilocks` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@m31` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@w59` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@goldilocks` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@m31` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@w59` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@goldilocks` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@m31` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@w59` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@goldilocks` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@m31` | R4 | < 0.5 (certified truncated) | | 5/0 |

### Q2b: one worker, exact; grobx random tests off (modified)

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | 1.004 | 0.992–1.017 | 5/5 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | 1.012 | 1.008–1.059 | 5/5 |
| `gen-chandrasekhar-h-11@m31` | R1 | 1.986 | 1.954–2.039 | 5/5 |
| `gen-chandrasekhar-h-12@w59` | R1 | 0.934 | 0.925–0.939 | 5/5 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | 0.966 | 0.960–0.975 | 5/5 |
| `gen-chandrasekhar-h-12@m31` | R1 | 1.853 | 1.842–1.864 | 5/5 |
| `gen-chandrasekhar-h-13@w59` | R1 | 0.896 | 0.892–0.898 | 5/5 |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | 0.905 | 0.902–0.907 | 5/5 |
| `gen-chandrasekhar-h-13@m31` | R1 | 1.774 | 1.767–1.825 | 5/5 |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | 0.703 | 0.701–0.705 | 5/5 |
| `katsura-12@goldilocks` | R2 | 0.733 | 0.731–0.736 | 5/5 |
| `katsura-12@m31` | R2 | 2.003 | 1.986–2.006 | 5/5 |
| `katsura-13@goldilocks` | R2 | 0.738 | 0.737–0.739 | 5/5 |
| `katsura-13@m31` | R2 | 2.261 | 2.247–2.276 | 5/5 |
| `eco-12@w59` | R2 | 1.044 | 1.033–1.056 | 5/5 |
| `eco-12@goldilocks` | R2 | 1.093 | 1.088–1.126 | 4/5 |
| `eco-12@m31` | R2 | 2.028 | 1.995–2.034 | 5/5 |
| `eco-13@w59` | R2 | 1.074 | 1.052–1.085 | 5/5 |
| `eco-13@goldilocks` | R2 | 1.061 | 1.053–1.096 | 5/5 |
| `eco-13@m31` | R2 | 2.071 | 2.058–2.092 | 5/5 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | 2.009 | 2.001–2.017 | 5/5 |
| `mq-full-11-s0@w59` | R3 | 0.747 | 0.743–0.754 | 5/5 |
| `mq-full-11-s0@goldilocks` | R3 | 0.754 | 0.747–0.762 | 5/5 |
| `mq-full-11-s0@m31` | R3 | 1.702 | 1.683–1.715 | 5/5 |
| `mq-full-12-s0@w59` | R3 | 0.728 | 0.725–0.731 | 5/5 |
| `mq-full-12-s0@goldilocks` | R3 | 0.770 | 0.769–0.774 | 5/5 |
| `mq-full-12-s0@m31` | R3 | 1.762 | 1.754–1.763 | 5/5 |
| `noon-9@w59` | R4 | 2.049 | 2.021–2.057 | 5/5 |
| `noon-9@goldilocks` | R4 | 2.057 | 2.047–2.071 | 5/5 |
| `noon-9@m31` | R4 | 2.278 | 2.255–2.330 | 5/5 |
| `noon-10@w59` | R4 | 0.371 | 0.370–0.377 | 5/5 |
| `noon-10@goldilocks` | R4 | 0.373 | 0.373–0.375 | 5/5 |
| `noon-10@m31` | R4 | 0.504 | 0.497–0.504 | 5/5 |

Intervals straddling 1.1: eco-12@goldilocks (rule 5 allows more repetitions).

### Q3: 16 workers, probabilistic

Whole-call failure bound: worst stated 2.33e-10; within the target.

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | 1.764 | 1.712–1.791 | 5/5 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | 1.805 | 1.772–1.817 | 5/5 |
| `gen-chandrasekhar-h-11@m31` | R1 | 4.269 | 4.215–4.289 | 5/5 |
| `gen-chandrasekhar-h-12@w59` | R1 | 1.383 | 1.378–1.384 | 5/5 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | 1.417 | 1.402–1.420 | 5/5 |
| `gen-chandrasekhar-h-12@m31` | R1 | 3.701 | 3.646–3.721 | 5/5 |
| `gen-chandrasekhar-h-13@w59` | R1 | incomplete | | |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-13@m31` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | 1.546 | 1.541–1.553 | 5/5 |
| `katsura-12@goldilocks` | R2 | 1.616 | 1.612–1.626 | 5/5 |
| `katsura-12@m31` | R2 | 7.106 | 7.042–7.125 | 5/5 |
| `katsura-13@goldilocks` | R2 | incomplete | | |
| `katsura-13@m31` | R2 | incomplete | | |
| `eco-12@w59` | R2 | 1.312 | 1.292–1.320 | 5/5 |
| `eco-12@goldilocks` | R2 | 1.350 | 1.324–1.351 | 5/5 |
| `eco-12@m31` | R2 | 5.082 | 4.964–5.093 | 5/5 |
| `eco-13@w59` | R2 | 1.069 | 1.065–1.076 | 5/5 |
| `eco-13@goldilocks` | R2 | 1.136 | 1.129–1.144 | 5/5 |
| `eco-13@m31` | R2 | 4.521 | 4.486–4.556 | 5/5 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | incomplete | | |
| `mq-full-11-s0@w59` | R3 | 1.231 | 1.226–1.237 | 5/5 |
| `mq-full-11-s0@goldilocks` | R3 | 1.313 | 1.308–1.323 | 5/5 |
| `mq-full-11-s0@m31` | R3 | 6.926 | 6.767–7.016 | 5/5 |
| `mq-full-12-s0@w59` | R3 | 1.054 | 1.052–1.056 | 5/5 |
| `mq-full-12-s0@goldilocks` | R3 | 1.105 | 1.104–1.107 | 5/5 |
| `mq-full-12-s0@m31` | R3 | 7.010 | 6.969–7.022 | 5/5 |
| `noon-9@w59` | R4 | incomplete | | |
| `noon-9@goldilocks` | R4 | incomplete | | |
| `noon-9@m31` | R4 | incomplete | | |
| `noon-10@w59` | R4 | incomplete | | |
| `noon-10@goldilocks` | R4 | incomplete | | |
| `noon-10@m31` | R4 | incomplete | | |

Second condition (probabilistic ÷ exact at 16 workers ≤ 0.87 on 2 families): failed. app/chandrasekhar-h: —; eco: —; katsura: —; noon: —; wide/dense-mq: 4.334 (4.320–4.348)

### Q4a: 16 workers, exact; grobx-certified

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | < 0.5 (certified truncated) | | 4/0 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | < 0.5 (certified truncated) | | 4/0 |
| `gen-chandrasekhar-h-11@m31` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@w59` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-12@m31` | R1 | < 0.5 (certified truncated) | | 4/0 |
| `gen-chandrasekhar-h-13@w59` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-13@m31` | R1 | < 0.5 (certified truncated) | | 5/0 |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-12@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-12@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `katsura-13@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-12@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@w59` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@goldilocks` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-13@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@w59` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@goldilocks` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-11-s0@m31` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@w59` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@goldilocks` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `mq-full-12-s0@m31` | R3 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@w59` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@goldilocks` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-9@m31` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@w59` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@goldilocks` | R4 | < 0.5 (certified truncated) | | 5/0 |
| `noon-10@m31` | R4 | < 0.5 (certified truncated) | | 5/0 |

### Q4b: 16 workers, exact; grobx random tests off (modified)

| Row | Regime | R | 95% | n |
|---|---|--:|---|---|
| `gen-chandrasekhar-h-11@w59` | R1 | 0.654 | 0.644–0.662 | 4/5 |
| `gen-chandrasekhar-h-11@goldilocks` | R1 | 0.656 | 0.643–0.662 | 4/5 |
| `gen-chandrasekhar-h-11@m31` | R1 | 1.687 | 1.673–1.722 | 5/5 |
| `gen-chandrasekhar-h-12@w59` | R1 | 0.487 | 0.486–0.490 | 5/5 |
| `gen-chandrasekhar-h-12@goldilocks` | R1 | 0.490 | 0.481–0.493 | 5/5 |
| `gen-chandrasekhar-h-12@m31` | R1 | 1.384 | 1.368–1.396 | 4/5 |
| `gen-chandrasekhar-h-13@w59` | R1 | 0.406 | 0.405–0.407 | 5/5 |
| `gen-chandrasekhar-h-13@goldilocks` | R1 | 0.408 | 0.406–0.410 | 5/5 |
| `gen-chandrasekhar-h-13@m31` | R1 | 1.161 | 1.155–1.169 | 5/5 |
| `gen-chandrasekhar-h-14@goldilocks` | R1 | incomplete | | |
| `gen-chandrasekhar-h-14@m31` | R1 | incomplete | | |
| `katsura-12@w59` | R2 | 0.215 | 0.214–0.216 | 5/5 |
| `katsura-12@goldilocks` | R2 | 0.217 | 0.216–0.219 | 5/5 |
| `katsura-12@m31` | R2 | 1.112 | 1.105–1.123 | 5/5 |
| `katsura-13@goldilocks` | R2 | 0.149 | 0.148–0.150 | 5/5 |
| `katsura-13@m31` | R2 | 0.770 | 0.752–0.826 | 5/5 |
| `eco-12@w59` | R2 | 0.819 | 0.815–0.827 | 5/5 |
| `eco-12@goldilocks` | R2 | 0.841 | 0.836–0.864 | 5/5 |
| `eco-12@m31` | R2 | 1.888 | 1.861–1.902 | 5/5 |
| `eco-13@w59` | R2 | 0.721 | 0.706–0.732 | 5/5 |
| `eco-13@goldilocks` | R2 | 0.718 | 0.710–0.735 | 5/5 |
| `eco-13@m31` | R2 | 1.618 | 1.599–1.633 | 5/5 |
| `eco-14@goldilocks` | R2 | incomplete | | |
| `eco-14@m31` | R2 | 1.331 | 1.327–1.335 | 5/5 |
| `mq-full-11-s0@w59` | R3 | 0.174 | 0.174–0.175 | 5/5 |
| `mq-full-11-s0@goldilocks` | R3 | 0.173 | 0.172–0.176 | 5/5 |
| `mq-full-11-s0@m31` | R3 | 1.175 | 1.159–1.191 | 5/5 |
| `mq-full-12-s0@w59` | R3 | 0.124 | 0.124–0.125 | 5/5 |
| `mq-full-12-s0@goldilocks` | R3 | 0.125 | 0.125–0.126 | 5/5 |
| `mq-full-12-s0@m31` | R3 | 0.830 | 0.829–0.838 | 5/5 |
| `noon-9@w59` | R4 | 2.124 | 2.115–2.153 | 5/5 |
| `noon-9@goldilocks` | R4 | 2.153 | 2.136–2.187 | 5/5 |
| `noon-9@m31` | R4 | 2.394 | 2.361–2.408 | 5/5 |
| `noon-10@w59` | R4 | 0.363 | 0.361–0.365 | 5/5 |
| `noon-10@goldilocks` | R4 | 0.366 | 0.365–0.368 | 5/5 |
| `noon-10@m31` | R4 | 0.494 | 0.491–0.500 | 5/5 |
