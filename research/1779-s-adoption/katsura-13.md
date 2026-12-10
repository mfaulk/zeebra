| Row | Workers | Arm | Kept / run | conversion_ns (s) | Call (s) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `wide64/conv-katsura-13` | 8 | classical | 3 / 3 | 154.95 | 158.19 | 48.41 | 105.95 | – | – | 20.85 | 19.43 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | classical-team | 3 / 3 | 79.65 | 82.89 | 48.39 | 30.70 | – | – | 20.59 | 19.34 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | default | 3 / 3 | 18.08 | 21.36 | 0.28 | 17.30 | 10.38 | 6.67 | 1.37 | 35.03 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | wiedemann | 3 / 3 | 18.15 | 21.44 | 0.30 | 17.35 | 10.42 | 6.70 | 1.37 | 34.98 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | z0 | 3 / 3 | 154.58 | 157.81 | 48.12 | 106.08 | – | – | 21.09 | 19.90 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | classical | 3 / 3 | 144.33 | 146.54 | 27.12 | 112.85 | – | – | 36.17 | 33.98 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | classical-team | 3 / 3 | 53.41 | 55.49 | 26.95 | 25.77 | – | – | 35.63 | 33.79 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | classical-team-8 | 3 / 3 | 57.95 | 60.02 | 26.68 | 30.66 | – | – | 35.50 | 33.60 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | default | 3 / 3 | 18.85 | 21.12 | 0.27 | 18.10 | 10.90 | 6.96 | 1.36 | 34.85 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | team-16 | 3 / 3 | 12.85 | 14.99 | 0.24 | 12.13 | 7.16 | 4.73 | 1.36 | 34.90 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | team-8 | 3 / 3 | 18.33 | 20.45 | 0.25 | 17.62 | 10.50 | 6.88 | 1.37 | 34.88 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | wiedemann | 3 / 3 | 19.88 | 22.04 | 0.27 | 19.15 | 11.31 | 7.59 | 1.36 | 34.89 | Wiedemann | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 16 | z0 | 6 / 6 | 130.99 | 133.09 | 26.35 | 104.04 | – | – | 37.57 | 34.94 | Classical | complete ×6 | 0db8cc0c4398 |

| Row | Workers | Arm ÷ z0 | Pairs | Median ratio [95% interval] | Per-pair ratios |
|---|--:|---|--:|---|---|
| `wide64/conv-katsura-13` | 8 | classical | 3 | 1.002 [0.997, 1.011] | 0.997, 1.011, 1.002 |
| `wide64/conv-katsura-13` | 8 | classical-team | 3 | 0.515 [0.500, 0.520] | 0.500, 0.520, 0.515 |
| `wide64/conv-katsura-13` | 8 | default | 3 | 0.117 [0.112, 0.118] | 0.112, 0.118, 0.117 |
| `wide64/conv-katsura-13` | 8 | wiedemann | 3 | 0.117 [0.113, 0.119] | 0.113, 0.119, 0.117 |
| `wide64/conv-katsura-13` | 16 | classical | 3 | 0.953 [0.937, 1.090] | 0.937, 0.953, 1.090 |
| `wide64/conv-katsura-13` | 16 | classical-team | 3 | 0.365 [0.348, 0.396] | 0.348, 0.365, 0.396 |
| `wide64/conv-katsura-13` | 16 | classical-team-8 | 3 | 0.422 [0.397, 0.434] | 0.422, 0.397, 0.434 |
| `wide64/conv-katsura-13` | 16 | default | 3 | 0.132 [0.129, 0.138] | 0.132, 0.129, 0.138 |
| `wide64/conv-katsura-13` | 16 | team-16 | 3 | 0.099 [0.099, 0.100] | 0.100, 0.099, 0.099 |
| `wide64/conv-katsura-13` | 16 | team-8 | 3 | 0.142 [0.141, 0.142] | 0.141, 0.142, 0.142 |
| `wide64/conv-katsura-13` | 16 | wiedemann | 3 | 0.136 [0.133, 0.142] | 0.133, 0.136, 0.142 |
