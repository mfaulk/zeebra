| Row | Workers | Arm | Kept / run | conversion_ns (s) | Call (s) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `w59/feistel-mimc-r9` | 1 | classical | 0 / 3 | – | – | – | – | – | – | 0.48 | – | Signature | stopped ×3 |  |
| `w59/feistel-mimc-r9` | 1 | default | 3 / 3 | 8.17 | 8.17 | 0.04 | 8.11 | 3.52 | 2.77 | 0.04 | 38.40 | Wiedemann | complete ×3 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 1 | wiedemann | 3 / 3 | 8.28 | 8.28 | 0.04 | 8.22 | 3.57 | 2.80 | 0.04 | 38.45 | Wiedemann | complete ×3 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 1 | z0 | 3 / 3 | 7.70 | 7.70 | 0.04 | 7.64 | 3.56 | 2.21 | 0.04 | 39.34 | Wiedemann | complete ×3 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 8 | classical | 0 / 3 | – | – | – | – | – | – | 0.48 | – | Signature | stopped ×3 |  |
| `w59/feistel-mimc-r9` | 8 | default | 3 / 3 | 8.28 | 8.28 | 0.03 | 8.23 | 3.57 | 2.82 | 0.04 | 39.87 | Wiedemann | complete ×3 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 8 | team-1 | 9 / 9 | 8.59 | 8.60 | 0.03 | 8.54 | 3.69 | 2.89 | 0.04 | 38.80 | Wiedemann | complete ×9 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 8 | team-8 | 9 / 9 | 8.57 | 8.57 | 0.03 | 8.52 | 3.70 | 2.89 | 0.04 | 39.36 | Wiedemann | complete ×9 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 8 | wiedemann | 3 / 3 | 8.23 | 8.23 | 0.03 | 8.18 | 3.57 | 2.76 | 0.04 | 39.71 | Wiedemann | complete ×3 | 1938565ad9b3 |
| `w59/feistel-mimc-r9` | 8 | z0 | 12 / 12 | 7.93 | 7.93 | 0.03 | 7.88 | 3.63 | 2.31 | 0.04 | 39.43 | Wiedemann | complete ×12 | 1938565ad9b3 |
| `wide64/conv-katsura-14` | 8 | classical | 0 / 1 | – | – | – | – | – | – | 66.85 | – | None | no-reply ×1 |  |
| `wide64/conv-katsura-14` | 8 | default | 1 / 1 | 121.28 | 147.58 | 1.01 | 118.49 | 72.80 | 45.09 | 5.22 | 33.79 | Wiedemann | complete ×1 | ae892d2f132f |
| `wide64/conv-katsura-14` | 8 | wiedemann | 1 / 1 | 121.19 | 147.53 | 1.03 | 118.38 | 72.68 | 45.11 | 5.22 | 33.80 | Wiedemann | complete ×1 | ae892d2f132f |
| `wide64/conv-katsura-14` | 8 | z0 | 0 / 1 | – | – | – | – | – | – | 68.27 | – | None | no-reply ×1 |  |

| Row | Workers | Arm ÷ z0 | Pairs | Median ratio [95% interval] | Per-pair ratios |
|---|--:|---|--:|---|---|
| `w59/feistel-mimc-r9` | 1 | classical | 0 | – | – |
| `w59/feistel-mimc-r9` | 1 | default | 3 | 1.067 [1.062, 1.073] | 1.062, 1.073, 1.067 |
| `w59/feistel-mimc-r9` | 1 | wiedemann | 3 | 1.078 [1.075, 1.085] | 1.075, 1.078, 1.085 |
| `w59/feistel-mimc-r9` | 8 | classical | 0 | – | – |
| `w59/feistel-mimc-r9` | 8 | default | 3 | 1.085 [1.076, 1.126] | 1.085, 1.126, 1.076 |
| `w59/feistel-mimc-r9` | 8 | team-1 | 9 | 1.076 [0.998, 1.090] | 1.072, 1.076, 1.088, 1.090, 0.998, 1.037, 1.126, 0.954, 1.079 |
| `w59/feistel-mimc-r9` | 8 | team-8 | 9 | 1.082 [0.993, 1.107] | 1.107, 1.082, 1.083, 1.075, 0.993, 1.067, 1.088, 0.952, 1.119 |
| `w59/feistel-mimc-r9` | 8 | wiedemann | 3 | 1.076 [1.055, 1.127] | 1.076, 1.127, 1.055 |
| `wide64/conv-katsura-14` | 8 | classical | 0 | – | – |
| `wide64/conv-katsura-14` | 8 | default | 0 | – | – |
| `wide64/conv-katsura-14` | 8 | wiedemann | 0 | – | – |
