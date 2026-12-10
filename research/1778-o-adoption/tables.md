| Row | Workers | Arm | Kept / run | fglm.operator_construction_ns (s) | Call (s) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `wide64/conv-katsura-13` | 8 | z0-border-ceiling | 3 / 3 | 45.78 | 154.72 | 45.78 | 105.11 | – | – | 6.23 | 5.91 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-13` | 8 | z0-default | 3 / 3 | 47.84 | 152.94 | 47.84 | 101.37 | – | – | 20.94 | 19.90 | Classical | complete ×3 | 0db8cc0c4398 |
| `wide64/conv-katsura-14` | 8 | z0-border-ceiling | 1 / 1 | 674.81 | 1570.92 | 674.81 | 867.53 | – | – | 28.07 | 6.24 | Classical | complete ×1 | ae892d2f132f |
– | – | None | no-reply flagged ×1 |  |

| Row | Workers | Arm ÷ z0-default | Pairs | Median ratio [95% interval] | Per-pair ratios |
|---|--:|---|--:|---|---|
| `wide64/conv-katsura-13` | 8 | z0-border-ceiling | 3 | 0.954 [0.953, 0.973] | 0.954, 0.973, 0.953 |
| `wide64/conv-katsura-14` | 8 | z0-border-ceiling | 0 | – | – |
