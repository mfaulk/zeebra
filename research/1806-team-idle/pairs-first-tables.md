| Row | Workers | Arm | Kept / run | clock_ns (s) | Call (s) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `babybear/bilinear-4x12-s1` | 16 | off | 3 / 3 | 30.74 | 30.74 | – | – | – | – | 1.24 | – | Signature | complete ×3 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | on | 3 / 3 | 25.02 | 25.02 | – | – | – | – | 1.24 | – | Signature | complete ×3 | 4067d57a284e |
| `babybear/mq-full-14-s0` | 16 | off | 3 / 3 | 28.89 | 28.89 | – | – | – | – | 10.07 | – | Signature | complete ×3 | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | on | 3 / 3 | 28.02 | 28.02 | – | – | – | – | 10.07 | – | Signature | complete ×3 | 4df039215847 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | off | 3 / 3 | 35.61 | 35.61 | – | – | – | – | 4.68 | – | Signature | complete ×3 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | on | 3 / 3 | 33.48 | 33.48 | – | – | – | – | 4.68 | – | Signature | complete ×3 | 5920f1052b47 |
| `gf31/mq-dense-20-s20` | 16 | off | 3 / 3 | 33.61 | 33.61 | – | – | – | – | 0.84 | – | Signature | complete ×3 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | on | 3 / 3 | 30.47 | 30.47 | – | – | – | – | 0.84 | – | Signature | complete ×3 | ad533735dd05 |
| `goldilocks/mq-full-13-s0` | 16 | off | 3 / 3 | 11.26 | 11.26 | – | – | – | – | 2.79 | – | Signature | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | on | 3 / 3 | 9.95 | 9.95 | – | – | – | – | 2.79 | – | Signature | complete ×3 | 2dc00d9b829a |
| `m31/mq-dense-20-s20` | 16 | off | 3 / 3 | 17.35 | 17.35 | – | – | – | – | 1.27 | – | Signature | complete ×3 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | on | 3 / 3 | 16.05 | 16.05 | – | – | – | – | 1.24 | – | Signature | complete ×3 | 0446f6014289 |

| Row | Workers | Arm ÷ off | Pairs | Median ratio [95% interval] | Per-pair ratios |
|---|--:|---|--:|---|---|
| `babybear/bilinear-4x12-s1` | 16 | on | 3 | 0.783 [0.759, 0.817] | 0.817, 0.783, 0.759 |
| `babybear/mq-full-14-s0` | 16 | on | 3 | 0.970 [0.970, 0.984] | 0.970, 0.970, 0.984 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | on | 3 | 0.977 [0.926, 1.004] | 1.004, 0.926, 0.977 |
| `gf31/mq-dense-20-s20` | 16 | on | 3 | 0.953 [0.891, 1.031] | 0.953, 0.891, 1.031 |
| `goldilocks/mq-full-13-s0` | 16 | on | 3 | 0.883 [0.855, 0.988] | 0.988, 0.883, 0.855 |
| `m31/mq-dense-20-s20` | 16 | on | 3 | 0.925 [0.910, 0.947] | 0.925, 0.947, 0.910 |
