54 attempts, 0 failed

### mq-dense-20-s20@m31

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 18.28 | 4.74 | 4.46 | 1.000 | 1.000 | 0 | 1.73 | yes |
| `base-on` | 3 | 16.14 | 2.53 | 2.26 | 0.883 | 0.535 | 260 | 1.73 | yes |
| `on16` | 3 | 14.65 | 1.12 | 0.85 | 0.801 | 0.236 | 260 | 1.74 | yes |
| `on32` | 3 | 14.60 | 1.01 | 0.74 | 0.799 | 0.213 | 146 | 1.81 | yes |
| `on64` | 3 | 14.57 | 0.97 | 0.70 | 0.797 | 0.205 | 78 | 1.68 | yes |
| `on128` | 3 | 14.61 | 1.00 | 0.73 | 0.799 | 0.212 | 40 | 2.00 | yes |

rejected_koszul 4,098,715, rejected_zero_row 3,144,824, pairs_created 13,387,725

### bilinear-4x12-s1@babybear

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 33.31 | 11.77 | 11.00 | 1.000 | 1.000 | 0 | 1.74 | yes |
| `base-on` | 3 | 24.06 | 2.75 | 1.97 | 0.722 | 0.234 | 457 | 1.73 | yes |
| `on16` | 3 | 24.52 | 2.91 | 2.14 | 0.736 | 0.248 | 457 | 1.72 | yes |
| `on32` | 3 | 24.54 | 2.83 | 2.06 | 0.737 | 0.240 | 246 | 1.72 | yes |
| `on64` | 3 | 24.54 | 2.82 | 2.05 | 0.737 | 0.240 | 130 | 1.70 | yes |
| `on128` | 3 | 24.67 | 2.94 | 2.16 | 0.741 | 0.249 | 71 | 1.72 | yes |

rejected_koszul 9,709,249, rejected_zero_row 5,922,440, pairs_created 34,346,540

### mq-dense-20-s20@gf31

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 31.16 | 4.73 | 4.46 | 1.000 | 1.000 | 0 | 0.75 | yes |
| `base-on` | 3 | 30.58 | 2.50 | 2.22 | 0.981 | 0.527 | 260 | 0.71 | yes |
| `on16` | 3 | 28.84 | 1.04 | 0.78 | 0.926 | 0.221 | 260 | 0.74 | yes |
| `on32` | 3 | 28.01 | 0.96 | 0.69 | 0.899 | 0.203 | 146 | 0.71 | yes |
| `on64` | 3 | 27.72 | 0.95 | 0.68 | 0.890 | 0.201 | 78 | 0.75 | yes |
| `on128` | 3 | 27.55 | 0.97 | 0.70 | 0.884 | 0.205 | 40 | 0.74 | yes |

rejected_koszul 4,098,191, rejected_zero_row 3,145,347, pairs_created 13,387,725
