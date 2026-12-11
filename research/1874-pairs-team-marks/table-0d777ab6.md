45 attempts, 0 failed

### mq-dense-20-s20@m31

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 18.30 | 4.74 | 4.47 | 1.000 | 1.000 | 0 | 1.72 | yes |
| `base-on` | 3 | 16.09 | 2.53 | 2.26 | 0.879 | 0.534 | 260 | 1.73 | yes |
| `on16` | 3 | 14.65 | 1.01 | 0.75 | 0.800 | 0.214 | 260 | 1.79 | yes |
| `on32` | 3 | 14.60 | 0.92 | 0.65 | 0.798 | 0.194 | 146 | 1.71 | yes |
| `on64` | 3 | 14.58 | 0.91 | 0.64 | 0.796 | 0.191 | 78 | 1.88 | yes |

rejected_koszul 4,098,715, rejected_zero_row 3,144,824, pairs_created 13,387,725

### bilinear-4x12-s1@babybear

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 33.16 | 11.77 | 11.00 | 1.000 | 1.000 | 0 | 1.72 | yes |
| `base-on` | 3 | 24.01 | 2.77 | 1.99 | 0.724 | 0.235 | 457 | 1.74 | yes |
| `on16` | 3 | 24.38 | 2.79 | 2.01 | 0.735 | 0.237 | 457 | 1.70 | yes |
| `on32` | 3 | 24.33 | 2.75 | 1.96 | 0.734 | 0.233 | 246 | 1.70 | yes |
| `on64` | 3 | 24.42 | 2.71 | 1.94 | 0.737 | 0.230 | 130 | 1.71 | yes |

rejected_koszul 9,709,249, rejected_zero_row 5,922,440, pairs_created 34,346,540

### mq-dense-20-s20@gf31

| Arm | n | call s | bookkeeping s | insertion s | call ÷ off | bookkeeping ÷ off | blocks | peak RSS GiB | counts = off |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `off` | 3 | 31.64 | 4.75 | 4.48 | 1.000 | 1.000 | 0 | 0.73 | yes |
| `base-on` | 3 | 30.47 | 2.50 | 2.23 | 0.963 | 0.526 | 260 | 0.74 | yes |
| `on16` | 3 | 28.72 | 0.95 | 0.68 | 0.908 | 0.201 | 260 | 0.72 | yes |
| `on32` | 3 | 27.91 | 0.88 | 0.62 | 0.882 | 0.186 | 146 | 0.72 | yes |
| `on64` | 3 | 27.57 | 0.88 | 0.61 | 0.871 | 0.186 | 78 | 0.74 | yes |

rejected_koszul 4,098,191, rejected_zero_row 3,145,347, pairs_created 13,387,725
