# #2010 summary

- plan `laptop` at `771dfe82c005`, Matthews-MacBook-Pro.local, wall 120.0 s, RSS 17179869184 B (not enforced), started 2026-12-28T18:38:19-0800

## Largest completed and checked rung

| Family | Field | Engine | Workers | Largest | Stopped at |
|---|---|---|--:|--:|---|
| bilinear | gf16 | zeebra | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf16 | openf4 | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf16 | singular | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf256-0x11b | zeebra | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf256-0x11b | openf4 | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf256-0x11b | singular | 1 | none | bilinear-4x4-m10: refused |
| bilinear | gf256-0x11d | zeebra | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf256-0x11d | openf4 | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf256-0x11d | singular | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf31 | zeebra | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf31 | openf4 | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| bilinear | gf31 | singular | 1 | bilinear-7x7-m16 | bilinear-8x8-m18: timeout |
| mq | gf16 | zeebra | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf16 | openf4 | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf16 | singular | 1 | mq-n16-m32 | mq-n18-m36: timeout |
| mq | gf256-0x11b | zeebra | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf256-0x11b | openf4 | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf256-0x11b | singular | 1 | none | mq-n8-m16: refused |
| mq | gf256-0x11d | zeebra | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf256-0x11d | openf4 | 1 | mq-n18-m36 | mq-n20-m40: timeout |
| mq | gf256-0x11d | singular | 1 | mq-n16-m32 | mq-n18-m36: timeout |
| mq | gf31 | zeebra | 1 | mq-n20-m40 |  |
| mq | gf31 | openf4 | 1 | mq-n20-m40 |  |
| mq | gf31 | singular | 1 | mq-n16-m32 | mq-n18-m36: timeout |

## Times

Engine wall, least of the attempts, seconds; process wall and peak RSS of the same attempt. `refused` and stops carry no time.

| Cell | Engine | Workers | Outcome | Engine s | Process s | Peak RSS MiB | CPU/wall | Checked |
|---|---|--:|---|--:|--:|--:|--:|---|
| mq-n8-m16@gf16 | zeebra | 1 | completed x3 | 0.002 | 0.032 | 5 | 0.13 | yes |
| mq-n8-m16@gf16 | openf4 | 1 | completed x3 | 0.013 | 0.030 | 4 | 0.22 | yes |
| mq-n8-m16@gf16 | singular | 1 | completed x3 | 0.013 | 0.028 | 5 | 0.70 | yes |
| mq-n10-m20@gf16 | zeebra | 1 | completed x3 | 0.008 | 0.022 | 6 | 0.48 | yes |
| mq-n10-m20@gf16 | openf4 | 1 | completed x3 | 0.030 | 0.061 | 7 | 0.32 | yes |
| mq-n10-m20@gf16 | singular | 1 | completed x3 | 0.031 | 0.055 | 6 | 0.71 | yes |
| mq-n12-m24@gf16 | zeebra | 1 | completed x3 | 0.039 | 0.061 | 10 | 0.70 | yes |
| mq-n12-m24@gf16 | openf4 | 1 | completed x3 | 0.089 | 0.121 | 13 | 0.74 | yes |
| mq-n12-m24@gf16 | singular | 1 | completed x3 | 0.200 | 0.227 | 8 | 0.91 | yes |
| mq-n14-m28@gf16 | zeebra | 1 | completed x3 | 0.827 | 0.839 | 40 | 0.99 | yes |
| mq-n14-m28@gf16 | openf4 | 1 | completed x3 | 0.469 | 0.491 | 29 | 0.96 | yes |
| mq-n14-m28@gf16 | singular | 1 | completed x3 | 2.153 | 2.188 | 16 | 0.99 | yes |
| mq-n16-m32@gf16 | zeebra | 1 | completed x3 | 6.160 | 6.184 | 92 | 1.00 | yes |
| mq-n16-m32@gf16 | openf4 | 1 | completed x3 | 6.559 | 6.586 | 383 | 1.00 | yes |
| mq-n16-m32@gf16 | singular | 1 | completed x1 | 15.494 | 15.537 | 42 | 1.00 | yes |
| mq-n18-m36@gf16 | zeebra | 1 | completed x1 | 33.188 | 33.219 | 240 | 1.00 | yes |
| mq-n18-m36@gf16 | openf4 | 1 | completed x1 | 52.471 | 52.510 | 1142 | 1.00 | yes |
| mq-n18-m36@gf16 | singular | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf16 | zeebra | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf16 | openf4 | 1 | timeout |  |  |  |  |  |
| mq-n8-m16@gf256-0x11d | zeebra | 1 | completed x3 | 0.002 | 0.031 | 5 | 0.13 | yes |
| mq-n8-m16@gf256-0x11d | openf4 | 1 | completed x3 | 0.013 | 0.030 | 4 | 0.24 | yes |
| mq-n8-m16@gf256-0x11d | singular | 1 | completed x3 | 0.016 | 0.032 | 5 | 0.76 | yes |
| mq-n10-m20@gf256-0x11d | zeebra | 1 | completed x3 | 0.008 | 0.031 | 6 | 0.38 | yes |
| mq-n10-m20@gf256-0x11d | openf4 | 1 | completed x3 | 0.027 | 0.061 | 7 | 0.33 | yes |
| mq-n10-m20@gf256-0x11d | singular | 1 | completed x3 | 0.038 | 0.062 | 6 | 0.74 | yes |
| mq-n12-m24@gf256-0x11d | zeebra | 1 | completed x3 | 0.043 | 0.059 | 10 | 0.79 | yes |
| mq-n12-m24@gf256-0x11d | openf4 | 1 | completed x3 | 0.100 | 0.114 | 13 | 0.83 | yes |
| mq-n12-m24@gf256-0x11d | singular | 1 | completed x3 | 0.217 | 0.233 | 8 | 0.97 | yes |
| mq-n14-m28@gf256-0x11d | zeebra | 1 | completed x3 | 0.922 | 0.959 | 31 | 0.97 | yes |
| mq-n14-m28@gf256-0x11d | openf4 | 1 | completed x3 | 0.494 | 0.520 | 29 | 0.96 | yes |
| mq-n14-m28@gf256-0x11d | singular | 1 | completed x3 | 2.321 | 2.355 | 17 | 0.99 | yes |
| mq-n16-m32@gf256-0x11d | zeebra | 1 | completed x3 | 6.916 | 6.939 | 98 | 1.00 | yes |
| mq-n16-m32@gf256-0x11d | openf4 | 1 | completed x3 | 6.954 | 6.982 | 391 | 1.00 | yes |
| mq-n16-m32@gf256-0x11d | singular | 1 | completed x1 | 16.390 | 16.432 | 44 | 1.00 | yes |
| mq-n18-m36@gf256-0x11d | zeebra | 1 | completed x1 | 36.918 | 36.937 | 255 | 1.00 | yes |
| mq-n18-m36@gf256-0x11d | openf4 | 1 | completed x1 | 56.352 | 56.380 | 1160 | 0.99 | yes |
| mq-n18-m36@gf256-0x11d | singular | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf256-0x11d | zeebra | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf256-0x11d | openf4 | 1 | timeout |  |  |  |  |  |
| mq-n8-m16@gf256-0x11b | zeebra | 1 | completed x3 | 0.002 | 0.029 | 5 | 0.15 | yes |
| mq-n8-m16@gf256-0x11b | openf4 | 1 | completed x3 | 0.015 | 0.032 | 4 | 0.25 | yes |
| mq-n8-m16@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n10-m20@gf256-0x11b | zeebra | 1 | completed x3 | 0.009 | 0.031 | 6 | 0.37 | yes |
| mq-n10-m20@gf256-0x11b | openf4 | 1 | completed x3 | 0.029 | 0.060 | 7 | 0.37 | yes |
| mq-n10-m20@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n12-m24@gf256-0x11b | zeebra | 1 | completed x3 | 0.043 | 0.061 | 10 | 0.77 | yes |
| mq-n12-m24@gf256-0x11b | openf4 | 1 | completed x3 | 0.100 | 0.133 | 13 | 0.74 | yes |
| mq-n12-m24@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n14-m28@gf256-0x11b | zeebra | 1 | completed x3 | 0.929 | 0.950 | 39 | 0.98 | yes |
| mq-n14-m28@gf256-0x11b | openf4 | 1 | completed x3 | 0.518 | 0.530 | 29 | 0.98 | yes |
| mq-n14-m28@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n16-m32@gf256-0x11b | zeebra | 1 | completed x3 | 6.948 | 6.973 | 98 | 1.00 | yes |
| mq-n16-m32@gf256-0x11b | openf4 | 1 | completed x3 | 7.381 | 7.402 | 391 | 1.00 | yes |
| mq-n16-m32@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n18-m36@gf256-0x11b | zeebra | 1 | completed x1 | 37.049 | 37.074 | 246 | 1.00 | yes |
| mq-n18-m36@gf256-0x11b | openf4 | 1 | completed x1 | 57.886 | 57.930 | 1169 | 1.00 | yes |
| mq-n18-m36@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n20-m40@gf256-0x11b | zeebra | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf256-0x11b | openf4 | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| mq-n8-m16@gf31 | zeebra | 1 | completed x3 | 0.001 | 0.031 | 5 | 0.12 | yes |
| mq-n8-m16@gf31 | openf4 | 1 | completed x3 | 0.015 | 0.029 | 4 | 0.21 | yes |
| mq-n8-m16@gf31 | singular | 1 | completed x3 | 0.016 | 0.030 | 5 | 0.67 | yes |
| mq-n10-m20@gf31 | zeebra | 1 | completed x3 | 0.004 | 0.031 | 6 | 0.22 | yes |
| mq-n10-m20@gf31 | openf4 | 1 | completed x3 | 0.015 | 0.031 | 7 | 0.41 | yes |
| mq-n10-m20@gf31 | singular | 1 | completed x3 | 0.029 | 0.056 | 6 | 0.61 | yes |
| mq-n12-m24@gf31 | zeebra | 1 | completed x3 | 0.014 | 0.031 | 9 | 0.60 | yes |
| mq-n12-m24@gf31 | openf4 | 1 | completed x3 | 0.041 | 0.061 | 13 | 0.70 | yes |
| mq-n12-m24@gf31 | singular | 1 | completed x3 | 0.139 | 0.174 | 8 | 0.85 | yes |
| mq-n14-m28@gf31 | zeebra | 1 | completed x3 | 0.158 | 0.175 | 26 | 0.94 | yes |
| mq-n14-m28@gf31 | openf4 | 1 | completed x3 | 0.168 | 0.182 | 30 | 0.94 | yes |
| mq-n14-m28@gf31 | singular | 1 | completed x3 | 1.654 | 1.696 | 16 | 0.98 | yes |
| mq-n16-m32@gf31 | zeebra | 1 | completed x3 | 1.140 | 1.163 | 80 | 0.99 | yes |
| mq-n16-m32@gf31 | openf4 | 1 | completed x3 | 1.907 | 1.928 | 385 | 0.99 | yes |
| mq-n16-m32@gf31 | singular | 1 | completed x1 | 12.964 | 12.991 | 43 | 1.00 | yes |
| mq-n18-m36@gf31 | zeebra | 1 | completed x3 | 5.922 | 5.949 | 167 | 1.00 | yes |
| mq-n18-m36@gf31 | openf4 | 1 | completed x1 | 13.927 | 13.939 | 1155 | 1.00 | yes |
| mq-n18-m36@gf31 | singular | 1 | timeout |  |  |  |  |  |
| mq-n20-m40@gf31 | zeebra | 1 | completed x1 | 33.644 | 33.680 | 439 | 1.00 | yes |
| mq-n20-m40@gf31 | openf4 | 1 | completed x1 | 85.081 | 85.123 | 3062 | 1.00 | yes |
| bilinear-4x4-m10@gf16 | zeebra | 1 | completed x3 | 0.001 | 0.032 | 5 | 0.13 | yes |
| bilinear-4x4-m10@gf16 | openf4 | 1 | completed x3 | 0.015 | 0.031 | 4 | 0.21 | yes |
| bilinear-4x4-m10@gf16 | singular | 1 | completed x3 | 0.014 | 0.053 | 5 | 0.35 | yes |
| bilinear-5x5-m12@gf16 | zeebra | 1 | completed x3 | 0.022 | 0.032 | 10 | 0.79 | yes |
| bilinear-5x5-m12@gf16 | openf4 | 1 | completed x3 | 0.026 | 0.052 | 8 | 0.53 | yes |
| bilinear-5x5-m12@gf16 | singular | 1 | completed x3 | 0.061 | 0.088 | 6 | 0.77 | yes |
| bilinear-6x6-m14@gf16 | zeebra | 1 | completed x3 | 0.622 | 0.635 | 42 | 0.98 | yes |
| bilinear-6x6-m14@gf16 | openf4 | 1 | completed x3 | 1.220 | 1.249 | 101 | 0.98 | yes |
| bilinear-6x6-m14@gf16 | singular | 1 | completed x3 | 2.107 | 2.141 | 14 | 0.99 | yes |
| bilinear-7x7-m16@gf16 | zeebra | 1 | completed x1 | 14.050 | 14.066 | 228 | 1.00 | yes |
| bilinear-7x7-m16@gf16 | openf4 | 1 | completed x1 | 27.053 | 27.087 | 839 | 1.00 | yes |
| bilinear-7x7-m16@gf16 | singular | 1 | completed x1 | 61.312 | 61.346 | 112 | 1.00 | yes |
| bilinear-8x8-m18@gf16 | zeebra | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf16 | openf4 | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf16 | singular | 1 | timeout |  |  |  |  |  |
| bilinear-4x4-m10@gf256-0x11d | zeebra | 1 | completed x3 | 0.001 | 0.031 | 5 | 0.12 | yes |
| bilinear-4x4-m10@gf256-0x11d | openf4 | 1 | completed x3 | 0.013 | 0.031 | 4 | 0.21 | yes |
| bilinear-4x4-m10@gf256-0x11d | singular | 1 | completed x3 | 0.016 | 0.032 | 5 | 0.70 | yes |
| bilinear-5x5-m12@gf256-0x11d | zeebra | 1 | completed x3 | 0.021 | 0.031 | 8 | 0.75 | yes |
| bilinear-5x5-m12@gf256-0x11d | openf4 | 1 | completed x3 | 0.029 | 0.061 | 8 | 0.46 | yes |
| bilinear-5x5-m12@gf256-0x11d | singular | 1 | completed x3 | 0.066 | 0.092 | 6 | 0.80 | yes |
| bilinear-6x6-m14@gf256-0x11d | zeebra | 1 | completed x3 | 0.637 | 0.664 | 44 | 0.96 | yes |
| bilinear-6x6-m14@gf256-0x11d | openf4 | 1 | completed x3 | 1.279 | 1.296 | 101 | 0.99 | yes |
| bilinear-6x6-m14@gf256-0x11d | singular | 1 | completed x3 | 2.181 | 2.224 | 14 | 0.98 | yes |
| bilinear-7x7-m16@gf256-0x11d | zeebra | 1 | completed x1 | 14.145 | 14.171 | 227 | 1.00 | yes |
| bilinear-7x7-m16@gf256-0x11d | openf4 | 1 | completed x1 | 28.572 | 28.583 | 965 | 1.00 | yes |
| bilinear-7x7-m16@gf256-0x11d | singular | 1 | completed x1 | 62.226 | 62.247 | 118 | 1.00 | yes |
| bilinear-8x8-m18@gf256-0x11d | zeebra | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf256-0x11d | openf4 | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf256-0x11d | singular | 1 | timeout |  |  |  |  |  |
| bilinear-4x4-m10@gf256-0x11b | zeebra | 1 | completed x3 | 0.001 | 0.031 | 5 | 0.12 | yes |
| bilinear-4x4-m10@gf256-0x11b | openf4 | 1 | completed x3 | 0.014 | 0.024 | 4 | 0.32 | yes |
| bilinear-4x4-m10@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-5x5-m12@gf256-0x11b | zeebra | 1 | completed x3 | 0.021 | 0.030 | 8 | 0.78 | yes |
| bilinear-5x5-m12@gf256-0x11b | openf4 | 1 | completed x3 | 0.028 | 0.062 | 8 | 0.48 | yes |
| bilinear-5x5-m12@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-6x6-m14@gf256-0x11b | zeebra | 1 | completed x3 | 0.642 | 0.660 | 43 | 0.97 | yes |
| bilinear-6x6-m14@gf256-0x11b | openf4 | 1 | completed x3 | 1.314 | 1.333 | 103 | 0.98 | yes |
| bilinear-6x6-m14@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-7x7-m16@gf256-0x11b | zeebra | 1 | completed x1 | 14.267 | 14.284 | 237 | 1.00 | yes |
| bilinear-7x7-m16@gf256-0x11b | openf4 | 1 | completed x1 | 29.329 | 29.357 | 867 | 1.00 | yes |
| bilinear-7x7-m16@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-8x8-m18@gf256-0x11b | zeebra | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf256-0x11b | openf4 | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-9x9-m20@gf256-0x11b | singular | 1 | refused |  |  |  |  |  |
| bilinear-4x4-m10@gf31 | zeebra | 1 | completed x3 | 0.001 | 0.031 | 6 | 0.12 | yes |
| bilinear-4x4-m10@gf31 | openf4 | 1 | completed x3 | 0.015 | 0.031 | 4 | 0.19 | yes |
| bilinear-4x4-m10@gf31 | singular | 1 | completed x3 | 0.014 | 0.030 | 5 | 0.59 | yes |
| bilinear-5x5-m12@gf31 | zeebra | 1 | completed x3 | 0.011 | 0.032 | 7 | 0.44 | yes |
| bilinear-5x5-m12@gf31 | openf4 | 1 | completed x3 | 0.028 | 0.060 | 8 | 0.30 | yes |
| bilinear-5x5-m12@gf31 | singular | 1 | completed x3 | 0.046 | 0.087 | 6 | 0.61 | yes |
| bilinear-6x6-m14@gf31 | zeebra | 1 | completed x3 | 0.221 | 0.231 | 35 | 0.97 | yes |
| bilinear-6x6-m14@gf31 | openf4 | 1 | completed x3 | 0.427 | 0.448 | 101 | 0.95 | yes |
| bilinear-6x6-m14@gf31 | singular | 1 | completed x3 | 1.514 | 1.548 | 14 | 0.98 | yes |
| bilinear-7x7-m16@gf31 | zeebra | 1 | completed x3 | 5.313 | 5.327 | 182 | 1.00 | yes |
| bilinear-7x7-m16@gf31 | openf4 | 1 | completed x3 | 7.638 | 7.664 | 979 | 1.00 | yes |
| bilinear-7x7-m16@gf31 | singular | 1 | completed x1 | 54.999 | 55.032 | 115 | 1.00 | yes |
| bilinear-8x8-m18@gf31 | zeebra | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf31 | openf4 | 1 | timeout |  |  |  |  |  |
| bilinear-8x8-m18@gf31 | singular | 1 | timeout |  |  |  |  |  |

## Agreement

- 41 cells with at least one checked basis; 41 with every engine's basis equal, 0 disagreeing.
- Singular's basis is among them on 27 cells.
- 0 completed attempts failed a check.
