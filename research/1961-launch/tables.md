# Signature team launches

Raw record SHA-256 `71cbe9b2eeff6bb7b3fc31c8e1b0db933239ab575aff063bef859cd13dc9f4df`

| Row | Workers | Call (s) | Launches | Threads | Caller (ms) | Caller / call | Helper sum (ms) |
|---|---|---|---|---|---|---|---|
| small | 1 | 0.000111 | 0 | 0 | 0.000 | 0.0000% | 0.000 |
| small | 8 | 0.000777 | 2 | 3 | 0.046 | 5.9771% | 0.110 |
| bilinear | 1 | 80.339295 | 0 | 0 | 0.000 | 0.0000% | 0.000 |
| bilinear | 8 | 24.742335 | 198 | 1389 | 12.752 | 0.0515% | 38.626 |
| mq | 1 | 99.932216 | 0 | 0 | 0.000 | 0.0000% | 0.000 |
| mq | 8 | 15.362287 | 92 | 644 | 5.268 | 0.0343% | 15.411 |
| eco | 1 | 2.874344 | 0 | 0 | 0.000 | 0.0000% | 0.000 |
| eco | 8 | 1.217810 | 138 | 960 | 7.418 | 0.6091% | 21.972 |

## 8 workers by stage

| Row | Stage | Launches | Threads | Caller (ms) | Helper sum (ms) | Mean per helper (µs) | Max (µs) |
|---|---|---|---|---|---|---|---|
| small | prereduce | 1 | 1 | 0.020 | 0.062 | 61.83 | 61.83 |
| small | interreduce | 1 | 2 | 0.026 | 0.048 | 24.02 | 24.71 |
| bilinear | pairs | 130 | 907 | 8.197 | 23.287 | 25.68 | 555.25 |
| bilinear | symbolic | 13 | 91 | 0.858 | 2.974 | 32.68 | 118.25 |
| bilinear | renumber | 13 | 91 | 0.789 | 2.644 | 29.05 | 123.29 |
| bilinear | cascade | 15 | 100 | 1.084 | 3.484 | 34.84 | 107.62 |
| bilinear | prereduce | 11 | 88 | 0.880 | 3.873 | 44.01 | 1328.29 |
| bilinear | interreduce | 16 | 112 | 0.944 | 2.364 | 21.11 | 50.62 |
| mq | pairs | 78 | 546 | 4.313 | 12.749 | 23.35 | 98.17 |
| mq | symbolic | 4 | 28 | 0.236 | 0.618 | 22.09 | 40.96 |
| mq | renumber | 4 | 28 | 0.225 | 0.654 | 23.37 | 38.29 |
| mq | cascade | 5 | 35 | 0.417 | 1.190 | 34.00 | 71.38 |
| mq | interreduce | 1 | 7 | 0.077 | 0.199 | 28.43 | 52.50 |
| eco | pairs | 57 | 399 | 2.998 | 8.812 | 22.08 | 94.67 |
| eco | symbolic | 23 | 161 | 1.249 | 4.127 | 25.63 | 103.33 |
| eco | renumber | 22 | 154 | 1.183 | 3.671 | 23.84 | 117.04 |
| eco | cascade | 22 | 146 | 1.189 | 3.427 | 23.47 | 57.88 |
| eco | prereduce | 2 | 16 | 0.136 | 0.363 | 22.70 | 59.62 |
| eco | interreduce | 12 | 84 | 0.664 | 1.573 | 18.72 | 41.04 |
