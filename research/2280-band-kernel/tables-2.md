## 1. What the saved sweeps address

| Run | Trace | Sweeps | Distinct pivots / sweep | Entries / pivot | Dense pivots | Cache lines / entry | Span / entry | Products / entry | Pivot bytes saved (GiB) | Live ns / product |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|

`Entries` are stored pivot entries (a dense pivot counts its whole span), counted once per distinct pivot of a sweep; `Products / entry` divides the sweep's product count by them, so it falls below the band width where a dense span holds zeros or a row does not take the pivot.

## 2. Controls and block sizes: thread-ns per pivot entry, median over passes

| Run | Trace | Threads | block0 | block16384 | dense4096 | dense16384 | dense65536 | scatter ÷ folded | block0 ÷ resident | block0 wall ÷ best blocked wall | replay ns / product | replay ÷ live |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| run-8x8 | `band-182828-w4-A` | 32 | 1.634 | 1.994 | 1.542 | 1.635 | 1.608 | – | – | 1.117 (dense4096) | 0.416 | 1.272 |
| run-8x8 | `band-182828-w4-C` | 32 | 1.121 | 1.167 | 1.103 | 1.032 | 1.097 | – | – | 1.254 (dense16384) | 0.549 | 0.084 |
| run-8x8 | `band-214899-w4-A` | 32 | 1.308 | 1.360 | 1.271 | 1.245 | 1.255 | – | – | 1.129 (dense65536) | 0.480 | 1.123 |
| run-8x8 | `band-214899-w4-C` | 32 | 1.060 | 1.154 | 1.140 | 1.101 | 1.071 | – | – | 0.946 (dense16384) | 0.575 | 0.103 |
| run-9x9 | `band-318393-w4-A` | 32 | 1.364 | 1.775 | 1.356 | 1.397 | 1.476 | – | – | 0.997 (dense4096) | 0.341 | 1.137 |
| run-9x9 | `band-318393-w4-C` | 32 | 1.526 | 1.784 | 1.503 | 1.509 | 1.453 | – | – | 1.272 (dense65536) | 0.400 | 0.460 |
| run-9x9 | `band-384973-w4-A` | 32 | 1.744 | 1.899 | 1.873 | 1.631 | 1.621 | – | – | 1.060 (dense65536) | 0.436 | 1.372 |
| run-9x9 | `band-384973-w4-C` | 8 | 1.468 | – | 0.851 | 0.844 | 0.832 | – | – | 1.866 (dense65536) | 0.937 | – |
| run-9x9 | `band-384973-w4-C` | 32 | 2.245 | 0.978 | 1.054 | 0.979 | 0.956 | – | – | 2.449 (dense65536) | 1.433 | 0.181 |

## 3. Shipped sweep ÷ blocked sweep: wall of the pass (the slowest thread), median over passes, and the range of pass-wise ratios

| Run | Trace | Threads | Passes | block16384 | dense4096 | dense16384 | dense65536 |
|---|---|--:|--:|--:|--:|--:|--:|
| run-8x8 | `band-182828-w4-A` | 32 | 3 | 0.841 [0.69, 0.92] | 1.117 [0.95, 1.16] | 0.988 [0.82, 1.05] | 1.047 [0.89, 1.18] |
| run-8x8 | `band-182828-w4-C` | 32 | 3 | 0.987 [0.76, 1.08] | 1.114 [0.97, 1.33] | 1.254 [1.09, 1.41] | 0.984 [0.82, 1.14] |
| run-8x8 | `band-214899-w4-A` | 32 | 3 | 1.012 [0.90, 1.04] | 1.054 [1.04, 1.11] | 1.073 [0.98, 1.08] | 1.129 [1.03, 1.19] |
| run-8x8 | `band-214899-w4-C` | 32 | 3 | 0.887 [0.84, 1.25] | 0.900 [0.85, 1.25] | 0.946 [0.80, 1.31] | 0.934 [0.93, 1.23] |
| run-9x9 | `band-318393-w4-A` | 32 | 3 | 0.740 [0.62, 1.00] | 0.997 [0.84, 1.04] | 0.933 [0.75, 1.07] | 0.943 [0.83, 0.94] |
| run-9x9 | `band-318393-w4-C` | 32 | 3 | 0.882 [0.87, 0.93] | 0.988 [0.81, 1.34] | 1.031 [1.03, 1.05] | 1.272 [0.90, 1.40] |
| run-9x9 | `band-384973-w4-A` | 32 | 3 | 0.924 [0.84, 0.96] | 0.984 [0.93, 1.06] | 1.039 [1.04, 1.10] | 1.060 [1.01, 1.07] |
| run-9x9 | `band-384973-w4-C` | 8 | 3 | – | 1.838 [0.79, 1.91] | 1.842 [0.80, 1.85] | 1.866 [0.80, 2.16] |
| run-9x9 | `band-384973-w4-C` | 32 | 3 | 2.313 [2.23, 2.56] | 2.297 [2.07, 2.38] | 2.340 [2.30, 2.50] | 2.449 [2.28, 2.52] |
