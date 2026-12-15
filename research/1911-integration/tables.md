# M43 I: integration tables (#1911)

Written by `tables.py tables` from `records.jsonl.gz`; the note is [`docs/research/m43-i-integration.md`](../../docs/research/m43-i-integration.md). `zeebra-f` is the final tree and `zeebra-z0` is Z0 `9b61b171`, both `--release`; grobx 0.202.1 `0ac297af`, msolve 0.11.0. The commit of the final tree is in the README beside this file.

## 0. Jobs

| Job | Label | Mode | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |
|---|---|---|--:|--:|--:|--:|---|
| `89ea8e592851` | m43-i-level | publication | 54 | 54 | 0 | 10.5 | 0.2–1.4 |
| `a027fd7a1b91` | m43-i-stages | publication | 12 | 12 | 0 | 2.3 | 0.1–0.6 |
| `26fdca12b8a0` | m43-i-grobx-mode | dev | 6 | 6 | 0 | 1.2 | 0.1–0.6 |
| `2979722ad821` | m43-i-l-memory | publication | 18 | 18 | 0 | 10.4 | 0.2–0.7 |
| `6d77c1630052` | m43-i-level-heldout | publication | 27 | 27 | 0 | 5.4 | 0.1–1.0 |
| `8804429aa40c` | m43-i-panel-mq | publication | 108 | 108 | 0 | 66.1 | 0.1–1.7 |
| `765c3832c06e` | m43-i-panel-structured | publication | 48 | 48 | 0 | 34.0 | 0.2–0.9 |
| `883e0d8c37cb` | m43-i-guard-e31 | publication | 156 | 156 | 0 | 27.5 | 0.2–2.5 |
| `0b3be4d89b90` | m43-i-guard-e64 | publication | 132 | 132 | 0 | 15.7 | 0.2–1.6 |
| `90152a532f94` | m43-i-w1 | publication | 10 | 10 | 0 | 24.4 | 0.2–0.4 |
| `e90b399e9146` | m43-i-poseidon | publication | 8 | 8 | 0 | 35.7 | 0.1–0.3 |
| `82de7ac8350c` | m43-i-long-comparands | publication | 4 | 4 | 0 | 14.1 | 0.2–0.8 |
| `9a291eca1745` | m43-i-poseidon-more | publication | 6 | 6 | 0 | 21.2 | 0.2–0.9 |
| `8fd1a7da4c80` | m43-i-conversion | publication | 2 | 2 | 0 | 11.7 | 0.3–0.4 |

Child wall in all: 4.67 hours.

## 1. Cells

Median library call in seconds over the kept attempts (kept / run); peak is the largest attempt's, GiB.

| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s1` | grobx-gb | – | 205.28 (1/1) | – | 255.30 (1/1) | 0.51 |
| `babybear/bilinear-4x12-s1` | msolve-gb | – | 26.60 (3/3) | – | 18.17 (3/3) | 0.64 |
| `babybear/bilinear-4x12-s1` | zeebra-f | 73.717 (1/1) | 29.71 (3/3) | 23.61 (3/3) | 21.76 (3/3) | 1.28 |
| `babybear/bilinear-4x12-s1` | zeebra-z0 | 74.515 (1/1) | 36.17 (3/3) | 30.72 (3/3) | 29.15 (3/3) | 1.28 |
| `babybear/eco-12` | zeebra-guard-f | 0.625 (3/3) | 0.339 (3/3) | – | – | 0.07 |
| `babybear/eco-12` | zeebra-guard-z0 | 0.652 (3/3) | 0.409 (3/3) | – | – | 0.07 |
| `babybear/eco-13` | zeebra-guard-f | 3.466 (3/3) | 1.599 (3/3) | – | – | 0.26 |
| `babybear/eco-13` | zeebra-guard-z0 | 3.506 (3/3) | 2.005 (3/3) | – | – | 0.26 |
| `babybear/eco-14` | zeebra-guard-f | 24.346 (3/3) | 9.435 (3/3) | – | – | 0.97 |
| `babybear/eco-14` | zeebra-guard-z0 | 24.474 (3/3) | 11.913 (3/3) | – | – | 0.97 |
| `babybear/gen-chandrasekhar-h-11` | zeebra-guard-f | 0.539 (3/3) | 0.273 (3/3) | – | – | 0.12 |
| `babybear/gen-chandrasekhar-h-11` | zeebra-guard-z0 | 0.550 (3/3) | 0.350 (3/3) | – | – | 0.12 |
| `babybear/gen-chandrasekhar-h-12` | zeebra-guard-f | 2.224 (3/3) | 1.042 (3/3) | – | – | 0.39 |
| `babybear/gen-chandrasekhar-h-12` | zeebra-guard-z0 | 2.285 (3/3) | 1.441 (3/3) | – | – | 0.39 |
| `babybear/gen-chandrasekhar-h-13` | zeebra-guard-f | 11.376 (3/3) | 4.252 (3/3) | – | – | 1.41 |
| `babybear/gen-chandrasekhar-h-13` | zeebra-guard-z0 | 11.357 (3/3) | 6.769 (3/3) | – | – | 1.41 |
| `babybear/gen-chandrasekhar-h-14` | zeebra-guard-f | 55.793 (3/3) | 18.524 (3/3) | – | – | 5.15 |
| `babybear/gen-chandrasekhar-h-14` | zeebra-guard-z0 | 56.174 (3/3) | 34.398 (3/3) | – | – | 5.15 |
| `babybear/katsura-12` | zeebra-guard-f | 0.925 (3/3) | 0.352 (3/3) | – | – | 0.21 |
| `babybear/katsura-12` | zeebra-guard-z0 | 0.959 (3/3) | 0.378 (3/3) | – | – | 0.20 |
| `babybear/katsura-13` | zeebra-guard-f | 5.664 (3/3) | 1.610 (3/3) | – | – | 0.81 |
| `babybear/katsura-13` | zeebra-guard-z0 | 5.657 (3/3) | 1.707 (3/3) | – | – | 0.81 |
| `babybear/mq-full-11-s0` | zeebra-guard-f | 0.914 (3/3) | 0.230 (3/3) | – | – | 0.17 |
| `babybear/mq-full-11-s0` | zeebra-guard-z0 | 0.922 (3/3) | 0.239 (3/3) | – | – | 0.17 |
| `babybear/mq-full-12-s0` | zeebra-guard-f | 6.254 (3/3) | 1.212 (3/3) | – | – | 0.63 |
| `babybear/mq-full-12-s0` | zeebra-guard-z0 | 6.289 (3/3) | 1.265 (3/3) | – | – | 0.63 |
| `babybear/mq-full-14-s0` | grobx-gb | – | 28.74 (3/3) | – | 88.62 (3/3) | 6.34 |
| `babybear/mq-full-14-s0` | zeebra-f | 263.179 (1/1) | 45.86 (3/3) | 26.14 (3/3) | 17.97 (3/3) | 10.11 |
| `babybear/mq-full-14-s0` | zeebra-z0 | 261.993 (1/1) | 46.67 (3/3) | 27.00 (3/3) | 19.02 (3/3) | 10.11 |
| `babybear/noon-10` | zeebra-guard-f | 6.153 (3/3) | 3.299 (3/3) | – | – | 1.50 |
| `babybear/noon-10` | zeebra-guard-z0 | 6.148 (3/3) | 4.391 (3/3) | – | – | 1.50 |
| `babybear/noon-9` | zeebra-guard-f | 0.849 (3/3) | 0.542 (3/3) | – | – | 0.25 |
| `babybear/noon-9` | zeebra-guard-z0 | 0.847 (3/3) | 0.667 (3/3) | – | – | 0.25 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | grobx-gb | – | 14.89 (3/3) | – | 76.87 (3/3) | 3.49 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | msolve-gb | – | 234.46 (1/1) | – | 105.21 (1/1) | 2.88 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | zeebra-f | 91.080 (1/1) | 17.64 (3/3) | 11.59 (3/3) | 8.97 (3/3) | 4.70 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | zeebra-z0 | – | 62.87 (3/3) | 32.93 (3/3) | 19.14 (3/3) | 4.69 |
| `gf31/mq-dense-20-s1020` | grobx-gb | – | – | – | 10.57 (9/9) | 0.29 |
| `gf31/mq-dense-20-s1020` | zeebra-f | – | – | – | 5.29 (9/9) | 0.88 |
| `gf31/mq-dense-20-s1020` | zeebra-z0 | – | – | – | 19.36 (9/9) | 0.87 |
| `gf31/mq-dense-20-s20` | grobx-gb | – | 8.59 (3/3) | – | 10.59 (15/15) | 0.29 |
| `gf31/mq-dense-20-s20` | msolve-gb | – | 21.50 (3/3) | – | 12.46 (3/3) | 0.62 |
| `gf31/mq-dense-20-s20` | zeebra-f | 82.326 (1/1) | 12.63 (12/12) | 7.89 (3/3) | 5.26 (12/12) | 0.90 |
| `gf31/mq-dense-20-s20` | zeebra-f-stages | – | – | – | 5.44 (3/3) | 0.90 |
| `gf31/mq-dense-20-s20` | zeebra-z0 | – | 56.27 (12/12) | 31.40 (3/3) | 19.50 (12/12) | 0.87 |
| `gf31/mq-dense-20-s20` | zeebra-z0-stages | – | – | – | 19.83 (3/3) | 0.87 |
| `goldilocks/mq-full-13-s0` | grobx-gb | – | 44.28 (3/3) | – | 37.18 (3/3) | 2.09 |
| `goldilocks/mq-full-13-s0` | zeebra-f | 123.370 (1/1) | 17.86 (3/3) | 9.45 (3/3) | 5.79 (3/3) | 2.81 |
| `goldilocks/mq-full-13-s0` | zeebra-z0 | 123.438 (1/1) | 17.95 (3/3) | 9.54 (3/3) | 5.87 (3/3) | 2.80 |
| `goldilocks/poseidon2-rf2-rp3-s0` | grobx-gb | – | 457.08 (1/1) | – | 363.65 (1/1) | 3.18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | zeebra-f | – | 303.53 (3/3) | 169.18 (3/3) | 111.83 (3/3) | 7.63 |
| `goldilocks/poseidon2-rf2-rp3-s0` | zeebra-z0 | – | 309.12 (1/1) | 170.66 (1/1) | 110.25 (1/1) | 7.63 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | zeebra-point-f | – | – | 377.05 (1/1) | 325.42 (1/1) | 7.63 |
| `m31/mq-dense-20-s20` | grobx-gb | – | 14.61 (3/3) | – | 13.19 (15/15) | 0.33 |
| `m31/mq-dense-20-s20` | msolve-gb | – | 29.60 (3/3) | – | 37.85 (3/3) | 0.66 |
| `m31/mq-dense-20-s20` | zeebra-f | 120.575 (1/1) | 19.98 (3/3) | 11.60 (3/3) | 7.85 (12/12) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-f-stages | – | – | – | 7.93 (3/3) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-z0 | 120.904 (1/1) | 24.63 (3/3) | 16.34 (3/3) | 12.73 (12/12) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-z0-stages | – | – | – | 12.96 (3/3) | 1.55 |
| `w59/eco-12` | zeebra-guard-f | 1.254 (3/3) | 0.453 (3/3) | – | – | 0.07 |
| `w59/eco-12` | zeebra-guard-z0 | 1.249 (3/3) | 0.516 (3/3) | – | – | 0.07 |
| `w59/eco-13` | zeebra-guard-f | 8.368 (3/3) | 2.589 (3/3) | – | – | 0.27 |
| `w59/eco-13` | zeebra-guard-z0 | 8.369 (3/3) | 2.997 (3/3) | – | – | 0.27 |
| `w59/gen-chandrasekhar-h-11` | zeebra-guard-f | 0.784 (3/3) | 0.288 (3/3) | – | – | 0.14 |
| `w59/gen-chandrasekhar-h-11` | zeebra-guard-z0 | 0.788 (3/3) | 0.366 (3/3) | – | – | 0.13 |
| `w59/gen-chandrasekhar-h-12` | zeebra-guard-f | 3.681 (3/3) | 1.105 (3/3) | – | – | 0.44 |
| `w59/gen-chandrasekhar-h-12` | zeebra-guard-z0 | 3.680 (3/3) | 1.501 (3/3) | – | – | 0.44 |
| `w59/gen-chandrasekhar-h-13` | zeebra-guard-f | 19.601 (3/3) | 4.933 (3/3) | – | – | 1.64 |
| `w59/gen-chandrasekhar-h-13` | zeebra-guard-z0 | 19.609 (3/3) | 7.352 (3/3) | – | – | 1.64 |
| `w59/katsura-12` | zeebra-guard-f | 2.400 (3/3) | 0.533 (3/3) | – | – | 0.22 |
| `w59/katsura-12` | zeebra-guard-z0 | 2.394 (3/3) | 0.545 (3/3) | – | – | 0.22 |
| `w59/katsura-13` | zeebra-guard-f | 18.523 (3/3) | 3.119 (3/3) | – | – | 0.93 |
| `w59/katsura-13` | zeebra-guard-z0 | 18.511 (3/3) | 3.194 (3/3) | – | – | 0.93 |
| `w59/mq-full-11-s0` | zeebra-guard-f | 2.766 (3/3) | 0.457 (3/3) | – | – | 0.20 |
| `w59/mq-full-11-s0` | zeebra-guard-z0 | 2.755 (3/3) | 0.464 (3/3) | – | – | 0.20 |
| `w59/mq-full-12-s0` | zeebra-guard-f | 18.857 (3/3) | 2.796 (3/3) | – | – | 0.71 |
| `w59/mq-full-12-s0` | zeebra-guard-z0 | 18.786 (3/3) | 2.815 (3/3) | – | – | 0.71 |
| `w59/noon-10` | zeebra-guard-f | 6.223 (3/3) | 3.444 (3/3) | – | – | 1.73 |
| `w59/noon-10` | zeebra-guard-z0 | 6.267 (3/3) | 4.533 (3/3) | – | – | 1.73 |
| `w59/noon-9` | zeebra-guard-f | 0.877 (3/3) | 0.553 (3/3) | – | – | 0.30 |
| `w59/noon-9` | zeebra-guard-z0 | 0.877 (3/3) | 0.680 (3/3) | – | – | 0.30 |

## 2. S32: 32 workers over 8, paired by repetition

| Row | zeebra-f (pairs) | zeebra-z0 (pairs) | grobx (pairs) | msolve (pairs) |
|---|---|---|---|---|
| `m31/mq-dense-20-s20` | 0.394 [0.387, 0.399] (3) | 0.519 [0.511, 0.524] (3) | 0.902 [0.847, 0.948] (3) | 1.283 [1.266, 1.286] (3) |
| `gf31/mq-dense-20-s20` | 0.414 [0.414, 0.417] (3) | 0.346 [0.346, 0.346] (3) | 1.212 [1.147, 1.309] (3) | 0.577 [0.572, 0.594] (3) |
| `babybear/mq-full-14-s0` | 0.392 [0.388, 0.395] (3) | 0.408 [0.407, 0.411] (3) | 3.084 [2.955, 3.189] (3) | not read |
| `goldilocks/mq-full-13-s0` | 0.325 [0.324, 0.331] (3) | 0.328 [0.324, 0.331] (3) | 0.842 [0.782, 0.845] (3) | not read |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 0.508 [0.505, 0.517] (3) | 0.304 [0.298, 0.305] (3) | 5.165 [5.033, 5.492] (3) | 0.449 (1) |
| `babybear/bilinear-4x12-s1` | 0.732 [0.728, 0.732] (3) | 0.807 [0.793, 0.809] (3) | 1.244 (1) | 0.682 [0.680, 0.738] (3) |
| `goldilocks/poseidon2-rf2-rp3-s0` | 0.369 [0.360, 0.374] (3) | 0.357 (1) | 0.796 (1) | not read |

## 3. W at equal counts: Zeebra over the comparand, paired inside a job

| Row | Comparand | zeebra-f at 8 (pairs) | zeebra-f at 32 (pairs) | zeebra-z0 at 32 (pairs) | Fastest ÷ fastest, medians (zeebra-f at, comparand at) |
|---|---|---|---|---|---|
| `m31/mq-dense-20-s20` | grobx | 1.369 [1.365, 1.370] (3) | 0.590 [0.579, 0.618] (12) | 0.959 [0.939, 0.998] (12) | 0.59 (32, 32) |
| `m31/mq-dense-20-s20` | msolve | 0.674 [0.671, 0.678] (3) | 0.208 [0.205, 0.209] (3) | 0.338 [0.334, 0.339] (3) | 0.27 (32, 8) |
| `gf31/mq-dense-20-s20` | grobx | 1.475 [1.467, 1.481] (3) | 0.497 [0.485, 0.524] (12) | 1.850 [1.793, 1.931] (12) | 0.61 (32, 8) |
| `gf31/mq-dense-20-s20` | msolve | 0.587 [0.586, 0.593] (3) | 0.420 [0.414, 0.428] (3) | 1.566 [1.527, 1.584] (3) | 0.42 (32, 32) |
| `babybear/mq-full-14-s0` | grobx | 1.596 [1.578, 1.601] (3) | 0.201 [0.195, 0.212] (3) | 0.217 [0.205, 0.224] (3) | 0.63 (32, 8) |
| `goldilocks/mq-full-13-s0` | grobx | 0.403 [0.401, 0.406] (3) | 0.156 [0.155, 0.170] (3) | 0.158 [0.156, 0.171] (3) | 0.16 (32, 32) |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | grobx | 1.185 [1.184, 1.190] (3) | 0.118 [0.110, 0.119] (3) | 0.249 [0.235, 0.250] (3) | 0.60 (32, 8) |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | msolve | – | – | – | 0.09 (32, 32) |
| `babybear/bilinear-4x12-s1` | grobx | – | – | – | 0.11 (32, 8) |
| `babybear/bilinear-4x12-s1` | msolve | 1.117 [1.117, 1.119] (3) | 1.201 [1.101, 1.203] (3) | 1.611 [1.463, 1.615] (3) | 1.20 (32, 32) |
| `goldilocks/poseidon2-rf2-rp3-s0` | grobx | 0.662 (1) | 0.308 (1) | 0.303 (1) | 0.31 (32, 32) |
| `gf31/mq-dense-20-s1020` | grobx | – | 0.497 [0.437, 0.520] (9) | 1.846 [1.605, 1.869] (9) | 0.50 (32, 32) |

## 4. The final tree over Z0, paired by repetition

| Row | Workers | Pairs | Call: median [95% interval] | min–max | Peak: median ratio | Peak: largest attempt ÷ Z0's cell | Peak final, Z0 (GiB) |
|---|--:|--:|---|---|--:|--:|---|
| `babybear/bilinear-4x12-s1` | 1 | 1 | 0.989 | 0.989–0.989 | 1.000 | 1.000 | 0.94, 0.94 |
| `babybear/bilinear-4x12-s1` | 8 | 3 | 0.821 [0.820, 0.823] | 0.820–0.823 | 1.001 | 1.001 | 1.19, 1.19 |
| `babybear/bilinear-4x12-s1` | 16 | 3 | 0.768 [0.765, 0.778] | 0.765–0.778 | 1.000 | 1.002 | 1.24, 1.24 |
| `babybear/bilinear-4x12-s1` | 32 | 3 | 0.747 [0.744, 0.753] | 0.744–0.753 | 0.997 | 1.001 | 1.28, 1.28 |
| `babybear/mq-full-14-s0` | 1 | 1 | 1.005 | 1.005–1.005 | 1.000 | 1.000 | 10.11, 10.11 |
| `babybear/mq-full-14-s0` | 8 | 3 | 0.986 [0.982, 0.986] | 0.982–0.986 | 1.000 | 1.000 | 10.09, 10.09 |
| `babybear/mq-full-14-s0` | 16 | 3 | 0.965 [0.964, 0.969] | 0.964–0.969 | 1.000 | 1.000 | 10.09, 10.09 |
| `babybear/mq-full-14-s0` | 32 | 3 | 0.945 [0.930, 0.955] | 0.930–0.955 | 1.000 | 1.000 | 10.09, 10.09 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | 3 | 0.281 [0.280, 0.282] | 0.280–0.282 | 1.000 | 1.000 | 4.68, 4.68 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | 3 | 0.352 [0.351, 0.352] | 0.351–0.352 | 1.000 | 1.000 | 4.68, 4.68 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | 3 | 0.476 [0.467, 0.478] | 0.467–0.478 | 1.000 | 1.000 | 4.69, 4.69 |
| `gf31/mq-dense-20-s1020` | 32 | 9 | 0.273 [0.269, 0.278] | 0.269–0.280 | 1.031 | 1.032 | 0.88, 0.85 |
| `gf31/mq-dense-20-s20` | 8 | 12 | 0.224 [0.224, 0.225] | 0.224–0.226 | 1.026 | 1.117 | 0.71, 0.69 |
| `gf31/mq-dense-20-s20` | 16 | 3 | 0.251 [0.250, 0.252] | 0.250–0.252 | 1.030 | 1.030 | 0.87, 0.84 |
| `gf31/mq-dense-20-s20` | 32 | 12 | 0.270 [0.269, 0.271] | 0.268–0.274 | 1.008 | 1.031 | 0.88, 0.87 |
| `goldilocks/mq-full-13-s0` | 1 | 1 | 0.999 | 0.999–0.999 | 1.000 | 1.000 | 2.81, 2.80 |
| `goldilocks/mq-full-13-s0` | 8 | 3 | 0.995 [0.994, 0.996] | 0.994–0.996 | 1.000 | 1.000 | 2.79, 2.79 |
| `goldilocks/mq-full-13-s0` | 16 | 3 | 0.990 [0.990, 0.992] | 0.990–0.992 | 1.000 | 1.001 | 2.79, 2.79 |
| `goldilocks/mq-full-13-s0` | 32 | 3 | 0.995 [0.987, 0.997] | 0.987–0.997 | 1.000 | 1.000 | 2.80, 2.80 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 1 | 0.979 | 0.979–0.979 | 1.001 | 1.001 | 7.53, 7.54 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | 1 | 0.991 | 0.991–0.991 | 1.000 | 1.002 | 7.57, 7.57 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | 1 | 1.014 | 1.014–1.014 | 0.999 | 0.999 | 7.62, 7.63 |
| `m31/mq-dense-20-s20` | 1 | 1 | 0.997 | 0.997–0.997 | 1.000 | 1.000 | 1.09, 1.09 |
| `m31/mq-dense-20-s20` | 8 | 3 | 0.810 [0.809, 0.815] | 0.809–0.815 | 1.045 | 1.045 | 1.19, 1.14 |
| `m31/mq-dense-20-s20` | 16 | 3 | 0.712 [0.707, 0.712] | 0.707–0.712 | 1.001 | 1.022 | 1.22, 1.20 |
| `m31/mq-dense-20-s20` | 32 | 12 | 0.617 [0.613, 0.620] | 0.608–0.635 | 1.001 | 1.003 | 1.55, 1.55 |

## 5. The remainder at 32 workers (staged arms)

| Row | Arm | Kept | Call | Elimination | Remainder | Selection | Pairs | Criteria | Extraction | Update |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `gf31/mq-dense-20-s20` | zeebra-z0-stages | 3 | 19.83 | 13.36 | 6.18 | 0.29 | 0.54 | 5.28 | 0.06 | 0.01 |
| `gf31/mq-dense-20-s20` | zeebra-f-stages | 3 | 5.44 | 4.02 | 1.10 | 0.27 | 0.23 | 0.56 | 0.02 | 0.00 |
| `m31/mq-dense-20-s20` | zeebra-z0-stages | 3 | 12.96 | 6.49 | 6.18 | 0.28 | 0.53 | 5.29 | 0.06 | 0.01 |
| `m31/mq-dense-20-s20` | zeebra-f-stages | 3 | 7.93 | 6.52 | 1.12 | 0.28 | 0.22 | 0.55 | 0.06 | 0.00 |

| Row | Pairs | Remainder, final ÷ Z0: median [95% interval] | Call, staged, final ÷ Z0 |
|---|--:|---|---|
| `gf31/mq-dense-20-s20` | 3 | 0.179 [0.175, 0.183] | 0.274 [0.269, 0.276] |
| `m31/mq-dense-20-s20` | 3 | 0.181 [0.178, 0.182] | 0.614 [0.595, 0.616] |

## 6. Guards: M40's rows, final ÷ Z0

| Row | Workers | Pairs | Call: median [95% interval] | min–max | Peak: median ratio | Peak: largest attempt ÷ Z0's cell | Peak final, Z0 (GiB) |
|---|--:|--:|---|---|--:|--:|---|
| `babybear/eco-12` | 1 | 3 | 0.958 [0.955, 0.972] | 0.955–0.972 | 1.004 | 1.008 | 0.07, 0.07 |
| `babybear/eco-12` | 8 | 3 | 0.829 [0.822, 0.832] | 0.822–0.832 | 0.981 | 0.999 | 0.07, 0.07 |
| `babybear/eco-13` | 1 | 3 | 0.989 [0.983, 1.005] | 0.983–1.005 | 1.005 | 1.005 | 0.24, 0.24 |
| `babybear/eco-13` | 8 | 3 | 0.794 [0.793, 0.802] | 0.793–0.802 | 0.993 | 1.007 | 0.26, 0.26 |
| `babybear/eco-14` | 1 | 3 | 0.991 [0.987, 1.000] | 0.987–1.000 | 1.001 | 1.001 | 0.89, 0.89 |
| `babybear/eco-14` | 8 | 3 | 0.793 [0.783, 0.795] | 0.783–0.795 | 1.000 | 1.002 | 0.97, 0.97 |
| `babybear/gen-chandrasekhar-h-11` | 1 | 3 | 0.995 [0.977, 1.015] | 0.977–1.015 | 1.007 | 1.011 | 0.12, 0.12 |
| `babybear/gen-chandrasekhar-h-11` | 8 | 3 | 0.778 [0.777, 0.786] | 0.777–0.786 | 1.003 | 1.017 | 0.11, 0.11 |
| `babybear/gen-chandrasekhar-h-12` | 1 | 3 | 0.963 [0.952, 0.973] | 0.952–0.973 | 1.001 | 1.002 | 0.39, 0.39 |
| `babybear/gen-chandrasekhar-h-12` | 8 | 3 | 0.724 [0.721, 0.727] | 0.721–0.727 | 0.998 | 0.999 | 0.39, 0.39 |
| `babybear/gen-chandrasekhar-h-13` | 1 | 3 | 1.002 [1.000, 1.011] | 1.000–1.011 | 1.000 | 1.000 | 1.41, 1.41 |
| `babybear/gen-chandrasekhar-h-13` | 8 | 3 | 0.630 [0.612, 0.633] | 0.612–0.633 | 0.999 | 0.999 | 1.40, 1.40 |
| `babybear/gen-chandrasekhar-h-14` | 1 | 3 | 0.993 [0.973, 0.995] | 0.973–0.995 | 1.000 | 1.000 | 5.14, 5.15 |
| `babybear/gen-chandrasekhar-h-14` | 8 | 3 | 0.537 [0.532, 0.539] | 0.532–0.539 | 1.000 | 1.000 | 5.13, 5.13 |
| `babybear/katsura-12` | 1 | 3 | 0.964 [0.883, 0.968] | 0.883–0.968 | 1.004 | 1.010 | 0.20, 0.20 |
| `babybear/katsura-12` | 8 | 3 | 0.931 [0.927, 0.936] | 0.927–0.936 | 0.999 | 1.000 | 0.20, 0.20 |
| `babybear/katsura-13` | 1 | 3 | 0.993 [0.970, 1.001] | 0.970–1.001 | 1.000 | 1.000 | 0.81, 0.81 |
| `babybear/katsura-13` | 8 | 3 | 0.943 [0.935, 0.950] | 0.935–0.950 | 0.999 | 1.000 | 0.80, 0.80 |
| `babybear/mq-full-11-s0` | 1 | 3 | 0.991 [0.981, 0.998] | 0.981–0.998 | 1.003 | 1.003 | 0.17, 0.17 |
| `babybear/mq-full-11-s0` | 8 | 3 | 0.957 [0.951, 0.966] | 0.951–0.966 | 1.005 | 1.008 | 0.17, 0.17 |
| `babybear/mq-full-12-s0` | 1 | 3 | 0.994 [0.985, 1.000] | 0.985–1.000 | 1.001 | 1.002 | 0.63, 0.63 |
| `babybear/mq-full-12-s0` | 8 | 3 | 0.958 [0.946, 0.961] | 0.946–0.961 | 1.003 | 1.005 | 0.63, 0.63 |
| `babybear/noon-10` | 1 | 3 | 0.992 [0.973, 1.047] | 0.973–1.047 | 1.000 | 1.000 | 1.50, 1.50 |
| `babybear/noon-10` | 8 | 3 | 0.751 [0.750, 0.754] | 0.750–0.754 | 1.002 | 1.003 | 1.50, 1.50 |
| `babybear/noon-9` | 1 | 3 | 1.002 [0.993, 1.006] | 0.993–1.006 | 1.005 | 1.005 | 0.25, 0.25 |
| `babybear/noon-9` | 8 | 3 | 0.814 [0.812, 0.821] | 0.812–0.821 | 1.001 | 1.007 | 0.25, 0.25 |
| `w59/eco-12` | 1 | 3 | 1.004 [1.002, 1.009] | 1.002–1.009 | 1.002 | 1.008 | 0.07, 0.07 |
| `w59/eco-12` | 8 | 3 | 0.878 [0.875, 0.878] | 0.875–0.878 | 1.003 | 1.007 | 0.07, 0.07 |
| `w59/eco-13` | 1 | 3 | 1.000 [0.987, 1.001] | 0.987–1.001 | 0.998 | 1.005 | 0.27, 0.27 |
| `w59/eco-13` | 8 | 3 | 0.864 [0.862, 0.865] | 0.862–0.865 | 1.001 | 1.007 | 0.27, 0.27 |
| `w59/gen-chandrasekhar-h-11` | 1 | 3 | 0.994 [0.990, 0.997] | 0.990–0.997 | 1.003 | 1.007 | 0.13, 0.13 |
| `w59/gen-chandrasekhar-h-11` | 8 | 3 | 0.791 [0.782, 0.791] | 0.782–0.791 | 0.990 | 0.994 | 0.13, 0.13 |
| `w59/gen-chandrasekhar-h-12` | 1 | 3 | 1.003 [0.998, 1.010] | 0.998–1.010 | 1.003 | 1.003 | 0.44, 0.44 |
| `w59/gen-chandrasekhar-h-12` | 8 | 3 | 0.737 [0.731, 0.737] | 0.731–0.737 | 0.995 | 0.995 | 0.44, 0.44 |
| `w59/gen-chandrasekhar-h-13` | 1 | 3 | 0.998 [0.998, 1.000] | 0.998–1.000 | 1.001 | 1.001 | 1.64, 1.63 |
| `w59/gen-chandrasekhar-h-13` | 8 | 3 | 0.671 [0.665, 0.675] | 0.665–0.675 | 1.000 | 1.001 | 1.63, 1.63 |
| `w59/katsura-12` | 1 | 3 | 1.003 [0.996, 1.004] | 0.996–1.004 | 0.998 | 1.005 | 0.22, 0.22 |
| `w59/katsura-12` | 8 | 3 | 0.977 [0.976, 0.983] | 0.976–0.983 | 0.997 | 0.998 | 0.22, 0.22 |
| `w59/katsura-13` | 1 | 3 | 1.001 [0.998, 1.002] | 0.998–1.002 | 1.000 | 1.001 | 0.93, 0.93 |
| `w59/katsura-13` | 8 | 3 | 0.978 [0.977, 0.978] | 0.977–0.978 | 1.000 | 1.000 | 0.93, 0.93 |
| `w59/mq-full-11-s0` | 1 | 3 | 1.004 [1.002, 1.010] | 1.002–1.010 | 1.002 | 1.004 | 0.20, 0.20 |
| `w59/mq-full-11-s0` | 8 | 3 | 0.987 [0.984, 0.988] | 0.984–0.988 | 0.994 | 1.003 | 0.20, 0.20 |
| `w59/mq-full-12-s0` | 1 | 3 | 1.003 [0.999, 1.006] | 0.999–1.006 | 1.001 | 1.001 | 0.71, 0.71 |
| `w59/mq-full-12-s0` | 8 | 3 | 0.993 [0.992, 0.993] | 0.992–0.993 | 1.000 | 1.002 | 0.70, 0.70 |
| `w59/noon-10` | 1 | 3 | 0.993 [0.985, 0.996] | 0.985–0.996 | 1.000 | 1.000 | 1.72, 1.72 |
| `w59/noon-10` | 8 | 3 | 0.760 [0.756, 0.763] | 0.756–0.763 | 0.999 | 1.000 | 1.73, 1.73 |
| `w59/noon-9` | 1 | 3 | 1.005 [0.998, 1.012] | 0.998–1.012 | 1.003 | 1.003 | 0.30, 0.30 |
| `w59/noon-9` | 8 | 3 | 0.813 [0.808, 0.819] | 0.808–0.819 | 0.995 | 1.006 | 0.30, 0.30 |

- 1 worker: 24 rows, 0.958–1.005, median 0.995; over 1.02: none.
- 8 workers: 24 rows, 0.537–0.993, median 0.814; over 1.02: none.

## 7. L's memory cell: planted MQ-20 at GF(31), 8 workers

- zeebra-z0: 12 attempts, MiB: 709, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711; median 711
- zeebra-f: 12 attempts, MiB: 689, 691, 691, 692, 715, 716, 743, 743, 743, 769, 769, 794; median 729

## 8. Digests

33 rows returned a digest; 33 returned one digest from every arm, count and repetition (msolve reports none).

| Row | Digest | Arms |
|---|---|---|
| `babybear/bilinear-4x12-s1` | `4067d57a284ee676` | grobx-gb, zeebra-f, zeebra-z0 |
| `babybear/eco-12` | `64998158fb4a1e56` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/eco-13` | `8ea04ac671a38b82` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/eco-14` | `c4b03379bc5f00c6` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/gen-chandrasekhar-h-11` | `de9f5c35feb88611` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/gen-chandrasekhar-h-12` | `39150ededf89b581` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/gen-chandrasekhar-h-13` | `02920b5e4e67d9be` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/gen-chandrasekhar-h-14` | `7bbf8dd8f2ca4293` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/katsura-12` | `283ce416b70ee5e7` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/katsura-13` | `60c13a7ce668512b` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/mq-full-11-s0` | `fcd1867197c5470b` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/mq-full-12-s0` | `e97d55e73c407154` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/mq-full-14-s0` | `4df039215847c63d` | grobx-gb, zeebra-f, zeebra-z0 |
| `babybear/noon-10` | `763a5d2797a521f0` | zeebra-guard-f, zeebra-guard-z0 |
| `babybear/noon-9` | `07bbb904f45a83a0` | zeebra-guard-f, zeebra-guard-z0 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | `5920f1052b47a0d9` | grobx-gb, zeebra-f, zeebra-z0 |
| `gf31/mq-dense-20-s1020` | `ec3e8a59f2cbe553` | grobx-gb, zeebra-f, zeebra-z0 |
| `gf31/mq-dense-20-s20` | `ad533735dd05288c` | grobx-gb, zeebra-f, zeebra-f-stages, zeebra-z0, zeebra-z0-stages |
| `goldilocks/mq-full-13-s0` | `2dc00d9b829a6360` | grobx-gb, zeebra-f, zeebra-z0 |
| `goldilocks/poseidon2-rf2-rp3-s0` | `063b306bfd18288f` | grobx-gb, zeebra-f, zeebra-z0 |
| `goldilocks/pt-poseidon2-rf2-rp3-s0` | `5a19eea56abdf8cd` | zeebra-point-f |
| `m31/mq-dense-20-s20` | `0446f60142894f71` | grobx-gb, zeebra-f, zeebra-f-stages, zeebra-z0, zeebra-z0-stages |
| `w59/eco-12` | `b4b9df3bc7b5b581` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/eco-13` | `b839d54a4e409e94` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/gen-chandrasekhar-h-11` | `493feda84e9beb52` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/gen-chandrasekhar-h-12` | `e44d016a54ebf196` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/gen-chandrasekhar-h-13` | `abf806358947389a` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/katsura-12` | `bdc6785816a0de29` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/katsura-13` | `73ab7185615a98d0` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/mq-full-11-s0` | `d22d79fdeb356f50` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/mq-full-12-s0` | `03d84913cbc83604` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/noon-10` | `0106560c304eaf5d` | zeebra-guard-f, zeebra-guard-z0 |
| `w59/noon-9` | `3acc1f01a8c29200` | zeebra-guard-f, zeebra-guard-z0 |

