# M43 A: Z0 tables (#1908)

Written by `tables.py tables` from `records.jsonl.gz`; the note is [`docs/research/m43-a-z0.md`](../../docs/research/m43-a-z0.md). Zeebra `9b61b171`, `--release`; grobx 0.202.1 `0ac297af`, msolve 0.11.0. Dev mode on reserved CCDs 1–4, beside other sessions, unless a job says otherwise.

## 0. Jobs

| Job | Label | Mode | Attempts | Complete | Flagged | Child wall (min) | Load on the other CCDs |
|---|---|---|--:|--:|--:|--:|---|
| `b67448f651aa` | m43-a-planted | dev | 66 | 66 | 0 | 24.2 | 2–63 |
| `efa896603e08` | m43-a-dense | dev | 5 | 4 | 1 | 6.4 | 1–5 |
| `0edb1713f692` | m43-a-structured | dev | 48 | 48 | 0 | 39.3 | 0–46 |
| `5e83b0095b61` | m43-a-dense | dev | 57 | 48 | 0 | 50.1 | 0–1 |
| `d76fd1d91687` | m43-a-long-comparands | dev | 6 | 6 | 0 | 20.0 | 0–1 |
| `e1c8aa3a9789` | m43-a-w1 | dev | 8 | 8 | 0 | 32.9 | 0–1 |
| `5bc0aab1256c` | m43-a-conversion | dev | 2 | 2 | 0 | 11.7 | 0–0 |
| `1804c4a25f61` | m43-a-poseidon | dev | 9 | 8 | 0 | 38.5 | 0–0 |
| `ae92de1b3177` | m43-a-w1-comparands | dev | 10 | 10 | 0 | 39.2 | 0–1 |
| `f0a428a65178` | m43-a-air-1 | dev | 1 | 1 | 0 | 0.1 | 2–2 |
| `b7110f065937` | m43-a-air-z | dev | 4 | 4 | 0 | 0.8 | 0–2 |
| `4aaf26f976ae` | m43-a-air-g | dev | 4 | 0 | 0 | 0.4 | 0–2 |
| `8a34bb917fcf` | m43-a-guard-e31 | dev | 26 | 26 | 0 | 4.7 | 0–2 |
| `9a9191db763f` | m43-a-guard-e64 | dev | 22 | 22 | 0 | 2.7 | 0–2 |
| `a19058784d89` | m43-a-msolve-dense | dev | 2 | 2 | 0 | 19.7 | 0–1 |
| `ce1125e0e875` | m43-a-rung-below-q10 | dev | 9 | 9 | 0 | 1.6 | 0–1 |
| `462ed1b7c0c9` | m43-a-rung-q9 | dev | 2 | 2 | 0 | 34.5 | 0–1 |

Child wall in all: 5.45 hours.

## 1. Library call, seconds

Median of the clean completed attempts; a cell with none shows what its attempts did. Peak is the attempt cgroup's for Zeebra and the comparand's own process for a comparand, the largest over the row's cells.

| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB |
|---|---|--:|--:|--:|--:|--:|
| m31/mq-dense-20-s20 | zeebra | 121.4¹ | 25.0 | 16.6 | 13.1 | 1.5 |
| m31/mq-dense-20-s20 | grobx | 95.4¹ | 14.7 | 11.9 | 7.8 | 0.3 |
| m31/mq-dense-20-s20 | msolve | 136.6¹ | 29.8 | 20.7 | 38.0 | 0.6 |
| gf31/mq-dense-20-s20 | zeebra | 379.1¹ | 56.8 | 31.8 | 20.3 | 0.9 |
| gf31/mq-dense-20-s20 | grobx | 53.6¹ | 8.6 | 8.5 | 5.6 | 0.3 |
| gf31/mq-dense-20-s20 | msolve | 109.0¹ | 21.8 | 15.4 | 12.7 | 0.6 |
| babybear/mq-full-14-s0 | zeebra | 264.1¹ | 46.8 | 27.1 | 19.1 | 10.1 |
| babybear/mq-full-14-s0 | grobx | 171.8¹ | 28.7 | 19.1 | 93.8 | 6.3 |
| babybear/mq-full-14-s0 | msolve | – | – | 621.2¹ | 515.5¹ | 2.2 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | zeebra | 438.2¹ | 62.9 | 32.9 | 18.9 | 4.7 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | grobx | 73.5¹ | 15.0 | 12.0 | 76.8 | 3.4 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | msolve | 734.8¹ | 228.4¹ | 134.6¹ | 105.4¹ | 1.2 |
| babybear/bilinear-4x12-s1 | zeebra | 74.2¹ | 36.2 | 31.2 | 29.7 | 1.3 |
| babybear/bilinear-4x12-s1 | grobx | 464.9¹ | 202.5¹ | 200.1¹ | 256.2¹ | 0.5 |
| babybear/bilinear-4x12-s1 | msolve | 118.2¹ | 26.6 | 42.5 | 18.5 | 0.6 |
| goldilocks/mq-full-13-s0 | zeebra | 123.6¹ | 18.0 | 9.6 | 5.8 | 2.8 |
| goldilocks/mq-full-13-s0 | grobx | 244.2¹ | 44.0 | 29.4 | 37.1 | 2.1 |
| goldilocks/mq-full-13-s0 | msolve | – | refused (characteristic<2147483648) | refused (characteristic<2147483648) | refused (characteristic<2147483648) | – |
| goldilocks/poseidon2-rf2-rp3-s0 | zeebra | – | 306.4¹ | 171.7¹ | 112.7¹ | 7.6 |
| goldilocks/poseidon2-rf2-rp3-s0 | grobx | – | 457.3¹ | 314.1¹ | 368.1¹ | 3.2 |
| goldilocks/poseidon2-rf2-rp3-s0 | msolve | – | refused (characteristic<2147483648) | – | – | – |
| babybear/poseidon2-air-chain-1 | zeebra | – | – | 2.0 | 2.0¹ | 2.4 |
| babybear/poseidon2-air-chain-1 | grobx | – | error | error | – | – |
| babybear/poseidon2-air-chain-2 | zeebra | – | – | 12.0¹ | 12.8¹ | 8.8 |
| babybear/poseidon2-air-chain-2 | grobx | – | error | error | – | – |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | zeebra | – | 6.2¹ | 3.4¹ | 2.1¹ | 0.8 |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | grobx | – | 1.7¹ | 1.8¹ | 7.0¹ | 0.5 |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | msolve | – | 17.3¹ | 11.8¹ | 9.6¹ | 0.2 |
| gamba/gamba-minrank_d_3_p_2_q_9_r_2-15 | zeebra | – | – | 1005.8¹ | 568.6¹ | 52.2 |

## 2. S32: the 32-worker call over the 8-worker call

Paired by repetition inside one job where both cells have two or more, with the paired bootstrap's 95% interval and the pairs; `ᵐ` is median over median. 16 ÷ 8 is beside it.

| Row | Zeebra 32 ÷ 8 | grobx 32 ÷ 8 | msolve 32 ÷ 8 | Zeebra 16 ÷ 8 | grobx 16 ÷ 8 | msolve 16 ÷ 8 | Zeebra 8 ÷ 1 |
|---|---|---|---|--:|--:|--:|--:|
| m31/mq-dense-20-s20 | 0.52 [0.52, 0.54] (3) | 0.50 [0.50, 0.68] (3) | 1.27 [1.15, 1.30] (3) | 0.66 | 0.81 | 0.69 | 0.21 |
| gf31/mq-dense-20-s20 | 0.36 [0.35, 0.39] (3) | 0.65 [0.57, 0.70] (3) | 0.58 [0.57, 0.65] (3) | 0.56 | 0.99 | 0.71 | 0.15 |
| babybear/mq-full-14-s0 | 0.41 [0.40, 0.41] (3) | 3.27 [3.22, 3.27] (3) | – | 0.58 | 0.67 | – | 0.18 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 0.30 [0.30, 0.30] (3) | 5.13 [1.56, 5.15] (3) | 0.46ᵐ | 0.52 | 0.80 | 0.59 | 0.14 |
| babybear/bilinear-4x12-s1 | 0.82 [0.80, 0.83] (3) | 1.27ᵐ | 0.69 [0.69, 0.71] (3) | 0.86 | 0.99 | 1.60 | 0.49 |
| goldilocks/mq-full-13-s0 | 0.33 [0.32, 0.33] (3) | 0.85 [0.82, 0.85] (3) | – | 0.53 | 0.67 | – | 0.15 |
| goldilocks/poseidon2-rf2-rp3-s0 | 0.37ᵐ | 0.81ᵐ | – | 0.56 | 0.69 | – | – |
| babybear/poseidon2-air-chain-1 | – | – | – | – | – | – | – |
| babybear/poseidon2-air-chain-2 | – | – | – | – | – | – | – |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | 0.34ᵐ | 4.14ᵐ | 0.55ᵐ | 0.54 | 1.07 | 0.69 | – |
| gamba/gamba-minrank_d_3_p_2_q_9_r_2-15 | – | – | – | – | – | – | – |

## 3. W at equal counts: Zeebra ÷ comparand

Below 1 Zeebra is faster. Paired by repetition where both cells have two or more (interval and pairs in §3.1); otherwise median over median, `ᵐ`.

| Row | Comparand | 1 | 8 | 16 | 32 | Fastest ÷ fastest | Zeebra at | Comparand at |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| m31/mq-dense-20-s20 | grobx | 1.27ᵐ | 1.70 | 1.44 | 1.67 | 1.67 | 32 | 32 |
| m31/mq-dense-20-s20 | msolve | 0.89ᵐ | 0.84 | 0.81 | 0.35 | 0.63 | 32 | 16 |
| gf31/mq-dense-20-s20 | grobx | 7.08ᵐ | 6.57 | 3.70 | 3.57 | 3.60 | 32 | 32 |
| gf31/mq-dense-20-s20 | msolve | 3.48ᵐ | 2.59 | 2.06 | 1.58 | 1.59 | 32 | 32 |
| babybear/mq-full-14-s0 | grobx | 1.54ᵐ | 1.63 | 1.41 | 0.20 | 1.00 | 32 | 16 |
| babybear/mq-full-14-s0 | msolve | – | – | 0.04ᵐ | 0.04ᵐ | 0.04 | 32 | 32 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | grobx | 5.96ᵐ | 4.20 | 2.73 | 0.25 | 1.57 | 32 | 16 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | msolve | 0.60ᵐ | 0.28ᵐ | 0.24ᵐ | 0.18ᵐ | 0.18 | 32 | 32 |
| babybear/bilinear-4x12-s1 | grobx | 0.16ᵐ | 0.18ᵐ | 0.16ᵐ | 0.12ᵐ | 0.15 | 32 | 16 |
| babybear/bilinear-4x12-s1 | msolve | 0.63ᵐ | 1.37 | 0.74 | 1.59 | 1.60 | 32 | 32 |
| goldilocks/mq-full-13-s0 | grobx | 0.51ᵐ | 0.41 | 0.32 | 0.16 | 0.20 | 32 | 16 |
| goldilocks/poseidon2-rf2-rp3-s0 | grobx | – | 0.67ᵐ | 0.55ᵐ | 0.31ᵐ | 0.36 | 32 | 16 |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | grobx | – | 3.70ᵐ | 1.87ᵐ | 0.30ᵐ | 1.25 | 32 | 8 |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | msolve | – | 0.36ᵐ | 0.28ᵐ | 0.22ᵐ | 0.22 | 32 | 32 |

### 3.1 The paired cells

| Row | Comparand | Workers | Zeebra ÷ comparand, 95% interval | Pairs |
|---|---|--:|---|--:|
| m31/mq-dense-20-s20 | grobx | 8 | 1.704 [1.625, 1.706] | 3 |
| m31/mq-dense-20-s20 | grobx | 16 | 1.439 [1.066, 1.564] | 3 |
| m31/mq-dense-20-s20 | grobx | 32 | 1.672 [1.345, 1.801] | 3 |
| m31/mq-dense-20-s20 | msolve | 8 | 0.840 [0.779, 0.841] | 3 |
| m31/mq-dense-20-s20 | msolve | 16 | 0.809 [0.800, 0.821] | 3 |
| m31/mq-dense-20-s20 | msolve | 32 | 0.347 [0.346, 0.350] | 3 |
| gf31/mq-dense-20-s20 | grobx | 8 | 6.567 [6.495, 6.585] | 3 |
| gf31/mq-dense-20-s20 | grobx | 16 | 3.702 [3.529, 4.111] | 3 |
| gf31/mq-dense-20-s20 | grobx | 32 | 3.575 [3.379, 4.407] | 3 |
| gf31/mq-dense-20-s20 | msolve | 8 | 2.590 [2.589, 2.608] | 3 |
| gf31/mq-dense-20-s20 | msolve | 16 | 2.057 [1.880, 2.099] | 3 |
| gf31/mq-dense-20-s20 | msolve | 32 | 1.581 [1.526, 1.629] | 3 |
| babybear/mq-full-14-s0 | grobx | 8 | 1.632 [1.629, 1.646] | 4 |
| babybear/mq-full-14-s0 | grobx | 16 | 1.413 [0.593, 1.415] | 3 |
| babybear/mq-full-14-s0 | grobx | 32 | 0.204 [0.200, 0.207] | 3 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | grobx | 8 | 4.200 [4.191, 4.210] | 3 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | grobx | 16 | 2.733 [0.844, 2.920] | 3 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | grobx | 32 | 0.249 [0.246, 0.807] | 3 |
| babybear/bilinear-4x12-s1 | msolve | 8 | 1.368 [1.357, 1.447] | 3 |
| babybear/bilinear-4x12-s1 | msolve | 16 | 0.738 [0.719, 0.741] | 3 |
| babybear/bilinear-4x12-s1 | msolve | 32 | 1.589 [1.582, 1.743] | 3 |
| goldilocks/mq-full-13-s0 | grobx | 8 | 0.408 [0.407, 0.409] | 3 |
| goldilocks/mq-full-13-s0 | grobx | 16 | 0.325 [0.288, 0.340] | 3 |
| goldilocks/mq-full-13-s0 | grobx | 32 | 0.157 [0.156, 0.162] | 3 |

## 4. The remainder's split (`zeebra-gb-stages`), seconds

Medians of the staged arm. The remainder is the call less symbolic preprocessing, elimination and interreduction, and its six terms add up to it; setup and settle are the calling thread's part *inside* elimination. Share is the remainder over the staged call.

| Row | Workers | Call | Symbolic | Elimination | Interreduction | **Remainder** | Share | Selection | Pairs | Criteria | Extraction | Update | Other | Setup | Settle |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| m31/mq-dense-20-s20 | 1 | 122.0¹ | 1.6¹ | 114.3¹ | 0.0¹ | **6.13** | 5% | 0.28¹ | 0.50¹ | 5.28¹ | 0.06¹ | 0.01¹ | 0.01¹ | 0.53¹ | 0.31¹ |
| m31/mq-dense-20-s20 | 8 | 25.9 | 0.3 | 18.8 | 0.0 | **6.78** | 26% | 0.29 | 0.57 | 5.84 | 0.06 | 0.01 | 0.01 | 0.53 | 0.42 |
| m31/mq-dense-20-s20 | 32 | 13.7 | 0.2 | 6.7 | 0.0 | **6.80** | 50% | 0.30 | 0.57 | 5.85 | 0.06 | 0.01 | 0.02 | 0.54 | 0.40 |
| gf31/mq-dense-20-s20 | 1 | 377.4¹ | 1.6¹ | 369.6¹ | 0.0¹ | **6.08** | 2% | 0.28¹ | 0.50¹ | 5.25¹ | 0.03¹ | 0.01¹ | 0.01¹ | 0.11¹ | 0.25¹ |
| gf31/mq-dense-20-s20 | 8 | 57.2 | 0.3 | 50.2 | 0.0 | **6.63** | 12% | 0.31 | 0.56 | 5.69 | 0.07 | 0.01 | 0.01 | 0.12 | 0.28 |
| gf31/mq-dense-20-s20 | 32 | 20.5 | 0.3 | 13.6 | 0.0 | **6.60** | 32% | 0.30 | 0.58 | 5.64 | 0.06 | 0.01 | 0.01 | 0.12 | 0.28 |
| babybear/mq-full-14-s0 | 8 | 47.4 | 2.1 | 37.4 | 6.7 | **1.09** | 2% | 0.03 | 0.41 | 0.58 | 0.06 | 0.00 | 0.00 | 2.73 | 0.46 |
| babybear/mq-full-14-s0 | 32 | 19.4 | 1.8 | 14.5 | 2.1 | **1.09** | 6% | 0.03 | 0.41 | 0.58 | 0.06 | 0.00 | 0.00 | 2.36 | 0.47 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 63.2 | 2.0 | 56.5 | 4.0 | **0.84** | 1% | 0.04 | 0.23 | 0.27 | 0.27 | 0.00 | 0.02 | 0.12 | 0.00 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 19.1 | 1.6 | 15.4 | 1.2 | **0.86** | 5% | 0.04 | 0.23 | 0.28 | 0.30 | 0.00 | 0.01 | 0.13 | 0.00 |
| babybear/bilinear-4x12-s1 | 8 | 37.4 | 0.9 | 25.4 | 0.8 | **10.22** | 27% | 0.84 | 1.17 | 8.10 | 0.08 | 0.01 | 0.04 | 0.90 | 0.32 |
| babybear/bilinear-4x12-s1 | 32 | 30.5 | 1.0 | 18.9 | 0.3 | **10.38** | 34% | 0.85 | 1.19 | 8.21 | 0.08 | 0.01 | 0.03 | 0.74 | 0.33 |
| goldilocks/mq-full-13-s0 | 8 | 18.1 | 0.5 | 16.0 | 1.2 | **0.41** | 2% | 0.01 | 0.11 | 0.16 | 0.12 | 0.00 | 0.00 | 0.11 | 0.00 |
| goldilocks/mq-full-13-s0 | 32 | 6.0 | 0.6 | 4.6 | 0.4 | **0.39** | 7% | 0.01 | 0.11 | 0.16 | 0.10 | 0.00 | 0.00 | 0.11 | 0.00 |
| goldilocks/poseidon2-rf2-rp3-s0 | 8 | 308.4¹ | 9.4¹ | 280.2¹ | 7.4¹ | not the signature route (Shipping(SparseHighDegree)) | | | | | | | | | |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | 111.5¹ | 7.7¹ | 84.9¹ | 7.5¹ | not the signature route (Shipping(SparseHighDegree)) | | | | | | | | | |

### 4.1 What `--stages` costs

The staged call over the timing record's, paired by repetition.

| Row | 1 | 8 | 32 |
|---|---|---|---|
| m31/mq-dense-20-s20 | 1.005ᵐ | 1.033 [1.031, 1.034] (3) | 1.040 [1.031, 1.048] (3) |
| gf31/mq-dense-20-s20 | 0.995ᵐ | 1.009 [1.008, 1.013] (3) | 1.004 [0.969, 1.011] (3) |
| babybear/mq-full-14-s0 | – | 1.012 [1.005, 1.019] (4) | 1.017 [1.000, 1.057] (3) |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | – | 1.005 [1.005, 1.022] (3) | 1.001 [1.001, 1.029] (3) |
| babybear/bilinear-4x12-s1 | – | 1.031 [0.979, 1.033] (3) | 1.028 [0.946, 1.039] (3) |
| goldilocks/mq-full-13-s0 | – | 1.008 [1.007, 1.009] (3) | 1.033 [1.029, 1.035] (3) |
| goldilocks/poseidon2-rf2-rp3-s0 | – | 1.007ᵐ | 0.990ᵐ |

## 5. Z0's peak memory, GiB (the memory gate's denominator)

The attempt cgroup's peak of the timing record, the largest over a cell's clean attempts.

| Row | 1 | 8 | 16 | 32 | Route | Team at 32 |
|---|--:|--:|--:|--:|---|--:|
| m31/mq-dense-20-s20 | 1.1 | 1.1 | 1.2 | 1.5 | Signature | 32 |
| gf31/mq-dense-20-s20 | 0.6 | 0.7 | 0.8 | 0.9 | Signature | 32 |
| babybear/mq-full-14-s0 | 10.1 | 10.1 | 10.1 | 10.1 | Signature | 32 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 4.7 | 4.7 | 4.7 | 4.7 | Signature | 32 |
| babybear/bilinear-4x12-s1 | 0.9 | 1.2 | 1.2 | 1.3 | Signature | 32 |
| goldilocks/mq-full-13-s0 | 2.8 | 2.8 | 2.8 | 2.8 | Signature | 32 |
| goldilocks/poseidon2-rf2-rp3-s0 | – | 7.5 | 7.6 | 7.6 | Shipping(SparseHighDegree) | 32 |
| babybear/poseidon2-air-chain-1 | – | – | 2.4 | 2.4 | Shipping(SparseCubic) | 32 |
| babybear/poseidon2-air-chain-2 | – | – | 8.8 | 8.8 | Shipping(SparseCubic) | 32 |
| gamba/gamba-minrank_d_2_p_2_q_10_r_2-15 | – | 0.8 | 0.8 | 0.8 | Signature | 32 |
| gamba/gamba-minrank_d_3_p_2_q_9_r_2-15 | – | – | 52.2 | 52.2 | Signature | 32 |

## 6. The point task at D = 16,807 (`zeebra-point`), seconds

| Row | Workers | Outcome | Call | Basis | Operators | Sequence | Dependence | Extraction | Check | Peak GiB |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|
| goldilocks/pt-poseidon2-rf2-rp3-s0 | 16 | complete | 377.6 | 170.2 | 1.8 | 131.6 | 71.1 | 2.6 | 0.0 | 7.6 |
| goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | complete | 325.7 | 111.1 | 1.8 | 135.7 | 74.1 | 2.6 | 0.0 | 7.6 |

## 7. M40's guard rows at Z0 (`zeebra-guard`), seconds

| Row | 1 | 8 | Peak GiB |
|---|--:|--:|--:|
| babybear/eco-12 | 0.627¹ | 0.409¹ | 0.1 |
| babybear/eco-13 | 3.517¹ | 2.001¹ | 0.3 |
| babybear/eco-14 | 24.028¹ | 11.902¹ | 1.0 |
| babybear/gen-chandrasekhar-h-11 | 0.544¹ | 0.347¹ | 0.1 |
| babybear/gen-chandrasekhar-h-12 | 2.240¹ | 1.440¹ | 0.4 |
| babybear/gen-chandrasekhar-h-13 | 10.908¹ | 6.692¹ | 1.4 |
| babybear/gen-chandrasekhar-h-14 | 54.956¹ | 34.458¹ | 5.1 |
| babybear/katsura-12 | 0.949¹ | 0.374¹ | 0.2 |
| babybear/katsura-13 | 5.568¹ | 1.691¹ | 0.8 |
| babybear/mq-full-11-s0 | 0.910¹ | 0.239¹ | 0.2 |
| babybear/mq-full-12-s0 | 6.254¹ | 1.261¹ | 0.6 |
| babybear/noon-9 | 0.841¹ | 0.664¹ | 0.2 |
| babybear/noon-10 | 6.118¹ | 4.390¹ | 1.5 |
| w59/eco-12 | 1.258¹ | 0.515¹ | 0.1 |
| w59/eco-13 | 8.385¹ | 2.993¹ | 0.3 |
| w59/gen-chandrasekhar-h-11 | 0.781¹ | 0.364¹ | 0.1 |
| w59/gen-chandrasekhar-h-12 | 3.697¹ | 1.498¹ | 0.4 |
| w59/gen-chandrasekhar-h-13 | 19.576¹ | 7.319¹ | 1.6 |
| w59/katsura-12 | 2.445¹ | 0.545¹ | 0.2 |
| w59/katsura-13 | 18.689¹ | 3.183¹ | 0.9 |
| w59/mq-full-11-s0 | 2.782¹ | 0.464¹ | 0.2 |
| w59/mq-full-12-s0 | 18.991¹ | 2.820¹ | 0.7 |
| w59/noon-9 | 0.888¹ | 0.679¹ | 0.3 |
| w59/noon-10 | 6.399¹ | 4.603¹ | 1.7 |

## 8. Basis digests

36 rows have a digest; 36 have one digest from every arm that reports one (Zeebra and grobx; msolve reports none).

