# M43 R: tables of the bench-host regret read (#1878)

Written by `regret.py` from `records.jsonl.gz`; the note is [`docs/research/m43-r-adoption.md`](../../docs/research/m43-r-adoption.md). Zeebra `0fa5007c`, `--release`. Call seconds.

## 0. Jobs

| Job | Label | Mode | CPUs | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |
|---|---|---|---|--:|--:|--:|--:|---|
| `e743c556feef` | m43-adoption-r-cubic-w1 | publication | 8-39 | 96 | 96 | 1 | 21.8 | 0–2 |
| `2ba0aba08bdf` | m43-adoption-r-cubic-mw | dev | 8-39 | 252 | 252 | 0 | 9.6 | 0–64 |
| `01b478580252` | m43-adoption-r-cubic-sig-mw | dev | 8-39 | 24 | 24 | 0 | 4.9 | 0–1 |
| `27450abf89c4` | m43-adoption-r-air | dev | 8-39 | 72 | 72 | 0 | 12.9 | 0–2 |
| `efa0644ea8c8` | m43-adoption-r-air-sig | dev | 8-39 | 4 | 0 | 0 | 3.7 | 0–0 |
| `8b1fa92b018e` | m43-adoption-r-ks | dev | 8-39 | 312 | 312 | 0 | 7.9 | 0–2 |
| `fc0d3f22c080` | m43-adoption-r-small | dev | 8-39 | 480 | 480 | 0 | 0.2 | 0–2 |
| `6921ed095309` | m43-adoption-r-ks-slow | dev | 8-39 | 166 | 156 | 0 | 8.5 | 0–2 |
| `4cb8179ac2fb` | m43-adoption-r-panel-mw | dev | 8-39 | 85 | 85 | 0 | 38.8 | 0–1 |
| `484ee55c7f8b` | m43-adoption-r-poseidon-w32 | dev | 8-39 | 2 | 2 | 0 | 4.2 | 0–0 |
| `8fa3f7594307` | m43-adoption-r-guards-w1 | publication | 8-39 | 144 | 144 | 0 | 27.4 | 0–1 |
| `3a9224b3aa50` | m43-adoption-r-guard-reread | publication | 8-39 | 24 | 24 | 0 | 6.7 | 0–1 |

Child wall in all: 2.45 hours.

## 1. Cells

| Row | Workers | Arm | Kept / run | Call (s) | Peak GiB | Route | Not complete | Digest |
|---|--:|---|--:|--:|--:|---|---|---|
| `babybear/bilinear-4x12-s1` | 8 | rules | 2 / 2 | 29.59 | 1.19 | Signature | – | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 8 | sig | 2 / 2 | 29.73 | 1.19 | Forced | – | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | rules | 2 / 2 | 23.56 | 1.24 | Signature | – | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | sig | 2 / 2 | 23.68 | 1.24 | Forced | – | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 32 | rules | 2 / 2 | 21.72 | 1.28 | Signature | – | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 32 | sig | 2 / 2 | 21.74 | 1.28 | Forced | – | 4067d57a284e |
| `babybear/eco-12` | 1 | default | 3 / 3 | 0.6255 | 0.07 | Signature | – | 64998158fb4a |
| `babybear/eco-12` | 1 | rules | 3 / 3 | 0.6228 | 0.07 | Signature | – | 64998158fb4a |
| `babybear/eco-13` | 1 | default | 3 / 3 | 3.42 | 0.24 | Signature | – | 8ea04ac671a3 |
| `babybear/eco-13` | 1 | rules | 3 / 3 | 3.43 | 0.24 | Signature | – | 8ea04ac671a3 |
| `babybear/eco-14` | 1 | default | 3 / 3 | 23.89 | 0.89 | Signature | – | c4b03379bc5f |
| `babybear/eco-14` | 1 | rules | 3 / 3 | 23.96 | 0.89 | Signature | – | c4b03379bc5f |
| `babybear/gen-chandrasekhar-h-11` | 1 | default | 3 / 3 | 0.5382 | 0.12 | Signature | – | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-11` | 1 | rules | 3 / 3 | 0.5395 | 0.12 | Signature | – | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-12` | 1 | default | 3 / 3 | 2.21 | 0.40 | Signature | – | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-12` | 1 | rules | 3 / 3 | 2.21 | 0.40 | Signature | – | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-13` | 1 | default | 15 / 15 | 10.84 | 1.41 | Signature | – | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-13` | 1 | rules | 15 / 15 | 10.81 | 1.41 | Signature | – | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-14` | 1 | default | 3 / 3 | 54.65 | 5.15 | Signature | – | 7bbf8dd8f2ca |
| `babybear/gen-chandrasekhar-h-14` | 1 | rules | 3 / 3 | 55.15 | 5.15 | Signature | – | 7bbf8dd8f2ca |
| `babybear/katsura-12` | 1 | default | 3 / 3 | 0.9241 | 0.21 | Signature | – | 283ce416b70e |
| `babybear/katsura-12` | 1 | rules | 3 / 3 | 0.9246 | 0.21 | Signature | – | 283ce416b70e |
| `babybear/katsura-13` | 1 | default | 3 / 3 | 5.51 | 0.81 | Signature | – | 60c13a7ce668 |
| `babybear/katsura-13` | 1 | rules | 3 / 3 | 5.48 | 0.81 | Signature | – | 60c13a7ce668 |
| `babybear/mq-full-11-s0` | 1 | default | 3 / 3 | 0.9184 | 0.17 | Signature | – | fcd1867197c5 |
| `babybear/mq-full-11-s0` | 1 | rules | 3 / 3 | 0.9189 | 0.17 | Signature | – | fcd1867197c5 |
| `babybear/mq-full-12-s0` | 1 | default | 3 / 3 | 6.25 | 0.63 | Signature | – | e97d55e73c40 |
| `babybear/mq-full-12-s0` | 1 | rules | 3 / 3 | 6.27 | 0.63 | Signature | – | e97d55e73c40 |
| `babybear/mq-full-14-s0` | 8 | rules | 3 / 3 | 45.99 | 10.09 | Signature | – | 4df039215847 |
| `babybear/mq-full-14-s0` | 8 | sig | 2 / 2 | 46.11 | 10.09 | Forced | – | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | rules | 2 / 2 | 26.22 | 10.09 | Signature | – | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | sig | 2 / 2 | 26.85 | 10.09 | Forced | – | 4df039215847 |
| `babybear/mq-full-14-s0` | 32 | rules | 2 / 2 | 18.22 | 10.09 | Signature | – | 4df039215847 |
| `babybear/mq-full-14-s0` | 32 | sig | 2 / 2 | 18.36 | 10.09 | Forced | – | 4df039215847 |
| `babybear/noon-10` | 1 | default | 3 / 3 | 6.09 | 1.50 | Signature | – | 763a5d2797a5 |
| `babybear/noon-10` | 1 | rules | 3 / 3 | 6.08 | 1.50 | Signature | – | 763a5d2797a5 |
| `babybear/noon-9` | 1 | default | 3 / 3 | 0.8359 | 0.25 | Signature | – | 07bbb904f45a |
| `babybear/noon-9` | 1 | rules | 3 / 3 | 0.8396 | 0.25 | Signature | – | 07bbb904f45a |
| `babybear/poseidon2-air-chain-1` | 1 | default | 3 / 3 | 1.81 | 2.34 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 1 | f4 | 3 / 3 | 1.77 | 2.34 | – | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 1 | linear | 3 / 3 | 1.81 | 2.34 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 1 | sig | 0 / 1 | – | – | – | 1 stopped | – |
| `babybear/poseidon2-air-chain-1` | 8 | default | 3 / 3 | 1.82 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 8 | f4 | 3 / 3 | 1.79 | 2.35 | – | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 8 | linear | 3 / 3 | 1.83 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 16 | default | 3 / 3 | 1.82 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 16 | f4 | 3 / 3 | 1.78 | 2.35 | – | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 16 | linear | 3 / 3 | 1.82 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 32 | default | 3 / 3 | 1.81 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 32 | f4 | 3 / 3 | 1.77 | 2.35 | – | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 32 | linear | 3 / 3 | 1.81 | 2.35 | Shipping(SparseCubic) | – | 4e12d9b7aafd |
| `babybear/poseidon2-air-chain-1` | 32 | sig | 0 / 1 | – | – | – | 1 stopped | – |
| `babybear/poseidon2-air-chain-2` | 1 | default | 3 / 3 | 9.05 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 1 | f4 | 3 / 3 | 8.91 | 8.75 | – | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 1 | linear | 3 / 3 | 9.09 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 1 | sig | 0 / 1 | – | – | – | 1 stopped | – |
| `babybear/poseidon2-air-chain-2` | 8 | default | 3 / 3 | 8.90 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 8 | f4 | 3 / 3 | 8.83 | 8.75 | – | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 8 | linear | 3 / 3 | 8.90 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 16 | default | 3 / 3 | 8.91 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 16 | f4 | 3 / 3 | 8.81 | 8.75 | – | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 16 | linear | 3 / 3 | 8.96 | 8.75 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 32 | default | 3 / 3 | 8.91 | 8.76 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 32 | f4 | 3 / 3 | 8.80 | 8.76 | – | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 32 | linear | 3 / 3 | 8.91 | 8.76 | Shipping(SparseCubic) | – | fb8d35abb195 |
| `babybear/poseidon2-air-chain-2` | 32 | sig | 0 / 1 | – | – | – | 1 stopped | – |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | rules | 2 / 2 | 18.18 | 4.68 | Signature | – | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | sig | 2 / 2 | 18.35 | 4.68 | Forced | – | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | rules | 2 / 2 | 11.90 | 4.68 | Signature | – | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | sig | 2 / 2 | 12.07 | 4.68 | Forced | – | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | rules | 2 / 2 | 9.32 | 4.69 | Signature | – | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | sig | 2 / 2 | 9.59 | 4.69 | Forced | – | 5920f1052b47 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | bilinear | 15 / 15 | 0.0226 | 0.02 | Signature | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | default | 15 / 15 | 0.0220 | 0.02 | Signature | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | f4 | 15 / 15 | 0.0405 | 0.02 | – | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | sig | 15 / 15 | 0.0220 | 0.02 | Forced | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | bilinear | 15 / 15 | 0.0230 | 0.02 | Signature | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | default | 15 / 15 | 0.0228 | 0.02 | Signature | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | f4 | 15 / 15 | 0.0182 | 0.02 | – | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | sig | 15 / 15 | 0.0228 | 0.02 | Forced | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | bilinear | 15 / 15 | 0.0192 | 0.02 | Shipping(WorkerCrossover) | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | default | 15 / 15 | 0.0197 | 0.02 | Shipping(WorkerCrossover) | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | f4 | 15 / 15 | 0.0194 | 0.02 | – | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | sig | 15 / 15 | 0.0311 | 0.02 | Forced | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | bilinear | 15 / 15 | 0.0183 | 0.02 | Shipping(WorkerCrossover) | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | default | 15 / 15 | 0.0180 | 0.02 | Shipping(WorkerCrossover) | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | f4 | 15 / 15 | 0.0180 | 0.02 | – | – | c44fc0d320b0 |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | sig | 15 / 15 | 0.0466 | 0.02 | Forced | – | c44fc0d320b0 |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | bilinear | 4 / 4 | 0.0078 | 0.01 | Shipping(Bilinear) | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | default | 1 / 1 | 0.0521 | 0.01 | Signature | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | f4 | 4 / 4 | 0.0078 | 0.01 | – | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | sig | 1 / 1 | 0.0525 | 0.02 | Forced | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | bilinear | 4 / 4 | 0.0080 | 0.01 | Shipping(Bilinear) | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | default | 1 / 1 | 0.0422 | 0.02 | Signature | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | f4 | 4 / 4 | 0.0080 | 0.01 | – | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | sig | 1 / 1 | 0.0417 | 0.02 | Forced | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | bilinear | 4 / 4 | 0.0080 | 0.01 | Shipping(Bilinear) | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | default | 1 / 1 | 0.0511 | 0.02 | Signature | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | f4 | 4 / 4 | 0.0080 | 0.01 | – | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | sig | 1 / 1 | 0.0516 | 0.02 | Forced | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | bilinear | 4 / 4 | 0.0080 | 0.01 | Shipping(Bilinear) | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | default | 1 / 1 | 0.0745 | 0.02 | Signature | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | f4 | 4 / 4 | 0.0080 | 0.01 | – | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | sig | 1 / 1 | 0.0722 | 0.01 | Forced | – | 6792a859bc9e |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | bilinear | 4 / 4 | 0.0219 | 0.02 | Shipping(Bilinear) | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | default | 1 / 1 | 0.2315 | 0.03 | Signature | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | f4 | 4 / 4 | 0.0217 | 0.02 | – | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | sig | 1 / 1 | 0.2373 | 0.03 | Forced | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | bilinear | 4 / 4 | 0.0200 | 0.02 | Shipping(Bilinear) | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | default | 1 / 1 | 0.1574 | 0.03 | Signature | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | f4 | 4 / 4 | 0.0200 | 0.02 | – | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | sig | 1 / 1 | 0.1569 | 0.03 | Forced | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | bilinear | 4 / 4 | 0.0208 | 0.02 | Shipping(Bilinear) | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | default | 1 / 1 | 0.1788 | 0.03 | Signature | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | f4 | 4 / 4 | 0.0212 | 0.02 | – | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | sig | 1 / 1 | 0.1777 | 0.03 | Forced | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | bilinear | 4 / 4 | 0.0215 | 0.02 | Shipping(Bilinear) | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | default | 1 / 1 | 0.2197 | 0.03 | Signature | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | f4 | 4 / 4 | 0.0212 | 0.02 | – | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | sig | 1 / 1 | 0.2164 | 0.03 | Forced | – | a3dfc8597e30 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | bilinear | 4 / 4 | 0.0219 | 0.02 | Shipping(Bilinear) | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | default | 1 / 1 | 0.2108 | 0.03 | Signature | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | f4 | 4 / 4 | 0.0218 | 0.02 | – | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | sig | 1 / 1 | 0.2057 | 0.03 | Forced | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | bilinear | 4 / 4 | 0.0215 | 0.02 | Shipping(Bilinear) | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | default | 1 / 1 | 0.1346 | 0.03 | Signature | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | f4 | 4 / 4 | 0.0214 | 0.02 | – | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | sig | 1 / 1 | 0.1339 | 0.03 | Forced | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | bilinear | 4 / 4 | 0.0222 | 0.01 | Shipping(Bilinear) | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | default | 1 / 1 | 0.1536 | 0.03 | Signature | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | f4 | 4 / 4 | 0.0223 | 0.02 | – | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | sig | 1 / 1 | 0.1562 | 0.03 | Forced | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | bilinear | 4 / 4 | 0.0222 | 0.02 | Shipping(Bilinear) | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | default | 1 / 1 | 0.1961 | 0.03 | Signature | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | f4 | 4 / 4 | 0.0222 | 0.02 | – | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | sig | 1 / 1 | 0.1924 | 0.03 | Forced | – | 6e16aaf73e5d |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | bilinear | 4 / 4 | 0.0912 | 0.02 | Shipping(Bilinear) | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | default | 1 / 1 | 1.44 | 0.05 | Signature | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | f4 | 4 / 4 | 0.0928 | 0.02 | – | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | sig | 1 / 1 | 1.45 | 0.05 | Forced | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | bilinear | 4 / 4 | 0.0656 | 0.02 | Shipping(Bilinear) | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | default | 1 / 1 | 0.6928 | 0.06 | Signature | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | f4 | 4 / 4 | 0.0661 | 0.02 | – | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | sig | 1 / 1 | 0.6883 | 0.06 | Forced | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | bilinear | 4 / 4 | 0.0673 | 0.02 | Shipping(Bilinear) | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | default | 1 / 1 | 0.6442 | 0.06 | Signature | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | f4 | 4 / 4 | 0.0677 | 0.02 | – | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | sig | 1 / 1 | 0.6348 | 0.06 | Forced | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | bilinear | 4 / 4 | 0.0725 | 0.02 | Shipping(Bilinear) | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | default | 1 / 1 | 0.6940 | 0.06 | Signature | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | f4 | 4 / 4 | 0.0717 | 0.02 | – | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | sig | 1 / 1 | 0.6961 | 0.06 | Forced | – | 81278e6bdfc3 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | bilinear | 4 / 4 | 0.0631 | 0.02 | Shipping(Bilinear) | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | default | 1 / 1 | 0.6335 | 0.04 | Signature | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | f4 | 4 / 4 | 0.0628 | 0.02 | – | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | sig | 1 / 1 | 0.6376 | 0.04 | Forced | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | bilinear | 4 / 4 | 0.0397 | 0.02 | Shipping(Bilinear) | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | default | 1 / 1 | 0.3697 | 0.05 | Signature | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | f4 | 4 / 4 | 0.0399 | 0.02 | – | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | sig | 1 / 1 | 0.3706 | 0.05 | Forced | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | bilinear | 4 / 4 | 0.0394 | 0.02 | Shipping(Bilinear) | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | default | 1 / 1 | 0.3743 | 0.05 | Signature | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | f4 | 4 / 4 | 0.0399 | 0.02 | – | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | sig | 1 / 1 | 0.3754 | 0.05 | Forced | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | bilinear | 4 / 4 | 0.0402 | 0.02 | Shipping(Bilinear) | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | default | 1 / 1 | 0.4092 | 0.04 | Signature | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | f4 | 4 / 4 | 0.0401 | 0.02 | – | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | sig | 1 / 1 | 0.4109 | 0.05 | Forced | – | c12d7d576812 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | bilinear | 4 / 4 | 12.02 | 0.12 | Shipping(Bilinear) | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | f4 | 4 / 4 | 12.02 | 0.12 | – | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | bilinear | 4 / 4 | 2.82 | 0.14 | Shipping(Bilinear) | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | f4 | 4 / 4 | 2.82 | 0.14 | – | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 16 | bilinear | 4 / 4 | 2.05 | 0.14 | Shipping(Bilinear) | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 16 | f4 | 4 / 4 | 2.07 | 0.14 | – | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | bilinear | 4 / 4 | 1.72 | 0.13 | Shipping(Bilinear) | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | f4 | 4 / 4 | 1.72 | 0.13 | – | – | 1afb113d8c71 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | bilinear | 4 / 4 | 0.1124 | 0.02 | Shipping(Bilinear) | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | f4 | 4 / 4 | 0.1131 | 0.02 | – | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | sig-bound | 1 / 1 | 1.14 | 0.06 | Forced | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | bilinear | 4 / 4 | 0.0629 | 0.02 | Shipping(Bilinear) | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | f4 | 4 / 4 | 0.0638 | 0.02 | – | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 16 | bilinear | 4 / 4 | 0.0616 | 0.02 | Shipping(Bilinear) | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 16 | f4 | 4 / 4 | 0.0613 | 0.02 | – | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | bilinear | 4 / 4 | 0.0603 | 0.02 | Shipping(Bilinear) | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | f4 | 4 / 4 | 0.0607 | 0.02 | – | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | sig-bound | 1 / 1 | 0.5571 | 0.06 | Forced | – | 30e614f353ab |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | bilinear | 4 / 4 | 1.33 | 0.11 | Shipping(Bilinear) | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | f4 | 4 / 4 | 1.33 | 0.11 | – | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | bilinear | 4 / 4 | 0.7500 | 0.12 | Shipping(Bilinear) | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | f4 | 4 / 4 | 0.7522 | 0.12 | – | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 16 | bilinear | 4 / 4 | 0.7035 | 0.12 | Shipping(Bilinear) | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 16 | f4 | 4 / 4 | 0.7013 | 0.12 | – | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | bilinear | 4 / 4 | 0.6890 | 0.11 | Shipping(Bilinear) | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | f4 | 4 / 4 | 0.6904 | 0.11 | – | – | 4949448f858c |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | bilinear | 4 / 4 | 0.2527 | 0.05 | Shipping(Bilinear) | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | f4 | 4 / 4 | 0.2517 | 0.05 | – | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | sig-bound | 1 / 1 | 17.03 | 0.34 | Forced | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | bilinear | 4 / 4 | 0.1657 | 0.05 | Shipping(Bilinear) | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | f4 | 4 / 4 | 0.1665 | 0.05 | – | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 16 | bilinear | 4 / 4 | 0.1646 | 0.05 | Shipping(Bilinear) | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 16 | f4 | 4 / 4 | 0.1679 | 0.05 | – | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | bilinear | 4 / 4 | 0.1645 | 0.05 | Shipping(Bilinear) | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | f4 | 4 / 4 | 0.1668 | 0.05 | – | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | sig-bound | 1 / 1 | 4.93 | 0.38 | Forced | – | 798e97944618 |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | bilinear | 3 / 4 | 24.70 | 0.27 | Shipping(Bilinear) | 1 stopped | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | f4 | 3 / 4 | 24.63 | 0.27 | – | 1 stopped | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | bilinear | 4 / 4 | 8.33 | 0.31 | Shipping(Bilinear) | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | f4 | 4 / 4 | 8.31 | 0.31 | – | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 16 | bilinear | 4 / 4 | 7.02 | 0.30 | Shipping(Bilinear) | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 16 | f4 | 4 / 4 | 7.03 | 0.30 | – | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | bilinear | 4 / 4 | 6.39 | 0.30 | Shipping(Bilinear) | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | f4 | 4 / 4 | 6.42 | 0.30 | – | – | 9c74c0c628df |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `gf31/mq-dense-20-s20` | 8 | rules | 3 / 3 | 12.57 | 0.73 | Signature | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | sig | 3 / 3 | 12.54 | 0.72 | Forced | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | rules | 3 / 3 | 7.82 | 0.87 | Signature | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | sig | 3 / 3 | 7.78 | 0.87 | Forced | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | rules | 3 / 3 | 5.35 | 0.90 | Signature | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | sig | 3 / 3 | 5.33 | 0.90 | Forced | – | ad533735dd05 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | bilinear | 4 / 4 | 0.0652 | 0.02 | Shipping(Bilinear) | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | f4 | 4 / 4 | 0.0658 | 0.02 | – | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | sig-bound | 1 / 1 | 0.6773 | 0.05 | Forced | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | bilinear | 4 / 4 | 0.0398 | 0.02 | Shipping(Bilinear) | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | f4 | 4 / 4 | 0.0395 | 0.02 | – | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 16 | bilinear | 4 / 4 | 0.0393 | 0.02 | Shipping(Bilinear) | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 16 | f4 | 4 / 4 | 0.0397 | 0.02 | – | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | bilinear | 4 / 4 | 0.0391 | 0.02 | Shipping(Bilinear) | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | f4 | 4 / 4 | 0.0394 | 0.02 | – | – | d99529a881f0 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | sig-bound | 1 / 1 | 0.4258 | 0.04 | Forced | – | d99529a881f0 |
| `goldilocks/mq-full-13-s0` | 8 | rules | 2 / 2 | 17.87 | 2.79 | Signature | – | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 8 | sig | 2 / 2 | 17.88 | 2.79 | Forced | – | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | rules | 2 / 2 | 9.46 | 2.79 | Signature | – | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | sig | 2 / 2 | 9.47 | 2.79 | Forced | – | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 32 | rules | 2 / 2 | 5.74 | 2.80 | Signature | – | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 32 | sig | 2 / 2 | 5.80 | 2.80 | Forced | – | 2dc00d9b829a |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | f4 | 1 / 1 | 111.71 | 7.62 | – | – | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | rules | 1 / 1 | 111.44 | 7.61 | Shipping(SparseHighDegree) | – | 063b306bfd18 |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | default | 3 / 3 | 0.0139 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | f4 | 3 / 3 | 0.0139 | 0.02 | – | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | linear | 3 / 3 | 0.0068 | 0.01 | Signature | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | sig | 3 / 3 | 0.0067 | 0.01 | Forced | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | default | 3 / 3 | 0.0111 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | f4 | 3 / 3 | 0.0111 | 0.02 | – | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | linear | 3 / 3 | 0.0112 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | sig | 3 / 3 | 0.0090 | 0.01 | Forced | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | default | 3 / 3 | 0.0115 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | f4 | 3 / 3 | 0.0115 | 0.02 | – | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | linear | 3 / 3 | 0.0115 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | sig | 3 / 3 | 0.0131 | 0.02 | Forced | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | default | 3 / 3 | 0.0121 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | f4 | 3 / 3 | 0.0115 | 0.02 | – | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | linear | 3 / 3 | 0.0115 | 0.02 | Shipping(SparseCubic) | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | sig | 3 / 3 | 0.0195 | 0.01 | Forced | – | dbf3a42c0317 |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | default | 3 / 3 | 1.68 | 0.06 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | f4 | 3 / 3 | 1.66 | 0.07 | – | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | linear | 3 / 3 | 0.8592 | 0.10 | Signature | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | sig | 3 / 3 | 0.8600 | 0.10 | Forced | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | default | 3 / 3 | 0.3748 | 0.07 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | f4 | 3 / 3 | 0.3765 | 0.07 | – | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | linear | 3 / 3 | 0.3764 | 0.07 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | sig | 3 / 3 | 0.9102 | 0.09 | Forced | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | default | 3 / 3 | 0.3139 | 0.07 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | f4 | 3 / 3 | 0.3156 | 0.07 | – | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | linear | 3 / 3 | 0.3170 | 0.07 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | sig | 3 / 3 | 0.9008 | 0.10 | Forced | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | default | 3 / 3 | 0.3142 | 0.06 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | f4 | 3 / 3 | 0.3131 | 0.06 | – | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | linear | 3 / 3 | 0.3173 | 0.06 | Shipping(SparseCubic) | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | sig | 3 / 3 | 0.9535 | 0.11 | Forced | – | 56f3cbeafcd1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | default | 3 / 3 | 1.66 | 0.07 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | f4 | 3 / 3 | 1.67 | 0.07 | – | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | linear | 3 / 3 | 0.8756 | 0.10 | Signature | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | sig | 3 / 3 | 0.8569 | 0.10 | Forced | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | default | 3 / 3 | 0.3755 | 0.07 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | f4 | 3 / 3 | 0.3760 | 0.07 | – | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | linear | 3 / 3 | 0.3764 | 0.07 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | sig | 3 / 3 | 0.9064 | 0.09 | Forced | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | default | 3 / 3 | 0.3137 | 0.07 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | f4 | 3 / 3 | 0.3147 | 0.07 | – | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | linear | 3 / 3 | 0.3152 | 0.07 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | sig | 3 / 3 | 0.9007 | 0.10 | Forced | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | default | 3 / 3 | 0.3122 | 0.06 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | f4 | 3 / 3 | 0.3144 | 0.06 | – | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | linear | 3 / 3 | 0.3102 | 0.06 | Shipping(SparseCubic) | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | sig | 3 / 3 | 0.9491 | 0.11 | Forced | – | f2b2a5417bb1 |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | default | 3 / 3 | 33.09 | 0.48 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | f4 | 3 / 3 | 33.14 | 0.48 | – | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | linear | 3 / 3 | 17.85 | 1.06 | Signature | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | sig | 3 / 3 | 17.82 | 1.06 | Forced | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | default | 3 / 3 | 5.45 | 0.50 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | f4 | 4 / 4 | 5.47 | 0.50 | – | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | linear | 3 / 3 | 5.47 | 0.50 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | sig | 1 / 1 | 17.26 | 1.25 | Forced | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | default | 3 / 3 | 3.60 | 0.58 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | f4 | 4 / 4 | 3.58 | 0.50 | – | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | linear | 3 / 3 | 3.58 | 0.50 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | sig | 1 / 1 | 19.51 | 0.71 | Forced | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | default | 3 / 3 | 2.81 | 0.50 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | f4 | 4 / 4 | 2.78 | 0.50 | – | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | linear | 3 / 3 | 2.80 | 0.50 | Shipping(SparseCubic) | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | sig | 1 / 1 | 19.26 | 0.78 | Forced | – | 419d0fb27d67 |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | default | 3 / 3 | 33.15 | 0.48 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | f4 | 3 / 3 | 33.15 | 0.48 | – | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | linear | 3 / 3 | 17.78 | 1.06 | Signature | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | sig | 3 / 3 | 17.76 | 1.06 | Forced | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | default | 3 / 3 | 5.44 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | f4 | 4 / 4 | 5.45 | 0.50 | – | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | linear | 3 / 3 | 5.48 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | sig | 1 / 1 | 17.18 | 1.23 | Forced | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | default | 3 / 3 | 3.58 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | f4 | 4 / 4 | 3.58 | 0.50 | – | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | linear | 3 / 3 | 3.57 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | sig | 1 / 1 | 19.58 | 0.71 | Forced | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | default | 3 / 3 | 2.77 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | f4 | 4 / 4 | 2.78 | 0.50 | – | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | linear | 3 / 3 | 2.76 | 0.50 | Shipping(SparseCubic) | – | f92a620c563d |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | sig | 1 / 1 | 19.23 | 0.79 | Forced | – | f92a620c563d |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | default | 3 / 3 | 0.0139 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | f4 | 3 / 3 | 0.0140 | 0.02 | – | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | linear | 3 / 3 | 0.0068 | 0.01 | Signature | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | sig | 3 / 3 | 0.0067 | 0.01 | Forced | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | default | 3 / 3 | 0.0113 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | f4 | 3 / 3 | 0.0113 | 0.02 | – | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | linear | 3 / 3 | 0.0112 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | sig | 3 / 3 | 0.0091 | 0.01 | Forced | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | default | 3 / 3 | 0.0115 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | f4 | 3 / 3 | 0.0114 | 0.02 | – | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | linear | 3 / 3 | 0.0115 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | sig | 3 / 3 | 0.0131 | 0.01 | Forced | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | default | 3 / 3 | 0.0120 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | f4 | 3 / 3 | 0.0122 | 0.02 | – | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | linear | 3 / 3 | 0.0117 | 0.02 | Shipping(SparseCubic) | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | sig | 3 / 3 | 0.0196 | 0.01 | Forced | – | 7b997e88a3b6 |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | default | 3 / 3 | 33.13 | 0.48 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | f4 | 3 / 3 | 33.14 | 0.48 | – | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | linear | 2 / 3 | 17.84 | 1.06 | Signature | 1 flagged | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | sig | 3 / 3 | 17.83 | 1.06 | Forced | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | default | 3 / 3 | 5.46 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | f4 | 4 / 4 | 5.46 | 0.50 | – | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | linear | 3 / 3 | 5.49 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | sig | 1 / 1 | 17.20 | 1.23 | Forced | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | default | 3 / 3 | 3.57 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | f4 | 4 / 4 | 3.58 | 0.50 | – | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | linear | 3 / 3 | 3.59 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | sig | 1 / 1 | 19.59 | 0.71 | Forced | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | default | 3 / 3 | 2.77 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | f4 | 4 / 4 | 2.76 | 0.50 | – | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | linear | 3 / 3 | 2.81 | 0.50 | Shipping(SparseCubic) | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | sig | 1 / 1 | 19.28 | 0.79 | Forced | – | ef52e262bb7b |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | default | 3 / 3 | 33.17 | 0.48 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | f4 | 3 / 3 | 33.35 | 0.48 | – | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | linear | 3 / 3 | 17.82 | 1.06 | Signature | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | sig | 3 / 3 | 17.74 | 1.06 | Forced | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | default | 3 / 3 | 5.44 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | f4 | 4 / 4 | 5.45 | 0.50 | – | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | linear | 3 / 3 | 5.45 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | sig | 1 / 1 | 17.20 | 1.24 | Forced | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | default | 3 / 3 | 3.59 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | f4 | 4 / 4 | 3.58 | 0.50 | – | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | linear | 3 / 3 | 3.55 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | sig | 1 / 1 | 19.58 | 0.71 | Forced | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | default | 3 / 3 | 2.77 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | f4 | 4 / 4 | 2.78 | 0.50 | – | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | linear | 3 / 3 | 2.78 | 0.50 | Shipping(SparseCubic) | – | 16e3252b467c |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | sig | 1 / 1 | 19.31 | 0.79 | Forced | – | 16e3252b467c |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | bilinear | 4 / 4 | 0.1973 | 0.04 | Shipping(Bilinear) | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | default | 1 / 1 | 34.16 | 0.66 | Signature | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | f4 | 4 / 4 | 0.1956 | 0.04 | – | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | sig | 1 / 1 | 34.21 | 0.66 | Forced | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | bilinear | 4 / 4 | 0.1480 | 0.04 | Shipping(Bilinear) | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | default | 1 / 1 | 15.56 | 0.73 | Signature | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | f4 | 4 / 4 | 0.1480 | 0.04 | – | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | sig | 1 / 1 | 15.63 | 0.74 | Forced | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | bilinear | 4 / 4 | 0.1500 | 0.04 | Shipping(Bilinear) | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | default | 1 / 1 | 13.57 | 0.70 | Signature | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | f4 | 4 / 4 | 0.1509 | 0.04 | – | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | sig | 1 / 1 | 13.50 | 0.71 | Forced | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | bilinear | 4 / 4 | 0.1524 | 0.04 | Shipping(Bilinear) | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | default | 1 / 1 | 12.00 | 0.77 | Signature | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | f4 | 4 / 4 | 0.1527 | 0.04 | – | – | 8a000a9f76bf |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | sig | 1 / 1 | 11.98 | 0.79 | Forced | – | 8a000a9f76bf |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | bilinear | 4 / 4 | 2.56 | 0.31 | Shipping(Bilinear) | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | f4 | 4 / 4 | 2.56 | 0.32 | – | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | bilinear | 4 / 4 | 1.66 | 0.33 | Shipping(Bilinear) | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | f4 | 4 / 4 | 1.66 | 0.33 | – | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 16 | bilinear | 4 / 4 | 1.58 | 0.33 | Shipping(Bilinear) | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 16 | f4 | 4 / 4 | 1.59 | 0.33 | – | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | bilinear | 4 / 4 | 1.59 | 0.33 | Shipping(Bilinear) | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | f4 | 4 / 4 | 1.58 | 0.33 | – | – | 3449afc8517e |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | sig-bound | 0 / 1 | – | – | Forced | 1 stopped | – |
| `m31/mq-dense-20-s20` | 8 | rules | 3 / 3 | 19.99 | 1.19 | Signature | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | sig | 3 / 3 | 19.91 | 1.19 | Forced | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | rules | 3 / 3 | 11.55 | 1.27 | Signature | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | sig | 3 / 3 | 11.54 | 1.24 | Forced | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | rules | 3 / 3 | 7.89 | 1.55 | Signature | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | sig | 3 / 3 | 7.85 | 1.55 | Forced | – | 0446f6014289 |
| `p31/gen-phosphorylation-7` | 1 | bilinear | 15 / 15 | 0.0081 | 0.02 | Shipping(Bilinear) | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 1 | default | 15 / 15 | 0.0058 | 0.02 | Signature | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 1 | f4 | 15 / 15 | 0.0084 | 0.02 | – | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 1 | sig | 15 / 15 | 0.0057 | 0.02 | Forced | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 8 | bilinear | 15 / 15 | 0.0091 | 0.02 | Shipping(Bilinear) | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 8 | default | 15 / 15 | 0.0081 | 0.10 | Signature | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 8 | f4 | 15 / 15 | 0.0090 | 0.02 | – | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 8 | sig | 15 / 15 | 0.0081 | 0.02 | Forced | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 16 | bilinear | 15 / 15 | 0.0102 | 0.02 | Shipping(Bilinear) | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 16 | default | 15 / 15 | 0.0107 | 0.02 | Signature | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 16 | f4 | 15 / 15 | 0.0102 | 0.02 | – | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 16 | sig | 15 / 15 | 0.0106 | 0.02 | Forced | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 32 | bilinear | 15 / 15 | 0.0091 | 0.02 | Shipping(Bilinear) | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 32 | default | 15 / 15 | 0.0154 | 0.02 | Signature | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 32 | f4 | 15 / 15 | 0.0090 | 0.02 | – | – | f6a03ae2620f |
| `p31/gen-phosphorylation-7` | 32 | sig | 15 / 15 | 0.0155 | 0.02 | Forced | – | f6a03ae2620f |
| `w59/eco-12` | 1 | default | 3 / 3 | 1.25 | 0.07 | Signature | – | b4b9df3bc7b5 |
| `w59/eco-12` | 1 | rules | 3 / 3 | 1.25 | 0.07 | Signature | – | b4b9df3bc7b5 |
| `w59/eco-13` | 1 | default | 3 / 3 | 8.37 | 0.27 | Signature | – | b839d54a4e40 |
| `w59/eco-13` | 1 | rules | 3 / 3 | 8.35 | 0.27 | Signature | – | b839d54a4e40 |
| `w59/gen-chandrasekhar-h-11` | 1 | default | 3 / 3 | 0.7871 | 0.14 | Signature | – | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 1 | rules | 3 / 3 | 0.7833 | 0.14 | Signature | – | 493feda84e9b |
| `w59/gen-chandrasekhar-h-12` | 1 | default | 3 / 3 | 3.67 | 0.44 | Signature | – | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 1 | rules | 3 / 3 | 3.67 | 0.44 | Signature | – | e44d016a54eb |
| `w59/gen-chandrasekhar-h-13` | 1 | default | 3 / 3 | 19.59 | 1.64 | Signature | – | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 1 | rules | 3 / 3 | 19.59 | 1.63 | Signature | – | abf806358947 |
| `w59/katsura-12` | 1 | default | 3 / 3 | 2.41 | 0.22 | Signature | – | bdc6785816a0 |
| `w59/katsura-12` | 1 | rules | 3 / 3 | 2.40 | 0.23 | Signature | – | bdc6785816a0 |
| `w59/katsura-13` | 1 | default | 3 / 3 | 18.49 | 0.93 | Signature | – | 73ab7185615a |
| `w59/katsura-13` | 1 | rules | 3 / 3 | 18.50 | 0.93 | Signature | – | 73ab7185615a |
| `w59/mq-full-11-s0` | 1 | default | 3 / 3 | 2.77 | 0.20 | Signature | – | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 1 | rules | 3 / 3 | 2.75 | 0.20 | Signature | – | d22d79fdeb35 |
| `w59/mq-full-12-s0` | 1 | default | 3 / 3 | 18.84 | 0.71 | Signature | – | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 1 | rules | 3 / 3 | 18.83 | 0.71 | Signature | – | 03d84913cbc8 |
| `w59/noon-10` | 1 | default | 3 / 3 | 6.18 | 1.72 | Signature | – | 0106560c304e |
| `w59/noon-10` | 1 | rules | 3 / 3 | 6.24 | 1.73 | Signature | – | 0106560c304e |
| `w59/noon-9` | 1 | default | 3 / 3 | 0.8782 | 0.30 | Signature | – | 3acc1f01a8c2 |
| `w59/noon-9` | 1 | rules | 3 / 3 | 0.8742 | 0.30 | Signature | – | 3acc1f01a8c2 |

## 2. Regret: a dispatcher arm over the fastest forced route

| Row | Workers | Fastest forced (s) | Other forced | Arm | Route | Call (s) | Regret [95% interval] (pairs) |
|---|--:|---|---|---|---|--:|---|
| `babybear/bilinear-4x12-s1` | 8 | sig 29.73 | – | rules | Signature | 29.59 | 0.995 [0.994, 0.997] (2) |
| `babybear/bilinear-4x12-s1` | 16 | sig 23.68 | – | rules | Signature | 23.56 | 0.995 [0.994, 0.996] (2) |
| `babybear/bilinear-4x12-s1` | 32 | sig 21.74 | – | rules | Signature | 21.72 | 0.999 [0.999, 0.999] (2) |
| `babybear/mq-full-14-s0` | 8 | sig 46.11 | – | rules | Signature | 45.99 | 0.999 [0.992, 1.005] (2) |
| `babybear/mq-full-14-s0` | 16 | sig 26.85 | – | rules | Signature | 26.22 | 0.977 [0.955, 0.999] (2) |
| `babybear/mq-full-14-s0` | 32 | sig 18.36 | – | rules | Signature | 18.22 | 0.993 [0.991, 0.995] (2) |
| `babybear/poseidon2-air-chain-1` | 1 | f4 1.77 | sig not inside 20 s | default | Shipping(SparseCubic) | 1.81 | 1.020 [1.016, 1.066] (3) |
| `babybear/poseidon2-air-chain-1` | 1 | f4 1.77 | sig not inside 20 s | linear | Shipping(SparseCubic) | 1.81 | 1.020 [1.016, 1.045] (3) |
| `babybear/poseidon2-air-chain-1` | 8 | f4 1.79 | – | default | Shipping(SparseCubic) | 1.82 | 1.016 [1.014, 1.019] (3) |
| `babybear/poseidon2-air-chain-1` | 8 | f4 1.79 | – | linear | Shipping(SparseCubic) | 1.83 | 1.019 [1.017, 1.026] (3) |
| `babybear/poseidon2-air-chain-1` | 16 | f4 1.78 | – | default | Shipping(SparseCubic) | 1.82 | 1.023 [1.008, 1.043] (3) |
| `babybear/poseidon2-air-chain-1` | 16 | f4 1.78 | – | linear | Shipping(SparseCubic) | 1.82 | 1.024 [1.008, 1.027] (3) |
| `babybear/poseidon2-air-chain-1` | 32 | f4 1.77 | sig not inside 20 s | default | Shipping(SparseCubic) | 1.81 | 1.017 [1.016, 1.030] (3) |
| `babybear/poseidon2-air-chain-1` | 32 | f4 1.77 | sig not inside 20 s | linear | Shipping(SparseCubic) | 1.81 | 1.022 [1.017, 1.032] (3) |
| `babybear/poseidon2-air-chain-2` | 1 | f4 8.91 | sig not inside 60 s | default | Shipping(SparseCubic) | 9.05 | 1.014 [1.014, 1.017] (3) |
| `babybear/poseidon2-air-chain-2` | 1 | f4 8.91 | sig not inside 60 s | linear | Shipping(SparseCubic) | 9.09 | 1.019 [1.019, 1.021] (3) |
| `babybear/poseidon2-air-chain-2` | 8 | f4 8.83 | – | default | Shipping(SparseCubic) | 8.90 | 1.012 [0.981, 1.017] (3) |
| `babybear/poseidon2-air-chain-2` | 8 | f4 8.83 | – | linear | Shipping(SparseCubic) | 8.90 | 1.016 [0.979, 1.021] (3) |
| `babybear/poseidon2-air-chain-2` | 16 | f4 8.81 | – | default | Shipping(SparseCubic) | 8.91 | 1.014 [1.010, 1.022] (3) |
| `babybear/poseidon2-air-chain-2` | 16 | f4 8.81 | – | linear | Shipping(SparseCubic) | 8.96 | 1.014 [1.008, 1.023] (3) |
| `babybear/poseidon2-air-chain-2` | 32 | f4 8.80 | sig not inside 60 s | default | Shipping(SparseCubic) | 8.91 | 1.014 [1.013, 1.015] (3) |
| `babybear/poseidon2-air-chain-2` | 32 | f4 8.80 | sig not inside 60 s | linear | Shipping(SparseCubic) | 8.91 | 1.012 [1.009, 1.013] (3) |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | sig 18.35 | – | rules | Signature | 18.18 | 0.990 [0.990, 0.991] (2) |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | sig 12.07 | – | rules | Signature | 11.90 | 0.986 [0.982, 0.990] (2) |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | sig 9.59 | – | rules | Signature | 9.32 | 0.973 [0.952, 0.993] (2) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | sig 0.0220 | f4 0.0405 | default | Signature | 0.0220 | 1.000 [0.992, 1.003] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | sig 0.0220 | f4 0.0405 | bilinear | Signature | 0.0226 | 1.026 [1.020, 1.032] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | f4 0.0182 | sig 0.0228 | default | Signature | 0.0228 | 1.252 [1.246, 1.256] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | f4 0.0182 | sig 0.0228 | bilinear | Signature | 0.0230 | 1.263 [1.253, 1.266] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | f4 0.0194 | sig 0.0311 | default | Shipping(WorkerCrossover) | 0.0197 | 1.010 [0.996, 1.018] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | f4 0.0194 | sig 0.0311 | bilinear | Shipping(WorkerCrossover) | 0.0192 | 0.998 [0.973, 1.007] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | f4 0.0180 | sig 0.0466 | default | Shipping(WorkerCrossover) | 0.0180 | 0.985 [0.963, 0.997] (15) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | f4 0.0180 | sig 0.0466 | bilinear | Shipping(WorkerCrossover) | 0.0183 | 0.988 [0.977, 0.993] (15) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | f4 0.0078 | sig 0.0525 | default | Signature | 0.0521 | 6.586 (1) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | f4 0.0078 | sig 0.0525 | bilinear | Shipping(Bilinear) | 0.0078 | 1.003 [0.981, 1.007] (4) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | f4 0.0080 | sig 0.0417 | default | Signature | 0.0422 | 5.202 (1) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | f4 0.0080 | sig 0.0417 | bilinear | Shipping(Bilinear) | 0.0080 | 1.003 [0.988, 1.009] (4) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | f4 0.0080 | sig 0.0516 | default | Signature | 0.0511 | 6.311 (1) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | f4 0.0080 | sig 0.0516 | bilinear | Shipping(Bilinear) | 0.0080 | 0.999 [0.990, 1.009] (4) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | f4 0.0080 | sig 0.0722 | default | Signature | 0.0745 | 9.219 (1) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | f4 0.0080 | sig 0.0722 | bilinear | Shipping(Bilinear) | 0.0080 | 1.002 [0.997, 1.008] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | f4 0.0217 | sig 0.2373 | default | Signature | 0.2315 | 10.416 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | f4 0.0217 | sig 0.2373 | bilinear | Shipping(Bilinear) | 0.0219 | 1.006 [0.960, 1.007] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | f4 0.0200 | sig 0.1569 | default | Signature | 0.1574 | 7.671 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | f4 0.0200 | sig 0.1569 | bilinear | Shipping(Bilinear) | 0.0200 | 0.996 [0.975, 1.004] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | f4 0.0212 | sig 0.1777 | default | Signature | 0.1788 | 8.333 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | f4 0.0212 | sig 0.1777 | bilinear | Shipping(Bilinear) | 0.0208 | 0.981 [0.965, 1.010] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | f4 0.0212 | sig 0.2164 | default | Signature | 0.2197 | 9.955 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | f4 0.0212 | sig 0.2164 | bilinear | Shipping(Bilinear) | 0.0215 | 1.005 [0.975, 1.038] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | f4 0.0218 | sig 0.2057 | default | Signature | 0.2108 | 9.472 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | f4 0.0218 | sig 0.2057 | bilinear | Shipping(Bilinear) | 0.0219 | 1.004 [0.981, 1.009] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | f4 0.0214 | sig 0.1339 | default | Signature | 0.1346 | 6.107 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | f4 0.0214 | sig 0.1339 | bilinear | Shipping(Bilinear) | 0.0215 | 1.002 [0.977, 1.010] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | f4 0.0223 | sig 0.1562 | default | Signature | 0.1536 | 6.747 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | f4 0.0223 | sig 0.1562 | bilinear | Shipping(Bilinear) | 0.0222 | 0.989 [0.975, 0.994] (4) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | f4 0.0222 | sig 0.1924 | default | Signature | 0.1961 | 8.603 (1) |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | f4 0.0222 | sig 0.1924 | bilinear | Shipping(Bilinear) | 0.0222 | 0.999 [0.968, 1.037] (4) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | f4 0.0928 | sig 1.45 | default | Signature | 1.44 | 15.055 (1) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | f4 0.0928 | sig 1.45 | bilinear | Shipping(Bilinear) | 0.0912 | 0.983 [0.924, 1.007] (4) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | f4 0.0661 | sig 0.6883 | default | Signature | 0.6928 | 10.362 (1) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | f4 0.0661 | sig 0.6883 | bilinear | Shipping(Bilinear) | 0.0656 | 0.994 [0.983, 1.005] (4) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | f4 0.0677 | sig 0.6348 | default | Signature | 0.6442 | 9.494 (1) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | f4 0.0677 | sig 0.6348 | bilinear | Shipping(Bilinear) | 0.0673 | 0.997 [0.975, 1.008] (4) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | f4 0.0717 | sig 0.6961 | default | Signature | 0.6940 | 9.529 (1) |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | f4 0.0717 | sig 0.6961 | bilinear | Shipping(Bilinear) | 0.0725 | 1.005 [0.999, 1.013] (4) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | f4 0.0628 | sig 0.6376 | default | Signature | 0.6335 | 10.011 (1) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | f4 0.0628 | sig 0.6376 | bilinear | Shipping(Bilinear) | 0.0631 | 1.005 [1.003, 1.020] (4) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | f4 0.0399 | sig 0.3706 | default | Signature | 0.3697 | 9.046 (1) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | f4 0.0399 | sig 0.3706 | bilinear | Shipping(Bilinear) | 0.0397 | 0.993 [0.980, 0.998] (4) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | f4 0.0399 | sig 0.3754 | default | Signature | 0.3743 | 9.309 (1) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | f4 0.0399 | sig 0.3754 | bilinear | Shipping(Bilinear) | 0.0394 | 0.989 [0.960, 1.008] (4) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | f4 0.0401 | sig 0.4109 | default | Signature | 0.4092 | 10.030 (1) |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | f4 0.0401 | sig 0.4109 | bilinear | Shipping(Bilinear) | 0.0402 | 1.018 [0.977, 1.027] (4) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | f4 12.02 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 12.02 | 1.000 [0.998, 1.004] (4) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | f4 2.82 | – | bilinear | Shipping(Bilinear) | 2.82 | 1.003 [0.996, 1.007] (4) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 16 | f4 2.07 | – | bilinear | Shipping(Bilinear) | 2.05 | 0.996 [0.982, 0.999] (4) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | f4 1.72 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 1.72 | 1.000 [0.994, 1.015] (4) |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | f4 0.1131 | sig-bound 1.14 | bilinear | Shipping(Bilinear) | 0.1124 | 0.984 [0.964, 1.018] (4) |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | f4 0.0638 | – | bilinear | Shipping(Bilinear) | 0.0629 | 0.989 [0.983, 0.991] (4) |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 16 | f4 0.0613 | – | bilinear | Shipping(Bilinear) | 0.0616 | 0.998 [0.985, 1.018] (4) |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | f4 0.0607 | sig-bound 0.5571 | bilinear | Shipping(Bilinear) | 0.0603 | 0.992 [0.964, 1.035] (4) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | f4 1.33 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 1.33 | 0.994 [0.989, 1.004] (4) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | f4 0.7522 | – | bilinear | Shipping(Bilinear) | 0.7500 | 0.996 [0.981, 1.001] (4) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 16 | f4 0.7013 | – | bilinear | Shipping(Bilinear) | 0.7035 | 1.000 [0.992, 1.003] (4) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | f4 0.6904 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 0.6890 | 0.995 [0.990, 1.003] (4) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | f4 0.2517 | sig-bound 17.03 | bilinear | Shipping(Bilinear) | 0.2527 | 1.004 [0.985, 1.011] (4) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | f4 0.1665 | – | bilinear | Shipping(Bilinear) | 0.1657 | 0.992 [0.983, 1.005] (4) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 16 | f4 0.1679 | – | bilinear | Shipping(Bilinear) | 0.1646 | 0.981 [0.892, 1.011] (4) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | f4 0.1668 | sig-bound 4.93 | bilinear | Shipping(Bilinear) | 0.1645 | 0.984 [0.970, 0.994] (4) |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | f4 24.63 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 24.70 | 1.003 [1.000, 1.004] (3) |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | f4 8.31 | – | bilinear | Shipping(Bilinear) | 8.33 | 0.997 [0.992, 1.006] (4) |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 16 | f4 7.03 | – | bilinear | Shipping(Bilinear) | 7.02 | 0.999 [0.991, 1.008] (4) |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | f4 6.42 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 6.39 | 0.993 [0.989, 0.997] (4) |
| `gf31/mq-dense-20-s20` | 8 | sig 12.54 | – | rules | Signature | 12.57 | 1.003 [1.002, 1.005] (3) |
| `gf31/mq-dense-20-s20` | 16 | sig 7.78 | – | rules | Signature | 7.82 | 1.001 [0.995, 1.006] (3) |
| `gf31/mq-dense-20-s20` | 32 | sig 5.33 | – | rules | Signature | 5.35 | 0.998 [0.984, 1.044] (3) |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | f4 0.0658 | sig-bound 0.6773 | bilinear | Shipping(Bilinear) | 0.0652 | 0.990 [0.942, 1.008] (4) |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | f4 0.0395 | – | bilinear | Shipping(Bilinear) | 0.0398 | 1.000 [0.977, 1.013] (4) |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 16 | f4 0.0397 | – | bilinear | Shipping(Bilinear) | 0.0393 | 0.987 [0.983, 0.997] (4) |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | f4 0.0394 | sig-bound 0.4258 | bilinear | Shipping(Bilinear) | 0.0391 | 0.997 [0.980, 1.003] (4) |
| `goldilocks/mq-full-13-s0` | 8 | sig 17.88 | – | rules | Signature | 17.87 | 1.000 [1.000, 1.000] (2) |
| `goldilocks/mq-full-13-s0` | 16 | sig 9.47 | – | rules | Signature | 9.46 | 0.999 [0.998, 1.001] (2) |
| `goldilocks/mq-full-13-s0` | 32 | sig 5.80 | – | rules | Signature | 5.74 | 0.990 [0.983, 0.996] (2) |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | f4 111.71 | – | rules | Shipping(SparseHighDegree) | 111.44 | 0.998 (1) |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | sig 0.0067 | f4 0.0139 | default | Shipping(SparseCubic) | 0.0139 | 2.072 [2.064, 2.074] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | sig 0.0067 | f4 0.0139 | linear | Signature | 0.0068 | 1.006 [1.005, 1.008] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | sig 0.0090 | f4 0.0111 | default | Shipping(SparseCubic) | 0.0111 | 1.230 [1.000, 1.243] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | sig 0.0090 | f4 0.0111 | linear | Shipping(SparseCubic) | 0.0112 | 1.237 [1.001, 1.251] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | f4 0.0115 | sig 0.0131 | default | Shipping(SparseCubic) | 0.0115 | 1.004 [1.002, 1.009] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | f4 0.0115 | sig 0.0131 | linear | Shipping(SparseCubic) | 0.0115 | 1.012 [0.999, 1.162] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | f4 0.0115 | sig 0.0195 | default | Shipping(SparseCubic) | 0.0121 | 1.054 [0.987, 1.176] (3) |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | f4 0.0115 | sig 0.0195 | linear | Shipping(SparseCubic) | 0.0115 | 1.001 [0.998, 1.004] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | sig 0.8600 | f4 1.66 | default | Shipping(SparseCubic) | 1.68 | 1.936 [1.910, 1.951] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | sig 0.8600 | f4 1.66 | linear | Signature | 0.8592 | 1.004 [0.976, 1.022] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | f4 0.3765 | sig 0.9102 | default | Shipping(SparseCubic) | 0.3748 | 0.997 [0.995, 1.000] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | f4 0.3765 | sig 0.9102 | linear | Shipping(SparseCubic) | 0.3764 | 1.000 [0.998, 1.001] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | f4 0.3156 | sig 0.9008 | default | Shipping(SparseCubic) | 0.3139 | 0.995 [0.987, 1.010] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | f4 0.3156 | sig 0.9008 | linear | Shipping(SparseCubic) | 0.3170 | 1.006 [1.003, 1.008] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | f4 0.3131 | sig 0.9535 | default | Shipping(SparseCubic) | 0.3142 | 1.004 [0.984, 1.008] (3) |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | f4 0.3131 | sig 0.9535 | linear | Shipping(SparseCubic) | 0.3173 | 1.012 [0.996, 1.025] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | sig 0.8569 | f4 1.67 | default | Shipping(SparseCubic) | 1.66 | 1.944 [1.900, 1.945] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | sig 0.8569 | f4 1.67 | linear | Signature | 0.8756 | 1.022 [0.992, 1.026] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | f4 0.3760 | sig 0.9064 | default | Shipping(SparseCubic) | 0.3755 | 0.999 [0.998, 1.000] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | f4 0.3760 | sig 0.9064 | linear | Shipping(SparseCubic) | 0.3764 | 1.000 [1.000, 1.001] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | f4 0.3147 | sig 0.9007 | default | Shipping(SparseCubic) | 0.3137 | 0.999 [0.989, 1.000] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | f4 0.3147 | sig 0.9007 | linear | Shipping(SparseCubic) | 0.3152 | 0.999 [0.998, 1.005] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | f4 0.3144 | sig 0.9491 | default | Shipping(SparseCubic) | 0.3122 | 0.989 [0.981, 0.996] (3) |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | f4 0.3144 | sig 0.9491 | linear | Shipping(SparseCubic) | 0.3102 | 0.987 [0.986, 1.003] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | sig 17.82 | f4 33.14 | default | Shipping(SparseCubic) | 33.09 | 1.853 [1.746, 1.859] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | sig 17.82 | f4 33.14 | linear | Signature | 17.85 | 1.002 [0.940, 1.002] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | f4 5.47 | sig 17.26 | default | Shipping(SparseCubic) | 5.45 | 0.994 [0.993, 1.002] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | f4 5.47 | sig 17.26 | linear | Shipping(SparseCubic) | 5.47 | 0.999 [0.996, 1.002] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | f4 3.58 | sig 19.51 | default | Shipping(SparseCubic) | 3.60 | 1.006 [1.001, 1.092] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | f4 3.58 | sig 19.51 | linear | Shipping(SparseCubic) | 3.58 | 0.998 [0.992, 1.002] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | f4 2.78 | sig 19.26 | default | Shipping(SparseCubic) | 2.81 | 0.995 [0.971, 1.005] (3) |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | f4 2.78 | sig 19.26 | linear | Shipping(SparseCubic) | 2.80 | 0.998 [0.995, 1.011] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | sig 17.76 | f4 33.15 | default | Shipping(SparseCubic) | 33.15 | 1.864 [1.829, 1.866] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | sig 17.76 | f4 33.15 | linear | Signature | 17.78 | 1.001 [0.987, 1.001] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | f4 5.45 | sig 17.18 | default | Shipping(SparseCubic) | 5.44 | 1.000 [0.995, 1.001] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | f4 5.45 | sig 17.18 | linear | Shipping(SparseCubic) | 5.48 | 1.004 [1.002, 1.008] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | f4 3.58 | sig 19.58 | default | Shipping(SparseCubic) | 3.58 | 0.998 [0.997, 1.001] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | f4 3.58 | sig 19.58 | linear | Shipping(SparseCubic) | 3.57 | 0.997 [0.996, 1.006] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | f4 2.78 | sig 19.23 | default | Shipping(SparseCubic) | 2.77 | 0.999 [0.971, 1.008] (3) |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | f4 2.78 | sig 19.23 | linear | Shipping(SparseCubic) | 2.76 | 0.992 [0.990, 1.002] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | sig 0.0067 | f4 0.0140 | default | Shipping(SparseCubic) | 0.0139 | 2.078 [2.075, 2.126] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | sig 0.0067 | f4 0.0140 | linear | Signature | 0.0068 | 1.008 [1.006, 1.018] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | sig 0.0091 | f4 0.0113 | default | Shipping(SparseCubic) | 0.0113 | 1.249 [1.218, 1.268] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | sig 0.0091 | f4 0.0113 | linear | Shipping(SparseCubic) | 0.0112 | 1.236 [1.218, 1.256] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | f4 0.0114 | sig 0.0131 | default | Shipping(SparseCubic) | 0.0115 | 1.006 [0.983, 1.007] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | f4 0.0114 | sig 0.0131 | linear | Shipping(SparseCubic) | 0.0115 | 1.006 [0.979, 1.019] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | f4 0.0122 | sig 0.0196 | default | Shipping(SparseCubic) | 0.0120 | 0.994 [0.885, 1.007] (3) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | f4 0.0122 | sig 0.0196 | linear | Shipping(SparseCubic) | 0.0117 | 0.961 [0.873, 0.998] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | sig 17.83 | f4 33.14 | default | Shipping(SparseCubic) | 33.13 | 1.858 [1.858, 1.861] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | sig 17.83 | f4 33.14 | linear | Signature | 17.84 | 1.001 [0.999, 1.002] (2) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | f4 5.46 | sig 17.20 | default | Shipping(SparseCubic) | 5.46 | 0.997 [0.995, 1.013] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | f4 5.46 | sig 17.20 | linear | Shipping(SparseCubic) | 5.49 | 1.002 [0.999, 1.132] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | f4 3.58 | sig 19.59 | default | Shipping(SparseCubic) | 3.57 | 0.997 [0.997, 1.007] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | f4 3.58 | sig 19.59 | linear | Shipping(SparseCubic) | 3.59 | 1.004 [0.994, 1.007] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | f4 2.76 | sig 19.28 | default | Shipping(SparseCubic) | 2.77 | 1.008 [0.990, 1.014] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | f4 2.76 | sig 19.28 | linear | Shipping(SparseCubic) | 2.81 | 1.021 [0.992, 1.023] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | sig 17.74 | f4 33.35 | default | Shipping(SparseCubic) | 33.17 | 1.865 [1.860, 1.966] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | sig 17.74 | f4 33.35 | linear | Signature | 17.82 | 1.005 [1.000, 1.005] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | f4 5.45 | sig 17.20 | default | Shipping(SparseCubic) | 5.44 | 1.001 [0.992, 1.007] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | f4 5.45 | sig 17.20 | linear | Shipping(SparseCubic) | 5.45 | 1.002 [0.994, 1.008] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | f4 3.58 | sig 19.58 | default | Shipping(SparseCubic) | 3.59 | 1.003 [0.999, 1.665] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | f4 3.58 | sig 19.58 | linear | Shipping(SparseCubic) | 3.55 | 0.993 [0.990, 1.085] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | f4 2.78 | sig 19.31 | default | Shipping(SparseCubic) | 2.77 | 0.995 [0.989, 1.006] (3) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | f4 2.78 | sig 19.31 | linear | Shipping(SparseCubic) | 2.78 | 0.995 [0.989, 1.005] (3) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | f4 0.1956 | sig 34.21 | default | Signature | 34.16 | 173.712 (1) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | f4 0.1956 | sig 34.21 | bilinear | Shipping(Bilinear) | 0.1973 | 1.006 [0.980, 1.042] (4) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | f4 0.1480 | sig 15.63 | default | Signature | 15.56 | 103.876 (1) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | f4 0.1480 | sig 15.63 | bilinear | Shipping(Bilinear) | 0.1480 | 1.002 [0.992, 1.008] (4) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | f4 0.1509 | sig 13.50 | default | Signature | 13.57 | 89.655 (1) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | f4 0.1509 | sig 13.50 | bilinear | Shipping(Bilinear) | 0.1500 | 0.998 [0.986, 1.007] (4) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | f4 0.1527 | sig 11.98 | default | Signature | 12.00 | 76.078 (1) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | f4 0.1527 | sig 11.98 | bilinear | Shipping(Bilinear) | 0.1524 | 1.007 [0.960, 1.017] (4) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | f4 2.56 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 2.56 | 1.000 [0.988, 1.010] (4) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | f4 1.66 | – | bilinear | Shipping(Bilinear) | 1.66 | 1.001 [0.980, 1.004] (4) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 16 | f4 1.59 | – | bilinear | Shipping(Bilinear) | 1.58 | 0.995 [0.989, 1.000] (4) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | f4 1.58 | sig-bound not inside 20 s | bilinear | Shipping(Bilinear) | 1.59 | 1.002 [0.979, 1.010] (4) |
| `m31/mq-dense-20-s20` | 8 | sig 19.91 | – | rules | Signature | 19.99 | 1.004 [0.999, 1.006] (3) |
| `m31/mq-dense-20-s20` | 16 | sig 11.54 | – | rules | Signature | 11.55 | 1.001 [0.991, 1.022] (3) |
| `m31/mq-dense-20-s20` | 32 | sig 7.85 | – | rules | Signature | 7.89 | 1.005 [1.001, 1.018] (3) |
| `p31/gen-phosphorylation-7` | 1 | sig 0.0057 | f4 0.0084 | default | Signature | 0.0058 | 1.008 [1.004, 1.015] (15) |
| `p31/gen-phosphorylation-7` | 1 | sig 0.0057 | f4 0.0084 | bilinear | Shipping(Bilinear) | 0.0081 | 1.409 [1.407, 1.420] (15) |
| `p31/gen-phosphorylation-7` | 8 | sig 0.0081 | f4 0.0090 | default | Signature | 0.0081 | 1.002 [0.988, 1.021] (15) |
| `p31/gen-phosphorylation-7` | 8 | sig 0.0081 | f4 0.0090 | bilinear | Shipping(Bilinear) | 0.0091 | 1.118 [1.112, 1.125] (15) |
| `p31/gen-phosphorylation-7` | 16 | f4 0.0102 | sig 0.0106 | default | Signature | 0.0107 | 1.045 [1.033, 1.053] (15) |
| `p31/gen-phosphorylation-7` | 16 | f4 0.0102 | sig 0.0106 | bilinear | Shipping(Bilinear) | 0.0102 | 1.000 [0.971, 1.019] (15) |
| `p31/gen-phosphorylation-7` | 32 | f4 0.0090 | sig 0.0155 | default | Signature | 0.0154 | 1.711 [1.657, 1.758] (15) |
| `p31/gen-phosphorylation-7` | 32 | f4 0.0090 | sig 0.0155 | bilinear | Shipping(Bilinear) | 0.0091 | 1.011 [0.986, 1.032] (15) |

### Regret by arm and worker count

| Arm | Workers | Cells | Within 1.10 | Did not finish | Worst | Worst cell |
|---|--:|--:|--:|--:|--:|---|
| bilinear | 1 | 15 | 14 | 0 | 1.409 | `p31/gen-phosphorylation-7` |
| bilinear | 8 | 15 | 13 | 0 | 1.263 | `gf31/minrank-ks-m5-n5-k4-r3-s1` |
| bilinear | 16 | 15 | 15 | 0 | 1.000 | `gf31/minrank-ks-m8-n8-k6-r4-s1` |
| bilinear | 32 | 15 | 15 | 0 | 1.018 | `gf31/minrank-ks-m7-n7-k4-r4-s1` |
| default | 1 | 18 | 4 | 0 | 173.712 | `m31/minrank-ks-m8-n8-k5-r4-s1` |
| default | 8 | 18 | 9 | 0 | 103.876 | `m31/minrank-ks-m8-n8-k5-r4-s1` |
| default | 16 | 18 | 12 | 0 | 89.655 | `m31/minrank-ks-m8-n8-k5-r4-s1` |
| default | 32 | 18 | 11 | 0 | 76.078 | `m31/minrank-ks-m8-n8-k5-r4-s1` |
| linear | 1 | 10 | 10 | 0 | 1.022 | `koalabear/poseidon2-rf2-rp2-s1` |
| linear | 8 | 10 | 8 | 0 | 1.237 | `koalabear/poseidon2-rf2-rp0-s0` |
| linear | 16 | 10 | 10 | 0 | 1.024 | `babybear/poseidon2-air-chain-1` |
| linear | 32 | 10 | 10 | 0 | 1.022 | `babybear/poseidon2-air-chain-1` |
| rules | 8 | 6 | 6 | 0 | 1.004 | `m31/mq-dense-20-s20` |
| rules | 16 | 6 | 6 | 0 | 1.001 | `gf31/mq-dense-20-s20` |
| rules | 32 | 7 | 7 | 0 | 1.005 | `m31/mq-dense-20-s20` |

## 3. A rule over the default, paired by repetition inside a job

| Row | Workers | Arm ÷ default | Call: median [95% interval] (pairs) | min–max | Peak memory | Routes |
|---|--:|---|---|---|--:|---|
| `babybear/eco-12` | 1 | rules | 0.996 [0.995, 1.018] (3) | 0.995–1.018 | 1.006 | Signature |
| `babybear/eco-13` | 1 | rules | 1.003 [1.002, 1.004] (3) | 1.002–1.004 | 0.995 | Signature |
| `babybear/eco-14` | 1 | rules | 1.003 [1.003, 1.009] (3) | 1.003–1.009 | 1.000 | Signature |
| `babybear/gen-chandrasekhar-h-11` | 1 | rules | 1.003 [0.993, 1.016] (3) | 0.993–1.016 | 1.008 | Signature |
| `babybear/gen-chandrasekhar-h-12` | 1 | rules | 1.004 [0.997, 1.007] (3) | 0.997–1.007 | 0.999 | Signature |
| `babybear/gen-chandrasekhar-h-13` | 1 | rules | 0.998 [0.995, 1.004] (15) | 0.966–1.031 | 1.000 | Signature |
| `babybear/gen-chandrasekhar-h-14` | 1 | rules | 1.005 [0.987, 1.009] (3) | 0.987–1.009 | 1.000 | Signature |
| `babybear/katsura-12` | 1 | rules | 1.000 [0.992, 1.005] (3) | 0.992–1.005 | 1.005 | Signature |
| `babybear/katsura-13` | 1 | rules | 0.995 [0.995, 0.998] (3) | 0.995–0.998 | 1.002 | Signature |
| `babybear/mq-full-11-s0` | 1 | rules | 1.001 [0.995, 1.010] (3) | 0.995–1.010 | 1.001 | Signature |
| `babybear/mq-full-12-s0` | 1 | rules | 1.003 [1.002, 1.005] (3) | 1.002–1.005 | 0.999 | Signature |
| `babybear/noon-10` | 1 | rules | 1.000 [0.973, 1.000] (3) | 0.973–1.000 | 1.001 | Signature |
| `babybear/noon-9` | 1 | rules | 1.009 [0.993, 1.010] (3) | 0.993–1.010 | 1.000 | Signature |
| `babybear/poseidon2-air-chain-1` | 1 | linear | 1.000 [0.981, 1.000] (3) | 0.981–1.000 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-1` | 8 | linear | 1.005 [1.001, 1.007] (3) | 1.001–1.007 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-1` | 16 | linear | 1.000 [0.982, 1.003] (3) | 0.982–1.003 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-1` | 32 | linear | 1.002 [1.001, 1.005] (3) | 1.001–1.005 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-2` | 1 | linear | 1.004 [1.004, 1.005] (3) | 1.004–1.005 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-2` | 8 | linear | 1.000 [0.999, 1.009] (3) | 0.999–1.009 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-2` | 16 | linear | 0.998 [0.992, 1.009] (3) | 0.992–1.009 | 1.000 | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-2` | 32 | linear | 0.997 [0.996, 0.999] (3) | 0.996–0.999 | 1.000 | Shipping(SparseCubic) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 1 | bilinear | 1.024 [1.018, 1.027] (15) | 1.010–1.038 | 1.000 | Signature |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 8 | bilinear | 1.009 [1.003, 1.015] (15) | 0.995–1.025 | 1.021 | Signature |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 16 | bilinear | 0.988 [0.959, 1.016] (15) | 0.920–1.021 | 1.088 | Shipping(WorkerCrossover) |
| `gf31/minrank-ks-m5-n5-k4-r3-s1` | 32 | bilinear | 1.003 [0.987, 1.020] (15) | 0.939–1.082 | 1.001 | Shipping(WorkerCrossover) |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | bilinear | 0.149 (1) | 0.149–0.149 | 0.802 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | bilinear | 0.190 (1) | 0.190–0.190 | 0.652 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 16 | bilinear | 0.157 (1) | 0.157–0.157 | 0.703 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | bilinear | 0.109 (1) | 0.109–0.109 | 0.820 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | bilinear | 0.092 (1) | 0.092–0.092 | 0.520 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | bilinear | 0.127 (1) | 0.127–0.127 | 0.506 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 16 | bilinear | 0.116 (1) | 0.116–0.116 | 0.503 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | bilinear | 0.098 (1) | 0.098–0.098 | 0.515 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | bilinear | 0.104 (1) | 0.104–0.104 | 0.578 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | bilinear | 0.160 (1) | 0.160–0.160 | 0.425 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 16 | bilinear | 0.145 (1) | 0.145–0.145 | 0.432 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | bilinear | 0.113 (1) | 0.113–0.113 | 0.557 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | bilinear | 0.061 (1) | 0.061–0.061 | 0.424 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | bilinear | 0.095 (1) | 0.095–0.095 | 0.346 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 16 | bilinear | 0.105 (1) | 0.105–0.105 | 0.371 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | bilinear | 0.105 (1) | 0.105–0.105 | 0.354 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | bilinear | 0.102 (1) | 0.102–0.102 | 0.399 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | bilinear | 0.108 (1) | 0.108–0.108 | 0.377 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 16 | bilinear | 0.106 (1) | 0.106–0.106 | 0.374 | Shipping(Bilinear) ÷ Signature |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | bilinear | 0.102 (1) | 0.102–0.102 | 0.392 | Shipping(Bilinear) ÷ Signature |
| `koalabear/poseidon2-rf2-rp0-s0` | 1 | linear | 0.485 [0.485, 0.489] (3) | 0.485–0.489 | 0.908 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp0-s0` | 8 | linear | 1.006 [1.000, 1.007] (3) | 1.000–1.007 | 0.918 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp0-s0` | 16 | linear | 1.003 [0.995, 1.160] (3) | 0.995–1.160 | 0.989 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp0-s0` | 32 | linear | 0.947 [0.851, 1.016] (3) | 0.851–1.016 | 0.999 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s0` | 1 | linear | 0.519 [0.511, 0.524] (3) | 0.511–0.524 | 1.558 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s0` | 8 | linear | 1.004 [0.998, 1.004] (3) | 0.998–1.004 | 1.009 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s0` | 16 | linear | 1.011 [0.998, 1.016] (3) | 0.998–1.016 | 1.008 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s0` | 32 | linear | 1.012 [1.009, 1.017] (3) | 1.009–1.017 | 0.992 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s1` | 1 | linear | 0.525 [0.522, 0.528] (3) | 0.522–0.528 | 1.564 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s1` | 8 | linear | 1.002 [1.000, 1.003] (3) | 1.000–1.003 | 0.984 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s1` | 16 | linear | 1.006 [0.999, 1.010] (3) | 0.999–1.010 | 1.001 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp2-s1` | 32 | linear | 1.006 [0.990, 1.014] (3) | 0.990–1.014 | 1.019 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s0` | 1 | linear | 0.539 [0.538, 0.541] (3) | 0.538–0.541 | 2.213 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s0` | 8 | linear | 1.003 [0.998, 1.008] (3) | 0.998–1.008 | 0.997 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s0` | 16 | linear | 0.997 [0.908, 0.998] (3) | 0.908–0.998 | 1.002 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s0` | 32 | linear | 1.016 [0.990, 1.028] (3) | 0.990–1.028 | 0.998 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s1` | 1 | linear | 0.537 [0.536, 0.539] (3) | 0.536–0.539 | 2.207 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s1` | 8 | linear | 1.003 [1.002, 1.013] (3) | 1.002–1.013 | 1.004 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s1` | 16 | linear | 0.999 [0.998, 1.004] (3) | 0.998–1.004 | 0.999 | Shipping(SparseCubic) |
| `koalabear/poseidon2-rf2-rp3-s1` | 32 | linear | 0.994 [0.994, 1.019] (3) | 0.994–1.019 | 1.000 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 1 | linear | 0.486 [0.473, 0.490] (3) | 0.473–0.490 | 0.903 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 8 | linear | 0.991 [0.990, 1.000] (3) | 0.990–1.000 | 1.004 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 16 | linear | 1.000 [0.996, 1.011] (3) | 0.996–1.011 | 0.995 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp0-s3` | 32 | linear | 0.986 [0.967, 0.991] (3) | 0.967–0.991 | 0.912 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 1 | linear | 0.538 [0.538, 0.539] (2) | 0.538–0.539 | 2.207 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 8 | linear | 1.004 [0.986, 1.138] (3) | 0.986–1.138 | 0.999 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 16 | linear | 0.997 [0.997, 1.010] (3) | 0.997–1.010 | 0.997 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s2` | 32 | linear | 1.007 [1.002, 1.016] (3) | 1.002–1.016 | 0.999 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 1 | linear | 0.537 [0.511, 0.539] (3) | 0.511–0.539 | 2.209 | Signature ÷ Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 8 | linear | 1.002 [1.000, 1.003] (3) | 1.000–1.003 | 1.003 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 16 | linear | 0.987 [0.652, 0.993] (3) | 0.652–0.993 | 0.995 | Shipping(SparseCubic) |
| `koalabear/pt-poseidon2-rf2-rp3-s3` | 32 | linear | 1.000 [0.998, 1.001] (3) | 0.998–1.001 | 0.997 | Shipping(SparseCubic) |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | bilinear | 0.006 (1) | 0.006–0.006 | 0.061 | Shipping(Bilinear) ÷ Signature |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | bilinear | 0.010 (1) | 0.010–0.010 | 0.057 | Shipping(Bilinear) ÷ Signature |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 16 | bilinear | 0.011 (1) | 0.011–0.011 | 0.058 | Shipping(Bilinear) ÷ Signature |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | bilinear | 0.013 (1) | 0.013–0.013 | 0.053 | Shipping(Bilinear) ÷ Signature |
| `p31/gen-phosphorylation-7` | 1 | bilinear | 1.397 [1.392, 1.404] (15) | 1.378–1.411 | 0.975 | Shipping(Bilinear) ÷ Signature |
| `p31/gen-phosphorylation-7` | 8 | bilinear | 1.115 [1.108, 1.151] (15) | 1.088–1.159 | 1.021 | Shipping(Bilinear) ÷ Signature |
| `p31/gen-phosphorylation-7` | 16 | bilinear | 0.953 [0.935, 0.979] (15) | 0.913–1.029 | 1.014 | Shipping(Bilinear) ÷ Signature |
| `p31/gen-phosphorylation-7` | 32 | bilinear | 0.587 [0.576, 0.609] (15) | 0.501–0.630 | 1.063 | Shipping(Bilinear) ÷ Signature |
| `w59/eco-12` | 1 | rules | 1.000 [0.993, 1.007] (3) | 0.993–1.007 | 0.985 | Signature |
| `w59/eco-13` | 1 | rules | 0.997 [0.993, 0.999] (3) | 0.993–0.999 | 0.996 | Signature |
| `w59/gen-chandrasekhar-h-11` | 1 | rules | 0.995 [0.983, 1.006] (3) | 0.983–1.006 | 1.003 | Signature |
| `w59/gen-chandrasekhar-h-12` | 1 | rules | 1.002 [0.991, 1.003] (3) | 0.991–1.003 | 0.999 | Signature |
| `w59/gen-chandrasekhar-h-13` | 1 | rules | 1.000 [1.000, 1.002] (3) | 1.000–1.002 | 1.000 | Signature |
| `w59/katsura-12` | 1 | rules | 0.993 [0.989, 0.998] (3) | 0.989–0.998 | 1.003 | Signature |
| `w59/katsura-13` | 1 | rules | 1.001 [1.001, 1.003] (3) | 1.001–1.003 | 1.002 | Signature |
| `w59/mq-full-11-s0` | 1 | rules | 0.994 [0.985, 1.000] (3) | 0.985–1.000 | 0.996 | Signature |
| `w59/mq-full-12-s0` | 1 | rules | 0.999 [0.999, 1.001] (3) | 0.999–1.001 | 1.000 | Signature |
| `w59/noon-10` | 1 | rules | 1.009 [1.003, 1.014] (3) | 1.003–1.014 | 1.000 | Signature |
| `w59/noon-9` | 1 | rules | 0.992 [0.990, 0.995] (3) | 0.990–0.995 | 0.997 | Signature |

### Cells whose route the rule leaves alone, against 1.02

- `bilinear`: 4 cells, 1 over 1.02; median 1.006, largest 1.024 (`gf31/minrank-ks-m5-n5-k4-r3-s1` at 1).
- `linear`: 32 cells, 0 over 1.02; median 1.002, largest 1.016 (`koalabear/poseidon2-rf2-rp3-s0` at 32).
- `rules`: 24 cells, 0 over 1.02; median 1.000, largest 1.009 (`w59/noon-10` at 1).

## 4. Digests

56 rows completed an attempt; 56 returned one basis digest from every arm and count.
