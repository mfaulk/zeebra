# #1805 adoption read: tables

Every cell of `records.jsonl.gz` (`adoption_tables.py tables records.jsonl.gz`). The arms `z0`, `candidate` and `before` are the guard jobs; `dispatcher`, `sig`, `f4`, `rules-off` and `ceiling-only` the panel jobs. A cell pools the jobs that ran it, so a panel cell may hold both candidates (`commit` in the records tells them apart).

| Row | Workers | Arm | Kept / run | clock_ns (s) | Call (s) | Operators (s) | Dependence (s) | Sequence (s) | Certificate (s) | Peak GiB | Peak ÷ operators | Route | Outcomes | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|
| `babybear/bilinear-4x12-s1` | 1 | dispatcher | 1 / 1 | 77.82 | 77.82 | – | – | – | – | 0.95 | – | Signature | complete ×1 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 1.57 | – | None | stopped ×1 |  |
| `babybear/bilinear-4x12-s1` | 1 | sig | 1 / 1 | 77.04 | 77.04 | – | – | – | – | 0.95 | – | Forced | complete ×1 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 8 | dispatcher | 6 / 6 | 37.15 | 37.15 | – | – | – | – | 1.20 | – | Signature | complete ×6 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 3.55 | – | None | stopped ×1 |  |
| `babybear/bilinear-4x12-s1` | 8 | sig | 6 / 6 | 37.12 | 37.12 | – | – | – | – | 1.21 | – | Forced | complete ×6 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | ceiling-only | 1 / 1 | 30.87 | 30.87 | – | – | – | – | 1.24 | – | Signature | complete ×1 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | dispatcher | 7 / 7 | 31.05 | 31.05 | – | – | – | – | 1.24 | – | Signature | complete ×7 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 16 | f4 | 0 / 2 | – | – | – | – | – | – | 3.55 | – | None | stopped ×1, timeout at 105 s ×1 |  |
| `babybear/bilinear-4x12-s1` | 16 | sig | 7 / 7 | 32.62 | 32.62 | – | – | – | – | 1.24 | – | Forced | complete ×7 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 32 | dispatcher | 4 / 4 | 30.94 | 30.94 | – | – | – | – | 1.27 | – | Signature | complete ×4 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 32 | f4 | 1 / 1 | 61.54 | 61.54 | – | – | – | – | 3.54 | – | None | complete ×1 | 4067d57a284e |
| `babybear/bilinear-4x12-s1` | 32 | sig | 4 / 4 | 30.90 | 30.90 | – | – | – | – | 1.27 | – | Forced | complete ×4 | 4067d57a284e |
| `babybear/eco-12` | 1 | candidate | 10 / 10 | 0.63 | 0.63 | – | – | – | – | 0.14 | – | Signature | complete ×10 | 64998158fb4a |
| `babybear/eco-12` | 1 | z0 | 10 / 10 | 0.63 | 0.63 | – | – | – | – | 0.07 | – | Signature | complete ×10 | 64998158fb4a |
| `babybear/eco-12` | 8 | candidate | 10 / 10 | 0.41 | 0.41 | – | – | – | – | 0.07 | – | Signature | complete ×10 | 64998158fb4a |
| `babybear/eco-12` | 8 | z0 | 10 / 10 | 0.41 | 0.41 | – | – | – | – | 0.07 | – | Signature | complete ×10 | 64998158fb4a |
| `babybear/eco-13` | 1 | candidate | 4 / 4 | 3.56 | 3.56 | – | – | – | – | 0.24 | – | Signature | complete ×4 | 8ea04ac671a3 |
| `babybear/eco-13` | 1 | z0 | 4 / 4 | 3.65 | 3.65 | – | – | – | – | 0.24 | – | Signature | complete ×4 | 8ea04ac671a3 |
| `babybear/eco-13` | 8 | candidate | 4 / 4 | 1.98 | 1.98 | – | – | – | – | 0.26 | – | Signature | complete ×4 | 8ea04ac671a3 |
| `babybear/eco-13` | 8 | z0 | 4 / 4 | 1.98 | 1.98 | – | – | – | – | 0.26 | – | Signature | complete ×4 | 8ea04ac671a3 |
| `babybear/eco-14` | 1 | candidate | 4 / 4 | 25.07 | 25.07 | – | – | – | – | 0.89 | – | Signature | complete ×4 | c4b03379bc5f |
| `babybear/eco-14` | 1 | z0 | 4 / 4 | 25.35 | 25.35 | – | – | – | – | 0.89 | – | Signature | complete ×4 | c4b03379bc5f |
| `babybear/eco-14` | 8 | candidate | 4 / 4 | 12.01 | 12.01 | – | – | – | – | 0.98 | – | Signature | complete ×4 | c4b03379bc5f |
| `babybear/eco-14` | 8 | z0 | 4 / 4 | 12.10 | 12.10 | – | – | – | – | 0.98 | – | Signature | complete ×4 | c4b03379bc5f |
| `babybear/gen-chandrasekhar-h-11` | 1 | candidate | 4 / 4 | 0.56 | 0.56 | – | – | – | – | 0.12 | – | Signature | complete ×4 | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-11` | 1 | z0 | 4 / 4 | 0.57 | 0.57 | – | – | – | – | 0.12 | – | Signature | complete ×4 | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-11` | 8 | candidate | 4 / 4 | 0.35 | 0.35 | – | – | – | – | 0.11 | – | Signature | complete ×4 | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-11` | 8 | z0 | 4 / 4 | 0.35 | 0.35 | – | – | – | – | 0.11 | – | Signature | complete ×4 | de9f5c35feb8 |
| `babybear/gen-chandrasekhar-h-12` | 1 | candidate | 4 / 4 | 2.34 | 2.34 | – | – | – | – | 0.39 | – | Signature | complete ×4 | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-12` | 1 | z0 | 4 / 4 | 2.34 | 2.34 | – | – | – | – | 0.39 | – | Signature | complete ×4 | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-12` | 8 | candidate | 4 / 4 | 1.46 | 1.46 | – | – | – | – | 0.39 | – | Signature | complete ×4 | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-12` | 8 | z0 | 4 / 4 | 1.48 | 1.48 | – | – | – | – | 0.39 | – | Signature | complete ×4 | 39150ededf89 |
| `babybear/gen-chandrasekhar-h-13` | 1 | candidate | 4 / 4 | 11.45 | 11.45 | – | – | – | – | 1.41 | – | Signature | complete ×4 | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-13` | 1 | z0 | 4 / 4 | 11.53 | 11.53 | – | – | – | – | 1.41 | – | Signature | complete ×4 | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-13` | 8 | candidate | 4 / 4 | 6.75 | 6.75 | – | – | – | – | 1.40 | – | Signature | complete ×4 | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-13` | 8 | z0 | 4 / 4 | 6.78 | 6.78 | – | – | – | – | 1.40 | – | Signature | complete ×4 | 02920b5e4e67 |
| `babybear/gen-chandrasekhar-h-14` | 1 | candidate | 4 / 4 | 59.00 | 59.00 | – | – | – | – | 5.15 | – | Signature | complete ×4 | 7bbf8dd8f2ca |
| `babybear/gen-chandrasekhar-h-14` | 1 | z0 | 4 / 4 | 57.39 | 57.39 | – | – | – | – | 5.15 | – | Signature | complete ×4 | 7bbf8dd8f2ca |
| `babybear/gen-chandrasekhar-h-14` | 8 | candidate | 4 / 4 | 34.77 | 34.77 | – | – | – | – | 5.13 | – | Signature | complete ×4 | 7bbf8dd8f2ca |
| `babybear/gen-chandrasekhar-h-14` | 8 | z0 | 4 / 4 | 35.32 | 35.32 | – | – | – | – | 5.13 | – | Signature | complete ×4 | 7bbf8dd8f2ca |
| `babybear/katsura-12` | 1 | candidate | 4 / 4 | 0.98 | 0.98 | – | – | – | – | 0.21 | – | Signature | complete ×4 | 283ce416b70e |
| `babybear/katsura-12` | 1 | z0 | 4 / 4 | 1.00 | 1.00 | – | – | – | – | 0.20 | – | Signature | complete ×4 | 283ce416b70e |
| `babybear/katsura-12` | 8 | candidate | 4 / 4 | 0.41 | 0.41 | – | – | – | – | 0.20 | – | Signature | complete ×4 | 283ce416b70e |
| `babybear/katsura-12` | 8 | z0 | 4 / 4 | 0.39 | 0.39 | – | – | – | – | 0.20 | – | Signature | complete ×4 | 283ce416b70e |
| `babybear/katsura-13` | 1 | candidate | 4 / 4 | 5.88 | 5.88 | – | – | – | – | 0.81 | – | Signature | complete ×4 | 60c13a7ce668 |
| `babybear/katsura-13` | 1 | z0 | 4 / 4 | 6.26 | 6.26 | – | – | – | – | 0.81 | – | Signature | complete ×4 | 60c13a7ce668 |
| `babybear/katsura-13` | 8 | candidate | 4 / 4 | 1.69 | 1.69 | – | – | – | – | 0.80 | – | Signature | complete ×4 | 60c13a7ce668 |
| `babybear/katsura-13` | 8 | z0 | 4 / 4 | 1.71 | 1.71 | – | – | – | – | 0.80 | – | Signature | complete ×4 | 60c13a7ce668 |
| `babybear/mq-full-11-s0` | 1 | candidate | 4 / 4 | 0.95 | 0.95 | – | – | – | – | 0.17 | – | Signature | complete ×4 | fcd1867197c5 |
| `babybear/mq-full-11-s0` | 1 | z0 | 4 / 4 | 0.97 | 0.97 | – | – | – | – | 0.17 | – | Signature | complete ×4 | fcd1867197c5 |
| `babybear/mq-full-11-s0` | 8 | candidate | 4 / 4 | 0.25 | 0.25 | – | – | – | – | 0.17 | – | Signature | complete ×4 | fcd1867197c5 |
| `babybear/mq-full-11-s0` | 8 | z0 | 4 / 4 | 0.25 | 0.25 | – | – | – | – | 0.17 | – | Signature | complete ×4 | fcd1867197c5 |
| `babybear/mq-full-12-s0` | 1 | candidate | 10 / 10 | 6.33 | 6.33 | – | – | – | – | 0.63 | – | Signature | complete ×10 | e97d55e73c40 |
| `babybear/mq-full-12-s0` | 1 | z0 | 10 / 10 | 6.30 | 6.30 | – | – | – | – | 0.63 | – | Signature | complete ×10 | e97d55e73c40 |
| `babybear/mq-full-12-s0` | 8 | candidate | 10 / 10 | 1.28 | 1.28 | – | – | – | – | 0.63 | – | Signature | complete ×10 | e97d55e73c40 |
| `babybear/mq-full-12-s0` | 8 | z0 | 10 / 10 | 1.29 | 1.29 | – | – | – | – | 0.63 | – | Signature | complete ×10 | e97d55e73c40 |
| `babybear/mq-full-14-s0` | 1 | dispatcher | 1 / 1 | 277.41 | 277.41 | – | – | – | – | 10.10 | – | Signature | complete ×1 | 4df039215847 |
| `babybear/mq-full-14-s0` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 3.59 | – | None | timeout at 600 s ×1 |  |
| `babybear/mq-full-14-s0` | 1 | sig | 1 / 1 | 275.73 | 275.73 | – | – | – | – | 10.10 | – | Forced | complete ×1 | 4df039215847 |
| `babybear/mq-full-14-s0` | 8 | dispatcher | 3 / 3 | 54.51 | 54.51 | – | – | – | – | 10.07 | – | Signature | complete ×3 | 4df039215847 |
| `babybear/mq-full-14-s0` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 3.95 | – | None | timeout at 190 s ×1 |  |
| `babybear/mq-full-14-s0` | 8 | sig | 3 / 3 | 54.90 | 54.90 | – | – | – | – | 10.08 | – | Forced | complete ×3 | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | ceiling-only | 1 / 1 | 28.89 | 28.89 | – | – | – | – | 10.07 | – | Signature | complete ×1 | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | dispatcher | 4 / 4 | 31.05 | 31.05 | – | – | – | – | 10.07 | – | Signature | complete ×4 | 4df039215847 |
| `babybear/mq-full-14-s0` | 16 | f4 | 0 / 2 | – | – | – | – | – | – | 3.99 | – | None | stopped ×1, timeout at 105 s ×1 |  |
| `babybear/mq-full-14-s0` | 16 | sig | 4 / 4 | 33.52 | 33.52 | – | – | – | – | 10.07 | – | Forced | complete ×4 | 4df039215847 |
| `babybear/mq-full-14-s0` | 32 | dispatcher | 3 / 3 | 19.50 | 19.50 | – | – | – | – | 10.07 | – | Signature | complete ×3 | 4df039215847 |
| `babybear/mq-full-14-s0` | 32 | f4 | 0 / 1 | – | – | – | – | – | – | 4.00 | – | None | stopped flagged ×1 |  |
| `babybear/mq-full-14-s0` | 32 | sig | 3 / 3 | 19.80 | 19.80 | – | – | – | – | 10.07 | – | Forced | complete ×3 | 4df039215847 |
| `babybear/noon-10` | 1 | candidate | 10 / 10 | 5.98 | 5.98 | – | – | – | – | 1.50 | – | Signature | complete ×10 | 763a5d2797a5 |
| `babybear/noon-10` | 1 | z0 | 10 / 10 | 5.99 | 5.99 | – | – | – | – | 1.50 | – | Signature | complete ×10 | 763a5d2797a5 |
| `babybear/noon-10` | 8 | candidate | 10 / 10 | 4.29 | 4.29 | – | – | – | – | 1.50 | – | Signature | complete ×10 | 763a5d2797a5 |
| `babybear/noon-10` | 8 | z0 | 9 / 9 | 4.27 | 4.27 | – | – | – | – | 1.50 | – | Signature | complete ×9 | 763a5d2797a5 |
| `babybear/noon-9` | 1 | candidate | 4 / 4 | 0.88 | 0.88 | – | – | – | – | 0.25 | – | Signature | complete ×4 | 07bbb904f45a |
| `babybear/noon-9` | 1 | z0 | 4 / 4 | 0.87 | 0.87 | – | – | – | – | 0.25 | – | Signature | complete ×4 | 07bbb904f45a |
| `babybear/noon-9` | 8 | candidate | 4 / 4 | 0.66 | 0.66 | – | – | – | – | 0.25 | – | Signature | complete ×4 | 07bbb904f45a |
| `babybear/noon-9` | 8 | z0 | 4 / 4 | 0.66 | 0.66 | – | – | – | – | 0.25 | – | Signature | complete ×4 | 07bbb904f45a |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 1 | dispatcher | 1 / 1 | 488.59 | 488.59 | – | – | – | – | 4.70 | – | Signature | complete ×1 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 3.23 | – | None | stopped ×1 |  |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 1 | sig | 1 / 1 | 463.87 | 463.87 | – | – | – | – | 4.70 | – | Forced | complete ×1 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | dispatcher | 6 / 6 | 64.36 | 64.36 | – | – | – | – | 4.68 | – | Signature | complete ×6 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 5.32 | – | None | timeout at 190 s ×1 |  |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | sig | 6 / 6 | 64.16 | 64.16 | – | – | – | – | 4.68 | – | Forced | complete ×6 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | ceiling-only | 1 / 1 | 33.14 | 33.14 | – | – | – | – | 4.68 | – | Signature | complete ×1 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | dispatcher | 6 / 6 | 33.50 | 33.50 | – | – | – | – | 4.68 | – | Signature | complete ×6 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | f4 | 0 / 1 | – | – | – | – | – | – | 5.56 | – | None | timeout at 130 s ×1 |  |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 16 | sig | 6 / 6 | 34.44 | 34.44 | – | – | – | – | 4.68 | – | Forced | complete ×6 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | dispatcher | 4 / 4 | 19.61 | 19.61 | – | – | – | – | 4.67 | – | Signature | complete ×4 | 5920f1052b47 |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | f4 | 0 / 1 | – | – | – | – | – | – | 5.58 | – | None | stopped ×1 |  |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | sig | 4 / 4 | 19.54 | 19.54 | – | – | – | – | 4.67 | – | Forced | complete ×4 | 5920f1052b47 |
| `gf31/mq-dense-20-s20` | 1 | dispatcher | 1 / 1 | 414.47 | 414.47 | – | – | – | – | 0.66 | – | Signature | complete ×1 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 1.58 | – | None | timeout at 600 s ×1 |  |
| `gf31/mq-dense-20-s20` | 1 | sig | 1 / 1 | 412.03 | 412.03 | – | – | – | – | 0.66 | – | Forced | complete ×1 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | dispatcher | 6 / 6 | 57.58 | 57.58 | – | – | – | – | 0.70 | – | Signature | complete ×6 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 1.93 | – | None | stopped ×1 |  |
| `gf31/mq-dense-20-s20` | 8 | sig | 6 / 6 | 57.38 | 57.38 | – | – | – | – | 0.70 | – | Forced | complete ×6 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | ceiling-only | 1 / 1 | 31.78 | 31.78 | – | – | – | – | 0.84 | – | Signature | complete ×1 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | dispatcher | 6 / 6 | 32.29 | 32.29 | – | – | – | – | 0.84 | – | Signature | complete ×6 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | f4 | 0 / 1 | – | – | – | – | – | – | 1.94 | – | None | stopped ×1 |  |
| `gf31/mq-dense-20-s20` | 16 | sig | 6 / 6 | 31.90 | 31.90 | – | – | – | – | 0.84 | – | Forced | complete ×6 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | dispatcher | 4 / 4 | 21.30 | 21.30 | – | – | – | – | 0.86 | – | Signature | complete ×4 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | f4 | 0 / 1 | – | – | – | – | – | – | 1.95 | – | None | stopped ×1 |  |
| `gf31/mq-dense-20-s20` | 32 | sig | 4 / 4 | 20.69 | 20.69 | – | – | – | – | 0.87 | – | Forced | complete ×4 | ad533735dd05 |
| `goldilocks/mq-full-13-s0` | 1 | dispatcher | 1 / 1 | 134.43 | 134.43 | – | – | – | – | 2.81 | – | Signature | complete ×1 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 1.61 | – | None | timeout at 210 s ×1 |  |
| `goldilocks/mq-full-13-s0` | 1 | sig | 1 / 1 | 137.76 | 137.76 | – | – | – | – | 2.81 | – | Forced | complete ×1 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 8 | dispatcher | 3 / 3 | 18.23 | 18.23 | – | – | – | – | 2.79 | – | Signature | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 2.61 | – | None | stopped ×1 |  |
| `goldilocks/mq-full-13-s0` | 8 | sig | 3 / 3 | 18.31 | 18.31 | – | – | – | – | 2.79 | – | Forced | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | ceiling-only | 1 / 1 | 9.72 | 9.72 | – | – | – | – | 2.79 | – | Signature | complete ×1 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | dispatcher | 3 / 3 | 10.75 | 10.75 | – | – | – | – | 2.79 | – | Signature | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 16 | f4 | 0 / 1 | – | – | – | – | – | – | 2.63 | – | None | stopped ×1 |  |
| `goldilocks/mq-full-13-s0` | 16 | sig | 3 / 3 | 11.36 | 11.36 | – | – | – | – | 2.79 | – | Forced | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 32 | dispatcher | 3 / 3 | 6.38 | 6.38 | – | – | – | – | 2.79 | – | Signature | complete ×3 | 2dc00d9b829a |
| `goldilocks/mq-full-13-s0` | 32 | f4 | 0 / 1 | – | – | – | – | – | – | 4.10 | – | None | stopped ×1 |  |
| `goldilocks/mq-full-13-s0` | 32 | sig | 3 / 3 | 5.91 | 5.91 | – | – | – | – | 2.78 | – | Forced | complete ×3 | 2dc00d9b829a |
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | dispatcher | 1 / 1 | 315.24 | 315.24 | – | – | – | – | 7.52 | – | Shipping(SparseHighDegree) | complete ×1 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | f4 | 1 / 1 | 314.66 | 314.66 | – | – | – | – | 7.53 | – | None | complete ×1 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | ceiling-only | 1 / 1 | 172.92 | 172.92 | – | – | – | – | 7.56 | – | Shipping(SparseHighDegree) | complete ×1 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | dispatcher | 1 / 1 | 182.41 | 182.41 | – | – | – | – | 7.56 | – | Shipping(SparseHighDegree) | complete ×1 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | f4 | 1 / 1 | 185.21 | 185.21 | – | – | – | – | 7.56 | – | None | complete ×1 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | rules-off | 0 / 1 | – | – | – | – | – | – | 19.80 | – | None | timeout at 390 s ×1 |  |
| `goldilocks/poseidon2-rf2-rp3-s0` | 16 | sig | 0 / 1 | – | – | – | – | – | – | 19.80 | – | None | timeout at 390 s ×1 |  |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | dispatcher | 3 / 3 | 119.70 | 119.70 | – | – | – | – | 7.60 | – | Shipping(SparseHighDegree) | complete ×3 | 063b306bfd18 |
| `goldilocks/poseidon2-rf2-rp3-s0` | 32 | f4 | 3 / 3 | 120.95 | 120.95 | – | – | – | – | 7.60 | – | None | complete ×3 | 063b306bfd18 |
| `m31/mq-dense-20-s20` | 1 | dispatcher | 1 / 1 | 131.29 | 131.29 | – | – | – | – | 1.10 | – | Signature | complete ×1 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 1 | f4 | 0 / 1 | – | – | – | – | – | – | 1.65 | – | None | timeout at 210 s ×1 |  |
| `m31/mq-dense-20-s20` | 1 | sig | 1 / 1 | 127.26 | 127.26 | – | – | – | – | 1.10 | – | Forced | complete ×1 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | dispatcher | 3 / 3 | 25.22 | 25.22 | – | – | – | – | 1.20 | – | Signature | complete ×3 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | f4 | 0 / 1 | – | – | – | – | – | – | 2.01 | – | None | stopped ×1 |  |
| `m31/mq-dense-20-s20` | 8 | sig | 3 / 3 | 25.86 | 25.86 | – | – | – | – | 1.19 | – | Forced | complete ×3 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | ceiling-only | 1 / 1 | 16.56 | 16.56 | – | – | – | – | 1.22 | – | Signature | complete ×1 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | dispatcher | 4 / 4 | 19.62 | 19.62 | – | – | – | – | 1.25 | – | Signature | complete ×4 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | f4 | 0 / 2 | – | – | – | – | – | – | 2.03 | – | None | no-reply ×1, stopped ×1 |  |
| `m31/mq-dense-20-s20` | 16 | sig | 4 / 4 | 18.54 | 18.54 | – | – | – | – | 1.19 | – | Forced | complete ×4 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | dispatcher | 3 / 3 | 13.39 | 13.39 | – | – | – | – | 1.53 | – | Signature | complete ×3 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | f4 | 0 / 1 | – | – | – | – | – | – | 2.04 | – | None | stopped ×1 |  |
| `m31/mq-dense-20-s20` | 32 | sig | 3 / 3 | 13.65 | 13.65 | – | – | – | – | 1.54 | – | Forced | complete ×3 | 0446f6014289 |
| `w59/eco-12` | 1 | before | 14 / 14 | 1.30 | 1.30 | – | – | – | – | 0.07 | – | Signature | complete ×14 | b4b9df3bc7b5 |
| `w59/eco-12` | 1 | candidate | 18 / 18 | 1.30 | 1.30 | – | – | – | – | 0.07 | – | Signature | complete ×18 | b4b9df3bc7b5 |
| `w59/eco-12` | 1 | z0 | 18 / 18 | 1.31 | 1.31 | – | – | – | – | 0.07 | – | Signature | complete ×18 | b4b9df3bc7b5 |
| `w59/eco-12` | 8 | before | 14 / 14 | 0.52 | 0.52 | – | – | – | – | 0.15 | – | Signature | complete ×14 | b4b9df3bc7b5 |
| `w59/eco-12` | 8 | candidate | 18 / 18 | 0.53 | 0.53 | – | – | – | – | 0.07 | – | Signature | complete ×18 | b4b9df3bc7b5 |
| `w59/eco-12` | 8 | z0 | 18 / 18 | 0.52 | 0.52 | – | – | – | – | 0.07 | – | Signature | complete ×18 | b4b9df3bc7b5 |
| `w59/eco-13` | 1 | before | 2 / 2 | 9.08 | 9.08 | – | – | – | – | 0.27 | – | Signature | complete ×2 | b839d54a4e40 |
| `w59/eco-13` | 1 | candidate | 6 / 6 | 8.87 | 8.87 | – | – | – | – | 0.27 | – | Signature | complete ×6 | b839d54a4e40 |
| `w59/eco-13` | 1 | z0 | 6 / 6 | 8.75 | 8.75 | – | – | – | – | 0.27 | – | Signature | complete ×6 | b839d54a4e40 |
| `w59/eco-13` | 8 | before | 2 / 2 | 3.01 | 3.01 | – | – | – | – | 0.27 | – | Signature | complete ×2 | b839d54a4e40 |
| `w59/eco-13` | 8 | candidate | 6 / 6 | 3.00 | 3.00 | – | – | – | – | 0.27 | – | Signature | complete ×6 | b839d54a4e40 |
| `w59/eco-13` | 8 | z0 | 6 / 6 | 3.00 | 3.00 | – | – | – | – | 0.27 | – | Signature | complete ×6 | b839d54a4e40 |
| `w59/gen-chandrasekhar-h-11` | 1 | before | 2 / 2 | 0.86 | 0.86 | – | – | – | – | 0.14 | – | Signature | complete ×2 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 1 | candidate | 6 / 6 | 0.81 | 0.81 | – | – | – | – | 0.14 | – | Signature | complete ×6 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 1 | z0 | 6 / 6 | 0.80 | 0.80 | – | – | – | – | 0.14 | – | Signature | complete ×6 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 8 | before | 2 / 2 | 0.36 | 0.36 | – | – | – | – | 0.13 | – | Signature | complete ×2 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 8 | candidate | 6 / 6 | 0.36 | 0.36 | – | – | – | – | 0.13 | – | Signature | complete ×6 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-11` | 8 | z0 | 6 / 6 | 0.36 | 0.36 | – | – | – | – | 0.13 | – | Signature | complete ×6 | 493feda84e9b |
| `w59/gen-chandrasekhar-h-12` | 1 | before | 2 / 2 | 4.07 | 4.07 | – | – | – | – | 0.44 | – | Signature | complete ×2 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 1 | candidate | 6 / 6 | 3.86 | 3.86 | – | – | – | – | 0.44 | – | Signature | complete ×6 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 1 | z0 | 6 / 6 | 3.88 | 3.88 | – | – | – | – | 0.44 | – | Signature | complete ×6 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 8 | before | 2 / 2 | 1.56 | 1.56 | – | – | – | – | 0.44 | – | Signature | complete ×2 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 8 | candidate | 30 / 30 | 1.55 | 1.55 | – | – | – | – | 0.44 | – | Signature | complete ×30 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-12` | 8 | z0 | 30 / 30 | 1.55 | 1.55 | – | – | – | – | 0.44 | – | Signature | complete ×30 | e44d016a54eb |
| `w59/gen-chandrasekhar-h-13` | 1 | before | 2 / 2 | 21.33 | 21.33 | – | – | – | – | 1.63 | – | Signature | complete ×2 | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 1 | candidate | 6 / 6 | 21.30 | 21.30 | – | – | – | – | 1.64 | – | Signature | complete ×6 | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 1 | z0 | 6 / 6 | 20.98 | 20.98 | – | – | – | – | 1.63 | – | Signature | complete ×6 | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 8 | before | 2 / 2 | 7.49 | 7.49 | – | – | – | – | 1.63 | – | Signature | complete ×2 | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 8 | candidate | 6 / 6 | 7.45 | 7.45 | – | – | – | – | 1.63 | – | Signature | complete ×6 | abf806358947 |
| `w59/gen-chandrasekhar-h-13` | 8 | z0 | 6 / 6 | 7.50 | 7.50 | – | – | – | – | 1.63 | – | Signature | complete ×6 | abf806358947 |
| `w59/katsura-12` | 1 | before | 2 / 2 | 2.58 | 2.58 | – | – | – | – | 0.22 | – | Signature | complete ×2 | bdc6785816a0 |
| `w59/katsura-12` | 1 | candidate | 6 / 6 | 2.60 | 2.60 | – | – | – | – | 0.22 | – | Signature | complete ×6 | bdc6785816a0 |
| `w59/katsura-12` | 1 | z0 | 6 / 6 | 2.55 | 2.55 | – | – | – | – | 0.22 | – | Signature | complete ×6 | bdc6785816a0 |
| `w59/katsura-12` | 8 | before | 2 / 2 | 0.56 | 0.56 | – | – | – | – | 0.22 | – | Signature | complete ×2 | bdc6785816a0 |
| `w59/katsura-12` | 8 | candidate | 6 / 6 | 0.56 | 0.56 | – | – | – | – | 0.22 | – | Signature | complete ×6 | bdc6785816a0 |
| `w59/katsura-12` | 8 | z0 | 6 / 6 | 0.56 | 0.56 | – | – | – | – | 0.22 | – | Signature | complete ×6 | bdc6785816a0 |
| `w59/katsura-13` | 1 | before | 2 / 2 | 20.19 | 20.19 | – | – | – | – | 0.93 | – | Signature | complete ×2 | 73ab7185615a |
| `w59/katsura-13` | 1 | candidate | 6 / 6 | 19.49 | 19.49 | – | – | – | – | 0.93 | – | Signature | complete ×6 | 73ab7185615a |
| `w59/katsura-13` | 1 | z0 | 6 / 6 | 19.61 | 19.61 | – | – | – | – | 0.93 | – | Signature | complete ×6 | 73ab7185615a |
| `w59/katsura-13` | 8 | before | 2 / 2 | 3.24 | 3.24 | – | – | – | – | 0.93 | – | Signature | complete ×2 | 73ab7185615a |
| `w59/katsura-13` | 8 | candidate | 6 / 6 | 3.24 | 3.24 | – | – | – | – | 0.93 | – | Signature | complete ×6 | 73ab7185615a |
| `w59/katsura-13` | 8 | z0 | 6 / 6 | 3.25 | 3.25 | – | – | – | – | 0.93 | – | Signature | complete ×6 | 73ab7185615a |
| `w59/mq-full-11-s0` | 1 | before | 2 / 2 | 3.07 | 3.07 | – | – | – | – | 0.20 | – | Signature | complete ×2 | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 1 | candidate | 6 / 6 | 2.99 | 2.99 | – | – | – | – | 0.20 | – | Signature | complete ×6 | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 1 | z0 | 6 / 6 | 3.01 | 3.01 | – | – | – | – | 0.20 | – | Signature | complete ×6 | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 8 | before | 2 / 2 | 0.48 | 0.48 | – | – | – | – | 0.20 | – | Signature | complete ×2 | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 8 | candidate | 6 / 6 | 0.48 | 0.48 | – | – | – | – | 0.20 | – | Signature | complete ×6 | d22d79fdeb35 |
| `w59/mq-full-11-s0` | 8 | z0 | 6 / 6 | 0.48 | 0.48 | – | – | – | – | 0.20 | – | Signature | complete ×6 | d22d79fdeb35 |
| `w59/mq-full-12-s0` | 1 | before | 2 / 2 | 20.74 | 20.74 | – | – | – | – | 0.71 | – | Signature | complete ×2 | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 1 | candidate | 6 / 6 | 20.39 | 20.39 | – | – | – | – | 0.71 | – | Signature | complete ×6 | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 1 | z0 | 6 / 6 | 20.45 | 20.45 | – | – | – | – | 0.71 | – | Signature | complete ×6 | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 8 | before | 2 / 2 | 2.92 | 2.92 | – | – | – | – | 0.70 | – | Signature | complete ×2 | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 8 | candidate | 6 / 6 | 2.88 | 2.88 | – | – | – | – | 0.70 | – | Signature | complete ×6 | 03d84913cbc8 |
| `w59/mq-full-12-s0` | 8 | z0 | 6 / 6 | 2.87 | 2.87 | – | – | – | – | 0.70 | – | Signature | complete ×6 | 03d84913cbc8 |
| `w59/noon-10` | 1 | before | 2 / 2 | 6.71 | 6.71 | – | – | – | – | 1.72 | – | Signature | complete ×2 | 0106560c304e |
| `w59/noon-10` | 1 | candidate | 6 / 6 | 6.63 | 6.63 | – | – | – | – | 1.72 | – | Signature | complete ×6 | 0106560c304e |
| `w59/noon-10` | 1 | z0 | 6 / 6 | 6.59 | 6.59 | – | – | – | – | 1.72 | – | Signature | complete ×6 | 0106560c304e |
| `w59/noon-10` | 8 | before | 2 / 2 | 4.59 | 4.59 | – | – | – | – | 1.73 | – | Signature | complete ×2 | 0106560c304e |
| `w59/noon-10` | 8 | candidate | 6 / 6 | 4.57 | 4.57 | – | – | – | – | 1.73 | – | Signature | complete ×6 | 0106560c304e |
| `w59/noon-10` | 8 | z0 | 6 / 6 | 4.57 | 4.57 | – | – | – | – | 1.73 | – | Signature | complete ×6 | 0106560c304e |
| `w59/noon-9` | 1 | before | 14 / 14 | 0.94 | 0.94 | – | – | – | – | 0.30 | – | Signature | complete ×14 | 3acc1f01a8c2 |
| `w59/noon-9` | 1 | candidate | 18 / 18 | 0.91 | 0.91 | – | – | – | – | 0.30 | – | Signature | complete ×18 | 3acc1f01a8c2 |
| `w59/noon-9` | 1 | z0 | 18 / 18 | 0.90 | 0.90 | – | – | – | – | 0.30 | – | Signature | complete ×18 | 3acc1f01a8c2 |
| `w59/noon-9` | 8 | before | 14 / 14 | 0.68 | 0.68 | – | – | – | – | 0.30 | – | Signature | complete ×14 | 3acc1f01a8c2 |
| `w59/noon-9` | 8 | candidate | 18 / 18 | 0.68 | 0.68 | – | – | – | – | 0.30 | – | Signature | complete ×18 | 3acc1f01a8c2 |
| `w59/noon-9` | 8 | z0 | 18 / 18 | 0.67 | 0.67 | – | – | – | – | 0.30 | – | Signature | complete ×18 | 3acc1f01a8c2 |
