# #2374: tables

Written by `read.py tables`. Development figures.

## 1. Routes on `main`, and the rule's decision derived from them

`routes-main.tsv`: `--task lex --stages` on the `base` binary at 8 workers, 150 s wall, untimed. `fires` is derived: the conversion reached the classical walk at a dimension of the rule. `unknown`: stopped before a route was known.

| Set | Row | Status | Route (fallback) | D | Modulus | Fires |
|---|---|---|---|--:|---|---|
| guard | `eco-12@babybear` | complete | Wiedemann | 1024 | narrow | no |
| guard | `eco-13@babybear` | complete | Wiedemann | 2048 | narrow | no |
| guard | `eco-14@babybear` | complete | Wiedemann | 4096 | narrow | no |
| guard | `gen-chandrasekhar-h-11@babybear` | complete | Wiedemann | 2048 | narrow | no |
| guard | `gen-chandrasekhar-h-12@babybear` | complete | Wiedemann | 4096 | narrow | no |
| guard | `gen-chandrasekhar-h-13@babybear` | complete | Wiedemann | 8192 | narrow | no |
| guard | `gen-chandrasekhar-h-14@babybear` | stopped: timeout | None | 16384 | narrow | unknown |
| guard | `katsura-12@babybear` | complete | Wiedemann | 2048 | narrow | no |
| guard | `katsura-13@babybear` | complete | Wiedemann | 4096 | narrow | no |
| guard | `mq-full-11-s0@babybear` | complete | Wiedemann | 2048 | narrow | no |
| guard | `mq-full-12-s0@babybear` | complete | Wiedemann | 4096 | narrow | no |
| guard | `noon-9@babybear` | stopped: timeout | None (NonCyclicProjection) | 19665 | narrow | **yes** |
| guard | `noon-10@babybear` | stopped: internal-limit-refusal | None (NonCyclicProjection) | 59029 | narrow | no |
| guard | `eco-12@w59` | complete | Wiedemann | 1024 | wide | no |
| guard | `eco-13@w59` | complete | Wiedemann | 2048 | wide | no |
| guard | `gen-chandrasekhar-h-11@w59` | complete | Wiedemann | 2048 | wide | no |
| guard | `gen-chandrasekhar-h-12@w59` | complete | Wiedemann | 4096 | wide | no |
| guard | `gen-chandrasekhar-h-13@w59` | complete | Wiedemann | 8192 | wide | no |
| guard | `katsura-12@w59` | complete | Wiedemann | 2048 | wide | no |
| guard | `katsura-13@w59` | complete | Wiedemann | 4096 | wide | no |
| guard | `mq-full-11-s0@w59` | complete | Wiedemann | 2048 | wide | no |
| guard | `mq-full-12-s0@w59` | complete | Wiedemann | 4096 | wide | no |
| guard | `noon-9@w59` | stopped: timeout | None (NonCyclicProjection) | 19665 | wide | **yes** |
| guard | `noon-10@w59` | stopped: internal-limit-refusal | None (NonCyclicProjection) | 59029 | wide | no |
| panel | `bilinear-4x12-s1@babybear` | complete | Classical (DenseOperator) | 1820 | narrow | no |
| panel | `mq-full-14-s0@babybear` | stopped: timeout | None | 16384 | narrow | unknown |
| panel | `poseidon2-air-chain-1@babybear` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `poseidon2-air-chain-2@babybear` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `poseidon2-air-chain-3@babybear` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `poseidon2-air-chain-4@babybear` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `gamba-minrank_d_3_p_2_q_8_r_2-15` | stopped: timeout | None | 17496 | narrow | unknown |
| panel | `mq-dense-20-s1020@gf31` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `mq-dense-20-s20@gf31` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| panel | `mq-full-13-s0@goldilocks` | complete | Wiedemann | 8192 | wide | no |
| panel | `poseidon2-rf2-rp3-s0@goldilocks` | stopped: timeout | None | None | wide | unknown |
| panel | `mq-dense-20-s20@m31` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| point | `conv-katsura-13@wide64` | complete | Wiedemann | 4096 | wide | no |
| point | `mq-dense-14-s14@m31` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| point | `mq-dense-18-s18@gf31` | complete | Classical (SmallQuotient) | 1 | narrow | no |
| point | `pt-poseidon2-rf2-rp2-s0@goldilocks` | complete | Wiedemann | 2401 | wide | no |
| point | `pt-poseidon2-rf2-rp2-s0@koalabear` | complete | Classical (DenseOperator) | 729 | narrow | no |
| point | `pt-poseidon2-rf2-rp2-s1@koalabear` | complete | Classical (DenseOperator) | 729 | narrow | no |
| point | `pt-poseidon2-rf2-rp3-s8014@goldilocks` | stopped: timeout | None | None | wide | unknown |

43 rows: 36 no, 2 yes (noon-9@babybear, noon-9@w59), 5 unknown.

## 2. A/B

Median seconds of the call (and of the dependence stage), then median paired ratios of the call with [least, greatest] and (pairs). `team` is the lex reply's `fglm.dependence_team` by arm.

| Group | Row | Workers | D, route; team | Arm: call s (dependence s) | rule ÷ off | team16 ÷ off | off ÷ base | rule ÷ base | Answers |
|---|---|--:|---|---|---|---|---|---|---|
| blocking | `pt-poseidon2-rf2-rp2-s0@koalabear` | 8 | point task | `base` 0.763 (0.111); `off` 0.751 (0.111); `rule` 0.755 (0.111); `team16` 0.855 (0.202) | 1.003 [0.956, 1.010] (9) | 1.129 [1.039, 1.194] (9) | 0.997 [0.970, 1.069] (9) | 0.995 [0.948, 1.077] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s0@koalabear` | 32 | point task | `base` 0.678 (0.115); `off` 0.700 (0.114); `rule` 0.682 (0.113); `team16` 0.807 (0.220) | 0.980 [0.917, 1.038] (9) | 1.137 [0.992, 1.205] (9) | 1.019 [0.953, 1.174] (9) | 1.048 [0.934, 1.211] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s1@koalabear` | 8 | point task | `base` 0.674 (0.105); `off` 0.674 (0.106); `rule` 0.674 (0.106); `team16` 0.719 (0.152) | 0.999 [0.964, 1.070] (9) | 1.067 [1.009, 1.115] (9) | 1.004 [0.974, 1.118] (9) | 1.008 [0.970, 1.078] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s1@koalabear` | 32 | point task | `base` 0.699 (0.110); `off` 0.743 (0.109); `rule` 0.713 (0.110); `team16` 0.754 (0.233) | 1.009 [0.933, 1.083] (9) | 1.139 [0.748, 1.400] (9) | 0.994 [0.918, 1.435] (9) | 0.998 [0.935, 1.339] (9) | one |
| wide | `eco-12@w59` | 16 | 1024, Classical; `off` 1, `rule` 16, `team16` 16 | `off` 3.109 (1.530); `rule` 2.665 (1.012); `team16` 2.708 (0.982) | 0.859 [0.801, 0.932] (5) | 0.870 [0.800, 0.908] (5) | — | — | one |
| wide | `katsura-12@w59` | 16 | 2048, Classical; `off` 1, `rule` 16, `team16` 16 | `off` 18.632 (14.610); `rule` 8.364 (4.266); `team16` 7.870 (4.031) | 0.448 [0.430, 0.467] (2) | 0.422 [0.418, 0.426] (2) | — | — | one |

## 3. The first read, at `11eecaf2`: the narrow dimension was 4,096

The same arms on the first candidate binary, whose rule differs only in `DEPENDENCE_TEAM_NARROW_DIMENSION`. Its `team16` columns are what moved that dimension to 2,048.

| Group | Row | Workers | D, route; team | Arm: call s (dependence s) | rule ÷ off | team16 ÷ off | off ÷ base | rule ÷ base | Answers |
|---|---|--:|---|---|---|---|---|---|---|
| blocking | `pt-poseidon2-rf2-rp2-s0@koalabear` | 8 | point task | `base` 0.626 (0.101); `off` 0.627 (0.101); `rule` 0.625 (0.100); `team16` 0.670 (0.144) | 0.998 [0.996, 1.012] (9) | 1.069 [1.066, 1.078] (9) | 0.999 [0.997, 1.008] (9) | 0.998 [0.995, 1.010] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s0@koalabear` | 32 | point task | `base` 0.540 (0.104); `off` 0.540 (0.104); `rule` 0.539 (0.104); `team16` 0.588 (0.150) | 1.001 [0.983, 1.006] (9) | 1.089 [1.066, 1.116] (9) | 0.998 [0.992, 1.015] (9) | 0.998 [0.988, 1.013] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s1@koalabear` | 8 | point task | `base` 0.626 (0.101); `off` 0.626 (0.101); `rule` 0.626 (0.101); `team16` 0.669 (0.144) | 1.000 [0.995, 1.006] (9) | 1.069 [1.065, 1.076] (9) | 1.000 [0.994, 1.003] (9) | 1.000 [0.994, 1.003] (9) | one |
| blocking | `pt-poseidon2-rf2-rp2-s1@koalabear` | 32 | point task | `base` 0.539 (0.104); `off` 0.540 (0.104); `rule` 0.542 (0.104); `team16` 0.586 (0.150) | 0.996 [0.984, 1.013] (9) | 1.084 [1.071, 1.160] (9) | 1.009 [0.984, 1.025] (9) | 1.005 [0.982, 1.022] (9) | one |
| wide | `eco-12@w59` | 16 | 1024, Classical; `off` 1, `rule` 16, `team16` 16 | `off` 2.370 (1.291); `rule` 1.754 (0.680); `team16` 1.730 (0.655) | 0.738 [0.678, 0.765] (5) | 0.731 [0.695, 0.765] (5) | — | — | one |
| wide | `katsura-12@w59` | 16 | 2048, Classical; `off` 1, `rule` 16, `team16` 16 | `off` 17.307 (13.964); `rule` 6.181 (2.770); `team16` 6.100 (2.698) | 0.375 [0.350, 0.382] (5) | 0.366 [0.348, 0.381] (5) | — | — | one |
| narrow | `eco-12@babybear` | 16 | 1024, Classical; `off` 1, `rule` 1, `team16` 16 | `off` 1.231 (0.268); `rule` 1.226 (0.268); `team16` 1.341 (0.400) | 0.992 [0.980, 1.000] (5) | 1.091 [1.042, 1.117] (5) | — | — | one |
| narrow | `katsura-12@babybear` | 16 | 2048, Classical; `off` 1, `rule` 1, `team16` 16 | `off` 5.176 (2.068); `rule` 5.209 (2.067); `team16` 4.638 (1.474) | 1.000 [0.982, 1.011] (5) | 0.897 [0.858, 0.958] (5) | — | — | one |
| narrow | `katsura-13@babybear` | 16 | 4096, Classical; `off` 1, `rule` 16, `team16` 16 | `off` 56.853 (26.499); `rule` 42.180 (11.371); `team16` 41.071 (10.511) | 0.766 [0.742, 0.776] (3) | 0.722 [0.699, 0.763] (3) | — | — | one |
| held | `bilinear-4x12-s1@babybear` | 8 | 1820, Classical; `off` 1, `rule` 1, `team16` 16 | `off` 30.081 (2.245); `rule` 31.077 (2.275); `team16` 29.099 (1.381) | 0.993 [0.981, 1.033] (3) | 0.967 [0.940, 0.993] (3) | — | — | one |
