# M45 I, the integration read: tables (#2281)

366 attempts, 360 complete and unflagged, 6 flagged, 1704 s (0.47 h) of child wall against a budget of 21600 s.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `m45-i-guards` | `485c26f4994e` | publication | 288 | 283 | 1124 | 0.31 |
| `m45-i-h412` | `6712400e7acc` | publication | 18 | 18 | 343 | 0.10 |
| `m45-i-airpt` | `8344fad42b09` | publication | 36 | 36 | 223 | 0.06 |
| `m45-i-guards-short` | `901b72eaddfc` | publication | 24 | 23 | 15 | 0.00 |
| **total** | | | 366 | 360 | 1704 | 0.47 |

## 1. Ratios

`rc` is the release candidate with no flag, `final` the final tree with no flag, `z0` Z0. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Guards: M40's 24 rows (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 8 | `rc` ÷ `z0` | 3 | 0.345 | 0.346 | 1.004 [0.988, 1.010] | 1.010 | 0.994 / 1.001 | pass |
| `babybear/eco-12` | 32 | `rc` ÷ `z0` | 5 | 0.499 | 0.498 | 0.993 [0.993, 1.024] | 1.024 | 1.047 / 1.070 | pass |
| `babybear/eco-13` | 8 | `rc` ÷ `z0` | 3 | 1.586 | 1.590 | 1.003 [0.989, 1.006] | 1.006 | 0.996 / 1.001 | pass |
| `babybear/eco-13` | 32 | `rc` ÷ `z0` | 3 | 1.682 | 1.652 | 0.981 [0.980, 1.001] | 1.001 | 0.981 / 1.006 | pass |
| `babybear/eco-14` | 8 | `rc` ÷ `z0` | 3 | 9.476 | 9.488 | 1.002 [1.001, 1.002] | 1.002 | 0.996 / 0.996 | pass |
| `babybear/eco-14` | 32 | `rc` ÷ `z0` | 3 | 8.365 | 8.328 | 0.998 [0.992, 1.001] | 1.001 | 0.998 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `rc` ÷ `z0` | 3 | 0.272 | 0.271 | 0.996 [0.988, 1.005] | 1.005 | 0.993 / 1.021 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `rc` ÷ `z0` | 4 | 0.326 | 0.321 | 0.991 [0.944, 0.996] | 0.996 | 0.983 / 1.009 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `rc` ÷ `z0` | 3 | 1.069 | 1.068 | 0.999 [0.998, 0.999] | 0.999 | 0.999 / 1.012 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `rc` ÷ `z0` | 3 | 0.963 | 0.964 | 1.002 [0.992, 1.003] | 1.003 | 1.004 / 1.025 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `rc` ÷ `z0` | 3 | 4.321 | 4.277 | 0.991 [0.990, 0.993] | 0.993 | 0.997 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `rc` ÷ `z0` | 3 | 3.474 | 3.494 | 1.002 [1.001, 1.007] | 1.007 | 1.017 / 1.025 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `rc` ÷ `z0` | 3 | 18.870 | 19.032 | 1.009 [1.006, 1.009] | 1.009 | 1.000 / 1.004 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `rc` ÷ `z0` | 3 | 14.205 | 14.268 | 1.007 [1.000, 1.038] | 1.038 | 1.005 / 1.022 | pass |
| `babybear/katsura-12` | 8 | `rc` ÷ `z0` | 3 | 0.356 | 0.359 | 1.010 [0.994, 1.016] | 1.016 | 1.001 / 1.009 | pass |
| `babybear/katsura-12` | 32 | `rc` ÷ `z0` | 5 | 0.376 | 0.374 | 0.994 [0.962, 1.007] | 1.007 | 0.995 / 1.012 | pass |
| `babybear/katsura-13` | 8 | `rc` ÷ `z0` | 3 | 1.593 | 1.589 | 0.996 [0.987, 0.999] | 0.999 | 0.998 / 1.079 | pass |
| `babybear/katsura-13` | 32 | `rc` ÷ `z0` | 3 | 1.351 | 1.346 | 0.986 [0.975, 1.000] | 1.000 | 1.009 / 1.013 | pass |
| `babybear/mq-full-11-s0` | 8 | `rc` ÷ `z0` | 3 | 0.229 | 0.227 | 0.994 [0.992, 0.996] | 0.996 | 1.014 / 1.015 | pass |
| `babybear/mq-full-11-s0` | 32 | `rc` ÷ `z0` | 3 | 0.248 | 0.237 | 0.957 [0.948, 0.982] | 0.982 | 0.960 / 0.983 | pass |
| `babybear/mq-full-12-s0` | 8 | `rc` ÷ `z0` | 3 | 1.215 | 1.215 | 1.002 [0.995, 1.002] | 1.002 | 1.003 / 1.005 | pass |
| `babybear/mq-full-12-s0` | 32 | `rc` ÷ `z0` | 3 | 0.782 | 0.762 | 0.975 [0.971, 0.978] | 0.978 | 0.996 / 1.002 | pass |
| `babybear/noon-10` | 8 | `rc` ÷ `z0` | 3 | 3.306 | 3.263 | 0.988 [0.985, 1.004] | 1.004 | 0.990 / 0.998 | pass |
| `babybear/noon-10` | 32 | `rc` ÷ `z0` | 3 | 3.541 | 3.511 | 0.987 [0.984, 0.995] | 0.995 | 0.991 / 0.994 | pass |
| `babybear/noon-9` | 8 | `rc` ÷ `z0` | 3 | 0.540 | 0.528 | 0.978 [0.978, 1.002] | 1.002 | 1.002 / 1.003 | pass |
| `babybear/noon-9` | 32 | `rc` ÷ `z0` | 3 | 0.648 | 0.643 | 0.992 [0.988, 0.998] | 0.998 | 1.004 / 1.031 | pass |
| `w59/eco-12` | 8 | `rc` ÷ `z0` | 3 | 0.455 | 0.455 | 1.000 [0.994, 1.005] | 1.005 | 0.983 / 0.999 | pass |
| `w59/eco-12` | 32 | `rc` ÷ `z0` | 3 | 0.531 | 0.531 | 1.001 [0.991, 1.003] | 1.003 | 1.014 / 1.020 | pass |
| `w59/eco-13` | 8 | `rc` ÷ `z0` | 3 | 2.596 | 2.591 | 0.998 [0.997, 0.999] | 0.999 | 0.976 / 1.000 | pass |
| `w59/eco-13` | 32 | `rc` ÷ `z0` | 3 | 2.186 | 2.173 | 0.992 [0.985, 1.001] | 1.001 | 1.000 / 1.011 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `rc` ÷ `z0` | 3 | 0.289 | 0.287 | 0.992 [0.989, 0.992] | 0.992 | 0.996 / 1.019 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `rc` ÷ `z0` | 3 | 0.347 | 0.340 | 0.978 [0.967, 0.983] | 0.983 | 1.018 / 1.024 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `rc` ÷ `z0` | 3 | 1.120 | 1.116 | 0.997 [0.996, 0.998] | 0.998 | 1.008 / 1.028 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `rc` ÷ `z0` | 3 | 1.030 | 1.027 | 0.997 [0.996, 1.010] | 1.010 | 1.001 / 1.009 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `rc` ÷ `z0` | 3 | 4.978 | 4.970 | 1.000 [0.997, 1.001] | 1.001 | 1.005 / 1.015 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `rc` ÷ `z0` | 3 | 3.791 | 3.767 | 0.994 [0.990, 0.994] | 0.994 | 0.995 / 1.000 | pass |
| `w59/katsura-12` | 8 | `rc` ÷ `z0` | 3 | 0.534 | 0.533 | 0.997 [0.997, 1.002] | 1.002 | 0.985 / 0.994 | pass |
| `w59/katsura-12` | 32 | `rc` ÷ `z0` | 5 | 0.411 | 0.405 | 0.985 [0.966, 1.000] | 1.000 | 1.003 / 1.033 | pass |
| `w59/katsura-13` | 8 | `rc` ÷ `z0` | 3 | 3.122 | 3.113 | 0.997 [0.994, 0.999] | 0.999 | 0.995 / 1.007 | pass |
| `w59/katsura-13` | 32 | `rc` ÷ `z0` | 3 | 1.596 | 1.579 | 0.992 [0.980, 0.994] | 0.994 | 0.999 / 1.006 | pass |
| `w59/mq-full-11-s0` | 8 | `rc` ÷ `z0` | 3 | 0.458 | 0.455 | 0.993 [0.992, 0.997] | 0.997 | 1.003 / 1.004 | pass |
| `w59/mq-full-11-s0` | 32 | `rc` ÷ `z0` | 3 | 0.297 | 0.283 | 0.951 [0.943, 0.978] | 0.978 | 0.997 / 1.093 | pass |
| `w59/mq-full-12-s0` | 8 | `rc` ÷ `z0` | 3 | 2.802 | 2.793 | 0.997 [0.996, 0.997] | 0.997 | 1.003 / 1.004 | pass |
| `w59/mq-full-12-s0` | 32 | `rc` ÷ `z0` | 3 | 1.106 | 1.099 | 0.999 [0.971, 1.000] | 1.000 | 0.991 / 0.997 | pass |
| `w59/noon-10` | 8 | `rc` ÷ `z0` | 3 | 3.477 | 3.437 | 0.985 [0.980, 0.988] | 0.988 | 0.998 / 0.998 | pass |
| `w59/noon-10` | 32 | `rc` ÷ `z0` | 3 | 3.692 | 3.642 | 0.986 [0.981, 0.988] | 0.988 | 0.998 / 0.999 | pass |
| `w59/noon-9` | 8 | `rc` ÷ `z0` | 3 | 0.552 | 0.549 | 0.987 [0.986, 1.012] | 1.012 | 1.003 / 1.009 | pass |
| `w59/noon-9` | 32 | `rc` ÷ `z0` | 3 | 0.672 | 0.672 | 1.000 [0.977, 1.017] | 1.017 | 1.043 / 1.061 | pass |

- `rc` ÷ `z0`: 48 cells; worst 1.010 (`babybear/katsura-12` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.047, worst pair peak 1.093.

### Bilinear 4×12, held out (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 3 | 29.750 | 16.966 | 0.570 [0.569, 0.571] | 0.571 | 0.991 / 0.992 | pass |
| `babybear/bilinear-4x12-s8014` | 8 | `rc` ÷ `final` | 3 | 16.966 | 16.914 | 0.997 [0.996, 0.998] | 0.998 | 0.997 / 1.002 | pass |
| `babybear/bilinear-4x12-s8014` | 8 | `rc` ÷ `z0` | 3 | 29.750 | 16.914 | 0.568 [0.568, 0.570] | 0.570 | 0.989 / 0.992 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 3 | 21.718 | 11.377 | 0.524 [0.516, 0.526] | 0.526 | 1.001 / 1.002 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `rc` ÷ `final` | 3 | 11.377 | 11.389 | 1.003 [1.000, 1.011] | 1.011 | 0.998 / 1.002 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `rc` ÷ `z0` | 3 | 21.718 | 11.389 | 0.524 [0.517, 0.532] | 0.532 | 1.000 / 1.003 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.570 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.002.
- `rc` ÷ `final`: 2 cells; worst 1.003 (`babybear/bilinear-4x12-s8014` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.998, worst pair peak 1.002.
- `rc` ÷ `z0`: 2 cells; worst 0.568 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.003.

### AIR chain heights 1 and 2, point (`airpt`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `final` ÷ `z0` | 3 | 0.804 | 0.059 | 0.073 [0.072, 0.073] | 0.073 | 0.954 / 0.954 | pass |
| `babybear/poseidon2-air-chain-1` | 8 | `rc` ÷ `final` | 3 | 0.059 | 0.059 | 1.000 [0.994, 1.017] | 1.017 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-1` | 8 | `rc` ÷ `z0` | 3 | 0.804 | 0.059 | 0.073 [0.073, 0.073] | 0.073 | 0.954 / 0.954 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `final` ÷ `z0` | 3 | 0.811 | 0.059 | 0.072 [0.072, 0.073] | 0.073 | 0.955 / 0.955 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `rc` ÷ `final` | 3 | 0.059 | 0.059 | 1.003 [0.994, 1.019] | 1.019 | 1.000 / 1.001 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `rc` ÷ `z0` | 3 | 0.811 | 0.059 | 0.072 [0.072, 0.074] | 0.074 | 0.954 / 0.955 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `final` ÷ `z0` | 3 | 3.413 | 0.171 | 0.050 [0.050, 0.050] | 0.050 | 0.912 / 0.912 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `rc` ÷ `final` | 3 | 0.171 | 0.172 | 1.005 [0.994, 1.030] | 1.030 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `rc` ÷ `z0` | 3 | 3.413 | 0.172 | 0.050 [0.050, 0.052] | 0.052 | 0.912 / 0.912 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `final` ÷ `z0` | 3 | 3.426 | 0.170 | 0.050 [0.050, 0.050] | 0.050 | 0.911 / 0.912 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `rc` ÷ `final` | 3 | 0.170 | 0.173 | 1.015 [1.003, 1.018] | 1.018 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `rc` ÷ `z0` | 3 | 3.426 | 0.173 | 0.050 [0.050, 0.051] | 0.051 | 0.912 / 0.912 | pass |

- `final` ÷ `z0`: 4 cells; worst 0.073 (`babybear/poseidon2-air-chain-1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.955, worst pair peak 0.955.
- `rc` ÷ `final`: 4 cells; worst 1.015 (`babybear/poseidon2-air-chain-2` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.001.
- `rc` ÷ `z0`: 4 cells; worst 0.073 (`babybear/poseidon2-air-chain-1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.954, worst pair peak 0.955.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `final` | 3 | 16.966 | 11.377 | 0.670 [0.669, 0.671] | 0.671 |
| `babybear/bilinear-4x12-s8014` | `rc` | 3 | 16.914 | 11.389 | 0.674 [0.673, 0.680] | 0.680 |
| `babybear/bilinear-4x12-s8014` | `z0` | 3 | 29.750 | 21.718 | 0.730 [0.726, 0.742] | 0.742 |

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `airpt` | `babybear/poseidon2-air-chain-1` | one digest (arms that return one) (3 arms) | found; one point | - |
| `airpt` | `babybear/poseidon2-air-chain-2` | one digest (arms that return one) (3 arms) | found; one point | - |
| `guard` | `babybear/eco-12` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/eco-13` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/eco-14` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-11` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-12` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-13` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-14` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/katsura-12` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/katsura-13` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/mq-full-11-s0` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/mq-full-12-s0` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/noon-10` | one digest (2 arms) | - | does not fire |
| `guard` | `babybear/noon-9` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/eco-12` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/eco-13` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-11` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-12` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-13` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/katsura-12` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/katsura-13` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/mq-full-11-s0` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/mq-full-12-s0` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/noon-10` | one digest (2 arms) | - | does not fire |
| `guard` | `w59/noon-9` | one digest (2 arms) | - | does not fire |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (3 arms) | - | fires |

## 3. Not timed

- babybear/eco-12 `guard-rc` w32 rep 485c26f4994e:0: complete, flagged ['bench clock 1726951 kHz is 3.6% off the session median']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep 485c26f4994e:0: complete, flagged ['bench clock 2039354 kHz is 3.3% off the session median']
- babybear/katsura-12 `guard-z0` w32 rep 485c26f4994e:0: complete, flagged ['bench clock 2848892 kHz is 3.8% off the session median']
- w59/katsura-12 `guard-z0` w32 rep 485c26f4994e:0: complete, flagged ['bench clock 2807961 kHz is 4.2% off the session median']
- w59/katsura-12 `guard-rc` w32 rep 485c26f4994e:0: complete, flagged ['bench clock 2791223 kHz is 3.7% off the session median']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep 901b72eaddfc:1: complete, flagged ['bench clock 2081718 kHz is 3.6% off the session median']
