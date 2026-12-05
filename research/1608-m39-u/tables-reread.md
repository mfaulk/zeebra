## Session

Job `d9a4df80785a`: 450 attempts, 450 completed, 47 flagged (bench clock kHz is off the session median ×47; rest load >= ×1); void: False. First attempt 2026-12-05T00:28:16.470Z, last ended 2026-12-05T01:26:44.667Z.

## The clock, by repetition

Median effective clock of the attempts of a repetition, and the widest gap between two arms of one row inside it. The rule flags an attempt more than 3% off the median of its own arm and row across the session.

| Repetition | Started | Median GHz | Lowest | Highest | Flagged | Widest gap inside a row |
|--:|---|--:|--:|--:|--:|--:|
| 0 | 00:28:16 | 4.003 | 3.770 | 4.211 | 15 of 45 | 6.2% |
| 1 | 00:34:15 | 4.033 | 3.819 | 4.151 | 4 of 45 | 5.8% |
| 2 | 00:40:11 | 4.023 | 3.842 | 4.165 | 8 of 45 | 5.4% |
| 3 | 00:46:06 | 3.990 | 3.793 | 4.147 | 13 of 45 | 5.5% |
| 4 | 00:52:03 | 4.051 | 3.752 | 4.258 | 2 of 45 | 7.9% |
| 5 | 00:57:53 | 4.133 | 3.963 | 4.233 | 0 of 45 | 3.1% |
| 6 | 01:03:39 | 4.135 | 3.812 | 4.260 | 1 of 45 | 8.3% |
| 7 | 01:09:24 | 4.136 | 3.967 | 4.278 | 1 of 45 | 3.5% |
| 8 | 01:15:13 | 4.131 | 3.747 | 4.265 | 1 of 45 | 9.7% |
| 9 | 01:20:59 | 4.128 | 3.890 | 4.267 | 2 of 45 | 4.8% |

## Controls

| Row | `off` (s) | A/A: `off ÷ off-aa` [95%] | pairs | `z0 ÷ off` [95%] | pairs | `z0 ÷ flat` [95%] | `z0 ÷ flat-pk` [95%] |
|---|--:|---|--:|---|--:|---|---|
| gen-chandrasekhar-h-11 | 0.681 | 1.019 [1.005, 1.024] | 8 | – | – | – | – |
| katsura-12 | 1.576 | – | – | 0.995 [0.979, 1.021] | 8 | 1.053 [1.034, 1.054] | 1.057 [1.039, 1.072] |
| eco-12 | 0.996 | – | – | 0.988 [0.974, 1.056] | 6 | 1.048 [1.012, 1.058] | 1.028 [1.027, 1.052] |
| mq-full-11-s0 | 0.942 | 1.005 [0.988, 1.023] | 9 | 0.992 [0.976, 1.008] | 8 | 1.049 [1.028, 1.064] | 1.069 [1.061, 1.089] |

## The four arms, by row

Speedups: baseline ÷ candidate, median of per-repetition ratios [95%].

| Row | `off` (s) | pairs | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` | Product of the two |
|---|--:|--:|---|---|---|---|--:|
| gen-chandrasekhar-h-11 | 0.681 | 6 | 1.052 [1.049, 1.067] | 1.038 [1.014, 1.056] | 0.985 [0.977, 1.001] | 1.038 [1.007, 1.050] | 1.092 |
| gen-chandrasekhar-h-12 | 3.192 | 9 | 1.011 [0.990, 1.013] | 1.031 [1.007, 1.035] | 1.031 [1.016, 1.041] | 1.029 [1.026, 1.053] | 1.043 |
| gen-chandrasekhar-h-13 | 16.398 | 10 | 1.031 [1.027, 1.040] | 1.047 [1.036, 1.054] | 1.025 [1.022, 1.031] | 1.060 [1.056, 1.070] | 1.080 |
| katsura-12 | 1.576 | 8 | 1.023 [1.011, 1.049] | 1.045 [1.031, 1.076] | 1.034 [1.026, 1.053] | 1.061 [1.035, 1.087] | 1.069 |
| katsura-13 | 12.159 | 9 | 1.025 [1.022, 1.037] | 1.048 [1.041, 1.055] | 1.028 [1.020, 1.040] | 1.056 [1.051, 1.064] | 1.074 |
| eco-12 | 0.996 | 6 | 1.021 [1.005, 1.040] | 1.040 [1.027, 1.057] | 1.021 [1.005, 1.022] | 1.041 [1.024, 1.053] | 1.062 |
| eco-13 | 6.275 | 9 | 1.033 [1.025, 1.038] | 1.040 [1.025, 1.047] | 1.016 [1.005, 1.025] | 1.050 [1.037, 1.065] | 1.074 |
| mq-full-11-s0 | 0.942 | 6 | 1.061 [1.050, 1.076] | 1.053 [1.041, 1.073] | 1.013 [0.999, 1.033] | 1.085 [1.068, 1.096] | 1.118 |
| mq-full-12-s0 | 6.453 | 7 | 1.005 [1.001, 1.016] | 1.039 [1.034, 1.044] | 1.023 [1.022, 1.034] | 1.039 [1.026, 1.044] | 1.044 |
| noon-9 | 0.931 | 8 | 0.990 [0.977, 1.000] | 0.985 [0.976, 1.004] | 0.996 [0.983, 1.026] | 0.998 [0.968, 1.011] | 0.976 |

## The rules

### U's go rule, packed keys off: `off ÷ flat` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.039 [1.028, 1.045] | 1.031 (gen-chandrasekhar-h-12) | 0.000 | yes |
| Katsura | 2 | 1.046 [1.037, 1.062] | 1.045 (katsura-12) | 0.000 | yes |
| Eco | 2 | 1.040 [1.028, 1.049] | 1.040 (eco-12) | 0.000 | yes |
| dense MQ | 2 | 1.046 [1.040, 1.056] | 1.039 (mq-full-12-s0) | 0.000 | yes |
| Noon | 1 | 0.985 [0.976, 1.004] | 0.985 (noon-9) | 0.045 | no |

Families passing: 4 (Chandrasekhar-H, Katsura, Eco, dense MQ); the rule needs 2. **PASS.**

### U's go rule, packed keys on: `pk ÷ flat-pk` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.013 [1.008, 1.021] | 0.985 (gen-chandrasekhar-h-11) | 0.017 | no |
| Katsura | 2 | 1.031 [1.025, 1.038] | 1.028 (katsura-13) | 0.000 | yes |
| Eco | 2 | 1.018 [1.009, 1.020] | 1.016 (eco-13) | 0.012 | no |
| dense MQ | 2 | 1.018 [1.011, 1.030] | 1.013 (mq-full-11-s0) | 0.012 | no |
| Noon | 1 | 0.996 [0.983, 1.026] | 0.996 (noon-9) | 0.034 | no |

Families passing: 1 (Katsura); the rule needs 2. **FAIL.**

**U's go rule: PASS** (keys off: pass; keys on: fail).

### `packed_keys` alone: `off ÷ pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.031 [1.025, 1.038] | 1.011 (gen-chandrasekhar-h-12) | 0.019 | no |
| Katsura | 2 | 1.024 [1.018, 1.037] | 1.023 (katsura-12) | 0.026 | no |
| Eco | 2 | 1.027 [1.019, 1.036] | 1.021 (eco-12) | 0.023 | no |
| dense MQ | 2 | 1.033 [1.027, 1.042] | 1.005 (mq-full-12-s0) | 0.017 | no |
| Noon | 1 | 0.990 [0.977, 1.000] | 0.990 (noon-9) | 0.060 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

### Both mechanisms (reported, no rule): `off ÷ flat-pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.042 [1.036, 1.053] | 1.029 (gen-chandrasekhar-h-12) | 0.008 | no |
| Katsura | 2 | 1.058 [1.046, 1.073] | 1.056 (katsura-13) | 0.000 | yes |
| Eco | 2 | 1.046 [1.036, 1.053] | 1.041 (eco-12) | 0.004 | no |
| dense MQ | 2 | 1.062 [1.053, 1.068] | 1.039 (mq-full-12-s0) | 0.000 | yes |
| Noon | 1 | 0.998 [0.968, 1.011] | 0.998 (noon-9) | 0.052 | no |

Families passing: 2 (Katsura, dense MQ); the rule needs 2. **PASS.**

**`packed_keys` at 1.05×: FAIL.**

## The symbolic stage

| Row | Symbolic, of the call (`off`) | `off ÷ pk` | `off ÷ flat` | `off ÷ flat-pk` | Rows served | Terms served |
|---|--:|---|---|---|--:|--:|
| gen-chandrasekhar-h-11 | 19.4% | 1.211 [1.194, 1.252] | 1.138 [1.123, 1.164] | 1.304 [1.275, 1.365] | 58.0% | 51.9% |
| gen-chandrasekhar-h-12 | 15.6% | 1.095 [1.067, 1.113] | 1.252 [1.012, 1.292] | 1.357 [1.327, 1.400] | 60.7% | 54.5% |
| gen-chandrasekhar-h-13 | 14.4% | 1.228 [1.205, 1.242] | 1.430 [1.413, 1.451] | 1.654 [1.623, 1.712] | 63.3% | 57.0% |
| katsura-12 | 15.7% | 1.108 [1.085, 1.199] | 1.345 [1.287, 1.470] | 1.458 [1.410, 1.606] | 65.4% | 64.9% |
| katsura-13 | 12.4% | 1.256 [1.222, 1.288] | 1.633 [1.615, 1.683] | 1.848 [1.804, 1.888] | 68.0% | 68.2% |
| eco-12 | 15.1% | 1.081 [1.043, 1.173] | 1.217 [1.168, 1.352] | 1.272 [1.243, 1.397] | 64.0% | 52.4% |
| eco-13 | 13.3% | 1.293 [1.265, 1.316] | 1.314 [1.299, 1.322] | 1.520 [1.508, 1.573] | 63.9% | 51.8% |
| mq-full-11-s0 | 17.5% | 1.385 [1.338, 1.413] | 1.367 [1.325, 1.386] | 1.674 [1.642, 1.703] | 54.4% | 58.4% |
| mq-full-12-s0 | 10.1% | 1.059 [1.045, 1.075] | 1.437 [1.410, 1.467] | 1.500 [1.466, 1.514] | 55.3% | 60.1% |
| noon-9 | 46.3% | 0.981 [0.963, 0.991] | 0.992 [0.975, 1.004] | 0.996 [0.946, 1.024] | 49.9% | 33.6% |

## Peak memory

Median `call_peak_rss_bytes`, MiB, and each arm ÷ `off`. The buffer is its own peak (two arenas and the slot table); `unbuffered` counts rows its budget turned away.

| Row | `z0` | `off` | `pk` | `flat` | `flat-pk` | `pk ÷ off` | `flat ÷ off` | `flat-pk ÷ off` | Buffer peak | Unbuffered |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | – | 101 | 102 | 115 | 115 | 1.010 | 1.138 | 1.142 | 16 | 0 |
| gen-chandrasekhar-h-12 | – | 309 | 310 | 362 | 365 | 1.004 | 1.172 | 1.181 | 64 | 0 |
| gen-chandrasekhar-h-13 | – | 1144 | 1149 | 1338 | 1341 | 1.004 | 1.169 | 1.172 | 257 | 0 |
| katsura-12 | 164 | 166 | 166 | 204 | 206 | 1.002 | 1.228 | 1.240 | 64 | 0 |
| katsura-13 | – | 680 | 679 | 845 | 847 | 1.000 | 1.243 | 1.246 | 256 | 0 |
| eco-12 | 64 | 64 | 66 | 76 | 77 | 1.022 | 1.177 | 1.201 | 12 | 0 |
| eco-13 | – | 222 | 225 | 273 | 276 | 1.016 | 1.232 | 1.243 | 80 | 0 |
| mq-full-11-s0 | 149 | 150 | 149 | 169 | 170 | 0.998 | 1.133 | 1.135 | 32 | 0 |
| mq-full-12-s0 | – | 493 | 494 | 566 | 567 | 1.002 | 1.149 | 1.149 | 128 | 0 |
| noon-9 | – | 223 | 237 | 246 | 261 | 1.063 | 1.105 | 1.169 | 35 | 0 |

## Digests and counters

450 completed attempts. One basis digest a row across every arm, `z0` included, and one set of work counters a row across the four arms.
