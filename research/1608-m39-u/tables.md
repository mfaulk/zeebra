## Session

Job `319b56084eea`: 480 attempts, 480 completed, 168 flagged (bench clock kHz is off the session median ×168; sibling cpu busy ×1); void: True. First attempt 2026-12-04T22:12:38.786Z, last ended 2026-12-04T23:13:51.929Z.

## The clock, by repetition

Median effective clock of the attempts of a repetition, and the widest gap between two arms of one row inside it. The rule flags an attempt more than 3% off the median of its own arm and row across the session.

| Repetition | Started | Median GHz | Lowest | Highest | Flagged | Widest gap inside a row |
|--:|---|--:|--:|--:|--:|--:|
| 0 | 22:12:38 | 3.899 | 3.772 | 4.188 | 20 of 48 | 9.8% |
| 1 | 22:18:44 | 3.965 | 3.773 | 4.283 | 21 of 48 | 9.9% |
| 2 | 22:24:49 | 3.843 | 3.722 | 4.093 | 6 of 48 | 5.3% |
| 3 | 22:31:00 | 3.886 | 3.695 | 4.138 | 16 of 48 | 7.6% |
| 4 | 22:37:06 | 3.815 | 3.701 | 4.034 | 11 of 48 | 5.6% |
| 5 | 22:43:16 | 3.819 | 3.735 | 4.065 | 10 of 48 | 4.6% |
| 6 | 22:49:26 | 3.840 | 3.690 | 4.127 | 10 of 48 | 9.4% |
| 7 | 22:55:41 | 4.079 | 3.569 | 4.310 | 35 of 48 | 8.7% |
| 8 | 23:01:39 | 3.899 | 3.680 | 4.212 | 24 of 48 | 9.1% |
| 9 | 23:07:43 | 3.915 | 3.748 | 4.112 | 15 of 48 | 7.6% |

## Controls

| Row | `off` (s) | A/A: `off ÷ off-aa` [95%] | pairs | `z0 ÷ off` [95%] | pairs | `z0 ÷ flat` [95%] | `z0 ÷ flat-pk` [95%] |
|---|--:|---|--:|---|--:|---|---|
| gen-chandrasekhar-h-11 | 0.680 | 1.011 [0.975, 1.013] | 3 | – | – | – | – |
| gen-chandrasekhar-h-12 | 3.463 | – | – | 1.001 [0.992, 1.005] | 6 | 1.012 [0.993, 1.013] | 0.922 [0.918, 0.948] |
| katsura-12 | 1.673 | 1.001 [0.991, 1.004] | 7 | 0.989 [0.985, 0.997] | 7 | 1.013 [1.009, 1.032] | 0.928 [0.921, 0.934] |
| eco-12 | 1.080 | – | – | 0.998 [0.986, 1.003] | 8 | 1.004 [0.997, 1.009] | 0.898 [0.894, 0.902] |
| mq-full-11-s0 | 0.996 | 1.007 [0.997, 1.017] | 6 | 0.989 [0.983, 0.997] | 6 | 1.035 [1.021, 1.044] | 0.929 [0.925, 0.949] |
| noon-9 | 0.966 | – | – | 0.999 [0.985, 1.012] | 2 | 0.967 [0.944, 0.990] | 0.876 [0.869, 0.888] |

## The four arms, by row

Speedups: baseline ÷ candidate, median of per-repetition ratios [95%].

| Row | `off` (s) | pairs | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` | Product of the two |
|---|--:|--:|---|---|---|---|--:|
| gen-chandrasekhar-h-11 | 0.680 | 1 | 1.039 [1.026, 1.057] | 1.011 [0.998, 1.025] | 0.821 [0.821, 0.821] | 0.897 [0.868, 0.926] | 1.051 |
| gen-chandrasekhar-h-12 | 3.463 | 4 | 1.016 [1.007, 1.029] | 1.007 [1.002, 1.013] | 0.910 [0.908, 0.923] | 0.926 [0.910, 0.947] | 1.023 |
| gen-chandrasekhar-h-13 | 17.594 | 6 | 1.023 [1.004, 1.025] | 1.027 [1.014, 1.029] | 0.943 [0.934, 0.949] | 0.957 [0.925, 0.964] | 1.050 |
| katsura-12 | 1.673 | 6 | 1.021 [1.012, 1.025] | 1.025 [1.017, 1.030] | 0.918 [0.914, 0.926] | 0.933 [0.931, 0.943] | 1.046 |
| katsura-13 | 13.138 | 5 | 1.024 [1.010, 1.036] | 1.032 [1.026, 1.048] | 0.948 [0.941, 0.955] | 0.979 [0.957, 0.990] | 1.057 |
| eco-12 | 1.080 | 7 | 1.018 [1.009, 1.023] | 1.008 [0.998, 1.012] | 0.887 [0.887, 0.891] | 0.902 [0.896, 0.906] | 1.027 |
| eco-13 | 6.846 | 7 | 1.036 [1.025, 1.091] | 1.028 [1.011, 1.077] | 0.909 [0.907, 0.912] | 0.936 [0.934, 0.993] | 1.064 |
| mq-full-11-s0 | 0.996 | 5 | 1.059 [1.051, 1.078] | 1.043 [1.028, 1.062] | 0.888 [0.883, 0.895] | 0.941 [0.937, 0.956] | 1.105 |
| mq-full-12-s0 | 6.579 | 3 | 0.996 [0.974, 1.006] | 0.998 [0.852, 1.004] | 0.927 [0.912, 0.951] | 0.917 [0.903, 0.947] | 0.993 |
| noon-9 | 0.966 | 2 | 1.024 [1.000, 1.025] | 0.968 [0.933, 1.004] | 0.876 [0.868, 0.902] | 0.889 [0.877, 0.925] | 0.992 |

## The rules

### U's go rule, packed keys off: `off ÷ flat` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.015 [1.007, 1.021] | 1.007 (gen-chandrasekhar-h-12) | 0.015 | no |
| Katsura | 2 | 1.028 [1.022, 1.038] | 1.025 (katsura-12) | 0.002 | no |
| Eco | 2 | 1.018 [1.006, 1.042] | 1.008 (eco-12) | 0.012 | no |
| dense MQ | 2 | 1.020 [0.943, 1.029] | 0.998 (mq-full-12-s0) | 0.010 | no |
| Noon | 1 | 0.968 [0.933, 1.004] | 0.968 (noon-9) | 0.062 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

### U's go rule, packed keys on: `pk ÷ flat-pk` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 0.890 [0.887, 0.895] | 0.821 (gen-chandrasekhar-h-11) | 0.140 | no |
| Katsura | 2 | 0.933 [0.929, 0.939] | 0.918 (katsura-12) | 0.097 | no |
| Eco | 2 | 0.898 [0.897, 0.902] | 0.887 (eco-12) | 0.132 | no |
| dense MQ | 2 | 0.907 [0.898, 0.921] | 0.888 (mq-full-11-s0) | 0.123 | no |
| Noon | 1 | 0.876 [0.868, 0.902] | 0.876 (noon-9) | 0.154 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

**U's go rule: FAIL** (keys off: fail; keys on: fail).

### `packed_keys` alone: `off ÷ pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.026 [1.016, 1.033] | 1.016 (gen-chandrasekhar-h-12) | 0.024 | no |
| Katsura | 2 | 1.023 [1.015, 1.028] | 1.021 (katsura-12) | 0.027 | no |
| Eco | 2 | 1.027 [1.020, 1.052] | 1.018 (eco-12) | 0.023 | no |
| dense MQ | 2 | 1.027 [1.013, 1.036] | 0.996 (mq-full-12-s0) | 0.023 | no |
| Noon | 1 | 1.024 [1.000, 1.025] | 1.024 (noon-9) | 0.026 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

### Both mechanisms (reported, no rule): `off ÷ flat-pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 0.926 [0.909, 0.938] | 0.897 (gen-chandrasekhar-h-11) | 0.124 | no |
| Katsura | 2 | 0.956 [0.945, 0.965] | 0.933 (katsura-12) | 0.094 | no |
| Eco | 2 | 0.919 [0.916, 0.947] | 0.902 (eco-12) | 0.131 | no |
| dense MQ | 2 | 0.929 [0.920, 0.947] | 0.917 (mq-full-12-s0) | 0.121 | no |
| Noon | 1 | 0.889 [0.877, 0.925] | 0.889 (noon-9) | 0.161 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

**`packed_keys` at 1.05×: FAIL.**

## The symbolic stage

| Row | Symbolic, of the call (`off`) | `off ÷ pk` | `off ÷ flat` | `off ÷ flat-pk` | Rows served | Terms served |
|---|--:|---|---|---|--:|--:|
| gen-chandrasekhar-h-11 | 19.3% | 1.215 [1.202, 1.230] | 1.092 [1.087, 1.098] | 0.688 [0.666, 0.710] | 58.0% | 51.9% |
| gen-chandrasekhar-h-12 | 16.3% | 1.134 [1.093, 1.165] | 1.111 [1.059, 1.137] | 0.677 [0.656, 0.696] | 60.7% | 54.5% |
| gen-chandrasekhar-h-13 | 14.1% | 1.203 [1.183, 1.226] | 1.217 [1.168, 1.222] | 0.774 [0.748, 0.786] | 63.3% | 57.0% |
| katsura-12 | 15.3% | 1.108 [1.107, 1.175] | 1.158 [1.152, 1.177] | 0.682 [0.680, 0.694] | 65.4% | 64.9% |
| katsura-13 | 11.9% | 1.244 [1.228, 1.253] | 1.431 [1.412, 1.449] | 0.903 [0.885, 0.909] | 68.0% | 68.2% |
| eco-12 | 15.1% | 1.103 [1.066, 1.138] | 1.053 [1.033, 1.105] | 0.595 [0.580, 0.616] | 64.0% | 52.4% |
| eco-13 | 13.3% | 1.340 [1.317, 1.879] | 1.175 [1.144, 1.651] | 0.667 [0.663, 0.964] | 63.9% | 51.8% |
| mq-full-11-s0 | 17.2% | 1.392 [1.368, 1.406] | 1.315 [1.291, 1.337] | 0.765 [0.753, 0.772] | 54.4% | 58.4% |
| mq-full-12-s0 | 10.6% | 1.072 [1.048, 1.108] | 1.217 [1.114, 1.267] | 0.679 [0.634, 0.693] | 55.3% | 60.1% |
| noon-9 | 46.3% | 1.021 [1.000, 1.030] | 0.963 [0.921, 1.006] | 0.798 [0.773, 0.825] | 49.9% | 33.6% |

## Peak memory

Median `call_peak_rss_bytes`, MiB, and each arm ÷ `off`. The buffer is its own peak (two arenas and the slot table); `unbuffered` counts rows its budget turned away.

| Row | `z0` | `off` | `pk` | `flat` | `flat-pk` | `pk ÷ off` | `flat ÷ off` | `flat-pk ÷ off` | Buffer peak | Unbuffered |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | – | 100 | 101 | 115 | 114 | 1.005 | 1.147 | 1.143 | 16 | 0 |
| gen-chandrasekhar-h-12 | 307 | 309 | 309 | 362 | 363 | 1.001 | 1.172 | 1.176 | 64 | 0 |
| gen-chandrasekhar-h-13 | – | 1144 | 1148 | 1336 | 1341 | 1.003 | 1.168 | 1.173 | 257 | 0 |
| katsura-12 | 164 | 165 | 165 | 204 | 205 | 0.999 | 1.237 | 1.243 | 64 | 0 |
| katsura-13 | – | 679 | 679 | 844 | 843 | 0.999 | 1.243 | 1.242 | 256 | 0 |
| eco-12 | 63 | 64 | 64 | 75 | 76 | 1.006 | 1.168 | 1.189 | 12 | 0 |
| eco-13 | – | 222 | 224 | 273 | 275 | 1.010 | 1.233 | 1.242 | 80 | 0 |
| mq-full-11-s0 | 149 | 149 | 148 | 167 | 168 | 0.995 | 1.126 | 1.132 | 32 | 0 |
| mq-full-12-s0 | – | 492 | 492 | 566 | 566 | 1.000 | 1.150 | 1.150 | 128 | 0 |
| noon-9 | 221 | 222 | 236 | 245 | 259 | 1.061 | 1.104 | 1.168 | 35 | 0 |

## Digests and counters

480 completed attempts. One basis digest a row across every arm, `z0` included, and one set of work counters a row across the four arms.
