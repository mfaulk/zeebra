**Flagged attempts are timed in every table below: for comparison only, never a verdict.**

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
| gen-chandrasekhar-h-11 | 0.685 | 1.008 [1.001, 1.018] | 10 | – | – | – | – |
| gen-chandrasekhar-h-12 | 3.456 | – | – | 0.996 [0.968, 1.005] | 10 | 0.999 [0.948, 1.035] | 0.919 [0.901, 0.935] |
| katsura-12 | 1.666 | 1.002 [0.993, 1.009] | 10 | 0.989 [0.983, 0.997] | 10 | 1.016 [1.000, 1.028] | 0.928 [0.921, 0.943] |
| eco-12 | 1.078 | – | – | 0.998 [0.986, 1.004] | 10 | 1.004 [0.997, 1.009] | 0.898 [0.893, 0.903] |
| mq-full-11-s0 | 0.992 | 1.007 [0.987, 1.024] | 10 | 0.989 [0.983, 0.997] | 10 | 1.032 [1.025, 1.040] | 0.929 [0.916, 0.946] |
| noon-9 | 0.974 | – | – | 0.996 [0.990, 1.011] | 10 | 0.988 [0.977, 1.001] | 0.876 [0.869, 0.888] |

## The four arms, by row

Speedups: baseline ÷ candidate, median of per-repetition ratios [95%].

| Row | `off` (s) | pairs | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` | Product of the two |
|---|--:|--:|---|---|---|---|--:|
| gen-chandrasekhar-h-11 | 0.685 | 10 | 1.036 [1.030, 1.051] | 1.015 [0.998, 1.024] | 0.879 [0.865, 0.894] | 0.920 [0.898, 0.926] | 1.051 |
| gen-chandrasekhar-h-12 | 3.456 | 10 | 1.016 [1.007, 1.042] | 1.007 [0.964, 1.067] | 0.910 [0.907, 0.923] | 0.927 [0.910, 0.964] | 1.023 |
| gen-chandrasekhar-h-13 | 17.468 | 10 | 1.024 [0.997, 1.042] | 1.027 [1.013, 1.036] | 0.943 [0.916, 0.964] | 0.959 [0.935, 0.983] | 1.052 |
| katsura-12 | 1.666 | 10 | 1.023 [1.017, 1.033] | 1.027 [1.019, 1.041] | 0.920 [0.914, 0.933] | 0.941 [0.932, 0.961] | 1.051 |
| katsura-13 | 12.961 | 10 | 1.021 [1.011, 1.025] | 1.028 [1.013, 1.040] | 0.950 [0.942, 0.968] | 0.975 [0.948, 0.991] | 1.050 |
| eco-12 | 1.078 | 10 | 1.018 [1.009, 1.023] | 1.008 [0.999, 1.012] | 0.890 [0.887, 0.899] | 0.903 [0.899, 0.917] | 1.027 |
| eco-13 | 6.832 | 10 | 1.036 [1.022, 1.077] | 1.030 [1.008, 1.077] | 0.910 [0.905, 0.931] | 0.941 [0.933, 0.981] | 1.066 |
| mq-full-11-s0 | 0.992 | 10 | 1.061 [1.053, 1.069] | 1.044 [1.028, 1.058] | 0.885 [0.872, 0.893] | 0.939 [0.926, 0.953] | 1.107 |
| mq-full-12-s0 | 6.579 | 10 | 1.000 [0.975, 1.008] | 1.004 [0.987, 1.020] | 0.949 [0.935, 0.956] | 0.947 [0.929, 0.955] | 1.005 |
| noon-9 | 0.974 | 10 | 0.997 [0.992, 1.012] | 0.990 [0.980, 1.004] | 0.879 [0.868, 0.890] | 0.877 [0.866, 0.888] | 0.987 |

## The rules

### U's go rule, packed keys off: `off ÷ flat` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.016 [1.000, 1.036] | 1.007 (gen-chandrasekhar-h-12) | 0.014 | no |
| Katsura | 2 | 1.027 [1.019, 1.037] | 1.027 (katsura-12) | 0.003 | no |
| Eco | 2 | 1.019 [1.008, 1.042] | 1.008 (eco-12) | 0.011 | no |
| dense MQ | 2 | 1.024 [1.013, 1.033] | 1.004 (mq-full-12-s0) | 0.006 | no |
| Noon | 1 | 0.990 [0.980, 1.004] | 0.990 (noon-9) | 0.040 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

### U's go rule, packed keys on: `pk ÷ flat-pk` against 1.03×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 0.910 [0.902, 0.918] | 0.879 (gen-chandrasekhar-h-11) | 0.120 | no |
| Katsura | 2 | 0.935 [0.930, 0.945] | 0.920 (katsura-12) | 0.095 | no |
| Eco | 2 | 0.900 [0.897, 0.910] | 0.890 (eco-12) | 0.130 | no |
| dense MQ | 2 | 0.916 [0.909, 0.922] | 0.885 (mq-full-11-s0) | 0.114 | no |
| Noon | 1 | 0.879 [0.868, 0.891] | 0.879 (noon-9) | 0.151 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

**U's go rule: FAIL** (keys off: fail; keys on: fail).

### `packed_keys` alone: `off ÷ pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 1.025 [1.016, 1.036] | 1.016 (gen-chandrasekhar-h-12) | 0.025 | no |
| Katsura | 2 | 1.022 [1.016, 1.026] | 1.021 (katsura-13) | 0.028 | no |
| Eco | 2 | 1.027 [1.019, 1.047] | 1.018 (eco-12) | 0.023 | no |
| dense MQ | 2 | 1.030 [1.017, 1.036] | 1.000 (mq-full-12-s0) | 0.020 | no |
| Noon | 1 | 0.997 [0.992, 1.013] | 0.997 (noon-9) | 0.053 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

### Both mechanisms (reported, no rule): `off ÷ flat-pk` against 1.05×

| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |
|---|--:|---|---|--:|---|
| Chandrasekhar-H | 3 | 0.935 [0.923, 0.950] | 0.920 (gen-chandrasekhar-h-11) | 0.115 | no |
| Katsura | 2 | 0.958 [0.945, 0.971] | 0.941 (katsura-12) | 0.092 | no |
| Eco | 2 | 0.922 [0.917, 0.943] | 0.903 (eco-12) | 0.128 | no |
| dense MQ | 2 | 0.943 [0.933, 0.950] | 0.939 (mq-full-11-s0) | 0.107 | no |
| Noon | 1 | 0.877 [0.866, 0.888] | 0.877 (noon-9) | 0.173 | no |

Families passing: 0 (none); the rule needs 2. **FAIL.**

**`packed_keys` at 1.05×: FAIL.**

## The symbolic stage

| Row | Symbolic, of the call (`off`) | `off ÷ pk` | `off ÷ flat` | `off ÷ flat-pk` | Rows served | Terms served |
|---|--:|---|---|---|--:|--:|
| gen-chandrasekhar-h-11 | 19.3% | 1.222 [1.212, 1.250] | 1.111 [1.086, 1.120] | 0.696 [0.680, 0.711] | 58.0% | 51.9% |
| gen-chandrasekhar-h-12 | 16.1% | 1.134 [1.096, 1.176] | 1.111 [1.039, 1.138] | 0.682 [0.658, 0.706] | 60.7% | 54.5% |
| gen-chandrasekhar-h-13 | 14.1% | 1.210 [1.183, 1.234] | 1.219 [1.168, 1.231] | 0.778 [0.752, 0.786] | 63.3% | 57.0% |
| katsura-12 | 15.4% | 1.136 [1.107, 1.175] | 1.171 [1.155, 1.259] | 0.692 [0.681, 0.736] | 65.4% | 64.9% |
| katsura-13 | 12.0% | 1.245 [1.230, 1.253] | 1.431 [1.399, 1.456] | 0.902 [0.862, 0.916] | 68.0% | 68.2% |
| eco-12 | 15.1% | 1.102 [1.066, 1.129] | 1.049 [1.033, 1.093] | 0.604 [0.581, 0.610] | 64.0% | 52.4% |
| eco-13 | 13.3% | 1.332 [1.294, 1.610] | 1.174 [1.123, 1.413] | 0.666 [0.662, 0.822] | 63.9% | 51.8% |
| mq-full-11-s0 | 17.3% | 1.399 [1.388, 1.411] | 1.317 [1.297, 1.342] | 0.758 [0.744, 0.772] | 54.4% | 58.4% |
| mq-full-12-s0 | 10.6% | 1.093 [1.060, 1.119] | 1.231 [1.178, 1.257] | 0.681 [0.661, 0.693] | 55.3% | 60.1% |
| noon-9 | 46.3% | 0.983 [0.976, 1.006] | 0.978 [0.968, 1.006] | 0.774 [0.771, 0.788] | 49.9% | 33.6% |

## Peak memory

Median `call_peak_rss_bytes`, MiB, and each arm ÷ `off`. The buffer is its own peak (two arenas and the slot table); `unbuffered` counts rows its budget turned away.

| Row | `z0` | `off` | `pk` | `flat` | `flat-pk` | `pk ÷ off` | `flat ÷ off` | `flat-pk ÷ off` | Buffer peak | Unbuffered |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | – | 100 | 100 | 115 | 115 | 1.000 | 1.147 | 1.146 | 16 | 0 |
| gen-chandrasekhar-h-12 | 307 | 309 | 310 | 362 | 363 | 1.003 | 1.173 | 1.177 | 64 | 0 |
| gen-chandrasekhar-h-13 | – | 1144 | 1148 | 1336 | 1341 | 1.003 | 1.168 | 1.172 | 257 | 0 |
| katsura-12 | 164 | 165 | 165 | 204 | 205 | 0.999 | 1.237 | 1.241 | 64 | 0 |
| katsura-13 | – | 679 | 678 | 844 | 844 | 0.999 | 1.242 | 1.243 | 256 | 0 |
| eco-12 | 63 | 64 | 64 | 75 | 76 | 1.006 | 1.168 | 1.186 | 12 | 0 |
| eco-13 | – | 221 | 224 | 273 | 275 | 1.010 | 1.233 | 1.243 | 80 | 0 |
| mq-full-11-s0 | 149 | 149 | 148 | 168 | 168 | 0.995 | 1.129 | 1.132 | 32 | 0 |
| mq-full-12-s0 | – | 492 | 492 | 566 | 566 | 0.999 | 1.149 | 1.150 | 128 | 0 |
| noon-9 | 222 | 222 | 236 | 245 | 259 | 1.060 | 1.104 | 1.166 | 35 | 0 |

## Digests and counters

480 completed attempts. One basis digest a row across every arm, `z0` included, and one set of work counters a row across the four arms.
