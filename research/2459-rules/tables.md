# M46 R, the combined read of the shape rules: tables (#2459)

2769 attempts, 2692 complete and unflagged, 77 flagged, 16268 s (4.52 h) of child wall against a budget of 25200 s.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `guards` | `1d28975eef20` | publication | 684 | 674 | 3941 | 1.09 |
| `claims9` | `3132d172ee4e` | publication | 612 | 594 | 2806 | 0.78 |
| `depkb` | `e4fe475d9d0e` | publication | 108 | 105 | 70 | 0.02 |
| `dep` | `a7bc43a19c7f` | publication | 63 | 63 | 1629 | 0.45 |
| `sparse` | `97fcb713c37f` | publication | 144 | 137 | 149 | 0.04 |
| `conventional` | `ceae37fac1b5` | publication | 258 | 253 | 4397 | 1.22 |
| `h412` | `b70362c4bc2f` | publication | 12 | 12 | 169 | 0.05 |
| `reread` | `0a030ae24aaa` | publication | 295 | 294 | 701 | 0.19 |
| `again` | `6fe35e460955` | publication | 126 | 118 | 196 | 0.05 |
| `dephold` | `f67a1bf17e5a` | publication | 9 | 9 | 222 | 0.06 |
| `claimsagain` | `2d3da79783cb` | publication | 92 | 90 | 388 | 0.11 |
| `depclaim` | `cf0c40006e09` | publication | 12 | 12 | 1056 | 0.29 |
| `sparseagain` | `eb8bd4285f37` | publication | 288 | 266 | 298 | 0.08 |
| `convagain` | `2384f83306d5` | publication | 66 | 65 | 247 | 0.07 |
| **total** | | | 2769 | 2692 | 16268 | 4.52 |

## 1. Ratios

`off` is the read's binary with no flag, `rules` the same binary under `--m46-rules`, `z0` v0.11.0; every other arm is the read's binary under one rule's flag. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.10 or a pair above 1.25.

### Guards: M40's 24 rows against Z0 (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 1 | `off` ÷ `z0` | 6 | 0.620 | 0.621 | 1.000 [0.985, 1.010] | 1.011 | 0.994 / 1.005 | pass |
| `babybear/eco-12` | 1 | `rules` ÷ `z0` | 5 | 0.619 | 0.617 | 0.988 [0.968, 0.999] | 0.999 | 0.992 / 0.996 | pass |
| `babybear/eco-12` | 1 | `rules` ÷ `off` | 5 | 0.619 | 0.617 | 0.989 [0.985, 0.997] | 0.997 | 0.993 / 0.995 | pass |
| `babybear/eco-12` | 8 | `off` ÷ `z0` | 3 | 0.345 | 0.344 | 0.998 [0.989, 0.998] | 0.998 | 0.996 / 1.014 | pass |
| `babybear/eco-12` | 8 | `rules` ÷ `z0` | 3 | 0.345 | 0.349 | 1.011 [1.005, 1.013] | 1.013 | 1.009 / 1.034 | pass |
| `babybear/eco-12` | 8 | `rules` ÷ `off` | 3 | 0.344 | 0.349 | 1.016 [1.013, 1.016] | 1.016 | 1.006 / 1.039 | pass |
| `babybear/eco-12` | 32 | `off` ÷ `z0` | 5 | 0.498 | 0.499 | 1.000 [0.996, 1.007] | 1.007 | 1.015 / 1.053 | pass |
| `babybear/eco-12` | 32 | `rules` ÷ `z0` | 6 | 0.498 | 0.497 | 1.002 [0.990, 1.006] | 1.007 | 0.959 / 0.993 | pass |
| `babybear/eco-12` | 32 | `rules` ÷ `off` | 5 | 0.499 | 0.498 | 1.001 [0.989, 1.008] | 1.008 | 0.942 / 1.079 | pass |
| `babybear/eco-13` | 1 | `off` ÷ `z0` | 3 | 3.399 | 3.373 | 0.997 [0.986, 1.003] | 1.003 | 1.006 / 1.008 | pass |
| `babybear/eco-13` | 1 | `rules` ÷ `z0` | 3 | 3.399 | 3.372 | 0.998 [0.988, 1.051] | 1.051 | 1.008 / 1.009 | pass |
| `babybear/eco-13` | 1 | `rules` ÷ `off` | 3 | 3.373 | 3.372 | 1.001 [0.995, 1.055] | 1.055 | 1.001 / 1.005 | pass |
| `babybear/eco-13` | 8 | `off` ÷ `z0` | 12 | 1.568 | 1.600 | 1.019 [1.018, 1.024] | 1.027 | 1.001 / 1.018 | pass |
| `babybear/eco-13` | 8 | `rules` ÷ `z0` | 12 | 1.568 | 1.585 | 1.011 [1.007, 1.017] | 1.022 | 1.003 / 1.035 | pass |
| `babybear/eco-13` | 8 | `rules` ÷ `off` | 12 | 1.600 | 1.585 | 0.992 [0.987, 0.994] | 1.010 | 1.001 / 1.017 | pass |
| `babybear/eco-13` | 8 | `clane` ÷ `off` | 9 | 1.599 | 1.599 | 1.000 [0.996, 1.006] | 1.008 | 0.995 / 1.001 | pass |
| `babybear/eco-13` | 8 | `pre` ÷ `off` | 9 | 1.599 | 1.601 | 1.004 [0.998, 1.007] | 1.009 | 0.990 / 0.997 | pass |
| `babybear/eco-13` | 8 | `wbase` ÷ `off` | 9 | 1.599 | 1.595 | 0.997 [0.995, 1.002] | 1.006 | 0.992 / 1.006 | pass |
| `babybear/eco-13` | 32 | `off` ÷ `z0` | 10 | 1.641 | 1.666 | 1.012 [1.008, 1.018] | 1.027 | 1.004 / 1.038 | pass |
| `babybear/eco-13` | 32 | `rules` ÷ `z0` | 11 | 1.640 | 1.661 | 1.012 [1.000, 1.015] | 1.021 | 1.008 / 1.024 | pass |
| `babybear/eco-13` | 32 | `rules` ÷ `off` | 10 | 1.666 | 1.661 | 0.997 [0.992, 1.003] | 1.005 | 1.000 / 1.027 | pass |
| `babybear/eco-13` | 32 | `clane` ÷ `off` | 7 | 1.664 | 1.661 | 0.998 [0.994, 1.000] | 1.003 | 0.999 / 1.026 | pass |
| `babybear/eco-13` | 32 | `pre` ÷ `off` | 7 | 1.664 | 1.665 | 1.002 [0.995, 1.008] | 1.011 | 1.004 / 1.024 | pass |
| `babybear/eco-13` | 32 | `wbase` ÷ `off` | 7 | 1.664 | 1.667 | 1.001 [0.996, 1.008] | 1.010 | 1.006 / 1.022 | pass |
| `babybear/eco-14` | 1 | `off` ÷ `z0` | 3 | 23.926 | 23.811 | 0.995 [0.941, 1.001] | 1.001 | 1.001 / 1.003 | pass |
| `babybear/eco-14` | 1 | `rules` ÷ `z0` | 3 | 23.926 | 23.753 | 0.993 [0.942, 1.001] | 1.001 | 1.000 / 1.002 | pass |
| `babybear/eco-14` | 1 | `rules` ÷ `off` | 3 | 23.811 | 23.753 | 1.000 [0.997, 1.001] | 1.001 | 0.999 / 0.999 | pass |
| `babybear/eco-14` | 8 | `off` ÷ `z0` | 3 | 9.503 | 9.478 | 0.997 [0.995, 0.998] | 0.998 | 1.001 / 1.001 | pass |
| `babybear/eco-14` | 8 | `rules` ÷ `z0` | 3 | 9.503 | 9.595 | 1.006 [1.005, 1.019] | 1.019 | 1.002 / 1.003 | pass |
| `babybear/eco-14` | 8 | `rules` ÷ `off` | 3 | 9.478 | 9.595 | 1.009 [1.007, 1.024] | 1.024 | 1.002 / 1.002 | pass |
| `babybear/eco-14` | 32 | `off` ÷ `z0` | 3 | 8.355 | 8.295 | 0.993 [0.989, 1.003] | 1.003 | 1.001 / 1.004 | pass |
| `babybear/eco-14` | 32 | `rules` ÷ `z0` | 3 | 8.355 | 8.344 | 0.999 [0.997, 1.006] | 1.006 | 1.001 / 1.004 | pass |
| `babybear/eco-14` | 32 | `rules` ÷ `off` | 3 | 8.295 | 8.344 | 1.006 [1.003, 1.008] | 1.008 | 1.000 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `off` ÷ `z0` | 3 | 0.532 | 0.529 | 0.993 [0.988, 0.998] | 0.998 | 1.010 / 1.011 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `rules` ÷ `z0` | 3 | 0.532 | 0.534 | 0.998 [0.991, 1.018] | 1.018 | 1.005 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `rules` ÷ `off` | 3 | 0.529 | 0.534 | 1.010 [0.993, 1.025] | 1.025 | 0.995 / 0.996 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `off` ÷ `z0` | 3 | 0.270 | 0.270 | 1.003 [0.994, 1.006] | 1.006 | 1.028 / 1.062 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `rules` ÷ `z0` | 3 | 0.270 | 0.270 | 1.002 [1.000, 1.007] | 1.007 | 1.004 / 1.074 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `rules` ÷ `off` | 3 | 0.270 | 0.270 | 1.000 [0.997, 1.009] | 1.009 | 0.987 / 1.045 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `off` ÷ `z0` | 3 | 0.322 | 0.321 | 0.988 [0.987, 1.004] | 1.004 | 0.987 / 1.038 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `rules` ÷ `z0` | 3 | 0.322 | 0.320 | 0.997 [0.979, 1.020] | 1.020 | 0.971 / 1.014 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `rules` ÷ `off` | 3 | 0.321 | 0.320 | 1.009 [0.993, 1.015] | 1.015 | 0.976 / 1.016 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `off` ÷ `z0` | 3 | 2.204 | 2.166 | 0.983 [0.882, 0.985] | 0.985 | 1.003 / 1.004 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `rules` ÷ `z0` | 3 | 2.204 | 2.182 | 0.984 [0.878, 0.994] | 0.994 | 0.999 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `rules` ÷ `off` | 3 | 2.166 | 2.182 | 1.002 [0.995, 1.009] | 1.009 | 0.996 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `off` ÷ `z0` | 3 | 1.066 | 1.063 | 0.994 [0.994, 0.998] | 0.998 | 0.993 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `rules` ÷ `z0` | 3 | 1.066 | 1.062 | 0.997 [0.993, 0.998] | 0.998 | 1.006 / 1.008 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `rules` ÷ `off` | 3 | 1.063 | 1.062 | 0.998 [0.998, 1.005] | 1.005 | 1.011 / 1.015 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `off` ÷ `z0` | 3 | 0.961 | 0.955 | 0.995 [0.984, 0.999] | 0.999 | 1.008 / 1.011 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `rules` ÷ `z0` | 3 | 0.961 | 0.955 | 0.993 [0.992, 0.997] | 0.997 | 0.998 / 1.009 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `rules` ÷ `off` | 3 | 0.955 | 0.955 | 0.996 [0.994, 1.013] | 1.013 | 0.992 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `off` ÷ `z0` | 3 | 10.548 | 10.627 | 1.007 [1.005, 1.010] | 1.010 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `rules` ÷ `z0` | 3 | 10.548 | 10.627 | 1.009 [1.003, 1.013] | 1.013 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `rules` ÷ `off` | 3 | 10.627 | 10.627 | 0.999 [0.998, 1.006] | 1.006 | 1.000 / 1.000 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `off` ÷ `z0` | 3 | 4.304 | 4.318 | 1.003 [1.003, 1.008] | 1.008 | 0.999 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `rules` ÷ `z0` | 3 | 4.304 | 4.319 | 1.003 [1.001, 1.010] | 1.010 | 1.002 / 1.003 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `rules` ÷ `off` | 3 | 4.318 | 4.319 | 1.001 [0.999, 1.002] | 1.002 | 0.998 / 1.003 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `off` ÷ `z0` | 3 | 3.481 | 3.485 | 1.003 [0.996, 1.025] | 1.025 | 0.986 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `rules` ÷ `z0` | 3 | 3.481 | 3.489 | 1.002 [0.998, 1.004] | 1.004 | 1.001 / 1.022 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `rules` ÷ `off` | 3 | 3.485 | 3.489 | 1.001 [0.978, 1.001] | 1.001 | 1.016 / 1.037 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `off` ÷ `z0` | 3 | 53.529 | 53.362 | 0.994 [0.994, 0.999] | 0.999 | 1.000 / 1.000 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `rules` ÷ `z0` | 3 | 53.529 | 53.597 | 1.001 [0.996, 1.002] | 1.002 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `rules` ÷ `off` | 3 | 53.362 | 53.597 | 1.004 [1.002, 1.008] | 1.008 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `off` ÷ `z0` | 3 | 19.069 | 18.820 | 0.988 [0.985, 0.996] | 0.996 | 0.999 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `rules` ÷ `z0` | 3 | 19.069 | 18.898 | 0.991 [0.989, 0.995] | 0.995 | 1.000 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `rules` ÷ `off` | 3 | 18.820 | 18.898 | 1.003 [0.999, 1.004] | 1.004 | 1.000 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `off` ÷ `z0` | 3 | 14.260 | 14.182 | 0.994 [0.991, 1.013] | 1.013 | 1.006 / 1.009 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `rules` ÷ `z0` | 3 | 14.260 | 14.138 | 0.991 [0.988, 0.993] | 0.993 | 0.997 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `rules` ÷ `off` | 3 | 14.182 | 14.138 | 0.997 [0.980, 0.997] | 0.997 | 0.992 / 0.998 | pass |
| `babybear/katsura-12` | 1 | `off` ÷ `z0` | 6 | 0.925 | 0.924 | 0.999 [0.988, 1.009] | 1.010 | 1.010 / 1.013 | pass |
| `babybear/katsura-12` | 1 | `rules` ÷ `z0` | 6 | 0.925 | 0.920 | 0.998 [0.983, 1.001] | 1.002 | 1.007 / 1.015 | pass |
| `babybear/katsura-12` | 1 | `rules` ÷ `off` | 6 | 0.924 | 0.920 | 0.994 [0.990, 1.001] | 1.003 | 1.000 / 1.006 | pass |
| `babybear/katsura-12` | 8 | `off` ÷ `z0` | 3 | 0.359 | 0.356 | 0.990 [0.969, 0.992] | 0.992 | 0.998 / 1.015 | pass |
| `babybear/katsura-12` | 8 | `rules` ÷ `z0` | 3 | 0.359 | 0.358 | 0.996 [0.976, 0.999] | 0.999 | 1.002 / 1.021 | pass |
| `babybear/katsura-12` | 8 | `rules` ÷ `off` | 3 | 0.356 | 0.358 | 1.007 [1.003, 1.008] | 1.008 | 1.006 / 1.019 | pass |
| `babybear/katsura-12` | 32 | `off` ÷ `z0` | 4 | 0.373 | 0.374 | 1.000 [0.995, 1.032] | 1.032 | 1.011 / 1.023 | pass |
| `babybear/katsura-12` | 32 | `rules` ÷ `z0` | 4 | 0.374 | 0.375 | 1.001 [0.998, 1.003] | 1.003 | 1.014 / 1.031 | pass |
| `babybear/katsura-12` | 32 | `rules` ÷ `off` | 3 | 0.374 | 0.374 | 1.004 [1.000, 1.005] | 1.005 | 0.998 / 1.008 | pass |
| `babybear/katsura-13` | 1 | `off` ÷ `z0` | 3 | 5.443 | 5.490 | 1.009 [1.005, 1.017] | 1.017 | 1.001 / 1.001 | pass |
| `babybear/katsura-13` | 1 | `rules` ÷ `z0` | 3 | 5.443 | 5.478 | 1.007 [1.004, 1.016] | 1.016 | 1.004 / 1.006 | pass |
| `babybear/katsura-13` | 1 | `rules` ÷ `off` | 3 | 5.490 | 5.478 | 0.998 [0.998, 0.999] | 0.999 | 1.004 / 1.004 | pass |
| `babybear/katsura-13` | 8 | `off` ÷ `z0` | 11 | 1.570 | 1.589 | 1.016 [1.003, 1.025] | 1.051 | 1.004 / 1.011 | pass |
| `babybear/katsura-13` | 8 | `rules` ÷ `z0` | 11 | 1.570 | 1.588 | 1.015 [1.005, 1.018] | 1.020 | 1.005 / 1.080 | pass |
| `babybear/katsura-13` | 8 | `rules` ÷ `off` | 11 | 1.589 | 1.588 | 0.995 [0.989, 1.001] | 1.018 | 1.002 / 1.068 | pass |
| `babybear/katsura-13` | 8 | `clane` ÷ `off` | 8 | 1.587 | 1.568 | 0.989 [0.976, 0.996] | 0.997 | 0.998 / 1.006 | pass |
| `babybear/katsura-13` | 8 | `pre` ÷ `off` | 8 | 1.587 | 1.592 | 1.006 [0.995, 1.015] | 1.018 | 0.997 / 1.007 | pass |
| `babybear/katsura-13` | 8 | `wbase` ÷ `off` | 8 | 1.587 | 1.640 | 1.033 [1.017, 1.037] | 1.038 | 0.995 / 1.003 | over |
| `babybear/katsura-13` | 32 | `off` ÷ `z0` | 11 | 1.339 | 1.343 | 1.005 [0.998, 1.013] | 1.018 | 1.001 / 1.006 | pass |
| `babybear/katsura-13` | 32 | `rules` ÷ `z0` | 11 | 1.339 | 1.354 | 1.012 [1.005, 1.021] | 1.023 | 0.997 / 1.009 | pass |
| `babybear/katsura-13` | 32 | `rules` ÷ `off` | 11 | 1.343 | 1.354 | 1.005 [1.001, 1.008] | 1.015 | 0.999 / 1.010 | pass |
| `babybear/katsura-13` | 32 | `clane` ÷ `off` | 8 | 1.345 | 1.341 | 0.995 [0.988, 1.005] | 1.014 | 0.998 / 1.009 | pass |
| `babybear/katsura-13` | 32 | `pre` ÷ `off` | 8 | 1.345 | 1.352 | 1.004 [1.002, 1.009] | 1.018 | 0.998 / 1.005 | pass |
| `babybear/katsura-13` | 32 | `wbase` ÷ `off` | 8 | 1.345 | 1.362 | 1.016 [1.008, 1.020] | 1.026 | 0.999 / 1.010 | pass |
| `babybear/mq-full-11-s0` | 1 | `off` ÷ `z0` | 3 | 0.903 | 0.909 | 1.005 [1.001, 1.029] | 1.029 | 1.000 / 1.007 | pass |
| `babybear/mq-full-11-s0` | 1 | `rules` ÷ `z0` | 3 | 0.903 | 0.809 | 0.895 [0.894, 0.903] | 0.903 | 1.008 / 1.015 | pass |
| `babybear/mq-full-11-s0` | 1 | `rules` ÷ `off` | 3 | 0.909 | 0.809 | 0.890 [0.877, 0.893] | 0.893 | 1.008 / 1.008 | pass |
| `babybear/mq-full-11-s0` | 8 | `off` ÷ `z0` | 3 | 0.227 | 0.225 | 0.996 [0.979, 1.002] | 1.002 | 1.003 / 1.009 | pass |
| `babybear/mq-full-11-s0` | 8 | `rules` ÷ `z0` | 3 | 0.227 | 0.214 | 0.946 [0.934, 0.957] | 0.957 | 0.980 / 0.985 | pass |
| `babybear/mq-full-11-s0` | 8 | `rules` ÷ `off` | 3 | 0.225 | 0.214 | 0.954 [0.944, 0.961] | 0.961 | 0.977 / 1.009 | pass |
| `babybear/mq-full-11-s0` | 32 | `off` ÷ `z0` | 3 | 0.241 | 0.237 | 0.983 [0.962, 0.988] | 0.988 | 1.017 / 1.043 | pass |
| `babybear/mq-full-11-s0` | 32 | `rules` ÷ `z0` | 3 | 0.241 | 0.237 | 0.974 [0.970, 1.001] | 1.001 | 1.013 / 1.047 | pass |
| `babybear/mq-full-11-s0` | 32 | `rules` ÷ `off` | 3 | 0.237 | 0.237 | 1.008 [0.985, 1.018] | 1.018 | 0.971 / 1.030 | pass |
| `babybear/mq-full-12-s0` | 1 | `off` ÷ `z0` | 3 | 6.175 | 6.201 | 1.004 [0.936, 1.007] | 1.007 | 1.003 / 1.003 | pass |
| `babybear/mq-full-12-s0` | 1 | `rules` ÷ `z0` | 3 | 6.175 | 5.455 | 0.884 [0.824, 0.886] | 0.886 | 1.005 / 1.005 | pass |
| `babybear/mq-full-12-s0` | 1 | `rules` ÷ `off` | 3 | 6.201 | 5.455 | 0.880 [0.880, 0.880] | 0.880 | 1.002 / 1.002 | pass |
| `babybear/mq-full-12-s0` | 8 | `off` ÷ `z0` | 3 | 1.220 | 1.207 | 0.990 [0.980, 0.992] | 0.992 | 1.002 / 1.029 | pass |
| `babybear/mq-full-12-s0` | 8 | `rules` ÷ `z0` | 3 | 1.220 | 1.115 | 0.914 [0.905, 0.926] | 0.926 | 0.980 / 1.007 | pass |
| `babybear/mq-full-12-s0` | 8 | `rules` ÷ `off` | 3 | 1.207 | 1.115 | 0.924 [0.924, 0.933] | 0.933 | 0.978 / 0.979 | pass |
| `babybear/mq-full-12-s0` | 32 | `off` ÷ `z0` | 3 | 0.758 | 0.754 | 0.998 [0.974, 0.998] | 0.998 | 0.986 / 0.995 | pass |
| `babybear/mq-full-12-s0` | 32 | `rules` ÷ `z0` | 3 | 0.758 | 0.737 | 0.973 [0.963, 0.974] | 0.974 | 0.993 / 0.993 | pass |
| `babybear/mq-full-12-s0` | 32 | `rules` ÷ `off` | 3 | 0.754 | 0.737 | 0.975 [0.974, 0.989] | 0.989 | 1.003 / 1.010 | pass |
| `babybear/noon-10` | 1 | `off` ÷ `z0` | 3 | 5.990 | 5.964 | 0.996 [0.950, 1.001] | 1.001 | 1.000 / 1.000 | pass |
| `babybear/noon-10` | 1 | `rules` ÷ `z0` | 3 | 5.990 | 5.928 | 0.989 [0.950, 0.994] | 0.994 | 1.000 / 1.001 | pass |
| `babybear/noon-10` | 1 | `rules` ÷ `off` | 3 | 5.964 | 5.928 | 0.993 [0.993, 1.001] | 1.001 | 1.000 / 1.000 | pass |
| `babybear/noon-10` | 8 | `off` ÷ `z0` | 3 | 3.278 | 3.265 | 0.994 [0.985, 1.006] | 1.006 | 0.998 / 1.001 | pass |
| `babybear/noon-10` | 8 | `rules` ÷ `z0` | 3 | 3.278 | 3.265 | 0.996 [0.993, 0.997] | 0.997 | 1.006 / 1.007 | pass |
| `babybear/noon-10` | 8 | `rules` ÷ `off` | 3 | 3.265 | 3.265 | 0.999 [0.991, 1.012] | 1.012 | 1.006 / 1.007 | pass |
| `babybear/noon-10` | 32 | `off` ÷ `z0` | 3 | 3.496 | 3.502 | 1.002 [1.001, 1.003] | 1.003 | 0.998 / 1.010 | pass |
| `babybear/noon-10` | 32 | `rules` ÷ `z0` | 3 | 3.496 | 3.477 | 0.997 [0.994, 1.003] | 1.003 | 1.010 / 1.010 | pass |
| `babybear/noon-10` | 32 | `rules` ÷ `off` | 3 | 3.502 | 3.477 | 0.995 [0.993, 1.000] | 1.000 | 1.002 / 1.012 | pass |
| `babybear/noon-9` | 1 | `off` ÷ `z0` | 3 | 0.827 | 0.830 | 1.007 [0.992, 1.014] | 1.014 | 1.002 / 1.004 | pass |
| `babybear/noon-9` | 1 | `rules` ÷ `z0` | 3 | 0.827 | 0.835 | 1.010 [0.989, 1.025] | 1.025 | 1.003 / 1.005 | pass |
| `babybear/noon-9` | 1 | `rules` ÷ `off` | 3 | 0.830 | 0.835 | 0.997 [0.996, 1.018] | 1.018 | 1.001 / 1.001 | pass |
| `babybear/noon-9` | 8 | `off` ÷ `z0` | 3 | 0.528 | 0.522 | 0.989 [0.984, 0.996] | 0.996 | 0.996 / 1.031 | pass |
| `babybear/noon-9` | 8 | `rules` ÷ `z0` | 3 | 0.528 | 0.518 | 0.980 [0.980, 0.987] | 0.987 | 0.999 / 1.030 | pass |
| `babybear/noon-9` | 8 | `rules` ÷ `off` | 3 | 0.522 | 0.518 | 0.991 [0.991, 0.997] | 0.997 | 0.999 / 1.003 | pass |
| `babybear/noon-9` | 32 | `off` ÷ `z0` | 3 | 0.643 | 0.631 | 0.988 [0.978, 1.007] | 1.007 | 0.983 / 1.003 | pass |
| `babybear/noon-9` | 32 | `rules` ÷ `z0` | 3 | 0.643 | 0.634 | 0.989 [0.982, 0.997] | 0.997 | 1.007 / 1.026 | pass |
| `babybear/noon-9` | 32 | `rules` ÷ `off` | 3 | 0.631 | 0.634 | 1.010 [0.975, 1.011] | 1.011 | 1.023 / 1.024 | pass |
| `w59/eco-12` | 1 | `off` ÷ `z0` | 6 | 1.238 | 1.248 | 1.008 [1.000, 1.023] | 1.035 | 1.006 / 1.023 | pass |
| `w59/eco-12` | 1 | `rules` ÷ `z0` | 6 | 1.238 | 1.246 | 1.008 [0.997, 1.016] | 1.019 | 1.004 / 1.021 | pass |
| `w59/eco-12` | 1 | `rules` ÷ `off` | 6 | 1.248 | 1.246 | 0.997 [0.990, 1.004] | 1.008 | 0.998 / 0.999 | pass |
| `w59/eco-12` | 8 | `off` ÷ `z0` | 3 | 0.455 | 0.453 | 0.998 [0.997, 1.001] | 1.001 | 1.050 / 1.071 | pass |
| `w59/eco-12` | 8 | `rules` ÷ `z0` | 3 | 0.455 | 0.455 | 0.998 [0.998, 1.002] | 1.002 | 1.025 / 1.066 | pass |
| `w59/eco-12` | 8 | `rules` ÷ `off` | 3 | 0.453 | 0.455 | 1.001 [0.997, 1.005] | 1.005 | 0.994 / 0.996 | pass |
| `w59/eco-12` | 32 | `off` ÷ `z0` | 4 | 0.526 | 0.526 | 0.998 [0.986, 1.014] | 1.014 | 0.996 / 1.041 | pass |
| `w59/eco-12` | 32 | `rules` ÷ `z0` | 3 | 0.525 | 0.528 | 1.007 [0.995, 1.010] | 1.010 | 1.013 / 1.037 | pass |
| `w59/eco-12` | 32 | `rules` ÷ `off` | 5 | 0.528 | 0.528 | 1.003 [0.991, 1.041] | 1.041 | 0.996 / 1.089 | pass |
| `w59/eco-13` | 1 | `off` ÷ `z0` | 3 | 8.310 | 8.348 | 1.003 [1.002, 1.007] | 1.007 | 1.000 / 1.005 | pass |
| `w59/eco-13` | 1 | `rules` ÷ `z0` | 3 | 8.310 | 8.341 | 1.003 [1.002, 1.005] | 1.005 | 0.997 / 1.003 | pass |
| `w59/eco-13` | 1 | `rules` ÷ `off` | 3 | 8.348 | 8.341 | 0.999 [0.996, 1.003] | 1.003 | 0.996 / 0.998 | pass |
| `w59/eco-13` | 8 | `off` ÷ `z0` | 11 | 2.592 | 2.593 | 1.001 [1.000, 1.002] | 1.004 | 1.003 / 1.038 | pass |
| `w59/eco-13` | 8 | `rules` ÷ `z0` | 11 | 2.592 | 2.595 | 1.001 [1.000, 1.003] | 1.004 | 1.008 / 1.044 | pass |
| `w59/eco-13` | 8 | `rules` ÷ `off` | 11 | 2.593 | 2.595 | 1.000 [0.998, 1.001] | 1.004 | 1.007 / 1.034 | pass |
| `w59/eco-13` | 8 | `clane` ÷ `off` | 8 | 2.593 | 2.592 | 0.999 [0.998, 1.000] | 1.001 | 0.997 / 1.039 | pass |
| `w59/eco-13` | 8 | `pre` ÷ `off` | 8 | 2.593 | 2.592 | 0.999 [0.999, 1.001] | 1.002 | 0.997 / 1.030 | pass |
| `w59/eco-13` | 8 | `wbase` ÷ `off` | 8 | 2.593 | 2.594 | 1.000 [0.999, 1.001] | 1.004 | 0.992 / 1.025 | pass |
| `w59/eco-13` | 32 | `off` ÷ `z0` | 11 | 2.181 | 2.189 | 1.007 [0.994, 1.019] | 1.022 | 1.003 / 1.028 | pass |
| `w59/eco-13` | 32 | `rules` ÷ `z0` | 11 | 2.181 | 2.184 | 1.004 [0.989, 1.010] | 1.021 | 1.003 / 1.040 | pass |
| `w59/eco-13` | 32 | `rules` ÷ `off` | 11 | 2.189 | 2.184 | 0.997 [0.990, 1.002] | 1.019 | 1.001 / 1.045 | pass |
| `w59/eco-13` | 32 | `clane` ÷ `off` | 8 | 2.186 | 2.176 | 0.996 [0.992, 1.001] | 1.012 | 1.002 / 1.016 | pass |
| `w59/eco-13` | 32 | `pre` ÷ `off` | 8 | 2.186 | 2.177 | 0.998 [0.991, 1.001] | 1.011 | 1.001 / 1.036 | pass |
| `w59/eco-13` | 32 | `wbase` ÷ `off` | 8 | 2.186 | 2.176 | 0.997 [0.987, 1.005] | 1.006 | 1.005 / 1.040 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `off` ÷ `z0` | 6 | 0.780 | 0.774 | 0.993 [0.984, 1.001] | 1.003 | 1.001 / 1.011 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `rules` ÷ `z0` | 6 | 0.780 | 0.776 | 0.996 [0.990, 0.998] | 0.998 | 1.000 / 1.010 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `rules` ÷ `off` | 6 | 0.774 | 0.776 | 1.001 [0.996, 1.009] | 1.014 | 0.999 / 1.002 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `off` ÷ `z0` | 3 | 0.285 | 0.286 | 1.002 [1.001, 1.005] | 1.005 | 1.029 / 1.033 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `rules` ÷ `z0` | 3 | 0.285 | 0.288 | 1.004 [1.004, 1.011] | 1.011 | 1.006 / 1.012 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `rules` ÷ `off` | 3 | 0.286 | 0.288 | 1.002 [1.002, 1.005] | 1.005 | 0.980 / 0.982 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `off` ÷ `z0` | 5 | 0.340 | 0.341 | 1.006 [1.000, 1.010] | 1.010 | 1.004 / 1.023 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `rules` ÷ `z0` | 4 | 0.340 | 0.340 | 1.002 [0.993, 1.005] | 1.005 | 1.023 / 1.046 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `rules` ÷ `off` | 3 | 0.341 | 0.340 | 0.996 [0.996, 1.000] | 1.000 | 1.029 / 1.033 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `off` ÷ `z0` | 6 | 3.627 | 3.657 | 1.011 [1.005, 1.022] | 1.022 | 0.999 / 1.005 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `rules` ÷ `z0` | 6 | 3.627 | 3.658 | 1.009 [1.003, 1.013] | 1.015 | 1.001 / 1.003 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `rules` ÷ `off` | 6 | 3.657 | 3.658 | 1.002 [0.982, 1.005] | 1.006 | 1.003 / 1.003 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `off` ÷ `z0` | 3 | 1.116 | 1.110 | 0.995 [0.992, 0.998] | 0.998 | 1.015 / 1.035 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `rules` ÷ `z0` | 3 | 1.116 | 1.105 | 0.990 [0.989, 0.998] | 0.998 | 1.024 / 1.027 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `rules` ÷ `off` | 3 | 1.110 | 1.105 | 0.996 [0.996, 1.000] | 1.000 | 0.999 / 1.012 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `off` ÷ `z0` | 5 | 1.019 | 1.018 | 0.999 [0.993, 1.008] | 1.008 | 1.007 / 1.023 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `rules` ÷ `z0` | 5 | 1.019 | 1.015 | 0.995 [0.993, 1.008] | 1.008 | 1.004 / 1.016 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `rules` ÷ `off` | 6 | 1.017 | 1.018 | 0.999 [0.991, 1.007] | 1.007 | 1.000 / 1.023 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `off` ÷ `z0` | 3 | 19.296 | 19.375 | 1.004 [0.999, 1.007] | 1.007 | 1.001 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `rules` ÷ `z0` | 3 | 19.296 | 19.347 | 1.001 [1.000, 1.003] | 1.003 | 0.999 / 1.000 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `rules` ÷ `off` | 3 | 19.375 | 19.347 | 0.999 [0.995, 1.001] | 1.001 | 0.999 / 0.999 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `off` ÷ `z0` | 3 | 4.970 | 4.958 | 0.997 [0.997, 0.998] | 0.998 | 1.001 / 1.002 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `rules` ÷ `z0` | 3 | 4.970 | 4.961 | 0.998 [0.998, 1.001] | 1.001 | 1.003 / 1.083 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `rules` ÷ `off` | 3 | 4.958 | 4.961 | 1.001 [1.000, 1.004] | 1.004 | 1.003 / 1.081 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `off` ÷ `z0` | 3 | 3.752 | 3.764 | 0.999 [0.998, 1.013] | 1.013 | 0.998 / 1.000 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `rules` ÷ `z0` | 3 | 3.752 | 3.763 | 1.002 [0.998, 1.003] | 1.003 | 1.001 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `rules` ÷ `off` | 3 | 3.764 | 3.763 | 1.000 [0.990, 1.003] | 1.003 | 1.003 / 1.004 | pass |
| `w59/katsura-12` | 1 | `off` ÷ `z0` | 6 | 2.402 | 2.394 | 0.995 [0.986, 1.005] | 1.009 | 1.003 / 1.010 | pass |
| `w59/katsura-12` | 1 | `rules` ÷ `z0` | 6 | 2.402 | 2.403 | 1.001 [0.988, 1.031] | 1.051 | 0.997 / 1.003 | pass |
| `w59/katsura-12` | 1 | `rules` ÷ `off` | 6 | 2.394 | 2.403 | 1.001 [0.999, 1.033] | 1.062 | 0.994 / 0.994 | pass |
| `w59/katsura-12` | 8 | `off` ÷ `z0` | 3 | 0.532 | 0.533 | 1.003 [1.001, 1.003] | 1.003 | 1.013 / 1.018 | pass |
| `w59/katsura-12` | 8 | `rules` ÷ `z0` | 3 | 0.532 | 0.533 | 1.000 [0.998, 1.002] | 1.002 | 1.014 / 1.026 | pass |
| `w59/katsura-12` | 8 | `rules` ÷ `off` | 3 | 0.533 | 0.533 | 0.999 [0.995, 0.999] | 0.999 | 1.003 / 1.008 | pass |
| `w59/katsura-12` | 32 | `off` ÷ `z0` | 3 | 0.409 | 0.405 | 0.998 [0.984, 1.005] | 1.005 | 1.008 / 1.048 | pass |
| `w59/katsura-12` | 32 | `rules` ÷ `z0` | 4 | 0.408 | 0.411 | 1.006 [0.999, 1.013] | 1.013 | 1.024 / 1.071 | pass |
| `w59/katsura-12` | 32 | `rules` ÷ `off` | 4 | 0.407 | 0.409 | 1.008 [0.990, 1.016] | 1.016 | 1.018 / 1.037 | pass |
| `w59/katsura-13` | 1 | `off` ÷ `z0` | 3 | 18.471 | 18.480 | 1.000 [0.998, 1.030] | 1.030 | 1.000 / 1.001 | pass |
| `w59/katsura-13` | 1 | `rules` ÷ `z0` | 3 | 18.471 | 18.487 | 1.001 [1.000, 1.002] | 1.002 | 1.000 / 1.000 | pass |
| `w59/katsura-13` | 1 | `rules` ÷ `off` | 3 | 18.480 | 18.487 | 1.000 [0.972, 1.004] | 1.004 | 1.000 / 1.001 | pass |
| `w59/katsura-13` | 8 | `off` ÷ `z0` | 3 | 3.102 | 3.113 | 1.003 [1.003, 1.004] | 1.004 | 0.998 / 1.005 | pass |
| `w59/katsura-13` | 8 | `rules` ÷ `z0` | 3 | 3.102 | 3.113 | 1.002 [1.001, 1.005] | 1.005 | 1.001 / 1.001 | pass |
| `w59/katsura-13` | 8 | `rules` ÷ `off` | 3 | 3.113 | 3.113 | 1.000 [0.999, 1.001] | 1.001 | 1.003 / 1.007 | pass |
| `w59/katsura-13` | 32 | `off` ÷ `z0` | 3 | 1.585 | 1.563 | 0.989 [0.986, 0.997] | 0.997 | 1.034 / 1.038 | pass |
| `w59/katsura-13` | 32 | `rules` ÷ `z0` | 3 | 1.585 | 1.572 | 0.992 [0.991, 1.012] | 1.012 | 0.996 / 1.036 | pass |
| `w59/katsura-13` | 32 | `rules` ÷ `off` | 3 | 1.563 | 1.572 | 1.005 [0.995, 1.023] | 1.023 | 0.964 / 1.001 | pass |
| `w59/mq-full-11-s0` | 1 | `off` ÷ `z0` | 5 | 2.752 | 2.756 | 1.000 [1.000, 1.003] | 1.003 | 1.002 / 1.003 | pass |
| `w59/mq-full-11-s0` | 1 | `rules` ÷ `z0` | 6 | 2.753 | 2.758 | 1.003 [0.999, 1.009] | 1.014 | 1.001 / 1.002 | pass |
| `w59/mq-full-11-s0` | 1 | `rules` ÷ `off` | 5 | 2.756 | 2.758 | 1.004 [0.998, 1.014] | 1.014 | 0.999 / 1.001 | pass |
| `w59/mq-full-11-s0` | 8 | `off` ÷ `z0` | 3 | 0.456 | 0.456 | 0.999 [0.997, 1.002] | 1.002 | 1.012 / 1.013 | pass |
| `w59/mq-full-11-s0` | 8 | `rules` ÷ `z0` | 3 | 0.456 | 0.455 | 0.999 [0.996, 1.001] | 1.001 | 1.009 / 1.020 | pass |
| `w59/mq-full-11-s0` | 8 | `rules` ÷ `off` | 3 | 0.456 | 0.455 | 0.999 [0.999, 1.000] | 1.000 | 0.996 / 1.015 | pass |
| `w59/mq-full-11-s0` | 32 | `off` ÷ `z0` | 6 | 0.286 | 0.287 | 0.998 [0.991, 1.014] | 1.015 | 1.001 / 1.042 | pass |
| `w59/mq-full-11-s0` | 32 | `rules` ÷ `z0` | 6 | 0.286 | 0.287 | 1.008 [0.991, 1.015] | 1.018 | 1.000 / 1.012 | pass |
| `w59/mq-full-11-s0` | 32 | `rules` ÷ `off` | 6 | 0.287 | 0.287 | 1.007 [0.987, 1.018] | 1.020 | 0.991 / 1.027 | pass |
| `w59/mq-full-12-s0` | 1 | `off` ÷ `z0` | 3 | 18.821 | 18.855 | 1.002 [1.001, 1.003] | 1.003 | 1.000 / 1.001 | pass |
| `w59/mq-full-12-s0` | 1 | `rules` ÷ `z0` | 3 | 18.821 | 18.878 | 1.003 [1.001, 1.005] | 1.005 | 1.001 / 1.002 | pass |
| `w59/mq-full-12-s0` | 1 | `rules` ÷ `off` | 3 | 18.855 | 18.878 | 1.001 [0.998, 1.002] | 1.002 | 1.000 / 1.001 | pass |
| `w59/mq-full-12-s0` | 8 | `off` ÷ `z0` | 3 | 2.795 | 2.794 | 1.000 [0.999, 1.002] | 1.002 | 1.000 / 1.003 | pass |
| `w59/mq-full-12-s0` | 8 | `rules` ÷ `z0` | 3 | 2.795 | 2.794 | 1.000 [0.999, 1.002] | 1.002 | 1.000 / 1.000 | pass |
| `w59/mq-full-12-s0` | 8 | `rules` ÷ `off` | 3 | 2.794 | 2.794 | 1.000 [0.999, 1.000] | 1.000 | 0.998 / 1.000 | pass |
| `w59/mq-full-12-s0` | 32 | `off` ÷ `z0` | 3 | 1.094 | 1.103 | 1.009 [1.007, 1.011] | 1.011 | 1.002 / 1.003 | pass |
| `w59/mq-full-12-s0` | 32 | `rules` ÷ `z0` | 3 | 1.094 | 1.108 | 1.010 [1.006, 1.021] | 1.021 | 1.003 / 1.014 | pass |
| `w59/mq-full-12-s0` | 32 | `rules` ÷ `off` | 3 | 1.103 | 1.108 | 0.999 [0.997, 1.014] | 1.014 | 1.001 / 1.010 | pass |
| `w59/noon-10` | 1 | `off` ÷ `z0` | 3 | 6.194 | 6.133 | 0.987 [0.982, 0.997] | 0.997 | 1.001 / 1.001 | pass |
| `w59/noon-10` | 1 | `rules` ÷ `z0` | 3 | 6.194 | 6.133 | 0.986 [0.982, 0.993] | 0.993 | 1.002 / 1.002 | pass |
| `w59/noon-10` | 1 | `rules` ÷ `off` | 3 | 6.133 | 6.133 | 1.000 [0.989, 1.006] | 1.006 | 1.000 / 1.000 | pass |
| `w59/noon-10` | 8 | `off` ÷ `z0` | 3 | 3.445 | 3.437 | 0.994 [0.981, 1.005] | 1.005 | 0.997 / 0.998 | pass |
| `w59/noon-10` | 8 | `rules` ÷ `z0` | 3 | 3.445 | 3.426 | 0.991 [0.989, 1.000] | 1.000 | 0.998 / 0.999 | pass |
| `w59/noon-10` | 8 | `rules` ÷ `off` | 3 | 3.437 | 3.426 | 0.996 [0.984, 1.020] | 1.020 | 1.002 / 1.002 | pass |
| `w59/noon-10` | 32 | `off` ÷ `z0` | 3 | 3.644 | 3.642 | 1.000 [0.982, 1.004] | 1.004 | 1.003 / 1.005 | pass |
| `w59/noon-10` | 32 | `rules` ÷ `z0` | 3 | 3.644 | 3.627 | 0.991 [0.987, 1.006] | 1.006 | 1.006 / 1.006 | pass |
| `w59/noon-10` | 32 | `rules` ÷ `off` | 3 | 3.642 | 3.627 | 1.002 [0.991, 1.006] | 1.006 | 1.003 / 1.008 | pass |
| `w59/noon-9` | 1 | `off` ÷ `z0` | 3 | 0.875 | 0.868 | 0.992 [0.990, 0.998] | 0.998 | 0.999 / 1.001 | pass |
| `w59/noon-9` | 1 | `rules` ÷ `z0` | 3 | 0.875 | 0.868 | 0.992 [0.978, 1.003] | 1.003 | 1.000 / 1.002 | pass |
| `w59/noon-9` | 1 | `rules` ÷ `off` | 3 | 0.868 | 0.868 | 1.002 [0.986, 1.005] | 1.005 | 0.999 / 1.003 | pass |
| `w59/noon-9` | 8 | `off` ÷ `z0` | 3 | 0.546 | 0.547 | 1.001 [0.988, 1.008] | 1.008 | 0.999 / 1.003 | pass |
| `w59/noon-9` | 8 | `rules` ÷ `z0` | 3 | 0.546 | 0.544 | 0.992 [0.992, 0.997] | 0.997 | 1.001 / 1.010 | pass |
| `w59/noon-9` | 8 | `rules` ÷ `off` | 3 | 0.547 | 0.544 | 0.996 [0.984, 1.004] | 1.004 | 1.002 / 1.008 | pass |
| `w59/noon-9` | 32 | `off` ÷ `z0` | 3 | 0.669 | 0.664 | 1.006 [0.984, 1.008] | 1.008 | 1.056 / 1.057 | pass |
| `w59/noon-9` | 32 | `rules` ÷ `z0` | 3 | 0.669 | 0.663 | 1.000 [0.992, 1.004] | 1.004 | 1.054 / 1.070 | pass |
| `w59/noon-9` | 32 | `rules` ÷ `off` | 3 | 0.664 | 0.663 | 0.998 [0.992, 1.007] | 1.007 | 0.997 / 1.085 | pass |

- `off` ÷ `z0`: 72 cells; median of medians 0.999; best 0.983 (`babybear/gen-chandrasekhar-h-12` at 1); worst 1.019 (`babybear/eco-13` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.056, worst pair peak 1.071.
- `rules` ÷ `z0`: 72 cells; median of medians 0.999; best 0.884 (`babybear/mq-full-12-s0` at 1); worst 1.015 (`babybear/katsura-13` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.054, worst pair peak 1.083.
- `rules` ÷ `off`: 72 cells; median of medians 1.000; best 0.880 (`babybear/mq-full-12-s0` at 1); worst 1.016 (`babybear/eco-12` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.029, worst pair peak 1.089.
- `clane` ÷ `off`: 6 cells; median of medians 0.997; best 0.989 (`babybear/katsura-13` at 8); worst 1.000 (`babybear/eco-13` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.002, worst pair peak 1.039.
- `pre` ÷ `off`: 6 cells; median of medians 1.003; best 0.998 (`w59/eco-13` at 32); worst 1.006 (`babybear/katsura-13` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.004, worst pair peak 1.036.
- `wbase` ÷ `off`: 6 cells; median of medians 1.001; best 0.997 (`babybear/eco-13` at 8); worst 1.033 (`babybear/katsura-13` at 8); 1 over 1.02, 0 with the interval above it; worst median peak 1.006, worst pair peak 1.040.

### Lane rule alone on the dense MQ guards (`gmq`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/mq-full-11-s0` | 1 | `lane` ÷ `off` | 3 | 0.900 | 0.806 | 0.896 [0.895, 0.897] | 0.897 | 1.008 / 1.015 | pass |
| `babybear/mq-full-11-s0` | 8 | `lane` ÷ `off` | 3 | 0.226 | 0.214 | 0.948 [0.948, 0.952] | 0.952 | 0.997 / 1.002 | pass |
| `babybear/mq-full-11-s0` | 32 | `lane` ÷ `off` | 3 | 0.240 | 0.237 | 0.989 [0.988, 0.990] | 0.990 | 1.003 / 1.014 | pass |
| `babybear/mq-full-12-s0` | 1 | `lane` ÷ `off` | 3 | 6.217 | 5.417 | 0.871 [0.871, 0.877] | 0.877 | 1.003 / 1.004 | pass |
| `babybear/mq-full-12-s0` | 8 | `lane` ÷ `off` | 3 | 1.211 | 1.118 | 0.920 [0.920, 0.925] | 0.925 | 0.975 / 0.980 | pass |
| `babybear/mq-full-12-s0` | 32 | `lane` ÷ `off` | 3 | 0.753 | 0.740 | 0.982 [0.982, 0.990] | 0.990 | 0.996 / 0.998 | pass |

- `lane` ÷ `off`: 6 cells; median of medians 0.934; best 0.871 (`babybear/mq-full-12-s0` at 1); worst 0.989 (`babybear/mq-full-11-s0` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.008, worst pair peak 1.015.

### Coprime rule: planted rows (`pl`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gf31/planted-16x29-s1` | 8 | `rules` ÷ `off` | 9 | 0.417 | 0.320 | 0.766 [0.763, 0.767] | 0.787 | 1.015 / 1.031 | pass |
| `gf31/planted-16x29-s1` | 8 | `coprime` ÷ `off` | 9 | 0.417 | 0.320 | 0.767 [0.764, 0.773] | 0.784 | 1.008 / 1.022 | pass |
| `gf31/planted-16x29-s1` | 32 | `rules` ÷ `off` | 13 | 0.318 | 0.240 | 0.754 [0.748, 0.759] | 0.767 | 1.020 / 1.046 | pass |
| `gf31/planted-16x29-s1` | 32 | `coprime` ÷ `off` | 12 | 0.318 | 0.242 | 0.759 [0.753, 0.768] | 0.775 | 1.013 / 1.066 | pass |
| `gf32003/planted-15x30-s1` | 8 | `rules` ÷ `off` | 9 | 0.142 | 0.134 | 0.943 [0.939, 0.946] | 0.949 | 1.003 / 1.031 | pass |
| `gf32003/planted-15x30-s1` | 8 | `coprime` ÷ `off` | 9 | 0.142 | 0.134 | 0.946 [0.937, 0.948] | 0.952 | 0.989 / 1.021 | pass |
| `gf32003/planted-15x30-s1` | 32 | `rules` ÷ `off` | 13 | 0.139 | 0.127 | 0.913 [0.895, 0.934] | 0.954 | 1.019 / 1.062 | pass |
| `gf32003/planted-15x30-s1` | 32 | `coprime` ÷ `off` | 11 | 0.139 | 0.126 | 0.901 [0.898, 0.915] | 0.940 | 1.000 / 1.050 | pass |

- `rules` ÷ `off`: 4 cells; median of medians 0.839; best 0.754 (`gf31/planted-16x29-s1` at 32); worst 0.943 (`gf32003/planted-15x30-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.020, worst pair peak 1.062.
- `coprime` ÷ `off`: 4 cells; median of medians 0.834; best 0.759 (`gf31/planted-16x29-s1` at 32); worst 0.946 (`gf32003/planted-15x30-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.013, worst pair peak 1.066.

### Coprime and lane rules: MinRank (`mr`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 8 | `rules` ÷ `off` | 9 | 0.767 | 0.675 | 0.882 [0.863, 0.902] | 0.905 | 0.982 / 1.027 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 8 | `coprime` ÷ `off` | 9 | 0.767 | 0.763 | 0.994 [0.982, 1.009] | 1.017 | 0.998 / 1.046 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 8 | `lane` ÷ `off` | 9 | 0.767 | 0.678 | 0.883 [0.873, 0.895] | 0.912 | 0.981 / 1.023 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 32 | `rules` ÷ `off` | 9 | 0.657 | 0.644 | 0.985 [0.972, 0.994] | 1.000 | 0.998 / 1.005 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 32 | `coprime` ÷ `off` | 9 | 0.657 | 0.656 | 0.997 [0.991, 1.006] | 1.009 | 0.996 / 1.012 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | 32 | `lane` ÷ `off` | 9 | 0.657 | 0.646 | 0.986 [0.971, 0.991] | 0.998 | 0.991 / 0.999 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | `rules` ÷ `off` | 9 | 18.077 | 14.925 | 0.824 [0.819, 0.833] | 0.833 | 0.988 / 0.997 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | `coprime` ÷ `off` | 9 | 18.077 | 18.027 | 0.999 [0.991, 1.003] | 1.007 | 1.000 / 1.001 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 8 | `lane` ÷ `off` | 9 | 18.077 | 14.873 | 0.821 [0.818, 0.831] | 0.838 | 0.988 / 1.004 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | `rules` ÷ `off` | 13 | 9.225 | 8.532 | 0.922 [0.920, 0.934] | 0.952 | 1.001 / 1.012 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | `coprime` ÷ `off` | 13 | 9.225 | 9.232 | 1.001 [0.997, 1.013] | 1.020 | 1.001 / 1.013 | pass |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | 32 | `lane` ÷ `off` | 12 | 9.224 | 8.652 | 0.937 [0.929, 0.944] | 0.954 | 0.994 / 1.009 | pass |

- `rules` ÷ `off`: 4 cells; median of medians 0.902; best 0.824 (`gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` at 8); worst 0.985 (`gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.027.
- `coprime` ÷ `off`: 4 cells; median of medians 0.998; best 0.994 (`gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` at 8); worst 1.001 (`gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.046.
- `lane` ÷ `off`: 4 cells; median of medians 0.910; best 0.821 (`gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` at 8); worst 0.986 (`gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.994, worst pair peak 1.023.

### Coprime rule: the panel's dense MQ-20 rows (held out) (`mq20`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gf31/mq-dense-20-s1020` | 8 | `rules` ÷ `off` | 9 | 12.337 | 6.684 | 0.542 [0.541, 0.543] | 0.544 | 0.745 / 0.777 | pass |
| `gf31/mq-dense-20-s1020` | 8 | `coprime` ÷ `off` | 9 | 12.337 | 6.707 | 0.544 [0.543, 0.545] | 0.546 | 0.745 / 0.750 | pass |
| `gf31/mq-dense-20-s1020` | 32 | `rules` ÷ `off` | 13 | 5.198 | 2.849 | 0.551 [0.541, 0.559] | 0.571 | 0.729 / 0.733 | pass |
| `gf31/mq-dense-20-s1020` | 32 | `coprime` ÷ `off` | 12 | 5.196 | 2.849 | 0.547 [0.542, 0.558] | 0.570 | 0.731 / 0.734 | pass |
| `gf31/mq-dense-20-s20` | 8 | `rules` ÷ `off` | 9 | 12.322 | 6.678 | 0.542 [0.539, 0.543] | 0.544 | 0.769 / 0.771 | pass |
| `gf31/mq-dense-20-s20` | 8 | `coprime` ÷ `off` | 9 | 12.322 | 6.693 | 0.543 [0.542, 0.545] | 0.547 | 0.768 / 0.774 | pass |
| `gf31/mq-dense-20-s20` | 32 | `rules` ÷ `off` | 12 | 5.222 | 2.826 | 0.543 [0.535, 0.546] | 0.556 | 0.736 / 0.787 | pass |
| `gf31/mq-dense-20-s20` | 32 | `coprime` ÷ `off` | 11 | 5.240 | 2.914 | 0.551 [0.547, 0.561] | 0.569 | 0.732 / 0.754 | pass |
| `m31/mq-dense-20-s20` | 8 | `rules` ÷ `off` | 9 | 19.861 | 6.810 | 0.342 [0.341, 0.344] | 0.347 | 0.800 / 0.837 | pass |
| `m31/mq-dense-20-s20` | 8 | `coprime` ÷ `off` | 9 | 19.861 | 6.813 | 0.343 [0.341, 0.344] | 0.347 | 0.800 / 0.838 | pass |
| `m31/mq-dense-20-s20` | 32 | `rules` ÷ `off` | 12 | 7.875 | 3.108 | 0.397 [0.385, 0.402] | 0.409 | 0.765 / 0.766 | pass |
| `m31/mq-dense-20-s20` | 32 | `coprime` ÷ `off` | 11 | 7.886 | 3.042 | 0.388 [0.379, 0.393] | 0.415 | 0.764 / 0.768 | pass |

- `rules` ÷ `off`: 6 cells; median of medians 0.542; best 0.342 (`m31/mq-dense-20-s20` at 8); worst 0.551 (`gf31/mq-dense-20-s1020` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.800, worst pair peak 0.837.
- `coprime` ÷ `off`: 6 cells; median of medians 0.543; best 0.343 (`m31/mq-dense-20-s20` at 8); worst 0.551 (`gf31/mq-dense-20-s20` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.800, worst pair peak 0.838.

### Promotion rule: held-out Kipnis–Shamir rows (`ks`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | `rules` ÷ `off` | 9 | 2.162 | 1.275 | 0.590 [0.589, 0.595] | 0.596 | 0.837 / 0.848 | pass |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | `rules` ÷ `off` | 8 | 0.040 | 0.037 | 0.936 [0.934, 0.941] | 0.946 | 1.003 / 1.055 | pass |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | `rules` ÷ `off` | 8 | 0.460 | 0.426 | 0.928 [0.923, 0.928] | 0.934 | 0.990 / 1.000 | pass |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | `rules` ÷ `off` | 12 | 0.085 | 0.079 | 0.928 [0.921, 0.938] | 0.963 | 1.074 / 1.151 | pass |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | `rules` ÷ `off` | 9 | 6.883 | 5.907 | 0.858 [0.857, 0.863] | 0.865 | 0.852 / 0.867 | pass |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | `rules` ÷ `off` | 9 | 0.027 | 0.025 | 0.918 [0.911, 0.926] | 0.931 | 1.054 / 1.116 | pass |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | `rules` ÷ `off` | 9 | 1.181 | 1.144 | 0.968 [0.961, 0.974] | 0.985 | 0.982 / 0.999 | pass |

- `rules` ÷ `off`: 7 cells; median of medians 0.928; best 0.590 (`gf31/minrank-ks-m7-n7-k6-r4-s1` at 8); worst 0.968 (`m31/minrank-ks-m9-n9-k5-r5-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.074, worst pair peak 1.151.

### `mq-random-10` (`mqr`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `m31/mq-random-10-s1` | 8 | `rules` ÷ `off` | 9 | 0.782 | 0.652 | 0.835 [0.832, 0.839] | 0.839 | 0.847 / 0.885 | pass |
| `m31/mq-random-10-s1` | 32 | `rules` ÷ `off` | 9 | 0.555 | 0.525 | 0.944 [0.911, 0.971] | 0.974 | 0.831 / 0.884 | pass |
| `m31/mq-random-10-s3` | 8 | `rules` ÷ `off` | 9 | 0.550 | 0.549 | 0.998 [0.994, 1.003] | 1.005 | 0.992 / 1.016 | pass |
| `m31/mq-random-10-s3` | 32 | `rules` ÷ `off` | 9 | 0.877 | 0.848 | 0.969 [0.961, 0.983] | 1.030 | 0.914 / 0.927 | pass |

- `rules` ÷ `off`: 4 cells; median of medians 0.957; best 0.835 (`m31/mq-random-10-s1` at 8); worst 0.998 (`m31/mq-random-10-s3` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.992, worst pair peak 1.016.

### Sparse bilinear rows: which rule holds them (`sp`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-6x8-s6-m17-d150` | 8 | `rules` ÷ `off` | 9 | 1.508 | 0.988 | 0.655 [0.653, 0.657] | 0.658 | 0.842 / 0.859 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 8 | `bilinear` ÷ `off` | 9 | 1.508 | 1.509 | 1.001 [0.994, 1.002] | 1.003 | 1.001 / 1.038 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 8 | `coprime` ÷ `off` | 9 | 1.508 | 0.988 | 0.654 [0.653, 0.657] | 0.658 | 0.839 / 0.865 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 32 | `rules` ÷ `off` | 9 | 1.516 | 0.941 | 0.621 [0.615, 0.625] | 0.625 | 0.808 / 0.824 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 32 | `bilinear` ÷ `off` | 9 | 1.516 | 1.516 | 1.004 [0.994, 1.016] | 1.016 | 0.997 / 1.010 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 32 | `coprime` ÷ `off` | 9 | 1.516 | 0.941 | 0.619 [0.617, 0.636] | 0.640 | 0.812 / 0.838 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 8 | `rules` ÷ `off` | 5 | 0.312 | 0.167 | 0.538 [0.521, 0.541] | 0.541 | 0.450 / 0.467 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 8 | `bilinear` ÷ `off` | 5 | 0.312 | 0.188 | 0.600 [0.592, 0.604] | 0.604 | 0.498 / 0.528 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 8 | `coprime` ÷ `off` | 2 | 0.316 | 0.094 | 0.297 [0.292, 0.302] | 0.302 | 0.622 / 0.633 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 32 | `rules` ÷ `off` | 8 | 0.417 | 0.163 | 0.389 [0.383, 0.393] | 0.394 | 0.407 / 0.439 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 32 | `bilinear` ÷ `off` | 8 | 0.417 | 0.168 | 0.404 [0.400, 0.407] | 0.409 | 0.450 / 0.505 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 32 | `coprime` ÷ `off` | 6 | 0.417 | 0.134 | 0.322 [0.316, 0.332] | 0.333 | 0.564 / 0.596 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 8 | `rules` ÷ `off` | 9 | 1.558 | 0.662 | 0.425 [0.423, 0.426] | 0.427 | 0.374 / 0.386 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 8 | `bilinear` ÷ `off` | 9 | 1.558 | 1.072 | 0.688 [0.687, 0.689] | 0.689 | 0.569 / 0.576 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 8 | `coprime` ÷ `off` | 9 | 1.558 | 0.419 | 0.269 [0.268, 0.270] | 0.271 | 0.403 / 0.411 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 32 | `rules` ÷ `off` | 9 | 1.707 | 0.388 | 0.226 [0.223, 0.233] | 0.236 | 0.219 / 0.231 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 32 | `bilinear` ÷ `off` | 9 | 1.707 | 0.485 | 0.284 [0.282, 0.286] | 0.288 | 0.348 / 0.360 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 32 | `coprime` ÷ `off` | 9 | 1.707 | 0.459 | 0.269 [0.266, 0.270] | 0.272 | 0.294 / 0.299 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 8 | `rules` ÷ `off` | 9 | 4.490 | 0.027 | 0.006 [0.006, 0.006] | 0.006 | 0.047 / 0.050 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 8 | `bilinear` ÷ `off` | 9 | 4.490 | 0.028 | 0.006 [0.006, 0.006] | 0.006 | 0.047 / 0.050 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 8 | `coprime` ÷ `off` | 9 | 4.490 | 0.025 | 0.006 [0.006, 0.006] | 0.006 | 0.054 / 0.057 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 32 | `rules` ÷ `off` | 8 | 4.447 | 0.028 | 0.006 [0.006, 0.006] | 0.007 | 0.048 / 0.050 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 32 | `bilinear` ÷ `off` | 8 | 4.447 | 0.029 | 0.006 [0.006, 0.007] | 0.007 | 0.048 / 0.050 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 32 | `coprime` ÷ `off` | 6 | 4.447 | 0.045 | 0.010 [0.010, 0.010] | 0.010 | 0.049 / 0.052 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 8 | `rules` ÷ `off` | 9 | 5.274 | 0.131 | 0.025 [0.025, 0.025] | 0.025 | 0.047 / 0.048 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 8 | `bilinear` ÷ `off` | 9 | 5.274 | 0.139 | 0.026 [0.026, 0.027] | 0.027 | 0.049 / 0.051 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 8 | `coprime` ÷ `off` | 6 | 5.276 | 0.132 | 0.025 [0.025, 0.025] | 0.025 | 0.087 / 0.088 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 32 | `rules` ÷ `off` | 7 | 5.477 | 0.130 | 0.024 [0.024, 0.024] | 0.024 | 0.044 / 0.046 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 32 | `bilinear` ÷ `off` | 7 | 5.480 | 0.133 | 0.024 [0.024, 0.024] | 0.024 | 0.043 / 0.046 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 32 | `coprime` ÷ `off` | 6 | 5.473 | 0.172 | 0.031 [0.031, 0.032] | 0.033 | 0.067 / 0.252 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 8 | `rules` ÷ `off` | 9 | 1.652 | 0.487 | 0.294 [0.292, 0.296] | 0.296 | 0.475 / 0.482 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 8 | `bilinear` ÷ `off` | 9 | 1.652 | 1.655 | 1.002 [0.997, 1.011] | 1.013 | 0.993 / 1.056 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 8 | `coprime` ÷ `off` | 9 | 1.652 | 0.486 | 0.294 [0.292, 0.297] | 0.297 | 0.473 / 0.481 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 32 | `rules` ÷ `off` | 9 | 1.697 | 0.507 | 0.297 [0.294, 0.301] | 0.302 | 0.431 / 0.446 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 32 | `bilinear` ÷ `off` | 9 | 1.697 | 1.704 | 1.003 [0.997, 1.007] | 1.014 | 0.994 / 1.001 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 32 | `coprime` ÷ `off` | 9 | 1.697 | 0.502 | 0.296 [0.291, 0.299] | 0.303 | 0.431 / 0.440 | pass |

- `rules` ÷ `off`: 12 cells; median of medians 0.296; best 0.006 (`babybear/bilinear-7x7-s3-m28-d150` at 8); worst 0.655 (`babybear/bilinear-6x8-s6-m17-d150` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.842, worst pair peak 0.859.
- `bilinear` ÷ `off`: 12 cells; median of medians 0.502; best 0.006 (`babybear/bilinear-7x7-s3-m28-d150` at 8); worst 1.004 (`babybear/bilinear-6x8-s6-m17-d150` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.056.
- `coprime` ÷ `off`: 12 cells; median of medians 0.281; best 0.006 (`babybear/bilinear-7x7-s3-m28-d150` at 8); worst 0.654 (`babybear/bilinear-6x8-s6-m17-d150` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.839, worst pair peak 0.865.

### Poseidon2 R_P = 3 basis (#2325) (`rp3`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | `rules` ÷ `off` | 3 | 302.539 | 301.153 | 0.994 [0.994, 0.998] | 0.998 | 1.001 / 1.001 | pass |
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | `promote` ÷ `off` | 3 | 302.539 | 304.523 | 1.005 [0.998, 1.028] | 1.028 | 0.985 / 0.987 | pass |

- `rules` ÷ `off`: 1 cells; median of medians 0.994; best 0.994 (`goldilocks/poseidon2-rf2-rp3-s0` at 8); worst 0.994 (`goldilocks/poseidon2-rf2-rp3-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.001.
- `promote` ÷ `off`: 1 cells; median of medians 1.005; best 1.005 (`goldilocks/poseidon2-rf2-rp3-s0` at 8); worst 1.005 (`goldilocks/poseidon2-rf2-rp3-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.985, worst pair peak 0.987.

### AIR chain heights 1–4 (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `rules` ÷ `off` | 3 | 0.293 | 0.292 | 0.999 [0.994, 1.005] | 1.005 | 1.000 / 1.002 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `rules` ÷ `off` | 9 | 0.292 | 0.293 | 1.005 [0.964, 1.055] | 1.067 | 1.000 / 1.008 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `rules` ÷ `off` | 3 | 1.156 | 1.162 | 1.003 [1.001, 1.006] | 1.006 | 1.000 / 1.001 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `rules` ÷ `off` | 3 | 1.112 | 1.103 | 0.995 [0.981, 1.018] | 1.018 | 0.998 / 1.003 | pass |
| `babybear/poseidon2-air-chain-3` | 8 | `rules` ÷ `off` | 3 | 2.330 | 2.321 | 0.996 [0.988, 1.015] | 1.015 | 1.001 / 1.002 | pass |
| `babybear/poseidon2-air-chain-3` | 32 | `rules` ÷ `off` | 3 | 2.237 | 2.244 | 1.003 [1.002, 1.004] | 1.004 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 8 | `rules` ÷ `off` | 3 | 4.547 | 4.529 | 0.999 [0.988, 0.999] | 0.999 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 32 | `rules` ÷ `off` | 3 | 4.308 | 4.309 | 1.000 [0.998, 1.002] | 1.002 | 1.000 / 1.000 | pass |

- `rules` ÷ `off`: 8 cells; median of medians 1.000; best 0.995 (`babybear/poseidon2-air-chain-2` at 32); worst 1.005 (`babybear/poseidon2-air-chain-1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.008.

### #2018's serial rows, forced conventional (`serial`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/katsura-11` | 1 | `rules` ÷ `off` | 3 | 9.583 | 6.910 | 0.721 [0.716, 0.723] | 0.723 | 1.014 / 1.015 | pass |
| `goldilocks/katsura-11` | 1 | `forward` ÷ `off` | 3 | 9.583 | 8.570 | 0.895 [0.892, 0.896] | 0.896 | 1.010 / 1.015 | pass |
| `goldilocks/mq-random-10-s0` | 1 | `rules` ÷ `off` | 3 | 0.170 | 0.148 | 0.877 [0.864, 0.877] | 0.877 | 1.100 / 1.104 | pass |
| `goldilocks/mq-random-10-s0` | 1 | `forward` ÷ `off` | 3 | 0.170 | 0.161 | 0.956 [0.938, 0.961] | 0.961 | 1.099 / 1.100 | pass |
| `goldilocks/noon-9` | 1 | `rules` ÷ `off` | 9 | 8.238 | 8.379 | 1.016 [1.012, 1.020] | 1.024 | 1.000 / 1.003 | pass |
| `goldilocks/noon-9` | 1 | `forward` ÷ `off` | 9 | 8.238 | 8.371 | 1.014 [1.008, 1.025] | 1.025 | 1.000 / 1.002 | pass |
| `m31/eco-11` | 1 | `rules` ÷ `off` | 3 | 1.170 | 0.908 | 0.779 [0.774, 0.787] | 0.787 | 1.004 / 1.009 | pass |
| `m31/eco-11` | 1 | `forward` ÷ `off` | 3 | 1.170 | 0.914 | 0.783 [0.781, 0.786] | 0.786 | 1.008 / 1.010 | pass |
| `m31/eco-12` | 1 | `rules` ÷ `off` | 3 | 9.175 | 7.346 | 0.803 [0.798, 0.806] | 0.806 | 0.999 / 1.006 | pass |
| `m31/eco-12` | 1 | `forward` ÷ `off` | 3 | 9.175 | 7.324 | 0.799 [0.797, 0.801] | 0.801 | 1.000 / 1.006 | pass |
| `m31/katsura-12` | 1 | `rules` ÷ `off` | 3 | 60.320 | 29.372 | 0.487 [0.487, 0.488] | 0.488 | 1.000 / 1.003 | pass |
| `m31/katsura-12` | 1 | `forward` ÷ `off` | 3 | 60.320 | 37.337 | 0.620 [0.618, 0.621] | 0.621 | 1.003 / 1.003 | pass |
| `m31/mq-random-10-s1` | 1 | `rules` ÷ `off` | 3 | 4.152 | 2.277 | 0.548 [0.546, 0.551] | 0.551 | 1.015 / 1.026 | pass |
| `m31/mq-random-10-s1` | 1 | `forward` ÷ `off` | 3 | 4.152 | 2.851 | 0.686 [0.683, 0.688] | 0.688 | 1.025 / 1.025 | pass |
| `m31/mq-random-10-s3` | 1 | `rules` ÷ `off` | 3 | 7.869 | 4.939 | 0.626 [0.625, 0.635] | 0.635 | 0.981 / 0.982 | pass |
| `m31/mq-random-10-s3` | 1 | `forward` ÷ `off` | 3 | 7.869 | 5.717 | 0.727 [0.726, 0.728] | 0.728 | 1.029 / 1.030 | pass |
| `m31/noon-7` | 1 | `rules` ÷ `off` | 3 | 0.147 | 0.146 | 0.995 [0.985, 0.996] | 0.996 | 1.020 / 1.025 | pass |
| `m31/noon-7` | 1 | `forward` ÷ `off` | 3 | 0.147 | 0.145 | 0.985 [0.981, 0.998] | 0.998 | 0.983 / 1.006 | pass |

- `rules` ÷ `off`: 9 cells; median of medians 0.779; best 0.487 (`m31/katsura-12` at 1); worst 1.016 (`goldilocks/noon-9` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.100, worst pair peak 1.104.
- `forward` ÷ `off`: 9 cells; median of medians 0.799; best 0.620 (`m31/katsura-12` at 1); worst 1.014 (`goldilocks/noon-9` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.099, worst pair peak 1.100.

### #2018's conventional guards, forced (`named`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `m31/cyclic-5` | 1 | `rules` ÷ `off` | 8 | 0.001 | 0.001 | 0.994 [0.987, 0.999] | 1.010 | 1.001 / 1.088 | pass |
| `m31/cyclic-5` | 8 | `rules` ÷ `off` | 3 | 0.001 | 0.001 | 0.985 [0.983, 1.000] | 1.000 | 1.001 / 1.078 | pass |
| `m31/cyclic-7` | 1 | `rules` ÷ `off` | 3 | 0.195 | 0.136 | 0.698 [0.687, 0.706] | 0.706 | 1.050 / 1.051 | pass |
| `m31/cyclic-7` | 8 | `rules` ÷ `off` | 2 | 0.076 | 0.075 | 0.991 [0.986, 0.996] | 0.996 | 0.986 / 1.011 | pass |
| `m31/katsura-11` | 1 | `rules` ÷ `off` | 3 | 6.561 | 3.325 | 0.507 [0.507, 0.507] | 0.507 | 1.000 / 1.001 | pass |
| `m31/katsura-11` | 8 | `rules` ÷ `off` | 3 | 1.142 | 0.974 | 0.852 [0.852, 0.856] | 0.856 | 0.902 / 0.905 | pass |
| `m31/katsura-7` | 1 | `rules` ÷ `off` | 3 | 0.004 | 0.003 | 0.922 [0.911, 0.922] | 0.922 | 1.002 / 1.004 | pass |
| `m31/katsura-7` | 8 | `rules` ÷ `off` | 3 | 0.003 | 0.003 | 0.911 [0.886, 0.932] | 0.932 | 0.944 / 1.067 | pass |

- `rules` ÷ `off`: 8 cells; median of medians 0.917; best 0.507 (`m31/katsura-11` at 1); worst 0.994 (`m31/cyclic-5` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.050, worst pair peak 1.088.

### #2276's six point controls (`ctl`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/mq-full-11-s0` | 8 | `rules` ÷ `off` | 3 | 1.086 | 1.075 | 0.991 [0.990, 0.996] | 0.996 | 0.996 / 1.018 | pass |
| `babybear/mq-full-11-s0` | 32 | `rules` ÷ `off` | 7 | 0.948 | 0.825 | 0.870 [0.765, 1.006] | 1.015 | 0.995 / 1.028 | pass |
| `gf31/mq-dense-18-s18` | 8 | `rules` ÷ `off` | 3 | 1.344 | 1.135 | 0.843 [0.842, 0.854] | 0.854 | 1.001 / 1.042 | pass |
| `gf31/mq-dense-18-s18` | 32 | `rules` ÷ `off` | 2 | 0.736 | 0.606 | 0.823 [0.820, 0.827] | 0.827 | 1.002 / 1.004 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 8 | `rules` ÷ `off` | 3 | 2.782 | 2.786 | 1.001 [0.999, 1.002] | 1.002 | 0.992 / 1.000 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 32 | `rules` ÷ `off` | 9 | 2.570 | 2.572 | 0.991 [0.945, 1.032] | 1.050 | 0.999 / 1.016 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `rules` ÷ `off` | 3 | 0.624 | 0.627 | 1.001 [1.000, 1.005] | 1.005 | 1.015 / 1.015 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `rules` ÷ `off` | 3 | 0.535 | 0.537 | 1.008 [1.000, 1.017] | 1.017 | 0.991 / 1.007 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `rules` ÷ `off` | 3 | 0.630 | 0.629 | 0.998 [0.997, 1.002] | 1.002 | 1.015 / 1.020 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `rules` ÷ `off` | 3 | 0.536 | 0.529 | 0.988 [0.983, 0.992] | 0.992 | 1.006 / 1.016 | pass |
| `m31/mq-dense-14-s14` | 8 | `rules` ÷ `off` | 3 | 0.089 | 0.084 | 0.940 [0.921, 0.946] | 0.946 | 0.974 / 0.979 | pass |
| `m31/mq-dense-14-s14` | 32 | `rules` ÷ `off` | 2 | 0.095 | 0.089 | 0.934 [0.908, 0.961] | 0.961 | 0.999 / 1.007 | pass |

- `rules` ÷ `off`: 12 cells; median of medians 0.990; best 0.823 (`gf31/mq-dense-18-s18` at 32); worst 1.008 (`koalabear/pt-poseidon2-rf2-rp2-s0` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.015, worst pair peak 1.042.

### Bilinear 4×12 (no rule fires) (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `rules` ÷ `off` | 3 | 16.114 | 16.079 | 0.998 [0.996, 1.003] | 1.003 | 0.999 / 1.002 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `rules` ÷ `off` | 3 | 10.052 | 10.008 | 0.995 [0.962, 1.000] | 1.000 | 0.982 / 0.996 | pass |

- `rules` ÷ `off`: 2 cells; median of medians 0.997; best 0.995 (`babybear/bilinear-4x12-s8014` at 32); worst 0.998 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 0.999, worst pair peak 1.002.

### Dependence rule: the rows that blocked P5 (`kb`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/pt-poseidon2-rf2-rp2-s0.koalabear` | 8 | `rule` ÷ `off` | 9 | 0.627 | 0.627 | 1.001 [0.998, 1.004] | 1.007 | 0.998 / 1.014 | pass |
| `dep/pt-poseidon2-rf2-rp2-s0.koalabear` | 8 | `team16` ÷ `off` | 9 | 0.627 | 0.684 | 1.091 [1.087, 1.096] | 1.102 | 1.003 / 1.028 | **FAIL** |
| `dep/pt-poseidon2-rf2-rp2-s0.koalabear` | 32 | `rule` ÷ `off` | 8 | 0.535 | 0.538 | 1.005 [0.994, 1.011] | 1.016 | 1.005 / 1.035 | pass |
| `dep/pt-poseidon2-rf2-rp2-s0.koalabear` | 32 | `team16` ÷ `off` | 7 | 0.533 | 0.624 | 1.171 [1.143, 1.275] | 1.309 | 1.005 / 1.023 | **FAIL** |
| `dep/pt-poseidon2-rf2-rp2-s1.koalabear` | 8 | `rule` ÷ `off` | 9 | 0.626 | 0.627 | 1.001 [0.998, 1.002] | 1.003 | 0.994 / 1.023 | pass |
| `dep/pt-poseidon2-rf2-rp2-s1.koalabear` | 8 | `team16` ÷ `off` | 9 | 0.626 | 0.686 | 1.095 [1.092, 1.097] | 1.099 | 1.005 / 1.010 | **FAIL** |
| `dep/pt-poseidon2-rf2-rp2-s1.koalabear` | 32 | `rule` ÷ `off` | 9 | 0.538 | 0.538 | 1.001 [0.994, 1.023] | 1.026 | 0.997 / 1.022 | pass |
| `dep/pt-poseidon2-rf2-rp2-s1.koalabear` | 32 | `team16` ÷ `off` | 9 | 0.538 | 0.611 | 1.137 [1.109, 1.188] | 1.291 | 0.998 / 1.009 | **FAIL** |

- `rule` ÷ `off`: 4 cells; median of medians 1.001; best 1.001 (`dep/pt-poseidon2-rf2-rp2-s0.koalabear` at 8); worst 1.005 (`dep/pt-poseidon2-rf2-rp2-s0.koalabear` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.005, worst pair peak 1.035.
- `team16` ÷ `off`: 4 cells; median of medians 1.116; best 1.091 (`dep/pt-poseidon2-rf2-rp2-s0.koalabear` at 8); worst 1.171 (`dep/pt-poseidon2-rf2-rp2-s0.koalabear` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.005, worst pair peak 1.028.

### Dependence rule: forced walks over BabyBear (`narrow`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/eco-12.babybear` | 16 | `rule` ÷ `off` | 3 | 1.227 | 1.222 | 0.995 [0.992, 1.004] | 1.004 | 0.998 / 1.002 | pass |
| `dep/eco-12.babybear` | 16 | `team16` ÷ `off` | 3 | 1.227 | 1.335 | 1.094 [1.084, 1.125] | 1.125 | 1.002 / 1.005 | **FAIL** |
| `dep/katsura-12.babybear` | 16 | `rule` ÷ `off` | 3 | 5.117 | 4.730 | 0.924 [0.908, 0.928] | 0.928 | 1.000 / 1.006 | pass |
| `dep/katsura-12.babybear` | 16 | `team16` ÷ `off` | 3 | 5.117 | 4.654 | 0.911 [0.908, 0.913] | 0.913 | 1.004 / 1.017 | pass |
| `dep/katsura-13.babybear` | 16 | `rule` ÷ `off` | 3 | 45.496 | 36.047 | 0.789 [0.786, 0.797] | 0.797 | 1.001 / 1.015 | pass |
| `dep/katsura-13.babybear` | 16 | `team16` ÷ `off` | 3 | 45.496 | 36.031 | 0.792 [0.786, 0.798] | 0.798 | 0.988 / 0.992 | pass |

- `rule` ÷ `off`: 3 cells; median of medians 0.924; best 0.789 (`dep/katsura-13.babybear` at 16); worst 0.995 (`dep/eco-12.babybear` at 16); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.015.
- `team16` ÷ `off`: 3 cells; median of medians 0.911; best 0.792 (`dep/katsura-13.babybear` at 16); worst 1.094 (`dep/eco-12.babybear` at 16); 1 over 1.02, 1 with the interval above it; worst median peak 1.004, worst pair peak 1.017.

### Dependence rule: Katsura-13 forced walk (`k13walk`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/conv-katsura-13.wide64` | 16 | `rule` ÷ `off` | 9 | 128.659 | 46.588 | 0.363 [0.360, 0.363] | 0.365 | 0.996 / 1.023 | pass |
| `dep/conv-katsura-13.wide64` | 32 | `rule` ÷ `off` | 3 | 126.867 | 52.211 | 0.411 [0.408, 0.419] | 0.419 | 1.005 / 1.023 | pass |

- `rule` ÷ `off`: 2 cells; median of medians 0.387; best 0.363 (`dep/conv-katsura-13.wide64` at 16); worst 0.411 (`dep/conv-katsura-13.wide64` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.005, worst pair peak 1.023.

### Dependence rule: Katsura-13 default route (`k13`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/conv-katsura-13.wide64` | 16 | `rule` ÷ `off` | 3 | 7.242 | 7.229 | 1.000 [0.987, 1.001] | 1.001 | 0.998 / 1.002 | pass |

- `rule` ÷ `off`: 1 cells; median of medians 1.000; best 1.000 (`dep/conv-katsura-13.wide64` at 16); worst 1.000 (`dep/conv-katsura-13.wide64` at 16); 0 over 1.02, 0 with the interval above it; worst median peak 0.998, worst pair peak 1.002.

### Dependence rule: forced walks over a 64-bit prime (`dwide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/eco-12.w59` | 16 | `rule` ÷ `off` | 3 | 2.362 | 1.666 | 0.705 [0.703, 0.708] | 0.708 | 0.995 / 0.998 | pass |
| `dep/eco-12.w59` | 16 | `team16` ÷ `off` | 3 | 2.362 | 1.785 | 0.755 [0.731, 0.756] | 0.756 | 0.996 / 0.999 | pass |
| `dep/katsura-12.w59` | 16 | `rule` ÷ `off` | 3 | 16.056 | 6.223 | 0.388 [0.378, 0.389] | 0.389 | 0.989 / 0.999 | pass |
| `dep/katsura-12.w59` | 16 | `team16` ÷ `off` | 3 | 16.056 | 6.054 | 0.377 [0.377, 0.380] | 0.380 | 1.001 / 1.002 | pass |

- `rule` ÷ `off`: 2 cells; median of medians 0.546; best 0.388 (`dep/katsura-12.w59` at 16); worst 0.705 (`dep/eco-12.w59` at 16); 0 over 1.02, 0 with the interval above it; worst median peak 0.995, worst pair peak 0.999.
- `team16` ÷ `off`: 2 cells; median of medians 0.566; best 0.377 (`dep/katsura-12.w59` at 16); worst 0.755 (`dep/eco-12.w59` at 16); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.002.

### held (`held`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `dep/bilinear-4x12-s1.babybear` | 8 | `rule` ÷ `off` | 3 | 24.701 | 24.506 | 0.991 [0.979, 1.005] | 1.005 | 1.000 / 1.000 | pass |
| `dep/bilinear-4x12-s1.babybear` | 8 | `team16` ÷ `off` | 3 | 24.701 | 24.027 | 0.973 [0.963, 0.975] | 0.975 | 1.000 / 1.000 | pass |

- `rule` ÷ `off`: 1 cells; median of medians 0.991; best 0.991 (`dep/bilinear-4x12-s1.babybear` at 8); worst 0.991 (`dep/bilinear-4x12-s1.babybear` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.
- `team16` ÷ `off`: 1 cells; median of medians 0.973; best 0.973 (`dep/bilinear-4x12-s1.babybear` at 8); worst 0.973 (`dep/bilinear-4x12-s1.babybear` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point |
|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - |
| `ctl` | `babybear/mq-full-11-s0` | none returned (2 arms) | found; one point |
| `ctl` | `gf31/mq-dense-18-s18` | none returned (2 arms) | found; one point |
| `ctl` | `goldilocks/pt-poseidon2-rf2-rp2-s0` | none returned (2 arms) | found; one point |
| `ctl` | `koalabear/pt-poseidon2-rf2-rp2-s0` | none returned (2 arms) | none; one point |
| `ctl` | `koalabear/pt-poseidon2-rf2-rp2-s1` | none returned (2 arms) | found; one point |
| `ctl` | `m31/mq-dense-14-s14` | none returned (2 arms) | found; one point |
| `dwide` | `dep/eco-12.w59` | one digest (3 arms) | - |
| `dwide` | `dep/katsura-12.w59` | one digest (3 arms) | - |
| `gmq` | `babybear/mq-full-11-s0` | one digest (2 arms) | - |
| `gmq` | `babybear/mq-full-12-s0` | one digest (2 arms) | - |
| `guard` | `babybear/eco-12` | one digest (3 arms) | - |
| `guard` | `babybear/eco-13` | one digest (6 arms) | - |
| `guard` | `babybear/eco-14` | one digest (3 arms) | - |
| `guard` | `babybear/gen-chandrasekhar-h-11` | one digest (3 arms) | - |
| `guard` | `babybear/gen-chandrasekhar-h-12` | one digest (3 arms) | - |
| `guard` | `babybear/gen-chandrasekhar-h-13` | one digest (3 arms) | - |
| `guard` | `babybear/gen-chandrasekhar-h-14` | one digest (3 arms) | - |
| `guard` | `babybear/katsura-12` | one digest (3 arms) | - |
| `guard` | `babybear/katsura-13` | one digest (6 arms) | - |
| `guard` | `babybear/mq-full-11-s0` | one digest (3 arms) | - |
| `guard` | `babybear/mq-full-12-s0` | one digest (3 arms) | - |
| `guard` | `babybear/noon-10` | one digest (3 arms) | - |
| `guard` | `babybear/noon-9` | one digest (3 arms) | - |
| `guard` | `w59/eco-12` | one digest (3 arms) | - |
| `guard` | `w59/eco-13` | one digest (6 arms) | - |
| `guard` | `w59/gen-chandrasekhar-h-11` | one digest (3 arms) | - |
| `guard` | `w59/gen-chandrasekhar-h-12` | one digest (3 arms) | - |
| `guard` | `w59/gen-chandrasekhar-h-13` | one digest (3 arms) | - |
| `guard` | `w59/katsura-12` | one digest (3 arms) | - |
| `guard` | `w59/katsura-13` | one digest (3 arms) | - |
| `guard` | `w59/mq-full-11-s0` | one digest (3 arms) | - |
| `guard` | `w59/mq-full-12-s0` | one digest (3 arms) | - |
| `guard` | `w59/noon-10` | one digest (3 arms) | - |
| `guard` | `w59/noon-9` | one digest (3 arms) | - |
| `held` | `dep/bilinear-4x12-s1.babybear` | one digest (3 arms) | - |
| `k13` | `dep/conv-katsura-13.wide64` | one digest (2 arms) | - |
| `k13walk` | `dep/conv-katsura-13.wide64` | one digest (2 arms) | - |
| `kb` | `dep/pt-poseidon2-rf2-rp2-s0.koalabear` | none returned (3 arms) | none; one point |
| `kb` | `dep/pt-poseidon2-rf2-rp2-s1.koalabear` | none returned (3 arms) | found; one point |
| `ks` | `gf31/minrank-ks-m7-n7-k6-r4-s1` | one digest (2 arms) | - |
| `ks` | `gf31/minrank-ks-m8-n8-k4-r4-s1` | one digest (2 arms) | - |
| `ks` | `gf31/minrank-ks-m8-n8-k6-r4-s1` | one digest (2 arms) | - |
| `ks` | `gf31/minrank-ks-m9-n9-k4-r5-s1` | one digest (2 arms) | - |
| `ks` | `gf31/minrank-ks-m9-n9-k6-r5-s1` | one digest (2 arms) | - |
| `ks` | `gf32003/minrank-ks-m7-n7-k4-r4-s2` | one digest (2 arms) | - |
| `ks` | `m31/minrank-ks-m9-n9-k5-r5-s1` | one digest (2 arms) | - |
| `mq20` | `gf31/mq-dense-20-s1020` | one digest (3 arms) | - |
| `mq20` | `gf31/mq-dense-20-s20` | one digest (3 arms) | - |
| `mq20` | `m31/mq-dense-20-s20` | one digest (3 arms) | - |
| `mqr` | `m31/mq-random-10-s1` | one digest (2 arms) | - |
| `mqr` | `m31/mq-random-10-s3` | one digest (2 arms) | - |
| `mr` | `gamba/gamba-minrank_d_3_p_2_q_7_r_2-15` | one digest (4 arms) | - |
| `mr` | `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | one digest (4 arms) | - |
| `named` | `m31/cyclic-5` | one digest (2 arms) | - |
| `named` | `m31/cyclic-7` | one digest (2 arms) | - |
| `named` | `m31/katsura-11` | one digest (2 arms) | - |
| `named` | `m31/katsura-7` | one digest (2 arms) | - |
| `narrow` | `dep/eco-12.babybear` | one digest (3 arms) | - |
| `narrow` | `dep/katsura-12.babybear` | one digest (3 arms) | - |
| `narrow` | `dep/katsura-13.babybear` | one digest (3 arms) | - |
| `pl` | `gf31/planted-16x29-s1` | one digest (3 arms) | - |
| `pl` | `gf32003/planted-15x30-s1` | one digest (3 arms) | - |
| `rp3` | `goldilocks/poseidon2-rf2-rp3-s0` | one digest (3 arms) | - |
| `serial` | `goldilocks/katsura-11` | one digest (3 arms) | - |
| `serial` | `goldilocks/mq-random-10-s0` | one digest (3 arms) | - |
| `serial` | `goldilocks/noon-9` | one digest (3 arms) | - |
| `serial` | `m31/eco-11` | one digest (3 arms) | - |
| `serial` | `m31/eco-12` | one digest (3 arms) | - |
| `serial` | `m31/katsura-12` | one digest (3 arms) | - |
| `serial` | `m31/mq-random-10-s1` | one digest (3 arms) | - |
| `serial` | `m31/mq-random-10-s3` | one digest (3 arms) | - |
| `serial` | `m31/noon-7` | one digest (3 arms) | - |
| `sp` | `babybear/bilinear-6x8-s6-m17-d150` | one digest (4 arms) | - |
| `sp` | `babybear/bilinear-6x8-s6-m21-d150` | one digest (4 arms) | - |
| `sp` | `babybear/bilinear-7x7-s3-m17-d50` | one digest (4 arms) | - |
| `sp` | `babybear/bilinear-7x7-s3-m28-d150` | one digest (4 arms) | - |
| `sp` | `babybear/bilinear-7x7-s4-m21-d100` | one digest (4 arms) | - |
| `sp` | `babybear/bilinear-7x7-s6-m18-d150` | one digest (4 arms) | - |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (2 arms) | - |

0 rows with more than one digest.

### Completion: a cell an arm stops on where another arm completes

None: every unflagged attempt of every arm completed wherever any arm did.

## 3. Not timed

- w59/mq-full-11-s0 `guard-off` w1 rep 1d28975eef20:0: complete, flagged ['peak 249.1 MB against 155.5 MB in the other eight attempts of the cell: the executable mapped with 2 MiB pages (#2326, #2470)']
- w59/eco-12 `guard-z0` w32 rep 1d28975eef20:1: complete, flagged ['bench clock 1615217 kHz is 3.4% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-off` w32 rep 1d28975eef20:1: complete, flagged ['bench clock 1852052 kHz is 3.9% off the session median']
- babybear/eco-12 `guard-off` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 1607458 kHz is 3.2% off the session median']
- babybear/katsura-12 `guard-off` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 2800062 kHz is 3.5% off the session median']
- w59/eco-12 `guard-rules` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 1674095 kHz is 4.8% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-rules` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 1983501 kHz is 4.1% off the session median']
- w59/gen-chandrasekhar-h-12 `guard-z0` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 1934076 kHz is 3.9% off the session median']
- w59/katsura-12 `guard-rules` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 2796376 kHz is 4.3% off the session median']
- w59/katsura-12 `guard-z0` w32 rep 1d28975eef20:2: complete, flagged ['bench clock 2792334 kHz is 3.7% off the session median']
- gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 `mr-lane` w32 rep 3132d172ee4e:0: complete, flagged ['sibling cpu 96 busy 5.5%', 'sibling cpu 97 busy 5.6%']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-off` w8 rep 3132d172ee4e:0: complete, flagged ['bench clock 1370656 kHz is 46.1% off the session median']
- m31/mq-dense-20-s20 `mq20-coprime` w32 rep 3132d172ee4e:1: complete, flagged ['bench clock 3201549 kHz is 3.6% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-off` w8 rep 3132d172ee4e:1: complete, flagged ['bench clock 1490799 kHz is 41.3% off the session median']
- gf31/planted-16x29-s1 `pl-coprime` w32 rep 3132d172ee4e:2: complete, flagged ['bench clock 2719126 kHz is 3.3% off the session median']
- gf31/minrank-ks-m8-n8-k6-r4-s1 `ks-off` w8 rep 3132d172ee4e:2: complete, flagged ["peak 200.4 MB against a cell median of 83.8 MB, with the solver's own peak_bytes (56.7 MB) inside the cell's range: the executable mapped with 2 MiB pages (#2326, #2470)"]
- m31/mq-dense-20-s20 `mq20-rules` w32 rep 3132d172ee4e:4: complete, flagged ['bench clock 3214089 kHz is 5.7% off the session median']
- m31/mq-dense-20-s20 `mq20-coprime` w32 rep 3132d172ee4e:4: complete, flagged ['bench clock 2992538 kHz is 3.2% off the session median']
- gf32003/planted-15x30-s1 `pl-coprime` w32 rep 3132d172ee4e:5: complete, flagged ['bench clock 3088448 kHz is 3.1% off the session median']
- gf31/mq-dense-20-s20 `mq20-off` w32 rep 3132d172ee4e:5: complete, flagged ['sibling cpu 97 busy 6.9%']
- gf31/mq-dense-20-s20 `mq20-rules` w32 rep 3132d172ee4e:5: complete, flagged ['bench clock 3251613 kHz is 4.5% off the session median']
- gf31/mq-dense-20-s1020 `mq20-coprime` w32 rep 3132d172ee4e:6: complete, flagged ['bench clock 3222553 kHz is 3.8% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-off` w8 rep 3132d172ee4e:6: complete, flagged ['bench clock 3185094 kHz is 25.3% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-rules` w8 rep 3132d172ee4e:6: complete, flagged ['bench clock 3060707 kHz is 6.6% off the session median']
- gf31/mq-dense-20-s20 `mq20-coprime` w32 rep 3132d172ee4e:7: complete, flagged ['bench clock 3207655 kHz is 3.7% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-off` w8 rep 3132d172ee4e:8: complete, flagged ['bench clock 3218646 kHz is 26.6% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-rules` w8 rep 3132d172ee4e:8: complete, flagged ['bench clock 1558793 kHz is 45.7% off the session median']
- gf31/minrank-ks-m9-n9-k4-r5-s1 `ks-off` w8 rep 3132d172ee4e:8: complete, flagged ['bench clock 3448690 kHz is 3.8% off the session median']
- dep/pt-poseidon2-rf2-rp2-s0.koalabear `kb-team16` w32 rep e4fe475d9d0e:6: complete, flagged ['sibling cpu 97 busy 5.1%']
- dep/pt-poseidon2-rf2-rp2-s0.koalabear `kb-rule` w32 rep e4fe475d9d0e:7: complete, flagged ['sibling cpu 96 busy 43.7%']
- dep/pt-poseidon2-rf2-rp2-s0.koalabear `kb-team16` w32 rep e4fe475d9d0e:7: complete, flagged ['sibling cpu 96 busy 27.8%']
- babybear/bilinear-7x7-s3-m28-d150 `sp-rules` w32 rep 97fcb713c37f:0: complete, flagged ['bench clock 1598649 kHz is 5.8% off the session median']
- babybear/bilinear-7x7-s3-m28-d150 `sp-bilinear` w32 rep 97fcb713c37f:0: complete, flagged ['bench clock 1598801 kHz is 5.8% off the session median']
- babybear/bilinear-7x7-s3-m28-d150 `sp-coprime` w32 rep 97fcb713c37f:0: complete, flagged ['sibling cpu 96 busy 8.5%', 'sibling cpu 97 busy 12.6%', 'bench clock 1966162 kHz is 4.0% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w8 rep 97fcb713c37f:0: complete, flagged ['bench clock 2920134 kHz is 16.8% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-bilinear` w32 rep 97fcb713c37f:1: complete, flagged ['bench clock 3602215 kHz is 3.9% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-off` w8 rep 97fcb713c37f:2: complete, flagged ['bench clock 3256589 kHz is 6.5% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w32 rep 97fcb713c37f:2: complete, flagged ['bench clock 1556706 kHz is 8.5% off the session median']
- m31/cyclic-7 `named-off` w8 rep ceae37fac1b5:0: complete, flagged ['bench clock 3418286 kHz is 4.7% off the session median']
- m31/cyclic-5 `named-rules` w1 rep ceae37fac1b5:2: complete, flagged ['peak 115.3 MB against 14.7 to 15.0 MB in the other five attempts of the cell: the executable mapped with 2 MiB pages (#2326, #2470)']
- gf31/mq-dense-18-s18 `ctl-rules` w32 rep ceae37fac1b5:2: complete, flagged ['bench clock 3284614 kHz is 4.4% off the session median']
- m31/mq-dense-14-s14 `ctl-off` w32 rep ceae37fac1b5:2: complete, flagged ['bench clock 3230682 kHz is 5.4% off the session median']
- babybear/mq-full-11-s0 `ctl-rules` w32 rep ceae37fac1b5:2: complete, flagged ["peak 289.9 MB against 168.6 to 173.1 MB in the other five attempts of the cell, with the solver's own peak_bytes the lowest of the six: the executable mapped with 2 MiB pages (#2326, #2470)"]
- babybear/eco-13 `guard-off` w32 rep 0a030ae24aaa:1: complete, flagged ["peak 452.5 MB against a cell median of 337.4 MB, with the solver's own peak_bytes (327.8 MB) inside the cell's range: the executable mapped with 2 MiB pages (#2326, #2470)"]
- w59/eco-12 `guard-z0` w32 rep 6fe35e460955:0: complete, flagged ['bench clock 1566190 kHz is 3.5% off the session median']
- w59/katsura-12 `guard-z0` w32 rep 6fe35e460955:0: complete, flagged ['bench clock 2838700 kHz is 5.2% off the session median']
- babybear/eco-12 `guard-rules` w1 rep 6fe35e460955:0: complete, flagged ['bench clock 4093047 kHz is 3.4% off the session median']
- babybear/katsura-12 `guard-rules` w32 rep 6fe35e460955:0: complete, flagged ['bench clock 2855985 kHz is 4.6% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-rules` w32 rep 6fe35e460955:1: complete, flagged ['bench clock 1856461 kHz is 4.7% off the session median']
- w59/katsura-12 `guard-off` w32 rep 6fe35e460955:2: complete, flagged ['bench clock 2824607 kHz is 3.9% off the session median']
- babybear/katsura-12 `guard-rules` w32 rep 6fe35e460955:2: complete, flagged ["peak 325.7 MB against a cell median of 222.2 MB, with the solver's own peak_bytes (207.8 MB) inside the cell's range: the executable mapped with 2 MiB pages (#2326, #2470)"]
- babybear/katsura-12 `guard-z0` w32 rep 6fe35e460955:2: complete, flagged ['bench clock 2816854 kHz is 3.6% off the session median']
- gf32003/planted-15x30-s1 `pl-coprime` w32 rep 2d3da79783cb:0: complete, flagged ['bench clock 3090424 kHz is 3.9% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-off` w8 rep 2d3da79783cb:1: complete, flagged ['bench clock 3316664 kHz is 12.4% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-off` w8 rep eb8bd4285f37:0: complete, flagged ['bench clock 3243743 kHz is 3.2% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:0: complete, flagged ['bench clock 3196008 kHz is 8.2% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w32 rep eb8bd4285f37:0: complete, flagged ['bench clock 1548594 kHz is 5.8% off the session median']
- babybear/bilinear-7x7-s3-m28-d150 `sp-coprime` w32 rep eb8bd4285f37:0: complete, flagged ['bench clock 1488752 kHz is 19.4% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w32 rep eb8bd4285f37:0: complete, flagged ['bench clock 1280227 kHz is 3.0% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:1: complete, flagged ['bench clock 3196911 kHz is 8.3% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-rules` w32 rep eb8bd4285f37:1: complete, flagged ['bench clock 3506370 kHz is 4.0% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:2: complete, flagged ['bench clock 3230296 kHz is 9.4% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-off` w8 rep eb8bd4285f37:2: complete, flagged ['bench clock 3260155 kHz is 3.7% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w32 rep eb8bd4285f37:2: complete, flagged ['bench clock 1252845 kHz is 5.1% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-rules` w32 rep eb8bd4285f37:2: complete, flagged ['bench clock 3483853 kHz is 3.3% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:3: complete, flagged ['bench clock 2698322 kHz is 8.6% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:4: complete, flagged ['bench clock 2704268 kHz is 8.4% off the session median']
- babybear/bilinear-7x7-s3-m28-d150 `sp-coprime` w32 rep eb8bd4285f37:4: complete, flagged ['bench clock 1960818 kHz is 6.2% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w8 rep eb8bd4285f37:4: complete, flagged ['bench clock 2501062 kHz is 14.5% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-bilinear` w32 rep eb8bd4285f37:4: complete, flagged ['bench clock 3614294 kHz is 4.7% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w8 rep eb8bd4285f37:5: complete, flagged ['bench clock 2710182 kHz is 8.2% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-off` w8 rep eb8bd4285f37:5: complete, flagged ['bench clock 3035606 kHz is 3.4% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-coprime` w32 rep eb8bd4285f37:5: complete, flagged ['bench clock 1527578 kHz is 4.4% off the session median']
- babybear/bilinear-6x8-s6-m21-d150 `sp-off` w32 rep eb8bd4285f37:5: complete, flagged ['bench clock 2056008 kHz is 3.5% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w8 rep eb8bd4285f37:5: complete, flagged ['bench clock 2500809 kHz is 14.6% off the session median']
- babybear/bilinear-7x7-s4-m21-d100 `sp-coprime` w32 rep eb8bd4285f37:5: complete, flagged ['bench clock 1387875 kHz is 5.1% off the session median']
- babybear/mq-full-11-s0 `ctl-rules` w32 rep 2384f83306d5:3: complete, flagged ['bench clock 3271239 kHz is 4.0% off the session median']
