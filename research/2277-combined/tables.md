# M45 S, the combined read: tables (#2277)

2537 attempts, 2463 complete and unflagged, 74 flagged, 19404 s (5.39 h) of child wall against a budget of 21600 s.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `guards` | `cbe0317103c4` | publication | 432 | 392 | 2763 | 0.77 |
| `guards-reread` | `67540eba27da` | publication | 42 | 42 | 418 | 0.12 |
| `guards-near` | `1276a9fd8d58` | publication | 14 | 14 | 49 | 0.01 |
| `small9` | `38bee9b1c40b` | publication | 477 | 465 | 559 | 0.16 |
| `bisect-kb` | `ce3cbbb59f22` | publication | 288 | 288 | 191 | 0.05 |
| `h412` | `c26f21fea876` | publication | 54 | 54 | 1237 | 0.34 |
| `claims` | `1cc484d24d55` | publication | 282 | 271 | 2196 | 0.61 |
| `sparse` | `dfad8cbbd8ed` | publication | 114 | 114 | 1280 | 0.36 |
| `b8x8` | `83ac97ab52f2` | publication | 2 | 2 | 2831 | 0.79 |
| `confirm-4x12` | `1f44195a2a49` | publication | 36 | 35 | 757 | 0.21 |
| `confirm-4x12` | `e1c4139a4a7d` | publication | 4 | 4 | 84 | 0.02 |
| `confirm-point` | `4366484a2260` | publication | 252 | 249 | 404 | 0.11 |
| `confirm` | `4fce5415b438` | publication | 144 | 144 | 597 | 0.17 |
| `confirm-near` | `92ceb14ede6a` | publication | 54 | 54 | 211 | 0.06 |
| `long` | `14022a97920a` | publication | 24 | 24 | 3650 | 1.01 |
| `confirm-wide` | `d9caf47455b7` | publication | 288 | 281 | 2161 | 0.60 |
| `confirm-short` | `3bc38eb24567` | publication | 30 | 30 | 18 | 0.01 |
| **total** | | | 2537 | 2463 | 19404 | 5.39 |

## 1. Ratios

`cand` is the candidate tree with no flag, `ranked` the same binary under `--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Guards: M40's 24 rows (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 1 | `cand` ÷ `z0` | 3 | 0.629 | 0.617 | 0.979 [0.969, 1.014] | 1.014 | 1.003 / 1.004 | pass |
| `babybear/eco-12` | 1 | `final` ÷ `z0` | 3 | 0.630 | 0.617 | 0.980 [0.940, 0.989] | 0.989 | 0.989 / 1.000 | pass |
| `babybear/eco-12` | 8 | `cand` ÷ `z0` | 9 | 0.347 | 0.343 | 0.991 [0.986, 0.995] | 0.997 | 1.000 / 1.028 | pass |
| `babybear/eco-12` | 8 | `final` ÷ `z0` | 9 | 0.347 | 0.344 | 0.992 [0.987, 1.015] | 1.019 | 0.996 / 1.032 | pass |
| `babybear/eco-12` | 32 | `cand` ÷ `z0` | 3 | 0.498 | 0.497 | 0.999 [0.996, 1.009] | 1.009 | 0.956 / 1.002 | pass |
| `babybear/eco-12` | 32 | `final` ÷ `z0` | 5 | 0.496 | 0.498 | 0.999 [0.983, 1.021] | 1.021 | 1.093 / 1.191 | pass |
| `babybear/eco-13` | 1 | `cand` ÷ `z0` | 3 | 3.407 | 3.341 | 0.981 [0.976, 0.986] | 0.986 | 1.001 / 1.005 | pass |
| `babybear/eco-13` | 1 | `final` ÷ `z0` | 3 | 3.417 | 3.347 | 0.979 [0.974, 0.983] | 0.983 | 1.000 / 1.006 | pass |
| `babybear/eco-13` | 8 | `cand` ÷ `z0` | 3 | 1.596 | 1.573 | 0.985 [0.974, 0.998] | 0.998 | 1.004 / 1.009 | pass |
| `babybear/eco-13` | 8 | `final` ÷ `z0` | 3 | 1.606 | 1.608 | 1.001 [0.997, 1.010] | 1.010 | 0.983 / 0.995 | pass |
| `babybear/eco-13` | 32 | `cand` ÷ `z0` | 3 | 1.667 | 1.652 | 0.991 [0.971, 0.994] | 0.994 | 1.002 / 1.022 | pass |
| `babybear/eco-13` | 32 | `final` ÷ `z0` | 3 | 1.697 | 1.660 | 0.978 [0.972, 0.998] | 0.998 | 0.997 / 1.006 | pass |
| `babybear/eco-14` | 1 | `cand` ÷ `z0` | 3 | 24.144 | 23.775 | 0.989 [0.983, 0.990] | 0.990 | 0.996 / 1.129 | pass |
| `babybear/eco-14` | 1 | `final` ÷ `z0` | 3 | 24.110 | 23.974 | 0.990 [0.988, 1.007] | 1.007 | 0.996 / 0.997 | pass |
| `babybear/eco-14` | 8 | `cand` ÷ `z0` | 9 | 9.547 | 9.502 | 0.998 [0.991, 1.003] | 1.003 | 0.999 / 1.006 | pass |
| `babybear/eco-14` | 8 | `final` ÷ `z0` | 9 | 9.529 | 9.548 | 1.001 [0.997, 1.026] | 1.026 | 1.000 / 1.003 | pass |
| `babybear/eco-14` | 32 | `cand` ÷ `z0` | 3 | 8.352 | 8.295 | 0.991 [0.990, 0.997] | 0.997 | 1.002 / 1.007 | pass |
| `babybear/eco-14` | 32 | `final` ÷ `z0` | 3 | 8.266 | 8.367 | 1.012 [0.997, 1.015] | 1.015 | 1.001 / 1.006 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `cand` ÷ `z0` | 3 | 0.538 | 0.531 | 0.992 [0.967, 0.999] | 0.999 | 1.009 / 1.021 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.537 | 0.532 | 0.991 [0.977, 0.992] | 0.992 | 0.998 / 1.011 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `cand` ÷ `z0` | 3 | 0.273 | 0.270 | 0.992 [0.991, 0.999] | 0.999 | 1.003 / 1.010 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.272 | 0.271 | 1.000 [0.997, 1.001] | 1.001 | 0.941 / 0.967 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `cand` ÷ `z0` | 2 | 0.327 | 0.324 | 0.990 [0.983, 0.996] | 0.996 | 1.010 / 1.018 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 5 | 0.325 | 0.322 | 1.003 [0.973, 1.005] | 1.005 | 1.027 / 1.071 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `cand` ÷ `z0` | 10 | 2.226 | 2.171 | 0.975 [0.971, 0.977] | 1.106 | 1.004 / 1.006 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 2.237 | 2.181 | 0.975 [0.973, 0.976] | 0.976 | 1.001 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `cand` ÷ `z0` | 3 | 1.068 | 1.062 | 0.995 [0.992, 1.016] | 1.016 | 1.001 / 1.007 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.069 | 1.069 | 0.998 [0.997, 1.000] | 1.000 | 1.005 / 1.085 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `cand` ÷ `z0` | 3 | 0.965 | 0.959 | 0.994 [0.985, 0.996] | 0.996 | 1.005 / 1.018 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 0.961 | 0.962 | 1.002 [0.989, 1.002] | 1.002 | 1.015 / 1.037 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `cand` ÷ `z0` | 3 | 10.873 | 10.381 | 0.956 [0.838, 0.959] | 0.959 | 1.000 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 10.763 | 10.448 | 0.972 [0.961, 0.974] | 0.974 | 1.000 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `cand` ÷ `z0` | 3 | 4.294 | 4.290 | 0.999 [0.991, 1.002] | 1.002 | 1.007 / 1.011 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.311 | 4.296 | 0.997 [0.994, 0.997] | 0.997 | 1.003 / 1.003 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `cand` ÷ `z0` | 3 | 3.499 | 3.481 | 0.994 [0.990, 0.998] | 0.998 | 1.007 / 1.020 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.504 | 3.484 | 0.992 [0.989, 0.995] | 0.995 | 0.998 / 1.013 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `cand` ÷ `z0` | 3 | 54.194 | 53.316 | 0.984 [0.979, 0.986] | 0.986 | 0.999 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `final` ÷ `z0` | 3 | 54.129 | 53.395 | 0.986 [0.984, 0.988] | 0.988 | 0.999 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `cand` ÷ `z0` | 4 | 18.965 | 19.090 | 1.008 [0.996, 1.010] | 1.010 | 0.999 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `final` ÷ `z0` | 3 | 18.936 | 19.068 | 1.006 [1.006, 1.007] | 1.007 | 0.999 / 1.003 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `cand` ÷ `z0` | 4 | 14.287 | 14.152 | 0.990 [0.979, 0.995] | 0.995 | 1.001 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `final` ÷ `z0` | 3 | 14.263 | 14.125 | 0.990 [0.989, 0.996] | 0.996 | 1.000 / 1.002 | pass |
| `babybear/katsura-12` | 1 | `cand` ÷ `z0` | 3 | 0.933 | 0.922 | 0.994 [0.983, 0.998] | 0.998 | 0.991 / 0.998 | pass |
| `babybear/katsura-12` | 1 | `final` ÷ `z0` | 3 | 0.923 | 0.922 | 0.993 [0.993, 1.002] | 1.002 | 0.991 / 0.992 | pass |
| `babybear/katsura-12` | 8 | `cand` ÷ `z0` | 9 | 0.356 | 0.360 | 1.009 [1.007, 1.017] | 1.017 | 1.006 / 1.012 | pass |
| `babybear/katsura-12` | 8 | `final` ÷ `z0` | 9 | 0.356 | 0.360 | 1.011 [1.003, 1.013] | 1.023 | 1.002 / 1.019 | pass |
| `babybear/katsura-12` | 32 | `cand` ÷ `z0` | 3 | 0.386 | 0.370 | 0.959 [0.959, 0.969] | 0.969 | 0.997 / 0.998 | pass |
| `babybear/katsura-12` | 32 | `final` ÷ `z0` | 5 | 0.387 | 0.371 | 0.962 [0.940, 0.977] | 0.977 | 0.995 / 1.015 | pass |
| `babybear/katsura-13` | 1 | `cand` ÷ `z0` | 3 | 5.513 | 5.427 | 0.985 [0.982, 0.986] | 0.986 | 0.997 / 0.997 | pass |
| `babybear/katsura-13` | 1 | `final` ÷ `z0` | 3 | 5.510 | 5.462 | 0.991 [0.977, 0.997] | 0.997 | 0.996 / 0.997 | pass |
| `babybear/katsura-13` | 8 | `cand` ÷ `z0` | 3 | 1.589 | 1.569 | 0.990 [0.987, 0.991] | 0.991 | 1.001 / 1.008 | pass |
| `babybear/katsura-13` | 8 | `final` ÷ `z0` | 3 | 1.590 | 1.587 | 0.998 [0.989, 1.007] | 1.007 | 0.997 / 1.073 | pass |
| `babybear/katsura-13` | 32 | `cand` ÷ `z0` | 3 | 1.365 | 1.340 | 0.979 [0.972, 0.985] | 0.985 | 1.000 / 1.007 | pass |
| `babybear/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.370 | 1.332 | 0.969 [0.967, 0.985] | 0.985 | 0.997 / 0.999 | pass |
| `babybear/mq-full-11-s0` | 1 | `cand` ÷ `z0` | 3 | 0.903 | 0.900 | 0.989 [0.989, 0.999] | 0.999 | 1.000 / 1.007 | pass |
| `babybear/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 0.901 | 0.905 | 1.005 [1.004, 1.012] | 1.012 | 0.999 / 1.000 | pass |
| `babybear/mq-full-11-s0` | 8 | `cand` ÷ `z0` | 3 | 0.226 | 0.226 | 1.002 [0.988, 1.006] | 1.006 | 1.004 / 1.030 | pass |
| `babybear/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.229 | 0.228 | 0.999 [0.981, 1.000] | 1.000 | 0.968 / 0.989 | pass |
| `babybear/mq-full-11-s0` | 32 | `cand` ÷ `z0` | 3 | 0.250 | 0.238 | 0.970 [0.947, 0.971] | 0.971 | 0.985 / 1.010 | pass |
| `babybear/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.247 | 0.239 | 0.966 [0.956, 0.970] | 0.970 | 1.049 / 1.059 | pass |
| `babybear/mq-full-12-s0` | 1 | `cand` ÷ `z0` | 3 | 6.185 | 6.189 | 1.001 [0.989, 1.003] | 1.003 | 1.001 / 1.001 | pass |
| `babybear/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 6.205 | 6.209 | 1.001 [0.991, 1.003] | 1.003 | 1.001 / 1.001 | pass |
| `babybear/mq-full-12-s0` | 8 | `cand` ÷ `z0` | 3 | 1.214 | 1.217 | 1.002 [0.990, 1.012] | 1.012 | 1.000 / 1.000 | pass |
| `babybear/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 1.216 | 1.224 | 1.010 [0.998, 1.013] | 1.013 | 1.004 / 1.026 | pass |
| `babybear/mq-full-12-s0` | 32 | `cand` ÷ `z0` | 3 | 0.771 | 0.759 | 0.985 [0.975, 0.985] | 0.985 | 1.000 / 1.002 | pass |
| `babybear/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 0.779 | 0.762 | 0.975 [0.970, 1.016] | 1.016 | 0.999 / 1.000 | pass |
| `babybear/noon-10` | 1 | `cand` ÷ `z0` | 3 | 6.017 | 5.965 | 0.992 [0.991, 0.997] | 0.997 | 1.000 / 1.000 | pass |
| `babybear/noon-10` | 1 | `final` ÷ `z0` | 3 | 6.035 | 5.989 | 0.992 [0.990, 1.037] | 1.037 | 1.000 / 1.000 | pass |
| `babybear/noon-10` | 8 | `cand` ÷ `z0` | 3 | 3.312 | 3.261 | 0.983 [0.982, 0.986] | 0.986 | 0.998 / 1.001 | pass |
| `babybear/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.318 | 3.257 | 0.977 [0.974, 0.993] | 0.993 | 0.997 / 0.998 | pass |
| `babybear/noon-10` | 32 | `cand` ÷ `z0` | 3 | 3.551 | 3.495 | 0.985 [0.983, 0.985] | 0.985 | 1.000 / 1.005 | pass |
| `babybear/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.543 | 3.502 | 0.994 [0.982, 0.997] | 0.997 | 0.994 / 0.997 | pass |
| `babybear/noon-9` | 1 | `cand` ÷ `z0` | 3 | 0.842 | 0.833 | 0.993 [0.990, 0.997] | 0.997 | 1.004 / 1.004 | pass |
| `babybear/noon-9` | 1 | `final` ÷ `z0` | 3 | 0.838 | 0.829 | 0.992 [0.990, 0.995] | 0.995 | 0.996 / 1.001 | pass |
| `babybear/noon-9` | 8 | `cand` ÷ `z0` | 3 | 0.543 | 0.524 | 0.966 [0.964, 0.971] | 0.971 | 0.988 / 1.001 | pass |
| `babybear/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.539 | 0.526 | 0.978 [0.977, 0.979] | 0.979 | 0.996 / 1.003 | pass |
| `babybear/noon-9` | 32 | `cand` ÷ `z0` | 3 | 0.657 | 0.637 | 0.971 [0.970, 0.976] | 0.976 | 0.986 / 0.987 | pass |
| `babybear/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.661 | 0.642 | 0.973 [0.965, 0.975] | 0.975 | 0.978 / 1.033 | pass |
| `w59/eco-12` | 1 | `cand` ÷ `z0` | 3 | 1.257 | 1.240 | 0.987 [0.982, 0.996] | 0.996 | 0.997 / 0.999 | pass |
| `w59/eco-12` | 1 | `final` ÷ `z0` | 3 | 1.245 | 1.238 | 0.992 [0.991, 1.005] | 1.005 | 0.997 / 1.005 | pass |
| `w59/eco-12` | 8 | `cand` ÷ `z0` | 3 | 0.454 | 0.455 | 1.001 [1.001, 1.001] | 1.001 | 1.005 / 1.040 | pass |
| `w59/eco-12` | 8 | `final` ÷ `z0` | 3 | 0.456 | 0.455 | 0.996 [0.992, 0.999] | 0.999 | 0.973 / 1.007 | pass |
| `w59/eco-12` | 32 | `cand` ÷ `z0` | 3 | 0.529 | 0.529 | 0.999 [0.995, 1.012] | 1.012 | 0.978 / 0.988 | pass |
| `w59/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.533 | 0.531 | 0.996 [0.988, 1.000] | 1.000 | 0.972 / 1.134 | pass |
| `w59/eco-13` | 1 | `cand` ÷ `z0` | 3 | 8.355 | 8.356 | 1.000 [0.990, 1.029] | 1.029 | 1.002 / 1.002 | pass |
| `w59/eco-13` | 1 | `final` ÷ `z0` | 3 | 8.374 | 8.262 | 0.986 [0.983, 1.029] | 1.029 | 1.002 / 1.002 | pass |
| `w59/eco-13` | 8 | `cand` ÷ `z0` | 3 | 2.595 | 2.588 | 0.997 [0.994, 0.999] | 0.999 | 0.988 / 0.998 | pass |
| `w59/eco-13` | 8 | `final` ÷ `z0` | 3 | 2.598 | 2.586 | 0.995 [0.992, 0.999] | 0.999 | 0.997 / 1.028 | pass |
| `w59/eco-13` | 32 | `cand` ÷ `z0` | 3 | 2.183 | 2.177 | 0.998 [0.981, 0.999] | 0.999 | 0.990 / 0.996 | pass |
| `w59/eco-13` | 32 | `final` ÷ `z0` | 3 | 2.189 | 2.175 | 0.994 [0.988, 1.019] | 1.019 | 1.001 / 1.007 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `cand` ÷ `z0` | 3 | 0.784 | 0.781 | 0.996 [0.989, 0.998] | 0.998 | 1.001 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.786 | 0.782 | 0.994 [0.994, 1.004] | 1.004 | 0.998 / 0.999 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `cand` ÷ `z0` | 3 | 0.290 | 0.286 | 0.987 [0.985, 0.989] | 0.989 | 1.011 / 1.019 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.289 | 0.286 | 0.989 [0.985, 0.992] | 0.992 | 1.003 / 1.028 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `cand` ÷ `z0` | 2 | 0.344 | 0.340 | 0.988 [0.977, 1.000] | 1.000 | 0.983 / 0.986 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 4 | 0.347 | 0.343 | 0.989 [0.977, 0.997] | 0.997 | 0.981 / 1.013 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `cand` ÷ `z0` | 3 | 3.681 | 3.640 | 0.989 [0.984, 1.003] | 1.003 | 1.004 / 1.004 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 3.672 | 3.627 | 0.986 [0.984, 0.988] | 0.988 | 1.001 / 1.004 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `cand` ÷ `z0` | 3 | 1.120 | 1.113 | 0.995 [0.992, 0.997] | 0.997 | 1.009 / 1.014 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.119 | 1.115 | 0.997 [0.990, 0.999] | 0.999 | 1.006 / 1.012 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `cand` ÷ `z0` | 3 | 1.031 | 1.026 | 0.995 [0.959, 1.003] | 1.003 | 0.995 / 1.014 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 1.037 | 1.022 | 0.985 [0.983, 0.991] | 0.991 | 1.003 / 1.006 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `cand` ÷ `z0` | 3 | 19.488 | 19.218 | 0.986 [0.984, 0.989] | 0.989 | 1.000 / 1.000 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 19.506 | 19.122 | 0.980 [0.977, 0.982] | 0.982 | 1.000 / 1.000 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `cand` ÷ `z0` | 3 | 4.968 | 4.950 | 0.996 [0.989, 1.001] | 1.001 | 1.000 / 1.002 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.977 | 4.965 | 0.997 [0.995, 1.003] | 1.003 | 1.001 / 1.002 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `cand` ÷ `z0` | 3 | 3.769 | 3.756 | 0.997 [0.990, 0.998] | 0.998 | 0.998 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.788 | 3.761 | 0.992 [0.991, 0.996] | 0.996 | 0.996 / 1.009 | pass |
| `w59/katsura-12` | 1 | `cand` ÷ `z0` | 3 | 2.390 | 2.387 | 0.999 [0.992, 1.003] | 1.003 | 0.999 / 1.000 | pass |
| `w59/katsura-12` | 1 | `final` ÷ `z0` | 3 | 2.396 | 2.385 | 0.995 [0.991, 1.004] | 1.004 | 0.992 / 0.999 | pass |
| `w59/katsura-12` | 8 | `cand` ÷ `z0` | 3 | 0.535 | 0.532 | 0.995 [0.993, 0.997] | 0.997 | 1.005 / 1.023 | pass |
| `w59/katsura-12` | 8 | `final` ÷ `z0` | 3 | 0.535 | 0.536 | 1.002 [0.999, 1.003] | 1.003 | 1.008 / 1.010 | pass |
| `w59/katsura-12` | 32 | `cand` ÷ `z0` | 3 | 0.413 | 0.407 | 0.990 [0.951, 1.004] | 1.004 | 1.010 / 1.028 | pass |
| `w59/katsura-12` | 32 | `final` ÷ `z0` | 4 | 0.414 | 0.409 | 0.989 [0.977, 0.997] | 0.997 | 1.004 / 1.015 | pass |
| `w59/katsura-13` | 1 | `cand` ÷ `z0` | 3 | 18.493 | 18.474 | 0.999 [0.996, 0.999] | 0.999 | 0.999 / 0.999 | pass |
| `w59/katsura-13` | 1 | `final` ÷ `z0` | 3 | 18.524 | 18.431 | 0.995 [0.992, 0.998] | 0.998 | 1.000 / 1.000 | pass |
| `w59/katsura-13` | 8 | `cand` ÷ `z0` | 3 | 3.122 | 3.117 | 0.998 [0.997, 0.999] | 0.999 | 1.004 / 1.007 | pass |
| `w59/katsura-13` | 8 | `final` ÷ `z0` | 3 | 3.124 | 3.113 | 0.995 [0.995, 0.997] | 0.997 | 1.001 / 1.023 | pass |
| `w59/katsura-13` | 32 | `cand` ÷ `z0` | 3 | 1.598 | 1.574 | 0.986 [0.968, 0.995] | 0.995 | 0.997 / 1.003 | pass |
| `w59/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.604 | 1.567 | 0.977 [0.973, 0.988] | 0.988 | 1.004 / 1.026 | pass |
| `w59/mq-full-11-s0` | 1 | `cand` ÷ `z0` | 3 | 2.770 | 2.762 | 0.991 [0.962, 1.043] | 1.043 | 0.998 / 1.001 | pass |
| `w59/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 2.760 | 2.756 | 0.998 [0.997, 1.004] | 1.004 | 1.000 / 1.001 | pass |
| `w59/mq-full-11-s0` | 8 | `cand` ÷ `z0` | 3 | 0.457 | 0.455 | 0.994 [0.993, 0.997] | 0.997 | 0.994 / 1.002 | pass |
| `w59/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.457 | 0.455 | 0.996 [0.994, 0.998] | 0.998 | 1.004 / 1.008 | pass |
| `w59/mq-full-11-s0` | 32 | `cand` ÷ `z0` | 3 | 0.295 | 0.284 | 0.962 [0.950, 0.965] | 0.965 | 0.995 / 1.028 | pass |
| `w59/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.294 | 0.284 | 0.971 [0.951, 0.983] | 0.983 | 1.013 / 1.026 | pass |
| `w59/mq-full-12-s0` | 1 | `cand` ÷ `z0` | 3 | 18.784 | 18.890 | 1.004 [1.001, 1.008] | 1.008 | 1.000 / 1.000 | pass |
| `w59/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 18.774 | 18.846 | 1.004 [1.000, 1.004] | 1.004 | 0.999 / 1.000 | pass |
| `w59/mq-full-12-s0` | 8 | `cand` ÷ `z0` | 3 | 2.807 | 2.793 | 0.995 [0.994, 0.996] | 0.996 | 1.002 / 1.005 | pass |
| `w59/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 2.802 | 2.793 | 0.997 [0.995, 0.999] | 0.999 | 0.997 / 1.004 | pass |
| `w59/mq-full-12-s0` | 32 | `cand` ÷ `z0` | 3 | 1.112 | 1.096 | 0.990 [0.961, 0.992] | 0.992 | 0.998 / 1.026 | pass |
| `w59/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 1.104 | 1.090 | 0.993 [0.985, 0.993] | 0.993 | 0.994 / 1.041 | pass |
| `w59/noon-10` | 1 | `cand` ÷ `z0` | 3 | 6.224 | 6.195 | 0.999 [0.987, 1.000] | 1.000 | 1.000 / 1.000 | pass |
| `w59/noon-10` | 1 | `final` ÷ `z0` | 3 | 6.193 | 6.180 | 0.996 [0.993, 0.999] | 0.999 | 1.000 / 1.000 | pass |
| `w59/noon-10` | 8 | `cand` ÷ `z0` | 3 | 3.480 | 3.433 | 0.987 [0.980, 0.988] | 0.988 | 0.997 / 0.998 | pass |
| `w59/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.479 | 3.445 | 0.992 [0.971, 0.992] | 0.992 | 0.994 / 0.997 | pass |
| `w59/noon-10` | 32 | `cand` ÷ `z0` | 3 | 3.710 | 3.626 | 0.976 [0.975, 1.000] | 1.000 | 0.995 / 0.999 | pass |
| `w59/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.693 | 3.656 | 0.988 [0.980, 0.998] | 0.998 | 0.998 / 0.999 | pass |
| `w59/noon-9` | 1 | `cand` ÷ `z0` | 3 | 0.882 | 0.876 | 0.996 [0.988, 0.997] | 0.997 | 1.002 / 1.002 | pass |
| `w59/noon-9` | 1 | `final` ÷ `z0` | 3 | 0.880 | 0.873 | 0.991 [0.987, 1.004] | 1.004 | 1.000 / 1.002 | pass |
| `w59/noon-9` | 8 | `cand` ÷ `z0` | 3 | 0.554 | 0.551 | 0.994 [0.977, 0.995] | 0.995 | 0.998 / 1.001 | pass |
| `w59/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.557 | 0.551 | 0.982 [0.975, 0.998] | 0.998 | 0.999 / 1.006 | pass |
| `w59/noon-9` | 32 | `cand` ÷ `z0` | 3 | 0.673 | 0.668 | 0.984 [0.981, 1.002] | 1.002 | 1.041 / 1.044 | pass |
| `w59/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.680 | 0.663 | 0.977 [0.950, 0.985] | 0.985 | 1.003 / 1.056 | pass |

- `cand` ÷ `z0`: 72 cells; worst 1.009 (`babybear/katsura-12` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.041, worst pair peak 1.129.
- `final` ÷ `z0`: 72 cells; worst 1.012 (`babybear/eco-14` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.093, worst pair peak 1.191.

### #2276's six point controls (`ctl`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/mq-full-11-s0` | 8 | `cand` ÷ `z0` | 9 | 1.937 | 1.060 | 0.547 [0.545, 0.549] | 0.551 | 0.996 / 1.003 | pass |
| `babybear/mq-full-11-s0` | 8 | `final` ÷ `z0` | 9 | 1.944 | 1.060 | 0.545 [0.544, 0.548] | 0.554 | 0.993 / 0.999 | pass |
| `babybear/mq-full-11-s0` | 32 | `cand` ÷ `z0` | 9 | 3.073 | 0.818 | 0.266 [0.264, 0.302] | 0.313 | 0.992 / 1.042 | pass |
| `babybear/mq-full-11-s0` | 32 | `final` ÷ `z0` | 9 | 3.081 | 0.816 | 0.267 [0.264, 0.319] | 0.355 | 0.987 / 1.028 | pass |
| `gf31/mq-dense-18-s18` | 8 | `cand` ÷ `z0` | 9 | 1.337 | 1.338 | 1.002 [0.995, 1.010] | 1.014 | 0.996 / 1.022 | pass |
| `gf31/mq-dense-18-s18` | 8 | `final` ÷ `z0` | 9 | 1.340 | 1.338 | 0.999 [0.989, 1.004] | 1.005 | 1.005 / 1.033 | pass |
| `gf31/mq-dense-18-s18` | 32 | `cand` ÷ `z0` | 7 | 0.743 | 0.735 | 0.992 [0.980, 0.999] | 1.003 | 1.019 / 1.038 | pass |
| `gf31/mq-dense-18-s18` | 32 | `final` ÷ `z0` | 8 | 0.746 | 0.742 | 0.996 [0.981, 1.013] | 1.019 | 0.996 / 1.003 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 8 | `cand` ÷ `z0` | 9 | 4.053 | 2.795 | 0.689 [0.687, 0.693] | 0.696 | 1.006 / 1.018 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 8 | `final` ÷ `z0` | 9 | 4.063 | 2.795 | 0.688 [0.687, 0.691] | 0.693 | 0.993 / 1.016 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 32 | `cand` ÷ `z0` | 8 | 4.406 | 2.553 | 0.582 [0.550, 0.593] | 0.600 | 1.003 / 1.024 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 32 | `final` ÷ `z0` | 9 | 4.396 | 2.618 | 0.592 [0.584, 0.602] | 0.610 | 1.001 / 1.013 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `cand` ÷ `z0` | 9 | 0.630 | 0.672 | 1.067 [1.065, 1.070] | 1.072 | 1.005 / 1.034 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `final` ÷ `z0` | 9 | 0.628 | 0.626 | 0.998 [0.996, 1.003] | 1.004 | 1.004 / 1.029 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `cand` ÷ `z0` | 9 | 0.535 | 0.584 | 1.091 [1.088, 1.112] | 1.291 | 0.994 / 1.015 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `final` ÷ `z0` | 9 | 0.534 | 0.534 | 0.999 [0.990, 1.012] | 1.012 | 0.997 / 1.027 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `cand` ÷ `z0` | 9 | 0.630 | 0.675 | 1.070 [1.066, 1.073] | 1.074 | 1.014 / 1.025 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `final` ÷ `z0` | 9 | 0.630 | 0.628 | 0.999 [0.992, 1.000] | 1.013 | 1.005 / 1.024 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `cand` ÷ `z0` | 9 | 0.534 | 0.585 | 1.092 [1.085, 1.168] | 1.254 | 1.002 / 1.022 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `final` ÷ `z0` | 9 | 0.532 | 0.536 | 1.006 [1.003, 1.016] | 1.019 | 1.000 / 1.033 | pass |
| `m31/mq-dense-14-s14` | 8 | `cand` ÷ `z0` | 8 | 0.088 | 0.089 | 1.008 [0.990, 1.016] | 1.030 | 0.993 / 1.042 | pass |
| `m31/mq-dense-14-s14` | 8 | `final` ÷ `z0` | 9 | 0.088 | 0.088 | 0.996 [0.993, 1.000] | 1.009 | 0.957 / 1.003 | pass |
| `m31/mq-dense-14-s14` | 32 | `cand` ÷ `z0` | 7 | 0.096 | 0.095 | 0.988 [0.968, 1.043] | 1.055 | 0.971 / 1.050 | pass |
| `m31/mq-dense-14-s14` | 32 | `final` ÷ `z0` | 7 | 0.096 | 0.095 | 1.006 [0.978, 1.010] | 1.029 | 0.977 / 1.013 | pass |

- `cand` ÷ `z0`: 12 cells; worst 1.092 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.019, worst pair peak 1.050.
- `final` ÷ `z0`: 12 cells; worst 1.006 (`m31/mq-dense-14-s14` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.005, worst pair peak 1.033.

### Bisection: the KoalaBear Poseidon2 R_P = 2 point controls, one escape flag an arm (`kb`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `cand` ÷ `z0` | 9 | 0.629 | 0.673 | 1.068 [1.065, 1.072] | 1.086 | 1.006 / 1.037 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `alloff` ÷ `z0` | 9 | 0.629 | 0.628 | 0.998 [0.994, 1.000] | 1.001 | 1.006 / 1.017 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `alloff` ÷ `cand` | 9 | 0.673 | 0.628 | 0.933 [0.929, 0.937] | 0.940 | 0.996 / 1.018 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `complete` ÷ `z0` | 9 | 0.629 | 0.672 | 1.067 [1.064, 1.070] | 1.072 | 1.008 / 1.042 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `complete` ÷ `cand` | 9 | 0.673 | 0.672 | 0.999 [0.997, 1.003] | 1.004 | 1.007 / 1.017 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `dw1` ÷ `z0` | 9 | 0.629 | 0.627 | 0.997 [0.995, 1.001] | 1.003 | 1.005 / 1.045 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `dw1` ÷ `cand` | 9 | 0.673 | 0.627 | 0.934 [0.930, 0.936] | 0.938 | 1.006 / 1.014 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `nomoment` ÷ `z0` | 9 | 0.629 | 0.672 | 1.069 [1.065, 1.072] | 1.077 | 1.013 / 1.041 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `nomoment` ÷ `cand` | 9 | 0.673 | 0.672 | 1.001 [0.995, 1.005] | 1.011 | 1.000 / 1.023 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `noparked` ÷ `z0` | 9 | 0.629 | 0.672 | 1.067 [1.064, 1.070] | 1.070 | 1.016 / 1.030 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `noparked` ÷ `cand` | 9 | 0.673 | 0.672 | 0.999 [0.995, 1.003] | 1.004 | 1.005 / 1.025 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `nosort` ÷ `z0` | 9 | 0.629 | 0.672 | 1.069 [1.067, 1.070] | 1.071 | 1.005 / 1.045 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 8 | `nosort` ÷ `cand` | 9 | 0.673 | 0.672 | 1.000 [0.998, 1.004] | 1.006 | 0.996 / 1.011 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `cand` ÷ `z0` | 9 | 0.539 | 0.592 | 1.100 [1.086, 1.156] | 1.190 | 1.008 / 1.037 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `alloff` ÷ `z0` | 9 | 0.539 | 0.536 | 0.993 [0.986, 1.005] | 1.010 | 0.992 / 1.014 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `alloff` ÷ `cand` | 9 | 0.592 | 0.536 | 0.907 [0.869, 0.918] | 0.924 | 0.983 / 1.006 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `complete` ÷ `z0` | 9 | 0.539 | 0.585 | 1.083 [1.076, 1.099] | 1.127 | 0.999 / 1.022 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `complete` ÷ `cand` | 9 | 0.592 | 0.585 | 0.973 [0.936, 0.999] | 1.031 | 0.995 / 1.022 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `dw1` ÷ `z0` | 9 | 0.539 | 0.533 | 0.991 [0.987, 0.998] | 1.002 | 1.000 / 1.037 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `dw1` ÷ `cand` | 9 | 0.592 | 0.533 | 0.900 [0.854, 0.915] | 0.921 | 0.996 / 1.018 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `nomoment` ÷ `z0` | 9 | 0.539 | 0.587 | 1.089 [1.075, 1.228] | 1.229 | 1.001 / 1.021 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `nomoment` ÷ `cand` | 9 | 0.592 | 0.587 | 1.003 [0.933, 1.076] | 1.129 | 0.996 / 1.007 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `noparked` ÷ `z0` | 9 | 0.539 | 0.584 | 1.087 [1.082, 1.094] | 1.177 | 1.000 / 1.031 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `noparked` ÷ `cand` | 9 | 0.592 | 0.584 | 0.995 [0.936, 1.000] | 1.086 | 0.995 / 1.012 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `nosort` ÷ `z0` | 9 | 0.539 | 0.582 | 1.087 [1.065, 1.165] | 1.273 | 1.004 / 1.023 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s0` | 32 | `nosort` ÷ `cand` | 9 | 0.592 | 0.582 | 0.988 [0.922, 1.075] | 1.165 | 0.999 / 1.029 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `cand` ÷ `z0` | 9 | 0.631 | 0.673 | 1.066 [1.063, 1.073] | 1.082 | 1.005 / 1.024 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `alloff` ÷ `z0` | 9 | 0.631 | 0.628 | 0.996 [0.991, 0.998] | 1.002 | 1.006 / 1.029 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `alloff` ÷ `cand` | 9 | 0.673 | 0.628 | 0.932 [0.929, 0.936] | 0.940 | 1.001 / 1.021 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `complete` ÷ `z0` | 9 | 0.631 | 0.674 | 1.068 [1.064, 1.070] | 1.071 | 1.014 / 1.018 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `complete` ÷ `cand` | 9 | 0.673 | 0.674 | 0.999 [0.997, 1.000] | 1.004 | 0.996 / 1.024 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `dw1` ÷ `z0` | 9 | 0.631 | 0.627 | 0.995 [0.992, 0.997] | 0.998 | 1.010 / 1.037 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `dw1` ÷ `cand` | 9 | 0.673 | 0.627 | 0.932 [0.927, 0.935] | 0.936 | 0.998 / 1.029 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `nomoment` ÷ `z0` | 9 | 0.631 | 0.673 | 1.066 [1.063, 1.071] | 1.072 | 1.002 / 1.032 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `nomoment` ÷ `cand` | 9 | 0.673 | 0.673 | 0.999 [0.995, 1.003] | 1.005 | 0.993 / 1.030 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `noparked` ÷ `z0` | 9 | 0.631 | 0.672 | 1.066 [1.061, 1.071] | 1.071 | 0.992 / 1.026 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `noparked` ÷ `cand` | 9 | 0.673 | 0.672 | 0.999 [0.992, 1.002] | 1.002 | 0.996 / 1.008 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `nosort` ÷ `z0` | 9 | 0.631 | 0.673 | 1.065 [1.064, 1.071] | 1.072 | 1.001 / 1.039 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 8 | `nosort` ÷ `cand` | 9 | 0.673 | 0.673 | 1.002 [0.992, 1.004] | 1.004 | 1.004 / 1.021 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `cand` ÷ `z0` | 9 | 0.534 | 0.587 | 1.101 [1.068, 1.171] | 1.257 | 0.992 / 1.015 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `alloff` ÷ `z0` | 9 | 0.534 | 0.541 | 1.008 [0.991, 1.020] | 1.020 | 0.996 / 1.020 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `alloff` ÷ `cand` | 9 | 0.587 | 0.541 | 0.917 [0.872, 0.933] | 0.938 | 1.007 / 1.023 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `complete` ÷ `z0` | 9 | 0.534 | 0.605 | 1.113 [1.089, 1.205] | 1.264 | 1.005 / 1.025 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `complete` ÷ `cand` | 9 | 0.587 | 0.605 | 1.025 [0.992, 1.054] | 1.092 | 1.004 / 1.033 | over |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `dw1` ÷ `z0` | 9 | 0.534 | 0.536 | 0.998 [0.989, 1.002] | 1.005 | 1.003 / 1.019 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `dw1` ÷ `cand` | 9 | 0.587 | 0.536 | 0.910 [0.851, 0.927] | 0.930 | 1.012 / 1.031 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `nomoment` ÷ `z0` | 9 | 0.534 | 0.585 | 1.104 [1.069, 1.191] | 1.204 | 0.984 / 1.036 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `nomoment` ÷ `cand` | 9 | 0.587 | 0.585 | 1.006 [0.997, 1.028] | 1.103 | 0.998 / 1.026 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `noparked` ÷ `z0` | 9 | 0.534 | 0.581 | 1.092 [1.075, 1.160] | 1.288 | 1.000 / 1.026 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `noparked` ÷ `cand` | 9 | 0.587 | 0.581 | 0.991 [0.930, 1.069] | 1.193 | 1.007 / 1.034 | pass |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `nosort` ÷ `z0` | 9 | 0.534 | 0.586 | 1.088 [1.078, 1.148] | 1.277 | 1.010 / 1.019 | **FAIL** |
| `koalabear/pt-poseidon2-rf2-rp2-s1` | 32 | `nosort` ÷ `cand` | 9 | 0.587 | 0.586 | 0.995 [0.937, 1.053] | 1.154 | 1.020 / 1.032 | pass |

- `cand` ÷ `z0`: 4 cells; worst 1.101 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.008, worst pair peak 1.037.
- `alloff` ÷ `z0`: 4 cells; worst 1.008 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.006, worst pair peak 1.029.
- `alloff` ÷ `cand`: 4 cells; worst 0.933 (`koalabear/pt-poseidon2-rf2-rp2-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.007, worst pair peak 1.023.
- `complete` ÷ `z0`: 4 cells; worst 1.113 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.014, worst pair peak 1.042.
- `complete` ÷ `cand`: 4 cells; worst 1.025 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 1 over 1.02, 0 with the interval above it; worst median peak 1.007, worst pair peak 1.033.
- `dw1` ÷ `z0`: 4 cells; worst 0.998 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.010, worst pair peak 1.045.
- `dw1` ÷ `cand`: 4 cells; worst 0.934 (`koalabear/pt-poseidon2-rf2-rp2-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.012, worst pair peak 1.031.
- `nomoment` ÷ `z0`: 4 cells; worst 1.104 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.013, worst pair peak 1.041.
- `nomoment` ÷ `cand`: 4 cells; worst 1.006 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.030.
- `noparked` ÷ `z0`: 4 cells; worst 1.092 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.016, worst pair peak 1.031.
- `noparked` ÷ `cand`: 4 cells; worst 0.999 (`koalabear/pt-poseidon2-rf2-rp2-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.007, worst pair peak 1.034.
- `nosort` ÷ `z0`: 4 cells; worst 1.088 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 32); 4 over 1.02, 4 with the interval above it; worst median peak 1.010, worst pair peak 1.045.
- `nosort` ÷ `cand`: 4 cells; worst 1.002 (`koalabear/pt-poseidon2-rf2-rp2-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.020, worst pair peak 1.032.

### #2018's four conventional guards (forced `--engine f4`) (`named`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `m31/cyclic-5` | 1 | `cand` ÷ `z0` | 9 | 0.001 | 0.001 | 1.019 [0.998, 1.038] | 1.039 | 1.000 / 1.082 | pass |
| `m31/cyclic-5` | 8 | `cand` ÷ `z0` | 9 | 0.001 | 0.001 | 1.003 [0.980, 1.019] | 1.024 | 0.999 / 1.084 | pass |
| `m31/cyclic-7` | 1 | `cand` ÷ `z0` | 7 | 0.196 | 0.195 | 0.998 [0.984, 1.013] | 1.020 | 1.046 / 1.051 | pass |
| `m31/cyclic-7` | 8 | `cand` ÷ `z0` | 6 | 0.078 | 0.078 | 1.004 [1.001, 1.016] | 1.024 | 1.050 / 1.147 | pass |
| `m31/katsura-11` | 1 | `cand` ÷ `z0` | 9 | 6.559 | 6.544 | 0.998 [0.995, 1.001] | 1.003 | 1.002 / 1.009 | pass |
| `m31/katsura-11` | 8 | `cand` ÷ `z0` | 9 | 1.156 | 1.153 | 0.998 [0.996, 1.000] | 1.001 | 1.004 / 1.022 | pass |
| `m31/katsura-7` | 1 | `cand` ÷ `z0` | 9 | 0.004 | 0.004 | 1.006 [1.004, 1.013] | 1.015 | 1.070 / 1.075 | pass |
| `m31/katsura-7` | 8 | `cand` ÷ `z0` | 9 | 0.003 | 0.003 | 1.005 [0.996, 1.012] | 1.014 | 1.004 / 1.147 | pass |

- `cand` ÷ `z0`: 8 cells; worst 1.019 (`m31/cyclic-5` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.070, worst pair peak 1.147.

### P3, P4: the D = 2,401 point (`d2401`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 16 | `cand` ÷ `z0` | 9 | 4.259 | 2.388 | 0.561 [0.508, 0.583] | 0.587 | 1.003 / 1.013 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 16 | `final` ÷ `z0` | 9 | 4.245 | 2.419 | 0.567 [0.512, 0.586] | 0.588 | 0.991 / 1.017 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 32 | `cand` ÷ `z0` | 9 | 4.394 | 2.587 | 0.590 [0.524, 0.594] | 0.596 | 0.984 / 1.008 | pass |
| `goldilocks/pt-poseidon2-rf2-rp2-s0` | 32 | `final` ÷ `z0` | 9 | 4.389 | 2.649 | 0.603 [0.594, 0.607] | 0.608 | 1.007 / 1.017 | pass |

- `cand` ÷ `z0`: 2 cells; worst 0.590 (`goldilocks/pt-poseidon2-rf2-rp2-s0` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.003, worst pair peak 1.013.
- `final` ÷ `z0`: 2 cells; worst 0.603 (`goldilocks/pt-poseidon2-rf2-rp2-s0` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.007, worst pair peak 1.017.

### `gen-phosphorylation-7` (`phos`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `p31/gen-phosphorylation-7` | 1 | `cand` ÷ `z0` | 9 | 0.006 | 0.006 | 1.005 [1.002, 1.013] | 1.016 | 0.998 / 1.066 | pass |
| `p31/gen-phosphorylation-7` | 1 | `ranked` ÷ `cand` | 9 | 0.006 | 0.006 | 1.009 [0.999, 1.013] | 1.015 | 1.000 / 1.069 | pass |
| `p31/gen-phosphorylation-7` | 1 | `ranked` ÷ `z0` | 9 | 0.006 | 0.006 | 1.012 [1.009, 1.015] | 1.021 | 1.000 / 1.065 | pass |
| `p31/gen-phosphorylation-7` | 8 | `cand` ÷ `z0` | 9 | 0.008 | 0.008 | 1.003 [0.962, 1.040] | 1.047 | 1.057 / 1.133 | pass |
| `p31/gen-phosphorylation-7` | 8 | `ranked` ÷ `cand` | 9 | 0.008 | 0.008 | 0.943 [0.914, 0.977] | 0.996 | 0.999 / 1.067 | pass |
| `p31/gen-phosphorylation-7` | 8 | `ranked` ÷ `z0` | 9 | 0.008 | 0.008 | 0.940 [0.923, 0.980] | 0.985 | 1.062 / 1.132 | pass |
| `p31/gen-phosphorylation-7` | 32 | `cand` ÷ `z0` | 9 | 0.015 | 0.015 | 1.013 [0.977, 1.046] | 1.212 | 0.997 / 1.141 | pass |
| `p31/gen-phosphorylation-7` | 32 | `ranked` ÷ `cand` | 9 | 0.015 | 0.015 | 0.956 [0.893, 0.993] | 1.010 | 1.006 / 1.208 | pass |
| `p31/gen-phosphorylation-7` | 32 | `ranked` ÷ `z0` | 9 | 0.015 | 0.015 | 0.960 [0.912, 1.015] | 1.023 | 0.996 / 1.147 | pass |

- `cand` ÷ `z0`: 3 cells; worst 1.013 (`p31/gen-phosphorylation-7` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.057, worst pair peak 1.141.
- `ranked` ÷ `cand`: 3 cells; worst 1.009 (`p31/gen-phosphorylation-7` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.006, worst pair peak 1.208.
- `ranked` ÷ `z0`: 3 cells; worst 1.012 (`p31/gen-phosphorylation-7` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.062, worst pair peak 1.147.

### Bilinear 4×12 (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `cand` ÷ `z0` | 9 | 29.773 | 29.711 | 0.998 [0.996, 1.001] | 1.005 | 1.000 / 1.002 | pass |
| `babybear/bilinear-4x12-s8014` | 8 | `ranked` ÷ `cand` | 9 | 29.711 | 16.919 | 0.569 [0.568, 0.572] | 0.574 | 0.992 / 0.995 | pass |
| `babybear/bilinear-4x12-s8014` | 8 | `ranked` ÷ `z0` | 9 | 29.773 | 16.919 | 0.568 [0.567, 0.569] | 0.571 | 0.991 / 0.994 | pass |
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 10 | 29.850 | 16.943 | 0.568 [0.567, 0.569] | 0.570 | 0.992 / 0.993 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `cand` ÷ `z0` | 9 | 21.729 | 21.700 | 0.999 [0.991, 1.006] | 1.009 | 1.008 / 1.014 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `ranked` ÷ `cand` | 9 | 21.700 | 11.387 | 0.524 [0.522, 0.526] | 0.526 | 0.998 / 1.014 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `ranked` ÷ `z0` | 9 | 21.729 | 11.387 | 0.524 [0.520, 0.526] | 0.526 | 1.003 / 1.014 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 21.716 | 11.427 | 0.525 [0.521, 0.529] | 0.530 | 1.000 / 1.013 | pass |
| `goldilocks/bilinear-4x12-s1` | 8 | `ranked` ÷ `cand` | 3 | 76.745 | 48.649 | 0.634 [0.634, 0.634] | 0.634 | 0.994 / 0.996 | pass |
| `goldilocks/bilinear-4x12-s1` | 32 | `ranked` ÷ `cand` | 3 | 45.437 | 23.816 | 0.524 [0.522, 0.525] | 0.525 | 1.009 / 1.017 | pass |

- `cand` ÷ `z0`: 2 cells; worst 0.999 (`babybear/bilinear-4x12-s8014` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.008, worst pair peak 1.014.
- `ranked` ÷ `cand`: 4 cells; worst 0.634 (`goldilocks/bilinear-4x12-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.009, worst pair peak 1.017.
- `ranked` ÷ `z0`: 2 cells; worst 0.568 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.003, worst pair peak 1.014.
- `final` ÷ `z0`: 2 cells; worst 0.568 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.013.

### F1: AIR chain heights 1–4, basis (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `cand` ÷ `z0` | 3 | 0.678 | 0.605 | 0.884 [0.880, 0.921] | 0.921 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `cand` ÷ `z0` | 3 | 0.676 | 0.601 | 0.888 [0.888, 0.891] | 0.891 | 0.999 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `cand` ÷ `z0` | 3 | 2.770 | 2.547 | 0.919 [0.914, 0.920] | 0.920 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `cand` ÷ `z0` | 3 | 2.800 | 2.597 | 0.930 [0.917, 0.933] | 0.933 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-3` | 8 | `cand` ÷ `z0` | 3 | 5.764 | 5.251 | 0.912 [0.911, 0.915] | 0.915 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-3` | 32 | `cand` ÷ `z0` | 3 | 5.798 | 5.250 | 0.905 [0.904, 0.907] | 0.907 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 8 | `cand` ÷ `z0` | 3 | 11.841 | 11.156 | 0.942 [0.941, 1.005] | 1.005 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 32 | `cand` ÷ `z0` | 3 | 11.955 | 11.228 | 0.939 [0.937, 0.940] | 0.940 | 1.000 / 1.000 | pass |

- `cand` ÷ `z0`: 8 cells; worst 0.942 (`babybear/poseidon2-air-chain-4` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.

### P1: AIR chain heights 1 and 2, point (`airpt`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `cand` ÷ `z0` | 3 | 0.808 | 0.059 | 0.072 [0.072, 0.073] | 0.073 | 0.953 / 0.954 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `cand` ÷ `z0` | 2 | 0.810 | 0.059 | 0.073 [0.073, 0.073] | 0.073 | 0.954 / 0.954 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `cand` ÷ `z0` | 3 | 3.416 | 0.172 | 0.050 [0.050, 0.051] | 0.051 | 0.911 / 0.911 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `cand` ÷ `z0` | 3 | 3.424 | 0.172 | 0.051 [0.050, 0.052] | 0.052 | 0.911 / 0.911 | pass |

- `cand` ÷ `z0`: 4 cells; worst 0.073 (`babybear/poseidon2-air-chain-1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.954, worst pair peak 0.954.

### R1: nine Kipnis–Shamir rows (`ks`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | `cand` ÷ `z0` | 2 | 0.054 | 0.007 | 0.131 [0.131, 0.131] | 0.131 | 0.824 / 0.824 | pass |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | `cand` ÷ `z0` | 3 | 0.041 | 0.007 | 0.175 [0.175, 0.179] | 0.179 | 0.833 / 0.833 | pass |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | `cand` ÷ `z0` | 2 | 0.070 | 0.007 | 0.104 [0.104, 0.104] | 0.104 | 1.014 / 1.153 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | `cand` ÷ `z0` | 3 | 0.233 | 0.019 | 0.080 [0.078, 0.080] | 0.080 | 0.483 / 0.483 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | `cand` ÷ `z0` | 3 | 0.155 | 0.017 | 0.108 [0.106, 0.108] | 0.108 | 0.531 / 0.539 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | `cand` ÷ `z0` | 3 | 0.212 | 0.018 | 0.083 [0.082, 0.084] | 0.084 | 0.584 / 0.673 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | `cand` ÷ `z0` | 3 | 0.206 | 0.019 | 0.090 [0.088, 0.092] | 0.092 | 0.525 / 0.529 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | `cand` ÷ `z0` | 3 | 0.135 | 0.018 | 0.135 [0.134, 0.135] | 0.135 | 0.502 / 0.510 | pass |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | `cand` ÷ `z0` | 3 | 0.190 | 0.019 | 0.101 [0.098, 0.102] | 0.102 | 0.575 / 0.586 | pass |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | `cand` ÷ `z0` | 2 | 1.437 | 0.080 | 0.056 [0.056, 0.056] | 0.056 | 0.342 / 0.345 | pass |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | `cand` ÷ `z0` | 2 | 0.666 | 0.050 | 0.076 [0.075, 0.076] | 0.076 | 0.307 / 0.314 | pass |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | `cand` ÷ `z0` | 3 | 0.686 | 0.056 | 0.081 [0.081, 0.084] | 0.084 | 0.342 / 0.359 | pass |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | `cand` ÷ `z0` | 3 | 0.632 | 0.056 | 0.089 [0.089, 0.089] | 0.089 | 0.385 / 0.385 | pass |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | `cand` ÷ `z0` | 3 | 0.366 | 0.033 | 0.090 [0.088, 0.090] | 0.090 | 0.378 / 0.390 | pass |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | `cand` ÷ `z0` | 3 | 0.410 | 0.033 | 0.081 [0.079, 0.081] | 0.081 | 0.407 / 0.434 | pass |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | `cand` ÷ `z0` | 3 | 1.178 | 0.111 | 0.094 [0.092, 0.095] | 0.095 | 0.299 / 0.319 | pass |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | `cand` ÷ `z0` | 3 | 0.536 | 0.059 | 0.110 [0.110, 0.111] | 0.111 | 0.261 / 0.264 | pass |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | `cand` ÷ `z0` | 2 | 0.559 | 0.057 | 0.102 [0.101, 0.103] | 0.103 | 0.302 / 0.315 | pass |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | `cand` ÷ `z0` | 3 | 17.279 | 0.210 | 0.012 [0.012, 0.012] | 0.012 | 0.090 / 0.092 | pass |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | `cand` ÷ `z0` | 2 | 6.256 | 0.119 | 0.019 [0.019, 0.019] | 0.019 | 0.082 / 0.083 | pass |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | `cand` ÷ `z0` | 3 | 4.928 | 0.120 | 0.024 [0.024, 0.025] | 0.025 | 0.078 / 0.082 | pass |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | `cand` ÷ `z0` | 2 | 0.706 | 0.059 | 0.083 [0.083, 0.083] | 0.083 | 0.373 / 0.376 | pass |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | `cand` ÷ `z0` | 3 | 0.400 | 0.033 | 0.083 [0.082, 0.084] | 0.084 | 0.382 / 0.390 | pass |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | `cand` ÷ `z0` | 3 | 0.434 | 0.033 | 0.076 [0.075, 0.077] | 0.077 | 0.399 / 0.408 | pass |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | `cand` ÷ `z0` | 3 | 35.912 | 0.162 | 0.005 [0.004, 0.005] | 0.005 | 0.041 / 0.042 | pass |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | `cand` ÷ `z0` | 2 | 15.778 | 0.124 | 0.008 [0.007, 0.009] | 0.009 | 0.039 / 0.039 | pass |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | `cand` ÷ `z0` | 2 | 12.152 | 0.118 | 0.010 [0.010, 0.010] | 0.010 | 0.035 / 0.036 | pass |

- `cand` ÷ `z0`: 27 cells; worst 0.175 (`gf31/minrank-ks-m6-n6-k4-r3-s1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.014, worst pair peak 1.153.

### R1: the four Kipnis–Shamir rows Z0 does not finish in 120 s (candidate alone) (`ksslow`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | `cand` alone | 3 | - | 11.676 | - | - | - | - |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | `cand` alone | 3 | - | 2.502 | - | - | - | - |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | `cand` alone | 3 | - | 1.389 | - | - | - | - |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | `cand` alone | 2 | - | 1.134 | - | - | - | - |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | `cand` alone | 3 | - | 0.571 | - | - | - | - |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | `cand` alone | 3 | - | 0.504 | - | - | - | - |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | `cand` alone | 3 | - | 24.505 | - | - | - | - |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | `cand` alone | 3 | - | 8.201 | - | - | - | - |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | `cand` alone | 3 | - | 6.265 | - | - | - | - |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | `cand` alone | 3 | - | 2.211 | - | - | - | - |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | `cand` alone | 3 | - | 1.291 | - | - | - | - |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | `cand` alone | 3 | - | 1.212 | - | - | - | - |


### P3, P4: the D = 16,807 point (`d16807`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/pt-poseidon2-rf2-rp3-s8014` | 32 | `final` ÷ `z0` | 3 | 321.979 | 239.257 | 0.743 [0.724, 0.754] | 0.754 | 1.000 / 1.002 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.743 (`goldilocks/pt-poseidon2-rf2-rp3-s8014` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.002.

### Katsura-13 lex, default route (`k13`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `wide64/conv-katsura-13` | 16 | `final` ÷ `z0` | 3 | 14.202 | 7.230 | 0.510 [0.508, 0.564] | 0.564 | 0.998 / 1.001 | pass |
| `wide64/conv-katsura-13` | 32 | `final` ÷ `z0` | 3 | 14.512 | 9.665 | 0.666 [0.622, 0.678] | 0.678 | 0.996 / 1.026 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.666 (`wide64/conv-katsura-13` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.998, worst pair peak 1.026.

### Poseidon2 R_P = 3 basis (conventional F4 ships) (`rp3`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | `final` ÷ `z0` | 3 | 297.497 | 301.060 | 1.012 [0.991, 1.015] | 1.015 | 1.000 / 1.000 | pass |

- `final` ÷ `z0`: 1 cells; worst 1.012 (`goldilocks/poseidon2-rf2-rp3-s0` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.

### Ranked rule: seeded sparse bilinear rows (`sp`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-6x8-s6-m17-d150` | 1 | `ranked` ÷ `cand` | 3 | 3.762 | 3.743 | 0.995 [0.990, 0.997] | 0.997 | 0.991 / 0.994 | pass |
| `babybear/bilinear-6x8-s6-m17-d150` | 8 | `ranked` ÷ `cand` | 3 | 2.395 | 1.571 | 0.656 [0.655, 0.656] | 0.656 | 1.027 / 1.031 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 1 | `ranked` ÷ `cand` | 3 | 0.535 | 0.536 | 1.003 [0.993, 1.008] | 1.008 | 0.993 / 1.000 | pass |
| `babybear/bilinear-6x8-s6-m21-d150` | 8 | `ranked` ÷ `cand` | 3 | 0.373 | 0.293 | 0.783 [0.782, 0.787] | 0.787 | 0.958 / 0.991 | pass |
| `babybear/bilinear-7x7-s3-m17-d150` | 1 | `ranked` ÷ `cand` | 3 | 27.214 | 27.294 | 1.002 [1.000, 1.006] | 1.006 | 1.000 / 1.000 | pass |
| `babybear/bilinear-7x7-s3-m17-d150` | 8 | `ranked` ÷ `cand` | 3 | 17.900 | 12.322 | 0.691 [0.686, 0.693] | 0.693 | 1.009 / 1.012 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 1 | `ranked` ÷ `cand` | 3 | 3.074 | 3.046 | 0.990 [0.923, 1.002] | 1.002 | 1.000 / 1.004 | pass |
| `babybear/bilinear-7x7-s3-m17-d50` | 8 | `ranked` ÷ `cand` | 3 | 2.285 | 1.456 | 0.639 [0.637, 0.640] | 0.640 | 1.052 / 1.052 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 1 | `ranked` ÷ `cand` | 3 | 10.360 | 10.402 | 1.004 [1.001, 1.008] | 1.008 | 0.999 / 1.000 | pass |
| `babybear/bilinear-7x7-s3-m28-d150` | 8 | `ranked` ÷ `cand` | 3 | 5.836 | 4.408 | 0.755 [0.754, 0.756] | 0.756 | 1.016 / 1.020 | pass |
| `babybear/bilinear-7x7-s4-m17-d100` | 1 | `ranked` ÷ `cand` | 3 | 31.185 | 31.250 | 1.000 [1.000, 1.002] | 1.002 | 1.000 / 1.000 | pass |
| `babybear/bilinear-7x7-s4-m17-d100` | 8 | `ranked` ÷ `cand` | 3 | 18.352 | 14.513 | 0.792 [0.789, 0.792] | 0.792 | 1.008 / 1.011 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 1 | `ranked` ÷ `cand` | 3 | 9.428 | 9.411 | 0.997 [0.997, 0.999] | 0.999 | 1.000 / 1.000 | pass |
| `babybear/bilinear-7x7-s4-m21-d100` | 8 | `ranked` ÷ `cand` | 3 | 5.960 | 4.938 | 0.828 [0.828, 0.829] | 0.829 | 0.996 / 1.004 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 1 | `ranked` ÷ `cand` | 3 | 3.662 | 3.651 | 0.996 [0.996, 1.002] | 1.002 | 1.000 / 1.000 | pass |
| `babybear/bilinear-7x7-s6-m18-d150` | 8 | `ranked` ÷ `cand` | 3 | 2.342 | 1.628 | 0.695 [0.693, 0.698] | 0.698 | 0.967 / 0.973 | pass |
| `babybear/bilinear-7x7-s6-m20-d150` | 1 | `ranked` ÷ `cand` | 3 | 14.617 | 14.703 | 1.006 [1.004, 1.007] | 1.007 | 1.000 / 1.000 | pass |
| `babybear/bilinear-7x7-s6-m20-d150` | 8 | `ranked` ÷ `cand` | 3 | 9.167 | 7.304 | 0.800 [0.792, 0.801] | 0.801 | 1.002 / 1.005 | pass |

- `ranked` ÷ `cand`: 18 cells; worst 1.006 (`babybear/bilinear-7x7-s6-m20-d150` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.052, worst pair peak 1.052.

### Ranked rule: seeded sparse bilinear 8×8, 8 workers (`sp8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s6-m23-d150` | 8 | `ranked` ÷ `cand` | 3 | 57.210 | 44.737 | 0.783 [0.781, 0.783] | 0.783 | 1.004 / 1.005 | pass |

- `ranked` ÷ `cand`: 1 cells; worst 0.783 (`babybear/bilinear-8x8-s6-m23-d150` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.004, worst pair peak 1.005.

### Ranked rule: bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `ranked` ÷ `cand` | 1 | 1972.772 | 810.655 | 0.411 [0.411, 0.411] | 0.411 | 1.011 / 1.011 | pass |

- `ranked` ÷ `cand`: 1 cells; worst 0.411 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.011, worst pair peak 1.011.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `cand` | 9 | 29.711 | 21.700 | 0.731 [0.730, 0.732] | 0.737 |
| `babybear/bilinear-4x12-s8014` | `final` | 9 | 16.941 | 11.427 | 0.675 [0.673, 0.676] | 0.677 |
| `babybear/bilinear-4x12-s8014` | `ranked` | 9 | 16.919 | 11.387 | 0.673 [0.670, 0.674] | 0.675 |
| `babybear/bilinear-4x12-s8014` | `z0` | 19 | 29.798 | 21.716 | 0.730 [0.727, 0.733] | 0.739 |
| `goldilocks/bilinear-4x12-s1` | `cand` | 3 | 76.745 | 45.437 | 0.593 [0.591, 0.594] | 0.594 |
| `goldilocks/bilinear-4x12-s1` | `ranked` | 3 | 48.649 | 23.816 | 0.489 [0.489, 0.490] | 0.490 |

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - | - |
| `airpt` | `babybear/poseidon2-air-chain-1` | one digest (arms that return one) (2 arms) | found; one point | - |
| `airpt` | `babybear/poseidon2-air-chain-2` | one digest (arms that return one) (2 arms) | found; one point | - |
| `b8` | `babybear/bilinear-8x8-s1` | one digest (2 arms) | - | fires |
| `ctl` | `babybear/mq-full-11-s0` | one digest (arms that return one) (3 arms) | found; one point | does not fire |
| `ctl` | `gf31/mq-dense-18-s18` | one digest (arms that return one) (3 arms) | found; one point | - |
| `ctl` | `goldilocks/pt-poseidon2-rf2-rp2-s0` | one digest (arms that return one) (3 arms) | found; one point | - |
| `ctl` | `koalabear/pt-poseidon2-rf2-rp2-s0` | one digest (arms that return one) (3 arms) | none; one point | - |
| `ctl` | `koalabear/pt-poseidon2-rf2-rp2-s1` | one digest (arms that return one) (3 arms) | found; one point | - |
| `ctl` | `m31/mq-dense-14-s14` | one digest (arms that return one) (3 arms) | found; one point | - |
| `d16807` | `goldilocks/pt-poseidon2-rf2-rp3-s8014` | one digest (arms that return one) (2 arms) | found; one point | - |
| `d2401` | `goldilocks/pt-poseidon2-rf2-rp2-s0` | one digest (arms that return one) (3 arms) | found; one point | - |
| `guard` | `babybear/eco-12` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/eco-13` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/eco-14` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-11` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-12` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-13` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/gen-chandrasekhar-h-14` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/katsura-12` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/katsura-13` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/mq-full-11-s0` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/mq-full-12-s0` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/noon-10` | one digest (3 arms) | - | does not fire |
| `guard` | `babybear/noon-9` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/eco-12` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/eco-13` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-11` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-12` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/gen-chandrasekhar-h-13` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/katsura-12` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/katsura-13` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/mq-full-11-s0` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/mq-full-12-s0` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/noon-10` | one digest (3 arms) | - | does not fire |
| `guard` | `w59/noon-9` | one digest (3 arms) | - | does not fire |
| `k13` | `wide64/conv-katsura-13` | one digest (2 arms) | - | - |
| `kb` | `koalabear/pt-poseidon2-rf2-rp2-s0` | one digest (arms that return one) (8 arms) | none; one point | - |
| `kb` | `koalabear/pt-poseidon2-rf2-rp2-s1` | one digest (arms that return one) (8 arms) | found; one point | - |
| `ks` | `gf31/minrank-ks-m6-n6-k4-r3-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m6-n6-k5-r3-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m6-n6-k5-r3-s2` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m6-n6-k6-r3-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m7-n7-k4-r4-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m8-n8-k4-r4-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf31/minrank-ks-m9-n9-k4-r5-s1` | one digest (2 arms) | - | does not fire |
| `ks` | `gf32003/minrank-ks-m7-n7-k4-r4-s2` | one digest (2 arms) | - | does not fire |
| `ks` | `m31/minrank-ks-m8-n8-k5-r4-s1` | one digest (2 arms) | - | does not fire |
| `ksslow` | `gf31/minrank-ks-m7-n7-k6-r4-s1` | one digest (1 arms) | - | does not fire |
| `ksslow` | `gf31/minrank-ks-m8-n8-k6-r4-s1` | one digest (1 arms) | - | does not fire |
| `ksslow` | `gf31/minrank-ks-m9-n9-k6-r5-s1` | one digest (1 arms) | - | does not fire |
| `ksslow` | `m31/minrank-ks-m9-n9-k5-r5-s1` | one digest (1 arms) | - | does not fire |
| `named` | `m31/cyclic-5` | one digest (2 arms) | - | - |
| `named` | `m31/cyclic-7` | one digest (2 arms) | - | - |
| `named` | `m31/katsura-11` | one digest (2 arms) | - | - |
| `named` | `m31/katsura-7` | one digest (2 arms) | - | - |
| `phos` | `p31/gen-phosphorylation-7` | one digest (3 arms) | - | fires |
| `rp3` | `goldilocks/poseidon2-rf2-rp3-s0` | one digest (2 arms) | - | - |
| `sp` | `babybear/bilinear-6x8-s6-m17-d150` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-6x8-s6-m21-d150` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s3-m17-d150` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s3-m17-d50` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s3-m28-d150` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s4-m17-d100` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s4-m21-d100` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s6-m18-d150` | one digest (2 arms) | - | fires |
| `sp` | `babybear/bilinear-7x7-s6-m20-d150` | one digest (2 arms) | - | fires |
| `sp8` | `babybear/bilinear-8x8-s6-m23-d150` | one digest (2 arms) | - | fires |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (4 arms) | - | fires |
| `wide` | `goldilocks/bilinear-4x12-s1` | one digest (2 arms) | - | fires |

## 3. Not timed

- babybear/eco-12 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-12 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-12 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-12 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-12 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-12 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-13 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/eco-14 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['bench clock 3703868 kHz is 9.7% off the session median', 'beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['bench clock 3983994 kHz is 5.2% off the session median', 'beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-12 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-z0` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-cand` w8 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-z0` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-13 `guard-cand` w32 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-14 `guard-z0` w1 rep cbe0317103c4:0: complete, flagged ['beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-14 `guard-cand` w1 rep cbe0317103c4:0: complete, flagged ['1 compiler process(es)', 'beside-preflight: another session ran rustdoc, clippy and a test build from about 07:03Z to 07:12Z (#2278)']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep cbe0317103c4:2: complete, flagged ['bench clock 1971135 kHz is 3.1% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-cand` w32 rep cbe0317103c4:2: complete, flagged ['bench clock 1861862 kHz is 5.1% off the session median']
- goldilocks/pt-poseidon2-rf2-rp2-s0 `ctl-z0` w32 rep 38bee9b1c40b:0: complete, flagged ['sibling cpu 97 busy 6.4%']
- m31/cyclic-7 `named-z0` w1 rep 38bee9b1c40b:0: complete, flagged ['bench clock 4198784 kHz is 3.4% off the session median']
- m31/mq-dense-14-s14 `ctl-z0` w32 rep 38bee9b1c40b:1: complete, flagged ['bench clock 3148173 kHz is 3.5% off the session median']
- gf31/mq-dense-18-s18 `ctl-cand` w32 rep 38bee9b1c40b:2: complete, flagged ['sibling cpu 76 busy 6.7%']
- m31/cyclic-7 `named-cand` w1 rep 38bee9b1c40b:2: complete, flagged ['bench clock 3920487 kHz is 3.3% off the session median']
- m31/cyclic-7 `named-z0` w8 rep 38bee9b1c40b:2: complete, flagged ['bench clock 3449110 kHz is 3.6% off the session median']
- m31/cyclic-7 `named-z0` w8 rep 38bee9b1c40b:4: complete, flagged ['bench clock 3506810 kHz is 5.4% off the session median']
- m31/cyclic-7 `named-cand` w8 rep 38bee9b1c40b:4: complete, flagged ['bench clock 3434761 kHz is 3.1% off the session median']
- m31/mq-dense-14-s14 `ctl-cand` w32 rep 38bee9b1c40b:6: complete, flagged ['bench clock 3015764 kHz is 3.0% off the session median']
- m31/cyclic-7 `named-z0` w8 rep 38bee9b1c40b:6: complete, flagged ['bench clock 3446406 kHz is 3.5% off the session median']
- gf31/mq-dense-18-s18 `ctl-z0` w32 rep 38bee9b1c40b:7: complete, flagged ['bench clock 3221729 kHz is 3.4% off the session median']
- m31/mq-dense-14-s14 `ctl-z0` w8 rep 38bee9b1c40b:8: complete, flagged ['bench clock 5535103 kHz is 47.0% off the session median']
- babybear/poseidon2-air-chain-1 `airpt-cand` w32 rep 1cc484d24d55:0: complete, flagged ['sibling cpu 96 busy 10.6%']
- gf31/minrank-ks-m6-n6-k4-r3-s1 `ks-z0` w1 rep 1cc484d24d55:0: complete, flagged ['bench clock 3737437 kHz is 3.3% off the session median']
- m31/minrank-ks-m8-n8-k5-r4-s1 `ks-cand` w32 rep 1cc484d24d55:0: complete, flagged ['bench clock 3164110 kHz is 6.5% off the session median']
- gf32003/minrank-ks-m7-n7-k4-r4-s2 `ks-cand` w1 rep 1cc484d24d55:0: complete, flagged ['bench clock 4183265 kHz is 7.5% off the session median']
- gf31/minrank-ks-m9-n9-k4-r5-s1 `ks-cand` w8 rep 1cc484d24d55:0: complete, flagged ['bench clock 3710081 kHz is 4.3% off the session median']
- gf31/minrank-ks-m6-n6-k6-r3-s1 `ks-cand` w8 rep 1cc484d24d55:1: complete, flagged ['bench clock 3107035 kHz is 9.2% off the session median']
- m31/minrank-ks-m8-n8-k5-r4-s1 `ks-cand` w8 rep 1cc484d24d55:1: complete, flagged ['bench clock 3565918 kHz is 4.0% off the session median']
- gf31/minrank-ks-m8-n8-k4-r4-s1 `ks-cand` w32 rep 1cc484d24d55:1: complete, flagged ['bench clock 3201100 kHz is 7.3% off the session median']
- gf31/minrank-ks-m8-n8-k6-r4-s1 `ksslow-cand` w1 rep 1cc484d24d55:1: complete, flagged ['bench clock 4183701 kHz is 3.8% off the session median']
- gf31/minrank-ks-m6-n6-k4-r3-s1 `ks-z0` w32 rep 1cc484d24d55:2: complete, flagged ['bench clock 1838132 kHz is 16.0% off the session median']
- gf31/minrank-ks-m6-n6-k6-r3-s1 `ks-cand` w1 rep 1cc484d24d55:2: complete, flagged ['bench clock 4176977 kHz is 6.2% off the session median']
- babybear/bilinear-4x12-s8014 `wide-final` w32 rep 1f44195a2a49:2: complete, flagged ['bench clock 1816321 kHz is 3.2% off the session median']
- m31/mq-dense-14-s14 `ctl-final` w32 rep 4366484a2260:1: complete, flagged ['bench clock 2845479 kHz is 5.1% off the session median']
- gf31/mq-dense-18-s18 `ctl-final` w32 rep 4366484a2260:2: complete, flagged ['bench clock 3221083 kHz is 3.9% off the session median']
- m31/mq-dense-14-s14 `ctl-final` w32 rep 4366484a2260:2: complete, flagged ['bench clock 3108024 kHz is 3.7% off the session median']
- babybear/eco-12 `guard-z0` w32 rep d9caf47455b7:0: complete, flagged ['bench clock 1679734 kHz is 3.1% off the session median']
- babybear/katsura-12 `guard-z0` w32 rep d9caf47455b7:0: complete, flagged ['bench clock 2834070 kHz is 3.9% off the session median']
- w59/katsura-12 `guard-final` w32 rep d9caf47455b7:0: complete, flagged ['bench clock 2869983 kHz is 3.3% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-z0` w32 rep d9caf47455b7:1: complete, flagged ['bench clock 2050858 kHz is 4.9% off the session median']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep d9caf47455b7:2: complete, flagged ['bench clock 1959176 kHz is 3.6% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-z0` w32 rep d9caf47455b7:2: complete, flagged ['bench clock 1894598 kHz is 3.1% off the session median']
- w59/katsura-12 `guard-final` w32 rep d9caf47455b7:2: complete, flagged ['bench clock 2684297 kHz is 3.4% off the session median']
