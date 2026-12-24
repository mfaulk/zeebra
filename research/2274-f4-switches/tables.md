# #2274 tables: conventional F4's switches, on ÷ off and on ÷ Z0

1209 attempts, 1200 complete and unflagged, 9 flagged, 3.71 h of child wall. Times are medians of the engine's `call_ns` over the paired repetitions; a ratio is the median of per-repetition ratios with a 95% bootstrap interval.

| Job | Attempts | Complete | Flagged | Child wall (s) |
|---|--:|--:|--:|--:|
| `bisect` | 12 | 12 | 0 | 3,703 |
| `m40` | 432 | 432 | 1 | 3,520 |
| `named` | 504 | 504 | 7 | 475 |
| `poseidon` | 9 | 9 | 0 | 2,793 |
| `serial` | 144 | 144 | 0 | 1,418 |
| `wide` | 108 | 108 | 1 | 1,459 |

## 1. Guards on conventional F4 (`named`, #2018's rows), one arm a switch

### F1 `support_term_sort`

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 0.992 [0.979, 1.000] | inconclusive | 1.003 [0.999, 1.016] | 1.016 | 0.996 / 1.083 |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 1.005 [0.987, 1.016] | inconclusive | 1.016 [0.999, 1.031] | 1.010 | 0.996 / 1.087 |
| `m31/cyclic-7` | 1 | 9 | 0.194 | 0.194 | 0.997 [0.983, 1.014] | inconclusive | 0.991 [0.981, 0.999] | 0.994 | 1.000 / 1.050 |
| `m31/cyclic-7` | 8 | 8 | 0.078 | 0.078 | 1.004 [0.993, 1.006] | n = 8 | 0.997 [0.988, 1.000] | 0.994 | 0.979 / 1.096 |
| `m31/katsura-11` | 1 | 9 | 6.575 | 6.566 | 0.998 [0.993, 1.004] | no-regression | 1.003 [0.993, 1.008] | 1.004 | 1.000 / 1.007 |
| `m31/katsura-11` | 8 | 9 | 1.146 | 1.146 | 1.000 [0.998, 1.002] | no-regression | 0.992 [0.989, 0.994] | 0.992 | 0.999 / 1.006 |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.004 | 1.002 [0.994, 1.008] | no-regression | 0.982 [0.974, 0.990] | 0.983 | 0.996 / 1.004 |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 1.003 [0.991, 1.009] | no-regression | 1.005 [1.001, 1.014] | 1.001 | 1.000 / 1.076 |

**Gate:** PASS

### F2 `dense_quadratic_fewest_fl`

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 1.000 [0.985, 1.007] | inconclusive | 1.010 [1.000, 1.022] | 1.016 | 1.004 / 1.084 |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 1.009 [1.001, 1.018] | no-regression | 1.021 [1.012, 1.036] | 1.010 | 1.082 / 1.086 |
| `m31/cyclic-7` | 1 | 9 | 0.194 | 0.195 | 1.002 [0.989, 1.015] | inconclusive | 0.992 [0.981, 1.002] | 0.994 | 1.003 / 1.054 |
| `m31/cyclic-7` | 8 | 8 | 0.078 | 0.078 | 1.008 [0.999, 1.013] | n = 8 | 1.007 [0.990, 1.011] | 0.994 | 0.975 / 1.197 |
| `m31/katsura-11` | 1 | 9 | 6.575 | 6.572 | 0.999 [0.995, 1.005] | no-regression | 1.002 [0.997, 1.005] | 1.004 | 1.000 / 1.009 |
| `m31/katsura-11` | 8 | 9 | 1.146 | 1.148 | 1.001 [0.999, 1.003] | no-regression | 0.993 [0.990, 0.997] | 0.992 | 1.009 / 1.014 |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.004 | 1.002 [0.999, 1.012] | no-regression | 0.985 [0.976, 0.994] | 0.983 | 1.000 / 1.071 |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 0.998 [0.993, 1.006] | no-regression | 1.001 [0.997, 1.012] | 1.001 | 1.007 / 1.081 |

**Gate:** FAIL: `m31/cyclic-5` at 8 (on ÷ Z0 1.021)

### F3 `promote_first`

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 0.994 [0.985, 1.012] | inconclusive | 1.010 [1.000, 1.025] | 1.016 | 1.000 / 1.085 |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 1.015 [1.007, 1.020] | no-regression | 1.027 [1.012, 1.038] | 1.010 | 1.005 / 1.084 |
| `m31/cyclic-7` | 1 | 9 | 0.194 | 0.175 | 0.903 [0.889, 0.912] | inconclusive | 0.893 [0.884, 0.898] | 0.994 | 1.001 / 1.050 |
| `m31/cyclic-7` | 8 | 7 | 0.078 | 0.076 | 0.978 [0.976, 0.980] | n = 7 | 0.969 [0.966, 0.983] | 0.994 | 0.912 / 1.078 |
| `m31/katsura-11` | 1 | 9 | 6.575 | 5.309 | 0.808 [0.804, 0.811] | no-regression | 0.811 [0.804, 0.814] | 1.004 | 1.007 / 1.009 |
| `m31/katsura-11` | 8 | 9 | 1.146 | 0.980 | 0.855 [0.854, 0.856] | no-regression | 0.849 [0.846, 0.850] | 0.992 | 0.885 / 0.897 |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.003 | 0.966 [0.958, 0.975] | no-regression | 0.949 [0.937, 0.955] | 0.983 | 1.001 / 1.071 |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 0.965 [0.958, 0.976] | no-regression | 0.969 [0.964, 0.980] | 1.001 | 1.002 / 1.079 |

**Gate:** FAIL: `m31/cyclic-5` at 8 (on ÷ Z0 1.027)

### F4 `uncounted_forward`

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 0.990 [0.980, 1.005] | inconclusive | 1.007 [0.997, 1.017] | 1.016 | 1.004 / 1.084 |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 0.992 [0.984, 1.017] | inconclusive | 1.003 [0.992, 1.028] | 1.010 | 0.997 / 1.007 |
| `m31/cyclic-7` | 1 | 8 | 0.195 | 0.171 | 0.874 [0.865, 0.888] | n = 8 | 0.867 [0.863, 0.874] | 0.994 | 0.998 / 1.003 |
| `m31/cyclic-7` | 8 | 8 | 0.078 | 0.078 | 1.004 [0.998, 1.007] | n = 8 | 0.997 [0.987, 1.003] | 0.994 | 0.956 / 1.100 |
| `m31/katsura-11` | 1 | 9 | 6.575 | 5.428 | 0.826 [0.821, 0.831] | no-regression | 0.827 [0.821, 0.834] | 1.004 | 1.000 / 1.008 |
| `m31/katsura-11` | 8 | 9 | 1.146 | 1.147 | 1.000 [0.999, 1.004] | no-regression | 0.992 [0.990, 0.996] | 0.992 | 0.994 / 1.014 |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.003 | 0.950 [0.946, 0.958] | no-regression | 0.935 [0.930, 0.937] | 0.983 | 0.999 / 1.068 |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 0.946 [0.938, 0.956] | no-regression | 0.951 [0.943, 0.959] | 1.001 | 0.939 / 1.075 |

**Gate:** PASS

### F5 `prime31_lane` + `prime64_lane`

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 0.991 [0.980, 1.003] | inconclusive | 1.001 [0.995, 1.018] | 1.016 | 1.000 / 1.084 |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 1.004 [1.002, 1.016] | no-regression | 1.009 [0.997, 1.056] | 1.010 | 1.004 / 1.087 |
| `m31/cyclic-7` | 1 | 9 | 0.194 | 0.145 | 0.746 [0.726, 0.751] | inconclusive | 0.734 [0.730, 0.742] | 0.994 | 1.048 / 1.051 |
| `m31/cyclic-7` | 8 | 7 | 0.077 | 0.078 | 1.008 [1.000, 1.014] | n = 7 | 0.999 [0.990, 1.007] | 0.994 | 1.004 / 1.152 |
| `m31/katsura-11` | 1 | 9 | 6.575 | 3.800 | 0.578 [0.575, 0.583] | no-regression | 0.580 [0.575, 0.582] | 1.004 | 1.018 / 1.817 |
| `m31/katsura-11` | 8 | 9 | 1.146 | 1.148 | 1.001 [0.998, 1.003] | no-regression | 0.993 [0.989, 0.996] | 0.992 | 1.001 / 1.022 |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.004 | 1.003 [0.994, 1.007] | no-regression | 0.983 [0.970, 0.991] | 0.983 | 1.000 / 1.069 |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 1.000 [0.998, 1.011] | no-regression | 1.006 [1.002, 1.015] | 1.001 | 0.996 / 1.082 |

**Gate:** FAIL: `m31/katsura-11` at 1 (peak ÷ off 1.018 / 1.817, peak ÷ Z0 1.020 / 1.832)

## 2. The shared all-on arm on M40's guard rows (`m40`, the signature route)

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `babybear/eco-12` | 1 | 3 | 0.630 | 0.630 | 1.000 [0.991, 1.004] | n = 3 | 0.987 [0.982, 1.001] | 0.996 | 0.992 / 1.005 |
| `babybear/eco-12` | 8 | 3 | 0.348 | 0.348 | 1.001 [0.995, 1.007] | n = 3 | 0.987 [0.985, 0.997] | 0.990 | 1.012 / 1.045 |
| `babybear/eco-13` | 1 | 3 | 3.396 | 3.437 | 1.011 [1.004, 1.020] | n = 3 | 0.985 [0.947, 0.989] | 0.979 | 1.002 / 1.004 |
| `babybear/eco-13` | 8 | 3 | 1.582 | 1.599 | 1.011 [1.003, 1.015] | n = 3 | 0.978 [0.975, 0.982] | 0.968 | 0.990 / 0.997 |
| `babybear/eco-14` | 1 | 3 | 24.087 | 24.238 | 1.007 [1.004, 1.010] | n = 3 | 1.012 [1.012, 1.013] | 1.004 | 1.000 / 1.001 |
| `babybear/eco-14` | 8 | 3 | 9.461 | 9.502 | 1.005 [0.998, 1.007] | n = 3 | 0.982 [0.977, 0.982] | 0.976 | 0.996 / 0.999 |
| `babybear/gen-chandrasekhar-h-11` | 1 | 3 | 0.540 | 0.544 | 1.007 [0.999, 1.019] | n = 3 | 0.999 [0.997, 1.011] | 0.992 | 1.001 / 1.010 |
| `babybear/gen-chandrasekhar-h-11` | 8 | 3 | 0.271 | 0.272 | 1.003 [0.996, 1.008] | n = 3 | 0.995 [0.991, 0.995] | 0.989 | 0.980 / 0.984 |
| `babybear/gen-chandrasekhar-h-12` | 1 | 3 | 2.219 | 2.225 | 1.003 [1.002, 1.019] | n = 3 | 0.990 [0.980, 1.004] | 0.985 | 1.002 / 1.002 |
| `babybear/gen-chandrasekhar-h-12` | 8 | 3 | 1.073 | 1.071 | 0.998 [0.998, 0.999] | n = 3 | 1.004 [1.000, 1.004] | 1.006 | 0.996 / 1.004 |
| `babybear/gen-chandrasekhar-h-13` | 1 | 3 | 10.870 | 10.813 | 0.995 [0.979, 1.008] | n = 3 | 1.004 [0.995, 1.007] | 1.009 | 1.000 / 1.001 |
| `babybear/gen-chandrasekhar-h-13` | 8 | 3 | 4.328 | 4.330 | 1.002 [0.999, 1.003] | n = 3 | 0.999 [0.998, 0.999] | 0.997 | 1.003 / 1.010 |
| `babybear/gen-chandrasekhar-h-14` | 1 | 3 | 54.680 | 55.474 | 1.016 [1.009, 1.017] | n = 3 | 1.017 [1.012, 1.020] | 1.003 | 1.000 / 1.000 |
| `babybear/gen-chandrasekhar-h-14` | 8 | 3 | 18.930 | 19.015 | 1.002 [1.000, 1.007] | n = 3 | 1.003 [1.002, 1.008] | 1.001 | 0.999 / 1.002 |
| `babybear/katsura-12` | 1 | 3 | 0.926 | 0.929 | 1.001 [0.993, 1.012] | n = 3 | 0.997 [0.959, 1.004] | 0.992 | 1.000 / 1.000 |
| `babybear/katsura-12` | 8 | 3 | 0.361 | 0.362 | 1.002 [0.988, 1.010] | n = 3 | 1.008 [1.000, 1.014] | 1.006 | 1.018 / 1.039 |
| `babybear/katsura-13` | 1 | 3 | 5.512 | 5.569 | 1.009 [1.009, 1.019] | n = 3 | 0.998 [0.996, 0.999] | 0.987 | 0.999 / 1.001 |
| `babybear/katsura-13` | 8 | 3 | 1.587 | 1.598 | 1.007 [1.001, 1.012] | n = 3 | 0.994 [0.992, 0.998] | 0.987 | 0.995 / 1.007 |
| `babybear/mq-full-11-s0` | 1 | 3 | 0.907 | 0.898 | 0.989 [0.988, 0.992] | n = 3 | 0.990 [0.990, 1.000] | 1.001 | 0.993 / 1.000 |
| `babybear/mq-full-11-s0` | 8 | 3 | 0.229 | 0.230 | 1.009 [1.008, 1.013] | n = 3 | 1.012 [1.002, 1.018] | 1.003 | 1.008 / 1.034 |
| `babybear/mq-full-12-s0` | 1 | 3 | 6.263 | 6.254 | 1.000 [0.993, 1.002] | n = 3 | 1.010 [1.006, 1.013] | 1.013 | 1.000 / 1.001 |
| `babybear/mq-full-12-s0` | 8 | 3 | 1.224 | 1.221 | 0.995 [0.993, 1.002] | n = 3 | 1.007 [1.006, 1.009] | 1.011 | 0.999 / 1.004 |
| `babybear/noon-10` | 1 | 3 | 6.035 | 6.018 | 0.997 [0.989, 1.000] | n = 3 | 0.997 [0.994, 0.997] | 0.999 | 1.001 / 1.001 |
| `babybear/noon-10` | 8 | 3 | 3.341 | 3.334 | 0.999 [0.998, 1.001] | n = 3 | 1.006 [1.004, 1.012] | 1.007 | 1.002 / 1.003 |
| `babybear/noon-9` | 1 | 3 | 0.841 | 0.845 | 1.005 [0.981, 1.053] | n = 3 | 1.012 [1.009, 1.061] | 1.007 | 1.000 / 1.001 |
| `babybear/noon-9` | 8 | 3 | 0.541 | 0.541 | 1.000 [0.992, 1.005] | n = 3 | 1.006 [0.997, 1.009] | 1.005 | 0.979 / 1.000 |
| `w59/eco-12` | 1 | 3 | 1.252 | 1.260 | 1.004 [1.001, 1.076] | n = 3 | 1.004 [1.000, 1.079] | 1.002 | 1.009 / 1.010 |
| `w59/eco-12` | 8 | 3 | 0.458 | 0.456 | 0.998 [0.989, 1.000] | n = 3 | 1.004 [0.998, 1.006] | 1.008 | 0.991 / 0.999 |
| `w59/eco-13` | 1 | 3 | 8.406 | 8.365 | 0.995 [0.990, 1.000] | n = 3 | 1.000 [0.997, 1.003] | 1.007 | 0.998 / 0.999 |
| `w59/eco-13` | 8 | 3 | 2.590 | 2.598 | 1.003 [1.000, 1.005] | n = 3 | 1.002 [0.998, 1.002] | 0.998 | 1.013 / 1.022 |
| `w59/gen-chandrasekhar-h-11` | 1 | 3 | 0.785 | 0.788 | 1.002 [1.000, 1.017] | n = 3 | 1.000 [0.996, 1.003] | 0.993 | 1.002 / 1.008 |
| `w59/gen-chandrasekhar-h-11` | 8 | 3 | 0.290 | 0.288 | 0.996 [0.995, 0.996] | n = 3 | 0.999 [0.996, 1.000] | 1.004 | 0.984 / 1.011 |
| `w59/gen-chandrasekhar-h-12` | 1 | 3 | 3.691 | 3.688 | 0.994 [0.991, 1.004] | n = 3 | 0.991 [0.991, 0.994] | 0.997 | 1.000 / 1.000 |
| `w59/gen-chandrasekhar-h-12` | 8 | 3 | 1.120 | 1.119 | 0.998 [0.997, 0.999] | n = 3 | 0.999 [0.996, 1.001] | 1.000 | 0.973 / 1.000 |
| `w59/gen-chandrasekhar-h-13` | 1 | 3 | 19.695 | 19.554 | 0.993 [0.991, 1.002] | n = 3 | 1.006 [1.003, 1.007] | 1.012 | 1.000 / 1.000 |
| `w59/gen-chandrasekhar-h-13` | 8 | 3 | 4.981 | 4.980 | 1.001 [0.998, 1.004] | n = 3 | 1.000 [0.998, 1.004] | 1.000 | 0.999 / 0.999 |
| `w59/katsura-12` | 1 | 3 | 2.412 | 2.399 | 0.995 [0.989, 1.008] | n = 3 | 1.000 [0.993, 1.006] | 1.004 | 0.998 / 0.999 |
| `w59/katsura-12` | 8 | 3 | 0.534 | 0.535 | 1.001 [1.001, 1.002] | n = 3 | 1.001 [1.000, 1.005] | 1.001 | 0.986 / 1.004 |
| `w59/katsura-13` | 1 | 3 | 18.625 | 18.522 | 0.997 [0.994, 0.998] | n = 3 | 1.000 [0.998, 1.003] | 1.005 | 1.000 / 1.000 |
| `w59/katsura-13` | 8 | 3 | 3.123 | 3.122 | 1.000 [1.000, 1.000] | n = 3 | 1.001 [0.999, 1.002] | 1.001 | 0.998 / 1.001 |
| `w59/mq-full-11-s0` | 1 | 3 | 2.764 | 2.771 | 1.003 [0.994, 1.005] | n = 3 | 1.006 [0.998, 1.007] | 1.004 | 0.999 / 1.003 |
| `w59/mq-full-11-s0` | 8 | 3 | 0.456 | 0.457 | 1.002 [0.993, 1.002] | n = 3 | 0.999 [0.998, 1.001] | 0.999 | 1.001 / 1.017 |
| `w59/mq-full-12-s0` | 1 | 3 | 18.906 | 18.862 | 0.997 [0.997, 0.999] | n = 3 | 1.001 [0.998, 1.004] | 1.003 | 1.000 / 1.001 |
| `w59/mq-full-12-s0` | 8 | 3 | 2.803 | 2.803 | 1.000 [1.000, 1.001] | n = 3 | 1.002 [0.999, 1.002] | 1.001 | 1.003 / 1.006 |
| `w59/noon-10` | 1 | 3 | 6.249 | 6.259 | 1.002 [0.988, 1.007] | n = 3 | 1.006 [0.972, 1.010] | 1.003 | 1.001 / 1.001 |
| `w59/noon-10` | 8 | 3 | 3.471 | 3.472 | 1.000 [0.998, 1.004] | n = 3 | 0.998 [0.995, 1.003] | 0.998 | 1.000 / 1.002 |
| `w59/noon-9` | 1 | 3 | 0.878 | 0.892 | 1.016 [1.012, 1.021] | n = 3 | 1.011 [1.010, 1.030] | 0.994 | 1.001 / 1.002 |
| `w59/noon-9` | 8 | 3 | 0.555 | 0.558 | 1.005 [0.997, 1.009] | n = 3 | 1.001 [1.000, 1.012] | 1.003 | 1.004 / 1.005 |

**Gate:** PASS

## 3. The shared all-on arm on Poseidon2 R_P = 3 (`poseidon`, the shipped conventional route)

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 3 | 302.459 | 309.025 | 1.022 [1.019, 1.026] | n = 3 | 1.033 [1.015, 1.035] | 1.013 | 0.984 / 0.987 |

**Gate:** FAIL: `goldilocks/poseidon2-rf2-rp3-s0` at 8 (on ÷ off 1.022, on ÷ Z0 1.033)

### The bisection (`bisect`): the same row, one arm a switch, two repetitions

`f2` has no arm: its rule refuses input with a generator of degree other than two.

**F1 `support_term_sort`**

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 2 | 300.954 | 301.690 | 1.002 [0.996, 1.009] | n = 2 | 1.004 [0.999, 1.009] | 1.001 | 1.001 / 1.001 |

**Gate:** PASS

**F3 `promote_first`**

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 2 | 300.954 | 308.622 | 1.026 [1.007, 1.044] | n = 2 | 1.027 [1.010, 1.044] | 1.001 | 0.985 / 0.985 |

**Gate:** FAIL: `goldilocks/poseidon2-rf2-rp3-s0` at 8 (on ÷ off 1.026, on ÷ Z0 1.027)

**F4 `uncounted_forward`**

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 2 | 300.954 | 302.893 | 1.006 [1.001, 1.012] | n = 2 | 1.008 [1.004, 1.012] | 1.001 | 0.999 / 1.000 |

**Gate:** PASS

**F5 `prime31_lane` + `prime64_lane`**

| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `goldilocks/poseidon2-rf2-rp3-s0` | 8 | 2 | 300.954 | 302.266 | 1.004 [1.004, 1.005] | n = 2 | 1.006 [1.005, 1.007] | 1.001 | 1.000 / 1.000 |

**Gate:** PASS

## 4. Claimed rows

### F1 `support_term_sort`

**`wide`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | 3 | 0.670 | 0.693 | 0.621 | 0.891 [0.888, 0.906] | 0.930 [0.918, 0.937] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-1` | 32 | 3 | 0.679 | 0.686 | 0.625 | 0.906 [0.905, 0.912] | 0.911 [0.910, 0.921] | 0.999 / 1.000 | yes |
| `babybear/poseidon2-air-chain-2` | 8 | 3 | 2.784 | 2.787 | 2.588 | 0.929 [0.926, 0.940] | 0.930 [0.926, 0.938] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-2` | 32 | 3 | 2.781 | 2.794 | 2.602 | 0.929 [0.927, 0.933] | 0.933 [0.928, 0.939] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-3` | 8 | 3 | 5.770 | 5.689 | 5.255 | 0.925 [0.920, 0.934] | 0.917 [0.904, 0.921] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-3` | 32 | 3 | 5.840 | 5.709 | 5.274 | 0.920 [0.914, 0.943] | 0.903 [0.898, 0.925] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-4` | 8 | 3 | 11.942 | 11.911 | 11.098 | 0.932 [0.929, 0.932] | 0.929 [0.928, 0.932] | 1.000 / 1.000 | yes |
| `babybear/poseidon2-air-chain-4` | 32 | 3 | 11.970 | 11.995 | 11.110 | 0.927 [0.923, 0.931] | 0.929 [0.927, 0.933] | 1.000 / 1.000 | yes |

### F2 `dense_quadratic_fewest_fl`

**`serial`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/mq-random-10-s0` | 1 | 3 | 0.171 | 0.171 | 0.172 | 1.006 [1.003, 1.006] | 1.009 [0.985, 1.013] | 1.003 / 1.051 | no |
| `m31/mq-random-10-s1` | 1 | 3 | 4.156 | 4.142 | 3.137 | 0.758 [0.751, 0.759] | 0.755 [0.752, 0.758] | 0.992 / 0.999 | yes |
| `m31/mq-random-10-s3` | 1 | 3 | 7.874 | 7.901 | 8.282 | 1.046 [1.045, 1.053] | 1.052 [1.048, 1.055] | 0.974 / 0.982 | slower |

**`wide`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `m31/mq-random-10-s1` | 8 | 3 | 0.790 | 0.783 | 0.697 | 0.887 [0.887, 0.894] | 0.883 [0.878, 0.885] | 0.932 / 0.965 | yes |
| `m31/mq-random-10-s1` | 32 | 3 | 0.541 | 0.539 | 0.520 | 0.952 [0.948, 0.982] | 0.961 [0.927, 0.963] | 0.945 / 1.075 | yes |
| `m31/mq-random-10-s3` | 8 | 3 | 1.417 | 1.404 | 1.547 | 1.101 [1.094, 1.106] | 1.092 [1.085, 1.094] | 0.951 / 0.957 | slower |
| `m31/mq-random-10-s3` | 32 | 3 | 0.857 | 0.853 | 0.903 | 1.062 [1.047, 1.064] | 1.054 [1.047, 1.065] | 0.892 / 0.910 | slower |

### F3 `promote_first`

**`serial`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/katsura-11` | 1 | 3 | 9.592 | 9.647 | 7.737 | 0.803 [0.800, 0.805] | 0.807 [0.805, 0.810] | 1.003 / 1.008 | yes |
| `goldilocks/mq-random-10-s0` | 1 | 3 | 0.171 | 0.171 | 0.158 | 0.927 [0.921, 0.935] | 0.930 [0.915, 0.931] | 1.000 / 1.003 | yes |
| `goldilocks/noon-9` | 1 | 3 | 8.616 | 7.204 | 7.342 | 1.019 [1.015, 1.021] | 0.853 [0.850, 0.858] | 1.001 / 1.004 | no |
| `m31/eco-11` | 1 | 3 | 1.164 | 1.168 | 1.143 | 0.981 [0.970, 0.983] | 0.980 [0.974, 0.983] | 1.007 / 1.007 | no |
| `m31/eco-12` | 1 | 3 | 9.208 | 9.099 | 8.834 | 0.964 [0.964, 0.980] | 0.957 [0.954, 0.967] | 0.999 / 1.000 | no |
| `m31/katsura-12` | 1 | 3 | 60.744 | 60.731 | 47.785 | 0.795 [0.780, 0.798] | 0.787 [0.782, 0.793] | 1.000 / 1.002 | yes |
| `m31/mq-random-10-s1` | 1 | 3 | 4.156 | 4.142 | 3.197 | 0.771 [0.769, 0.773] | 0.769 [0.769, 0.771] | 0.999 / 1.012 | yes |
| `m31/mq-random-10-s3` | 1 | 3 | 7.874 | 7.901 | 6.844 | 0.865 [0.865, 0.868] | 0.870 [0.867, 0.870] | 0.983 / 0.987 | yes |
| `m31/noon-7` | 1 | 3 | 0.148 | 0.143 | 0.145 | 1.010 [0.998, 1.021] | 0.974 [0.962, 1.005] | 0.974 / 1.001 | no |

### F4 `uncounted_forward`

**`serial`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/katsura-11` | 1 | 3 | 9.592 | 9.647 | 8.446 | 0.877 [0.875, 0.882] | 0.881 [0.880, 0.886] | 1.003 / 1.008 | yes |
| `goldilocks/mq-random-10-s0` | 1 | 3 | 0.171 | 0.171 | 0.152 | 0.886 [0.884, 0.899] | 0.886 [0.879, 0.895] | 0.997 / 1.048 | yes |
| `goldilocks/noon-9` | 1 | 3 | 8.616 | 7.204 | 7.314 | 1.015 [1.010, 1.019] | 0.851 [0.845, 0.854] | 1.001 / 1.001 | no |
| `m31/eco-11` | 1 | 3 | 1.164 | 1.168 | 0.989 | 0.848 [0.843, 0.856] | 0.850 [0.847, 0.854] | 0.996 / 1.001 | yes |
| `m31/eco-12` | 1 | 3 | 9.208 | 9.099 | 7.752 | 0.852 [0.843, 0.855] | 0.844 [0.835, 0.846] | 0.999 / 1.004 | yes |
| `m31/katsura-12` | 1 | 3 | 60.744 | 60.731 | 54.598 | 0.902 [0.899, 0.904] | 0.895 [0.894, 0.904] | 1.000 / 1.000 | yes |
| `m31/mq-random-10-s1` | 1 | 3 | 4.156 | 4.142 | 3.578 | 0.861 [0.855, 0.865] | 0.861 [0.855, 0.862] | 1.004 / 1.010 | yes |
| `m31/mq-random-10-s3` | 1 | 3 | 7.874 | 7.901 | 7.067 | 0.894 [0.893, 0.898] | 0.898 [0.896, 0.901] | 1.005 / 1.740 | yes |
| `m31/noon-7` | 1 | 3 | 0.148 | 0.143 | 0.142 | 0.991 [0.982, 1.009] | 0.959 [0.943, 0.994] | 1.023 / 1.025 | no |

### F5 `prime31_lane` + `prime64_lane`

**`serial`**

| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/katsura-11` | 1 | 3 | 9.592 | 9.647 | 8.574 | 0.889 [0.887, 0.890] | 0.894 [0.892, 0.896] | 1.018 / 1.019 | yes |
| `goldilocks/mq-random-10-s0` | 1 | 3 | 0.171 | 0.171 | 0.165 | 0.976 [0.960, 0.982] | 0.970 [0.955, 0.985] | 1.053 / 1.100 | no |
| `goldilocks/noon-9` | 1 | 3 | 8.616 | 7.204 | 7.191 | 0.998 [0.997, 0.999] | 0.836 [0.833, 0.840] | 0.988 / 0.988 | no |
| `m31/eco-11` | 1 | 3 | 1.164 | 1.168 | 0.987 | 0.845 [0.844, 0.847] | 0.848 [0.842, 0.849] | 1.007 / 1.011 | yes |
| `m31/eco-12` | 1 | 3 | 9.208 | 9.099 | 7.994 | 0.875 [0.873, 0.880] | 0.868 [0.865, 0.869] | 1.005 / 1.007 | yes |
| `m31/katsura-12` | 1 | 3 | 60.744 | 60.731 | 36.276 | 0.598 [0.597, 0.603] | 0.597 [0.594, 0.599] | 1.004 / 1.004 | yes |
| `m31/mq-random-10-s1` | 1 | 3 | 4.156 | 4.142 | 3.008 | 0.727 [0.726, 0.728] | 0.726 [0.723, 0.729] | 1.034 / 1.046 | yes |
| `m31/mq-random-10-s3` | 1 | 3 | 7.874 | 7.901 | 5.759 | 0.729 [0.726, 0.731] | 0.731 [0.727, 0.735] | 1.041 / 1.044 | yes |
| `m31/noon-7` | 1 | 3 | 0.148 | 0.143 | 0.145 | 1.011 [1.005, 1.012] | 0.982 [0.963, 0.997] | 1.015 / 1.042 | no |

## 5. Summary a switch

| Switch | Guard cells failing (`named`, `bisect`) | Worst guard on ÷ off | Worst guard on ÷ Z0 | Worst guard peak | Best claimed on ÷ off | Claimed cells gaining 1.05× | Claimed cells past 1.02 | Worst claimed peak attempt |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| F1 `support_term_sort` | 0 of 9 | 1.005 (`m31/cyclic-5` at 8) | 1.016 (`m31/cyclic-5` at 8) | 1.096 (`m31/cyclic-7` at 8) | 0.891 (`babybear/poseidon2-air-chain-1` at 8) | 8 of 8 | 0 of 8 | 1.000 (`babybear/poseidon2-air-chain-2` at 32) |
| F2 `dense_quadratic_fewest_fl` | 1 of 8 | 1.009 (`m31/cyclic-5` at 8) | 1.021 (`m31/cyclic-5` at 8) | 1.197 (`m31/cyclic-7` at 8) | 0.758 (`m31/mq-random-10-s1` at 1) | 3 of 7 | 3 of 7 | 1.075 (`m31/mq-random-10-s1` at 32) |
| F3 `promote_first` | 2 of 9 | 1.026 (`goldilocks/poseidon2-rf2-rp3-s0` at 8) | 1.027 (`m31/cyclic-5` at 8) | 1.085 (`m31/cyclic-5` at 1) | 0.771 (`m31/mq-random-10-s1` at 1) | 6 of 10 | 0 of 10 | 1.012 (`m31/mq-random-10-s1` at 1) |
| F4 `uncounted_forward` | 0 of 9 | 1.006 (`goldilocks/poseidon2-rf2-rp3-s0` at 8) | 1.008 (`goldilocks/poseidon2-rf2-rp3-s0` at 8) | 1.100 (`m31/cyclic-7` at 8) | 0.826 (`m31/katsura-11` at 1) | 8 of 10 | 0 of 10 | 1.740 (`m31/mq-random-10-s3` at 1) |
| F5 `prime31_lane` + `prime64_lane` | 1 of 9 | 1.008 (`m31/cyclic-7` at 8) | 1.009 (`m31/cyclic-5` at 8) | 1.817 (`m31/katsura-11` at 1) | 0.578 (`m31/katsura-11` at 1) | 7 of 10 | 0 of 10 | 1.817 (`m31/katsura-11` at 1) |

The shared `all` arm: 1 of 49 cells fail a gate: poseidon: `goldilocks/poseidon2-rf2-rp3-s0` at 8 (on ÷ off 1.022, on ÷ Z0 1.033).

## 6. Verification

| Row | Basis digests across arms and clean attempts | Route |
|---|---|---|
| `babybear/eco-12` | one digest (3 arms) | Signature |
| `babybear/eco-13` | one digest (3 arms) | Signature |
| `babybear/eco-14` | one digest (3 arms) | Signature |
| `babybear/gen-chandrasekhar-h-11` | one digest (3 arms) | Signature |
| `babybear/gen-chandrasekhar-h-12` | one digest (3 arms) | Signature |
| `babybear/gen-chandrasekhar-h-13` | one digest (3 arms) | Signature |
| `babybear/gen-chandrasekhar-h-14` | one digest (3 arms) | Signature |
| `babybear/katsura-12` | one digest (3 arms) | Signature |
| `babybear/katsura-13` | one digest (3 arms) | Signature |
| `babybear/mq-full-11-s0` | one digest (3 arms) | Signature |
| `babybear/mq-full-12-s0` | one digest (3 arms) | Signature |
| `babybear/noon-10` | one digest (3 arms) | Signature |
| `babybear/noon-9` | one digest (3 arms) | Signature |
| `babybear/poseidon2-air-chain-1` | one digest (3 arms) | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-2` | one digest (3 arms) | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-3` | one digest (3 arms) | Shipping(SparseCubic) |
| `babybear/poseidon2-air-chain-4` | one digest (3 arms) | Shipping(SparseCubic) |
| `goldilocks/katsura-11` | one digest (5 arms) | forced conventional F4 |
| `goldilocks/mq-random-10-s0` | one digest (6 arms) | forced conventional F4 |
| `goldilocks/noon-9` | one digest (5 arms) | forced conventional F4 |
| `goldilocks/poseidon2-rf2-rp3-s0` | one digest (7 arms) | Shipping(SparseHighDegree) |
| `m31/cyclic-5` | one digest (7 arms) | forced conventional F4 |
| `m31/cyclic-7` | one digest (7 arms) | forced conventional F4 |
| `m31/eco-11` | one digest (5 arms) | forced conventional F4 |
| `m31/eco-12` | one digest (5 arms) | forced conventional F4 |
| `m31/katsura-11` | one digest (7 arms) | forced conventional F4 |
| `m31/katsura-12` | one digest (5 arms) | forced conventional F4 |
| `m31/katsura-7` | one digest (7 arms) | forced conventional F4 |
| `m31/mq-random-10-s1` | one digest (6 arms) | forced conventional F4 |
| `m31/mq-random-10-s3` | one digest (6 arms) | forced conventional F4 |
| `m31/noon-7` | one digest (5 arms) | forced conventional F4 |
| `w59/eco-12` | one digest (3 arms) | Signature |
| `w59/eco-13` | one digest (3 arms) | Signature |
| `w59/gen-chandrasekhar-h-11` | one digest (3 arms) | Signature |
| `w59/gen-chandrasekhar-h-12` | one digest (3 arms) | Signature |
| `w59/gen-chandrasekhar-h-13` | one digest (3 arms) | Signature |
| `w59/katsura-12` | one digest (3 arms) | Signature |
| `w59/katsura-13` | one digest (3 arms) | Signature |
| `w59/mq-full-11-s0` | one digest (3 arms) | Signature |
| `w59/mq-full-12-s0` | one digest (3 arms) | Signature |
| `w59/noon-10` | one digest (3 arms) | Signature |
| `w59/noon-9` | one digest (3 arms) | Signature |

**Not timed:**

- m31/cyclic-7 z0 w8 rep named:2: complete, flagged ['bench clock 3426908 kHz is 3.2% off the session median']
- m31/cyclic-7 f4 w1 rep named:3: complete, flagged ['bench clock 4080654 kHz is 3.9% off the session median']
- m31/cyclic-7 f2 w8 rep named:3: complete, flagged ['bench clock 3854402 kHz is 15.8% off the session median']
- m31/cyclic-7 off w8 rep named:3: complete, flagged ['bench clock 3493197 kHz is 5.0% off the session median']
- m31/cyclic-7 f5 w8 rep named:6: complete, flagged ['bench clock 3457925 kHz is 3.9% off the session median']
- m31/cyclic-7 f3 w8 rep named:8: complete, flagged ['bench clock 3394876 kHz is 4.0% off the session median']
- m31/cyclic-7 z0 w8 rep named:8: complete, flagged ['bench clock 3491376 kHz is 5.2% off the session median']
- babybear/eco-14 z0 w1 rep m40:0: complete, flagged ['bench clock 4219491 kHz is 3.3% off the session median']
- babybear/poseidon2-air-chain-2 z0 w32 rep wide:0: complete, flagged ['sibling cpu 96 busy 28.8%', 'sibling cpu 97 busy 5.5%']
