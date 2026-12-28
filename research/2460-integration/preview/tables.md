# M46 I, the integration read: tables (#2460)

800 attempts, 788 complete and unflagged, 12 flagged, 30954 s (8.60 h) of child wall.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `probe-decision` | `6dcc121fcc26` | publication | 72 | 72 | 224 | 0.06 |
| `probe-k7-decision` | `2f75a0aaede6` | publication | 90 | 90 | 3 | 0.00 |
| `guards` | `a0a76abae7b4` | publication | 432 | 425 | 2574 | 0.71 |
| `h412-s1` | `d27d12cb90ad` | publication | 36 | 36 | 527 | 0.15 |
| `air-chain-pinned` | `6b451a564ab1` | publication | 72 | 72 | 1273 | 0.35 |
| `b8bb-s1` | `71b4796bba79` | publication | 10 | 10 | 6651 | 1.85 |
| `guards-reread` | `c319bae5e3f2` | publication | 30 | 25 | 182 | 0.05 |
| `guards-near` | `d5d74115efc0` | publication | 48 | 48 | 151 | 0.04 |
| `b8gl-s1` | `3c0e7bc6fa35` | publication | 10 | 10 | 19369 | 5.38 |
| **total** | | | 800 | 788 | 30954 | 8.60 |

## 1. Ratios

`final` is the final tree with no flag, `z0` Z0; in the `probe` group `base` is main before the freeze and `cand` that commit with #2517; `msolve` is msolve 0.12.0 as it ships and `grobx` grobx 0.202.2. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Guards: M40's 24 rows (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 1 | `final` ÷ `z0` | 3 | 0.626 | 0.624 | 0.997 [0.978, 1.157] | 1.157 | 0.986 / 1.001 | pass |
| `babybear/eco-12` | 8 | `final` ÷ `z0` | 3 | 0.345 | 0.348 | 1.008 [1.004, 1.012] | 1.012 | 1.022 / 1.026 | pass |
| `babybear/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.495 | 0.501 | 1.007 [1.003, 1.019] | 1.019 | 0.991 / 0.996 | pass |
| `babybear/eco-13` | 1 | `final` ÷ `z0` | 3 | 3.357 | 3.383 | 1.009 [1.006, 1.011] | 1.011 | 1.008 / 1.010 | pass |
| `babybear/eco-13` | 8 | `final` ÷ `z0` | 3 | 1.577 | 1.588 | 1.011 [1.007, 1.012] | 1.012 | 1.019 / 1.020 | pass |
| `babybear/eco-13` | 32 | `final` ÷ `z0` | 9 | 1.642 | 1.650 | 1.009 [0.994, 1.016] | 1.030 | 1.004 / 1.420 | **PEAK** |
| `babybear/eco-14` | 1 | `final` ÷ `z0` | 3 | 23.912 | 23.805 | 0.998 [0.990, 0.998] | 0.998 | 1.003 / 1.003 | pass |
| `babybear/eco-14` | 8 | `final` ÷ `z0` | 3 | 9.539 | 9.472 | 0.993 [0.990, 1.000] | 1.000 | 1.002 / 1.004 | pass |
| `babybear/eco-14` | 32 | `final` ÷ `z0` | 3 | 8.294 | 8.253 | 0.999 [0.994, 1.004] | 1.004 | 0.995 / 1.004 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.534 | 0.536 | 1.004 [0.986, 1.013] | 1.013 | 1.005 / 1.012 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.270 | 0.269 | 0.996 [0.996, 1.006] | 1.006 | 1.018 / 1.080 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 3 | 0.320 | 0.323 | 1.001 [0.991, 1.017] | 1.017 | 0.972 / 0.993 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 2.192 | 2.203 | 1.005 [0.992, 1.116] | 1.116 | 1.004 / 1.006 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.068 | 1.062 | 0.995 [0.994, 0.996] | 0.996 | 1.001 / 1.014 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 0.957 | 0.956 | 1.000 [0.984, 1.000] | 1.000 | 1.001 / 1.015 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 10.540 | 10.589 | 1.005 [0.999, 1.008] | 1.008 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.307 | 4.304 | 1.001 [0.999, 1.009] | 1.009 | 0.998 / 1.011 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.500 | 3.471 | 0.992 [0.989, 1.001] | 1.001 | 1.003 / 1.022 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `final` ÷ `z0` | 3 | 53.695 | 53.091 | 0.988 [0.987, 0.992] | 0.992 | 1.000 / 1.000 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `final` ÷ `z0` | 4 | 19.081 | 18.984 | 0.992 [0.988, 1.003] | 1.003 | 1.002 / 1.082 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `final` ÷ `z0` | 3 | 14.281 | 14.236 | 0.997 [0.992, 1.000] | 1.000 | 1.000 / 1.001 | pass |
| `babybear/katsura-12` | 1 | `final` ÷ `z0` | 3 | 0.926 | 0.937 | 1.010 [1.008, 1.016] | 1.016 | 1.013 / 1.015 | pass |
| `babybear/katsura-12` | 8 | `final` ÷ `z0` | 9 | 0.361 | 0.368 | 1.021 [1.014, 1.028] | 1.031 | 1.013 / 1.017 | over |
| `babybear/katsura-12` | 32 | `final` ÷ `z0` | 5 | 0.374 | 0.374 | 0.996 [0.994, 1.008] | 1.008 | 1.007 / 1.040 | pass |
| `babybear/katsura-13` | 1 | `final` ÷ `z0` | 9 | 5.471 | 5.529 | 1.011 [1.007, 1.023] | 1.052 | 1.001 / 1.003 | pass |
| `babybear/katsura-13` | 8 | `final` ÷ `z0` | 3 | 1.570 | 1.592 | 1.015 [1.013, 1.021] | 1.021 | 0.999 / 0.999 | pass |
| `babybear/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.331 | 1.351 | 1.014 [1.000, 1.017] | 1.017 | 1.000 / 1.006 | pass |
| `babybear/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 0.907 | 0.807 | 0.889 [0.889, 0.894] | 0.894 | 1.015 / 1.016 | pass |
| `babybear/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.227 | 0.219 | 0.963 [0.962, 0.981] | 0.981 | 0.993 / 0.994 | pass |
| `babybear/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.238 | 0.238 | 1.002 [0.966, 1.008] | 1.008 | 1.014 / 1.020 | pass |
| `babybear/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 6.189 | 5.488 | 0.888 [0.879, 0.889] | 0.889 | 1.005 / 1.005 | pass |
| `babybear/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 1.220 | 1.139 | 0.934 [0.927, 0.944] | 0.944 | 0.974 / 0.975 | pass |
| `babybear/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 0.757 | 0.754 | 0.997 [0.976, 0.999] | 0.999 | 0.997 / 1.028 | pass |
| `babybear/noon-10` | 1 | `final` ÷ `z0` | 3 | 5.981 | 5.919 | 0.990 [0.985, 0.991] | 0.991 | 1.000 / 1.001 | pass |
| `babybear/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.260 | 3.285 | 1.008 [1.000, 1.013] | 1.013 | 0.997 / 1.002 | pass |
| `babybear/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.497 | 3.466 | 0.993 [0.991, 0.996] | 0.996 | 0.996 / 1.000 | pass |
| `babybear/noon-9` | 1 | `final` ÷ `z0` | 3 | 0.835 | 0.837 | 1.002 [1.002, 1.004] | 1.004 | 1.003 / 1.005 | pass |
| `babybear/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.528 | 0.520 | 0.984 [0.975, 0.993] | 0.993 | 1.002 / 1.005 | pass |
| `babybear/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.646 | 0.642 | 0.994 [0.989, 1.010] | 1.010 | 1.004 / 1.016 | pass |
| `w59/eco-12` | 1 | `final` ÷ `z0` | 3 | 1.239 | 1.240 | 1.001 [0.998, 1.003] | 1.003 | 1.007 / 1.007 | pass |
| `w59/eco-12` | 8 | `final` ÷ `z0` | 3 | 0.454 | 0.456 | 1.004 [1.000, 1.005] | 1.005 | 1.054 / 1.067 | pass |
| `w59/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.527 | 0.524 | 0.994 [0.982, 1.016] | 1.016 | 1.001 / 1.044 | pass |
| `w59/eco-13` | 1 | `final` ÷ `z0` | 3 | 8.302 | 8.336 | 0.999 [0.995, 1.007] | 1.007 | 1.000 / 1.000 | pass |
| `w59/eco-13` | 8 | `final` ÷ `z0` | 3 | 2.595 | 2.593 | 0.999 [0.998, 1.001] | 1.001 | 1.000 / 1.032 | pass |
| `w59/eco-13` | 32 | `final` ÷ `z0` | 4 | 2.185 | 2.175 | 0.998 [0.992, 1.008] | 1.008 | 0.988 / 1.030 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.780 | 0.777 | 0.997 [0.973, 1.016] | 1.016 | 1.001 / 1.004 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.285 | 0.286 | 1.005 [1.002, 1.008] | 1.008 | 1.013 / 1.019 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 4 | 0.338 | 0.343 | 1.013 [0.999, 1.023] | 1.023 | 0.990 / 1.013 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 3.634 | 3.641 | 1.003 [0.995, 1.004] | 1.004 | 0.997 / 1.000 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.116 | 1.113 | 0.999 [0.991, 1.000] | 1.000 | 1.007 / 1.026 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 1.022 | 1.022 | 1.000 [0.984, 1.012] | 1.012 | 1.007 / 1.025 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 19.320 | 19.310 | 1.001 [0.999, 1.002] | 1.002 | 1.000 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.965 | 4.965 | 1.000 [0.995, 1.003] | 1.003 | 0.987 / 1.013 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.772 | 3.779 | 0.999 [0.997, 1.005] | 1.005 | 1.016 / 1.019 | pass |
| `w59/katsura-12` | 1 | `final` ÷ `z0` | 3 | 2.397 | 2.408 | 1.003 [0.995, 1.025] | 1.025 | 1.003 / 1.004 | pass |
| `w59/katsura-12` | 8 | `final` ÷ `z0` | 3 | 0.533 | 0.533 | 1.000 [0.995, 1.004] | 1.004 | 1.020 / 1.023 | pass |
| `w59/katsura-12` | 32 | `final` ÷ `z0` | 3 | 0.407 | 0.408 | 1.009 [0.984, 1.010] | 1.010 | 1.002 / 1.032 | pass |
| `w59/katsura-13` | 1 | `final` ÷ `z0` | 3 | 18.424 | 18.415 | 1.000 [0.972, 1.000] | 1.000 | 1.000 / 1.001 | pass |
| `w59/katsura-13` | 8 | `final` ÷ `z0` | 3 | 3.107 | 3.115 | 1.003 [1.002, 1.003] | 1.003 | 1.008 / 1.094 | pass |
| `w59/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.576 | 1.573 | 0.998 [0.998, 1.003] | 1.003 | 1.011 / 1.036 | pass |
| `w59/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 2.758 | 2.756 | 0.999 [0.997, 1.003] | 1.003 | 1.001 / 1.005 | pass |
| `w59/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.455 | 0.455 | 1.000 [1.000, 1.001] | 1.001 | 1.008 / 1.010 | pass |
| `w59/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.286 | 0.286 | 0.999 [0.974, 1.024] | 1.024 | 1.073 / 1.108 | pass |
| `w59/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 18.818 | 18.853 | 1.002 [0.999, 1.002] | 1.002 | 1.000 / 1.000 | pass |
| `w59/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 2.799 | 2.795 | 0.999 [0.997, 1.000] | 1.000 | 1.002 / 1.004 | pass |
| `w59/mq-full-12-s0` | 32 | `final` ÷ `z0` | 9 | 1.090 | 1.104 | 1.015 [0.989, 1.034] | 1.037 | 1.007 / 1.012 | pass |
| `w59/noon-10` | 1 | `final` ÷ `z0` | 3 | 6.190 | 6.081 | 0.982 [0.980, 0.984] | 0.984 | 1.001 / 1.001 | pass |
| `w59/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.454 | 3.418 | 0.998 [0.976, 1.011] | 1.011 | 1.009 / 1.009 | pass |
| `w59/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.659 | 3.664 | 0.999 [0.998, 1.022] | 1.022 | 1.007 / 1.008 | pass |
| `w59/noon-9` | 1 | `final` ÷ `z0` | 3 | 0.881 | 0.869 | 0.987 [0.917, 1.000] | 1.000 | 1.000 / 1.000 | pass |
| `w59/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.549 | 0.544 | 0.991 [0.977, 1.007] | 1.007 | 1.000 / 1.014 | pass |
| `w59/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.662 | 0.662 | 1.002 [0.982, 1.011] | 1.011 | 1.016 / 1.058 | pass |

- `final` ÷ `z0`: 72 cells; worst 1.021 (`babybear/katsura-12` at 8); 1 over 1.02, 0 with the interval above it; worst median peak 1.073, worst pair peak 1.420.

### Bilinear 4×12, held out (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 9 | 16.955 | 16.071 | 0.947 [0.945, 0.951] | 0.952 | 1.001 / 1.004 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 11.476 | 9.998 | 0.871 [0.869, 0.874] | 0.878 | 0.987 / 1.022 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.947 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.022.

### AIR chain heights 1–4, basis (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `final` ÷ `z0` | 9 | 0.604 | 0.299 | 0.494 [0.489, 0.498] | 0.499 | 1.121 / 1.122 | **PEAK** |
| `babybear/poseidon2-air-chain-2` | 8 | `final` ÷ `z0` | 9 | 2.589 | 1.134 | 0.439 [0.436, 0.443] | 0.444 | 1.114 / 1.114 | **PEAK** |
| `babybear/poseidon2-air-chain-3` | 8 | `final` ÷ `z0` | 9 | 5.188 | 2.332 | 0.450 [0.445, 0.451] | 0.453 | 1.174 / 1.176 | **PEAK** |
| `babybear/poseidon2-air-chain-4` | 8 | `final` ÷ `z0` | 9 | 11.199 | 4.634 | 0.414 [0.412, 0.418] | 0.420 | 1.107 / 1.109 | **PEAK** |

- `final` ÷ `z0`: 4 cells; worst 0.494 (`babybear/poseidon2-air-chain-1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.174, worst pair peak 1.176.

### Bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 5 | 812.968 | 469.538 | 0.578 [0.574, 0.583] | 0.583 | 1.000 / 1.006 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.578 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.006.

### Bilinear 8×8 at Goldilocks (`g8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 5 | 2676.582 | 1144.754 | 0.428 [0.426, 0.429] | 0.429 | 1.041 / 1.104 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.428 (`goldilocks/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.041, worst pair peak 1.104.

### #2339: main with #2517 (`cand`) against main (`base`), the point task (`probe`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/katsura-12` | 8 | `cand` ÷ `base` | 9 | 1.529 | 1.536 | 1.004 [1.000, 1.006] | 1.008 | 0.997 / 1.013 | pass |
| `babybear/poseidon2-air-chain-1` | 8 | `cand` ÷ `base` | 9 | 0.059 | 0.017 | 0.289 [0.279, 0.292] | 0.295 | 1.001 / 1.002 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `cand` ÷ `base` | 9 | 0.173 | 0.048 | 0.280 [0.278, 0.281] | 0.282 | 1.001 / 1.001 | pass |
| `m31/katsura-7` | 8 | `cand` ÷ `base` | 54 | 0.005 | 0.005 | 0.994 [0.989, 0.999] | 1.100 | 0.999 / 1.124 | pass |

- `cand` ÷ `base`: 4 cells; worst 1.004 (`babybear/katsura-12` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.124.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `final` | 9 | 16.071 | 9.998 | 0.624 [0.620, 0.626] | 0.628 |
| `babybear/bilinear-4x12-s8014` | `z0` | 9 | 16.955 | 11.476 | 0.677 [0.676, 0.680] | 0.683 |

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - | - |
| `b8` | `babybear/bilinear-8x8-s1` | one digest (2 arms) | - | fires |
| `g8` | `goldilocks/bilinear-8x8-s1` | one digest (2 arms) | - | - |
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
| `probe` | `babybear/katsura-12` | none returned (2 arms) | found; one point | does not fire |
| `probe` | `babybear/poseidon2-air-chain-1` | none returned (2 arms) | found; one point | - |
| `probe` | `babybear/poseidon2-air-chain-2` | none returned (2 arms) | found; one point | - |
| `probe` | `m31/katsura-7` | none returned (2 arms) | found; one point | - |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (2 arms) | - | fires |

## 3. Not timed

- babybear/eco-12 `guard-z0` w32 rep a0a76abae7b4:0: complete, flagged ['sibling cpu 96 busy 14.4%']
- babybear/eco-12 `guard-final` w32 rep a0a76abae7b4:0: complete, flagged ['sibling cpu 96 busy 18.4%']
- babybear/katsura-12 `guard-final` w32 rep a0a76abae7b4:0: complete, flagged ['bench clock 2791284 kHz is 3.5% off the session median']
- babybear/eco-12 `guard-final` w32 rep a0a76abae7b4:1: complete, flagged ['bench clock 1717150 kHz is 3.9% off the session median']
- babybear/gen-chandrasekhar-h-14 `guard-final` w8 rep a0a76abae7b4:1: complete, flagged ['bench clock 2876154 kHz is 3.5% off the session median']
- w59/eco-13 `guard-z0` w32 rep a0a76abae7b4:1: complete, flagged ['bench clock 1451974 kHz is 3.8% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-final` w32 rep a0a76abae7b4:1: complete, flagged ['bench clock 1863855 kHz is 3.4% off the session median']
- w59/eco-13 `guard-z0` w32 rep c319bae5e3f2:1: complete, flagged ['bench clock 1362235 kHz is 3.7% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-final` w32 rep c319bae5e3f2:1: complete, flagged ['bench clock 1947325 kHz is 3.4% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-z0` w32 rep c319bae5e3f2:1: complete, flagged ['bench clock 1968400 kHz is 4.2% off the session median']
- babybear/gen-chandrasekhar-h-14 `guard-final` w8 rep c319bae5e3f2:2: complete, flagged ['bench clock 2886525 kHz is 3.3% off the session median']
- babybear/eco-12 `guard-z0` w32 rep c319bae5e3f2:2: complete, flagged ['bench clock 1715785 kHz is 3.7% off the session median']
