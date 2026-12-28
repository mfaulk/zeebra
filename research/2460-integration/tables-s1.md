# M46 I, the integration read: tables (#2460)

670 attempts, 658 complete and unflagged, 12 flagged, 23005 s (6.39 h) of child wall.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `guards` | `67392ef6aeac` | publication | 432 | 425 | 2575 | 0.72 |
| `guards-near` | `75f04a8baecf` | publication | 12 | 12 | 8 | 0.00 |
| `h412-s1` | `3ebaada8003d` | publication | 36 | 36 | 530 | 0.15 |
| `air-chain-pinned` | `46dfe1e28b28` | publication | 72 | 71 | 1289 | 0.36 |
| `b8bb-s1` | `0ecb0230c18d` | publication | 10 | 10 | 6711 | 1.86 |
| `b8gl-s1` | `4046a25b29a2` | publication | 6 | 6 | 11649 | 3.24 |
| `guards-reread` | `ec81cc469b22` | publication | 36 | 32 | 30 | 0.01 |
| `guards-near` | `fbb619c1ad83` | publication | 48 | 48 | 162 | 0.05 |
| `air-chain-pinned-reread` | `98fff6a2838f` | publication | 18 | 18 | 51 | 0.01 |
| **total** | | | 670 | 658 | 23005 | 6.39 |

## 1. Ratios

`final` is the final tree with no flag, `z0` Z0; in the `probe` group `base` is main before the freeze and `cand` that commit with #2517; `msolve` is msolve 0.12.0 as it ships and `grobx` grobx 0.202.2. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Guards: M40's 24 rows (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 1 | `final` ÷ `z0` | 3 | 0.631 | 0.625 | 0.987 [0.976, 0.996] | 0.996 | 0.987 / 1.001 | pass |
| `babybear/eco-12` | 8 | `final` ÷ `z0` | 3 | 0.345 | 0.340 | 0.986 [0.986, 0.987] | 0.987 | 1.022 / 1.032 | pass |
| `babybear/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.498 | 0.497 | 0.998 [0.994, 1.001] | 1.001 | 0.941 / 0.958 | pass |
| `babybear/eco-13` | 1 | `final` ÷ `z0` | 3 | 3.351 | 3.375 | 1.008 [0.982, 1.107] | 1.107 | 1.008 / 1.008 | pass |
| `babybear/eco-13` | 8 | `final` ÷ `z0` | 3 | 1.584 | 1.605 | 1.013 [1.011, 1.014] | 1.014 | 1.008 / 1.008 | pass |
| `babybear/eco-13` | 32 | `final` ÷ `z0` | 3 | 1.644 | 1.662 | 1.010 [1.005, 1.023] | 1.023 | 0.990 / 1.008 | pass |
| `babybear/eco-14` | 1 | `final` ÷ `z0` | 3 | 24.028 | 23.909 | 0.994 [0.993, 0.995] | 0.995 | 1.001 / 1.003 | pass |
| `babybear/eco-14` | 8 | `final` ÷ `z0` | 3 | 9.555 | 9.461 | 0.988 [0.986, 0.992] | 0.992 | 1.008 / 1.012 | pass |
| `babybear/eco-14` | 32 | `final` ÷ `z0` | 3 | 8.312 | 8.307 | 0.997 [0.996, 0.999] | 0.999 | 0.996 / 0.996 | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.541 | 0.529 | 0.977 [0.961, 0.993] | 0.993 | 1.011 / 1.013 | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.270 | 0.272 | 1.008 [1.003, 1.016] | 1.016 | 1.036 / 1.052 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 4 | 0.323 | 0.325 | 1.008 [1.006, 1.036] | 1.036 | 0.987 / 1.086 | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 2.194 | 2.153 | 0.981 [0.951, 0.996] | 0.996 | 0.999 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.067 | 1.055 | 0.989 [0.984, 0.990] | 0.990 | 1.008 / 1.009 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 0.959 | 0.950 | 0.991 [0.987, 0.995] | 0.995 | 0.997 / 1.012 | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 10.574 | 10.586 | 1.001 [1.000, 1.006] | 1.006 | 1.001 / 1.002 | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.294 | 4.283 | 0.996 [0.994, 0.998] | 0.998 | 0.995 / 1.004 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.471 | 3.469 | 1.000 [0.991, 1.001] | 1.001 | 1.001 / 1.001 | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | `final` ÷ `z0` | 3 | 53.754 | 53.197 | 0.990 [0.984, 0.991] | 0.991 | 1.000 / 1.000 | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | `final` ÷ `z0` | 3 | 19.007 | 18.722 | 0.984 [0.980, 0.989] | 0.989 | 1.000 / 1.029 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `final` ÷ `z0` | 3 | 14.250 | 14.019 | 0.984 [0.981, 0.984] | 0.984 | 0.998 / 1.002 | pass |
| `babybear/katsura-12` | 1 | `final` ÷ `z0` | 3 | 0.927 | 0.913 | 0.984 [0.829, 0.995] | 0.995 | 1.013 / 1.014 | pass |
| `babybear/katsura-12` | 8 | `final` ÷ `z0` | 9 | 0.361 | 0.354 | 0.977 [0.975, 0.990] | 0.990 | 1.000 / 1.021 | pass |
| `babybear/katsura-12` | 32 | `final` ÷ `z0` | 3 | 0.372 | 0.371 | 0.995 [0.995, 0.997] | 0.997 | 1.025 / 1.032 | pass |
| `babybear/katsura-13` | 1 | `final` ÷ `z0` | 9 | 5.452 | 5.531 | 1.010 [0.998, 1.021] | 1.024 | 1.001 / 1.002 | pass |
| `babybear/katsura-13` | 8 | `final` ÷ `z0` | 9 | 1.580 | 1.612 | 1.020 [1.014, 1.024] | 1.028 | 0.997 / 1.006 | over |
| `babybear/katsura-13` | 32 | `final` ÷ `z0` | 9 | 1.337 | 1.348 | 1.005 [1.001, 1.024] | 1.025 | 1.004 / 1.013 | pass |
| `babybear/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 0.896 | 0.802 | 0.895 [0.870, 0.897] | 0.897 | 1.008 / 1.015 | pass |
| `babybear/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.227 | 0.215 | 0.951 [0.928, 0.958] | 0.958 | 0.998 / 1.001 | pass |
| `babybear/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.238 | 0.237 | 0.994 [0.977, 0.998] | 0.998 | 1.014 / 1.021 | pass |
| `babybear/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 6.186 | 5.449 | 0.880 [0.879, 0.894] | 0.894 | 1.005 / 1.005 | pass |
| `babybear/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 1.217 | 1.111 | 0.913 [0.909, 0.916] | 0.916 | 0.973 / 0.976 | pass |
| `babybear/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 0.769 | 0.741 | 0.963 [0.962, 0.984] | 0.984 | 0.990 / 0.993 | pass |
| `babybear/noon-10` | 1 | `final` ÷ `z0` | 3 | 6.020 | 6.005 | 0.994 [0.951, 1.005] | 1.005 | 1.000 / 1.001 | pass |
| `babybear/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.257 | 3.249 | 0.999 [0.990, 1.000] | 1.000 | 1.009 / 1.020 | pass |
| `babybear/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.511 | 3.495 | 0.994 [0.993, 1.000] | 1.000 | 1.004 / 1.007 | pass |
| `babybear/noon-9` | 1 | `final` ÷ `z0` | 3 | 0.832 | 0.837 | 1.015 [0.997, 1.019] | 1.019 | 1.006 / 1.008 | pass |
| `babybear/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.524 | 0.521 | 0.999 [0.991, 1.001] | 1.001 | 0.992 / 0.997 | pass |
| `babybear/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.639 | 0.640 | 1.000 [0.973, 1.002] | 1.002 | 1.013 / 1.023 | pass |
| `w59/eco-12` | 1 | `final` ÷ `z0` | 3 | 1.267 | 1.245 | 0.980 [0.977, 1.006] | 1.006 | 1.007 / 1.007 | pass |
| `w59/eco-12` | 8 | `final` ÷ `z0` | 3 | 0.454 | 0.452 | 0.996 [0.996, 0.998] | 0.998 | 1.019 / 1.057 | pass |
| `w59/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.526 | 0.530 | 1.008 [0.999, 1.031] | 1.031 | 1.026 / 2.515 | **PEAK** |
| `w59/eco-13` | 1 | `final` ÷ `z0` | 3 | 8.332 | 8.303 | 0.992 [0.992, 0.997] | 0.997 | 1.000 / 1.000 | pass |
| `w59/eco-13` | 8 | `final` ÷ `z0` | 3 | 2.590 | 2.581 | 0.996 [0.995, 0.998] | 0.998 | 1.029 / 1.039 | pass |
| `w59/eco-13` | 32 | `final` ÷ `z0` | 3 | 2.167 | 2.170 | 1.000 [0.992, 1.006] | 1.006 | 0.996 / 1.020 | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | `final` ÷ `z0` | 3 | 0.780 | 0.772 | 0.991 [0.901, 0.992] | 0.992 | 1.003 / 1.009 | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | `final` ÷ `z0` | 3 | 0.286 | 0.287 | 1.007 [1.003, 1.026] | 1.026 | 1.004 / 1.026 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 5 | 0.340 | 0.342 | 1.004 [0.971, 1.017] | 1.017 | 0.995 / 1.013 | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | `final` ÷ `z0` | 3 | 3.622 | 3.663 | 1.006 [0.982, 1.027] | 1.027 | 1.000 / 1.001 | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | `final` ÷ `z0` | 3 | 1.116 | 1.100 | 0.986 [0.985, 0.986] | 0.986 | 1.011 / 1.024 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 1.024 | 1.016 | 0.991 [0.985, 0.997] | 0.997 | 1.009 / 1.012 | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | `final` ÷ `z0` | 3 | 19.314 | 19.251 | 0.997 [0.995, 1.000] | 1.000 | 1.001 / 1.002 | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | `final` ÷ `z0` | 3 | 4.972 | 4.909 | 0.986 [0.985, 0.990] | 0.990 | 1.002 / 1.004 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.783 | 3.745 | 0.993 [0.989, 0.994] | 0.994 | 0.995 / 1.001 | pass |
| `w59/katsura-12` | 1 | `final` ÷ `z0` | 3 | 2.387 | 2.395 | 1.006 [0.988, 1.006] | 1.006 | 1.003 / 1.006 | pass |
| `w59/katsura-12` | 8 | `final` ÷ `z0` | 3 | 0.535 | 0.531 | 0.992 [0.989, 0.997] | 0.997 | 1.020 / 1.028 | pass |
| `w59/katsura-12` | 32 | `final` ÷ `z0` | 5 | 0.409 | 0.406 | 0.990 [0.976, 1.005] | 1.005 | 0.984 / 1.003 | pass |
| `w59/katsura-13` | 1 | `final` ÷ `z0` | 3 | 18.587 | 18.479 | 0.998 [0.994, 0.999] | 0.999 | 1.000 / 1.001 | pass |
| `w59/katsura-13` | 8 | `final` ÷ `z0` | 3 | 3.111 | 3.109 | 0.999 [0.999, 0.999] | 0.999 | 0.999 / 1.000 | pass |
| `w59/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.576 | 1.582 | 1.004 [0.999, 1.010] | 1.010 | 1.004 / 1.025 | pass |
| `w59/mq-full-11-s0` | 1 | `final` ÷ `z0` | 3 | 2.750 | 2.760 | 1.001 [1.001, 1.017] | 1.017 | 1.005 / 1.008 | pass |
| `w59/mq-full-11-s0` | 8 | `final` ÷ `z0` | 3 | 0.456 | 0.456 | 0.999 [0.998, 1.006] | 1.006 | 1.001 / 1.020 | pass |
| `w59/mq-full-11-s0` | 32 | `final` ÷ `z0` | 9 | 0.282 | 0.285 | 1.010 [0.998, 1.016] | 1.023 | 1.008 / 1.026 | pass |
| `w59/mq-full-12-s0` | 1 | `final` ÷ `z0` | 3 | 18.882 | 18.863 | 0.999 [0.996, 1.001] | 1.001 | 1.000 / 1.001 | pass |
| `w59/mq-full-12-s0` | 8 | `final` ÷ `z0` | 3 | 2.797 | 2.790 | 0.997 [0.996, 0.999] | 0.999 | 0.997 / 1.003 | pass |
| `w59/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 1.090 | 1.103 | 1.006 [1.005, 1.016] | 1.016 | 0.994 / 0.999 | pass |
| `w59/noon-10` | 1 | `final` ÷ `z0` | 3 | 6.202 | 6.148 | 0.987 [0.985, 0.997] | 0.997 | 1.001 / 1.001 | pass |
| `w59/noon-10` | 8 | `final` ÷ `z0` | 3 | 3.458 | 3.420 | 0.992 [0.989, 0.995] | 0.995 | 1.000 / 1.004 | pass |
| `w59/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.652 | 3.656 | 1.000 [0.999, 1.015] | 1.015 | 1.000 / 1.000 | pass |
| `w59/noon-9` | 1 | `final` ÷ `z0` | 5 | 0.871 | 0.880 | 1.010 [1.000, 1.016] | 1.016 | 1.000 / 1.002 | pass |
| `w59/noon-9` | 8 | `final` ÷ `z0` | 3 | 0.549 | 0.548 | 0.998 [0.970, 1.021] | 1.021 | 1.000 / 1.015 | pass |
| `w59/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.666 | 0.662 | 1.004 [0.985, 1.004] | 1.004 | 0.992 / 1.005 | pass |

- `final` ÷ `z0`: 72 cells; worst 1.020 (`babybear/katsura-13` at 8); 1 over 1.02, 0 with the interval above it; worst median peak 1.036, worst pair peak 2.515.

### Bilinear 4×12, held out (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 9 | 16.947 | 16.257 | 0.960 [0.957, 0.962] | 0.964 | 1.003 / 1.010 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 11.472 | 10.160 | 0.886 [0.883, 0.892] | 0.895 | 1.003 / 1.020 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.960 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.003, worst pair peak 1.020.

### AIR chain heights 1–4, basis (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `final` ÷ `z0` | 17 | 0.605 | 0.257 | 0.426 [0.423, 0.428] | 0.433 | 0.999 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `final` ÷ `z0` | 9 | 2.603 | 1.022 | 0.391 [0.389, 0.395] | 0.399 | 0.997 / 0.997 | pass |
| `babybear/poseidon2-air-chain-3` | 8 | `final` ÷ `z0` | 9 | 5.182 | 1.958 | 0.377 [0.377, 0.383] | 0.386 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 8 | `final` ÷ `z0` | 9 | 11.190 | 4.128 | 0.369 [0.367, 0.370] | 0.372 | 0.996 / 1.000 | pass |

- `final` ÷ `z0`: 4 cells; worst 0.426 (`babybear/poseidon2-air-chain-1` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.

### Bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 5 | 813.452 | 481.592 | 0.592 [0.588, 0.594] | 0.594 | 1.001 / 1.008 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.592 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.008.

### Bilinear 8×8 at Goldilocks (`g8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 2681.432 | 1147.223 | 0.427 [0.425, 0.428] | 0.428 | 1.023 / 1.062 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.427 (`goldilocks/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.023, worst pair peak 1.062.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `final` | 9 | 16.257 | 10.160 | 0.625 [0.623, 0.626] | 0.630 |
| `babybear/bilinear-4x12-s8014` | `z0` | 9 | 16.947 | 11.472 | 0.678 [0.673, 0.680] | 0.681 |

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
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (2 arms) | - | fires |

## 3. Not timed

- babybear/eco-12 `guard-z0` w32 rep 67392ef6aeac:0: complete, flagged ['sibling cpu 96 busy 33.3%']
- w59/katsura-12 `guard-final` w32 rep 67392ef6aeac:0: complete, flagged ['bench clock 2720206 kHz is 3.1% off the session median']
- babybear/eco-12 `guard-z0` w32 rep 67392ef6aeac:1: complete, flagged ['sibling cpu 96 busy 6.1%']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep 67392ef6aeac:1: complete, flagged ['bench clock 1953479 kHz is 3.1% off the session median']
- w59/noon-9 `guard-final` w1 rep 67392ef6aeac:1: complete, flagged ['bench clock 3983021 kHz is 3.0% off the session median']
- babybear/katsura-12 `guard-final` w32 rep 67392ef6aeac:2: complete, flagged ['bench clock 2822934 kHz is 3.6% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-final` w32 rep 67392ef6aeac:2: complete, flagged ['bench clock 1991430 kHz is 6.0% off the session median']
- babybear/poseidon2-air-chain-1 `air-z0` w8 rep 46dfe1e28b28:7: complete, flagged ['bench clock 2684486 kHz is 3.8% off the session median']
- babybear/katsura-12 `guard-z0` w32 rep ec81cc469b22:0: complete, flagged ['bench clock 2810196 kHz is 3.7% off the session median']
- babybear/gen-chandrasekhar-h-11 `guard-z0` w32 rep ec81cc469b22:1: complete, flagged ['sibling cpu 96 busy 7.6%']
- babybear/katsura-12 `guard-final` w32 rep ec81cc469b22:1: complete, flagged ['bench clock 2829645 kHz is 4.5% off the session median']
- babybear/eco-12 `guard-final` w32 rep ec81cc469b22:2: complete, flagged ['bench clock 1614764 kHz is 3.2% off the session median']
