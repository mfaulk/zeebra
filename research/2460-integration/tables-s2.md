# M46 I, the integration read: tables (#2460)

220 attempts, 216 complete and unflagged, 4 flagged, 19464 s (5.41 h) of child wall.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `guards-s2` | `41adb1d8e48c` | publication | 144 | 140 | 467 | 0.13 |
| `h412-s2` | `ed3efc831c06` | publication | 36 | 36 | 532 | 0.15 |
| `b8bb-s2` | `8b81b13f58b5` | publication | 10 | 10 | 6723 | 1.87 |
| `b8gl-s2` | `966b0fa648e6` | publication | 6 | 6 | 11718 | 3.25 |
| `guards-reread-s2` | `9823da5b35e4` | publication | 24 | 24 | 25 | 0.01 |
| **total** | | | 220 | 216 | 19464 | 5.41 |

## 1. Ratios

`final` is the final tree with no flag, `z0` Z0; in the `probe` group `base` is main before the freeze and `cand` that commit with #2517; `msolve` is msolve 0.12.0 as it ships and `grobx` grobx 0.202.2. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Guards: M40's 24 rows (`guard`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/eco-12` | 32 | `final` ÷ `z0` | 3 | 0.502 | 0.496 | 0.988 [0.978, 0.998] | 0.998 | 1.005 / 1.067 | pass |
| `babybear/eco-13` | 32 | `final` ÷ `z0` | 3 | 1.632 | 1.645 | 1.006 [0.999, 1.018] | 1.018 | 0.999 / 1.025 | pass |
| `babybear/eco-14` | 32 | `final` ÷ `z0` | 3 | 8.368 | 8.288 | 0.989 [0.985, 1.002] | 1.002 | 1.002 / 1.005 | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 3 | 0.323 | 0.321 | 0.998 [0.995, 1.003] | 1.003 | 1.054 / 1.056 | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 0.963 | 0.950 | 0.989 [0.982, 0.992] | 0.992 | 0.996 / 0.999 | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.483 | 3.479 | 1.000 [0.993, 1.001] | 1.001 | 1.006 / 1.022 | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | `final` ÷ `z0` | 3 | 14.238 | 14.034 | 0.981 [0.976, 0.987] | 0.987 | 0.995 / 0.997 | pass |
| `babybear/katsura-12` | 32 | `final` ÷ `z0` | 3 | 0.372 | 0.373 | 1.003 [1.002, 1.003] | 1.003 | 0.979 / 1.023 | pass |
| `babybear/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.338 | 1.358 | 1.015 [1.005, 1.022] | 1.022 | 1.008 / 1.017 | pass |
| `babybear/mq-full-11-s0` | 32 | `final` ÷ `z0` | 5 | 0.238 | 0.239 | 0.998 [0.989, 1.006] | 1.006 | 0.989 / 1.029 | pass |
| `babybear/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 0.761 | 0.750 | 0.981 [0.973, 0.990] | 0.990 | 1.001 / 1.011 | pass |
| `babybear/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.494 | 3.486 | 0.997 [0.992, 1.001] | 1.001 | 1.010 / 1.013 | pass |
| `babybear/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.635 | 0.631 | 0.993 [0.992, 1.015] | 1.015 | 1.023 / 1.029 | pass |
| `w59/eco-12` | 32 | `final` ÷ `z0` | 5 | 0.530 | 0.533 | 1.004 [0.996, 1.014] | 1.014 | 0.966 / 1.027 | pass |
| `w59/eco-13` | 32 | `final` ÷ `z0` | 5 | 2.174 | 2.172 | 0.997 [0.993, 1.007] | 1.007 | 0.986 / 1.044 | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | `final` ÷ `z0` | 5 | 0.340 | 0.343 | 1.003 [0.984, 1.034] | 1.034 | 0.995 / 1.032 | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | `final` ÷ `z0` | 3 | 1.025 | 1.012 | 0.986 [0.985, 0.998] | 0.998 | 1.001 / 1.003 | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | `final` ÷ `z0` | 3 | 3.759 | 3.757 | 1.000 [0.997, 1.001] | 1.001 | 0.999 / 1.004 | pass |
| `w59/katsura-12` | 32 | `final` ÷ `z0` | 3 | 0.405 | 0.406 | 0.994 [0.992, 1.009] | 1.009 | 0.998 / 1.028 | pass |
| `w59/katsura-13` | 32 | `final` ÷ `z0` | 3 | 1.571 | 1.586 | 1.002 [1.002, 1.022] | 1.022 | 1.014 / 1.039 | pass |
| `w59/mq-full-11-s0` | 32 | `final` ÷ `z0` | 3 | 0.285 | 0.285 | 0.998 [0.980, 1.006] | 1.006 | 1.015 / 1.016 | pass |
| `w59/mq-full-12-s0` | 32 | `final` ÷ `z0` | 3 | 1.110 | 1.091 | 0.986 [0.971, 1.003] | 1.003 | 0.985 / 1.030 | pass |
| `w59/noon-10` | 32 | `final` ÷ `z0` | 3 | 3.660 | 3.626 | 0.992 [0.987, 0.998] | 0.998 | 1.007 / 1.009 | pass |
| `w59/noon-9` | 32 | `final` ÷ `z0` | 3 | 0.660 | 0.665 | 1.011 [0.990, 1.016] | 1.016 | 0.945 / 1.065 | pass |

- `final` ÷ `z0`: 24 cells; worst 1.015 (`babybear/katsura-13` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.054, worst pair peak 1.067.

### Bilinear 4×12, held out (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 9 | 16.986 | 16.264 | 0.957 [0.955, 0.984] | 0.989 | 1.004 / 1.006 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 11.474 | 10.167 | 0.886 [0.885, 0.889] | 0.927 | 1.005 / 1.024 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.957 (`babybear/bilinear-4x12-s8014` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.005, worst pair peak 1.024.

### Bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 5 | 814.957 | 481.069 | 0.592 [0.589, 0.595] | 0.595 | 1.001 / 1.007 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.592 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.007.

### Bilinear 8×8 at Goldilocks (`g8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 2685.823 | 1161.639 | 0.433 [0.431, 0.434] | 0.434 | 1.039 / 1.066 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.433 (`goldilocks/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.039, worst pair peak 1.066.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `final` | 9 | 16.264 | 10.167 | 0.625 [0.608, 0.627] | 0.653 |
| `babybear/bilinear-4x12-s8014` | `z0` | 9 | 16.986 | 11.474 | 0.675 [0.673, 0.677] | 0.678 |

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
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

- w59/eco-12 `guard-z0` w32 rep 41adb1d8e48c:0: complete, flagged ['bench clock 1564975 kHz is 3.2% off the session median']
- babybear/mq-full-11-s0 `guard-z0` w32 rep 41adb1d8e48c:1: complete, flagged ['bench clock 2779469 kHz is 3.5% off the session median']
- w59/eco-13 `guard-final` w32 rep 41adb1d8e48c:1: complete, flagged ['bench clock 1431194 kHz is 4.0% off the session median']
- w59/gen-chandrasekhar-h-11 `guard-final` w32 rep 41adb1d8e48c:1: complete, flagged ['bench clock 1946926 kHz is 3.3% off the session median']
