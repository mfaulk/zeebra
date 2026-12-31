# M48 I, the integration read: tables (#2631)

160 attempts, 158 complete and unflagged, 2 flagged, 11746 s (3.26 h) of child wall.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `wide-s1` | `41d212de4348` | publication | 72 | 70 | 673 | 0.19 |
| `wide-s1-reread` | `e766b6e0bbea` | publication | 4 | 4 | 13 | 0.00 |
| `air` | `84d7a4c0efbc` | publication | 72 | 72 | 1139 | 0.32 |
| `b8bb-s1` | `55b6c7ae29ee` | publication | 6 | 6 | 2938 | 0.82 |
| `b8gl-s1` | `6880986848db` | publication | 6 | 6 | 6983 | 1.94 |
| **total** | | | 160 | 158 | 11746 | 3.26 |

## 1. Ratios

`final` is the final tree with no flag, `z0` Z0 (`v0.12.0`); `msolve` is msolve 0.12.0 as it ships and `grobx` grobx 0.202.2. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Planted MQ-20 at 2³¹ − 1 and the held-out bilinear 4×12 (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 8 | `final` ÷ `z0` | 9 | 16.210 | 15.255 | 0.941 [0.939, 0.945] | 0.945 | 0.822 / 0.857 | pass |
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 10.150 | 9.005 | 0.887 [0.884, 0.890] | 0.891 | 0.865 / 0.872 | pass |
| `m31/mq-dense-20-s20` | 8 | `final` ÷ `z0` | 9 | 6.792 | 6.709 | 0.987 [0.984, 0.991] | 0.991 | 0.991 / 0.995 | pass |
| `m31/mq-dense-20-s20` | 32 | `final` ÷ `z0` | 9 | 3.080 | 2.888 | 0.955 [0.914, 0.983] | 0.992 | 1.006 / 1.015 | pass |

- `final` ÷ `z0`: 4 cells; worst 0.987 (`m31/mq-dense-20-s20` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.006, worst pair peak 1.015.

### AIR chain heights 1–4, basis (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 8 | `final` ÷ `z0` | 9 | 0.258 | 0.175 | 0.678 [0.676, 0.682] | 0.692 | 0.964 / 0.966 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `final` ÷ `z0` | 9 | 1.010 | 0.631 | 0.624 [0.618, 0.628] | 0.632 | 0.921 / 0.921 | pass |
| `babybear/poseidon2-air-chain-3` | 8 | `final` ÷ `z0` | 9 | 1.950 | 1.366 | 0.701 [0.694, 0.709] | 0.716 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 8 | `final` ÷ `z0` | 9 | 4.122 | 2.513 | 0.610 [0.608, 0.617] | 0.617 | 0.893 / 0.894 | pass |

- `final` ÷ `z0`: 4 cells; worst 0.701 (`babybear/poseidon2-air-chain-3` at 8); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.000.

### Bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 479.842 | 451.586 | 0.941 [0.936, 0.943] | 0.943 | 1.048 / 1.048 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.941 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.048, worst pair peak 1.048.

### Bilinear 8×8 at Goldilocks (`g8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 1142.888 | 1127.860 | 0.989 [0.984, 0.991] | 0.991 | 0.939 / 0.940 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.989 (`goldilocks/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.939, worst pair peak 0.940.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | `final` | 9 | 15.255 | 9.005 | 0.589 [0.588, 0.592] | 0.593 |
| `babybear/bilinear-4x12-s8014` | `z0` | 9 | 16.210 | 10.150 | 0.626 [0.626, 0.627] | 0.627 |

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - | - |
| `b8` | `babybear/bilinear-8x8-s1` | one digest (2 arms) | - | fires |
| `g8` | `goldilocks/bilinear-8x8-s1` | one digest (2 arms) | - | - |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (2 arms) | - | fires |
| `wide` | `m31/mq-dense-20-s20` | one digest (2 arms) | - | - |

## 3. Not timed

- m31/mq-dense-20-s20 `wide-z0` w32 rep 41d212de4348:2: complete, flagged ['bench clock 3176425 kHz is 4.7% off the session median']
- m31/mq-dense-20-s20 `wide-final` w32 rep 41d212de4348:6: complete, flagged ['bench clock 3112739 kHz is 3.4% off the session median']
