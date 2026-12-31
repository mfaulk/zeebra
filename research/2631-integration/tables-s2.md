# M48 I, the integration read: tables (#2631)

60 attempts, 54 complete and unflagged, 6 flagged, 10247 s (2.85 h) of child wall.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `wide-s2` | `316251fc2043` | publication | 36 | 30 | 247 | 0.07 |
| `wide-s2-reread-mq` | `38203948705b` | publication | 10 | 10 | 32 | 0.01 |
| `wide-s2-reread-h412` | `e706eceaa76e` | publication | 2 | 2 | 21 | 0.01 |
| `b8bb-s2` | `068e33e72239` | publication | 6 | 6 | 2960 | 0.82 |
| `b8gl-s2` | `613db4dac99d` | publication | 6 | 6 | 6987 | 1.94 |
| **total** | | | 60 | 54 | 10247 | 2.85 |

## 1. Ratios

`final` is the final tree with no flag, `z0` Z0 (`v0.12.0`); `msolve` is msolve 0.12.0 as it ships and `grobx` grobx 0.202.2. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### Planted MQ-20 at 2³¹ − 1 and the held-out bilinear 4×12 (`wide`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-4x12-s8014` | 32 | `final` ÷ `z0` | 9 | 10.159 | 8.951 | 0.881 [0.873, 0.884] | 0.890 | 0.867 / 0.871 | pass |
| `m31/mq-dense-20-s20` | 32 | `final` ÷ `z0` | 9 | 3.090 | 2.942 | 0.958 [0.937, 0.987] | 0.997 | 1.000 / 1.010 | pass |

- `final` ÷ `z0`: 2 cells; worst 0.958 (`m31/mq-dense-20-s20` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.000, worst pair peak 1.010.

### Bilinear 8×8 at BabyBear (`b8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 483.105 | 454.503 | 0.941 [0.936, 0.945] | 0.945 | 1.047 / 1.050 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.941 (`babybear/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 1.047, worst pair peak 1.050.

### Bilinear 8×8 at Goldilocks (`g8`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `goldilocks/bilinear-8x8-s1` | 32 | `final` ÷ `z0` | 3 | 1144.975 | 1127.181 | 0.989 [0.981, 0.989] | 0.989 | 0.911 / 0.945 | pass |

- `final` ÷ `z0`: 1 cells; worst 0.989 (`goldilocks/bilinear-8x8-s1` at 32); 0 over 1.02, 0 with the interval above it; worst median peak 0.911, worst pair peak 0.945.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `b8` | `babybear/bilinear-8x8-s1` | one digest (2 arms) | - | fires |
| `g8` | `goldilocks/bilinear-8x8-s1` | one digest (2 arms) | - | - |
| `wide` | `babybear/bilinear-4x12-s8014` | one digest (2 arms) | - | fires |
| `wide` | `m31/mq-dense-20-s20` | one digest (2 arms) | - | - |

## 3. Not timed

- m31/mq-dense-20-s20 `wide-z0` w32 rep 316251fc2043:0: complete, flagged ['sibling cpu 97 busy 28.0%']
- babybear/bilinear-4x12-s8014 `wide-z0` w32 rep 316251fc2043:0: complete, flagged ['sibling cpu 96 busy 12.4%', 'sibling cpu 97 busy 5.9%']
- m31/mq-dense-20-s20 `wide-z0` w32 rep 316251fc2043:1: complete, flagged ['bench clock 3143904 kHz is 3.2% off the session median']
- m31/mq-dense-20-s20 `wide-final` w32 rep 316251fc2043:2: complete, flagged ['bench clock 3090265 kHz is 3.3% off the session median']
- m31/mq-dense-20-s20 `wide-final` w32 rep 316251fc2043:5: complete, flagged ['bench clock 2846394 kHz is 4.8% off the session median']
- m31/mq-dense-20-s20 `wide-z0` w32 rep 316251fc2043:6: complete, flagged ['bench clock 3145204 kHz is 3.2% off the session median']
