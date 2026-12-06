550 attempts, 51 flagged and left out; jobs 1fc12b3adb75, e2e4d7ed0c90; void sessions: none. A cell is median (95%), pairs.

## The off arm (babybear, one worker): `off` ÷ `z0`, above 1 is slower

| Row | Z0 (s) | `off` ÷ `z0` |
|---|--:|--:|
| noon-10 | 6.063 | 1.005 (0.985–1.013), 10 |
| noon-9 | 0.838 | 0.998 (0.990–1.009), 10 |
| gen-chandrasekhar-h-12 | 2.280 | 0.992 (0.980–1.012), 9 |
| katsura-12 | 0.959 | 0.997 (0.982–1.005), 8 |
| eco-12 | 0.643 | 0.993 (0.968–1.000), 7 |
| mq-full-11-s0 | 0.937 | 1.002 (0.993–1.015), 7 |

Rows whose interval lies wholly above 1.01: none.

## Dense MQ at 2^31 - 1, eight workers: `z0-w8` ÷ `team-w8`, above 1 is faster

| Row | Z0 at 8 (s) | `z0-w8` ÷ `team-w8` | `off-w8` ÷ `team-w8` (one binary) | `z0-w8` ÷ `off-w8` | peak RSS, `team-w8` ÷ `z0-w8` |
|---|--:|--:|--:|--:|--:|
| mq-full-11-s0 | 0.516 | 1.372 (1.364–1.381), 11 | 1.366 (1.350–1.380), 10 | 1.005 (1.000–1.014), 10 | 1.030 |
| mq-full-12-s0 | 2.637 | 1.475 (1.455–1.487), 11 | 1.460 (1.443–1.476), 11 | 1.002 (0.993–1.020), 11 | 1.097 |
| **dense MQ** | | **1.423** (geometric mean) | | | |

## Kernel rows at 2^31 - 1, above 1 is faster

| Row | Z0 at 1 (s) | `z0` ÷ `team`, 1 worker | Z0 at 8 (s) | `z0-w8` ÷ `team-w8` | `off-w8` ÷ `team-w8` (one binary) | `z0-w8` ÷ `off-w8` | peak RSS at 8, `team-w8` ÷ `z0-w8` |
|---|--:|--:|--:|--:|--:|--:|--:|
| eco-13 | 3.459 | 1.009 (1.006–1.014), 19 | 4.704 | 1.040 (1.032–1.049), 11 | 1.043 (1.040–1.050), 11 | 1.000 (0.986–1.005), 11 | 1.173 |
| katsura-13 | 5.707 | 1.005 (0.997–1.010), 20 | 3.874 | 1.071 (1.062–1.074), 11 | 1.085 (1.070–1.091), 11 | 0.992 (0.977–1.008), 11 | 1.139 |
| gen-chandrasekhar-h-13 | 10.932 | 1.005 (1.001–1.008), 20 | 8.982 | 1.073 (1.062–1.089), 11 | 1.068 (1.054–1.091), 11 | 1.008 (0.995–1.014), 11 | 1.085 |
| mq-full-12-s0 | 6.202 | 1.007 (1.005–1.011), 19 | 2.637 | 1.475 (1.455–1.487), 11 | 1.460 (1.443–1.476), 11 | 1.002 (0.993–1.020), 11 | 1.097 |
| noon-9 | 0.857 | 1.000 (0.990–1.002), 17 | 0.878 | 1.128 (1.121–1.174), 9 | 1.119 (1.114–1.125), 9 | 1.009 (0.999–1.047), 9 | 1.105 |

Kernel rows slower than 1.02x of Z0 with the switch on: none.

Basis digests: equal across arms on every row.

The off arm's ratios rest on at least 7 pairs; the off-arm rule sets no floor.

- off arm: no interval wholly above 1.01: yes
- dense MQ at 1.05x on the 8-worker call, no row below 1.00x: yes
- no kernel row slower than 1.02x at 1 or 8 workers: yes
- every basis digest equal: yes
- no void session: yes
- at least 9 pairs in every adoption ratio (least 9): yes

OFF-ARM RULE: passes
ADOPTION GATE: met
