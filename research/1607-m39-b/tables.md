704 attempts, 2 flagged and left out; jobs a8ff779ddc94; void sessions: none. A cell is median (95%), pairs.

## The off arm (babybear, one worker): `off` ÷ `z0`, above 1 is slower

| Row | Z0 (s) | `off` ÷ `z0` |
|---|--:|--:|
| noon-10 | 6.292 | 1.006 (0.998–1.010), 11 |
| noon-9 | 0.877 | 0.998 (0.991–1.008), 11 |
| gen-chandrasekhar-h-12 | 3.107 | 1.003 (0.996–1.018), 11 |
| katsura-12 | 1.508 | 1.008 (0.994–1.013), 11 |
| eco-12 | 0.981 | 0.997 (0.982–1.002), 10 |
| mq-full-11-s0 | 0.917 | 1.003 (1.000–1.014), 10 |

Rows whose interval lies wholly above 1.01: none.

## m31, one worker: `z0` ÷ `band`, above 1 is faster

| Family | Row | Z0 (s) | `z0` ÷ `band` |
|---|---|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.658 | 1.177 (1.162–1.181), 11 |
| Chandrasekhar-H | gen-chandrasekhar-h-12 | 3.141 | 1.264 (1.251–1.275), 11 |
| **Chandrasekhar-H** | geometric mean | | **1.220** |
| Katsura | katsura-12 | 1.515 | 1.527 (1.512–1.552), 11 |
| Eco | eco-12 | 0.970 | 1.433 (1.424–1.441), 11 |
| Eco | eco-13 | 6.082 | 1.656 (1.648–1.665), 11 |
| **Eco** | geometric mean | | **1.540** |
| dense MQ | mq-full-12-s0 | 6.210 | 0.987 (0.982–0.995), 11 |
| Noon | noon-9 | 0.904 | 0.996 (0.994–1.003), 11 |

Families at 1.10x with no row below 1.00x: Chandrasekhar-H, Katsura, Eco.

## koalabear, one worker: `z0` ÷ `band`, above 1 is faster

| Family | Row | Z0 (s) | `z0` ÷ `band` |
|---|---|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.652 | 1.189 (1.171–1.194), 11 |
| Chandrasekhar-H | gen-chandrasekhar-h-12 | 3.120 | 1.275 (1.258–1.290), 11 |
| **Chandrasekhar-H** | geometric mean | | **1.231** |
| Katsura | katsura-12 | 1.512 | 1.550 (1.540–1.576), 11 |
| Eco | eco-12 | 0.982 | 1.433 (1.426–1.459), 11 |
| Eco | eco-13 | 6.054 | 1.657 (1.648–1.662), 11 |
| **Eco** | geometric mean | | **1.541** |

Families at 1.10x with no row below 1.00x: Chandrasekhar-H, Katsura, Eco.

## Kernel rows at 2^31 - 1, above 1 is faster

| Row | `z0` ÷ `band`, 1 worker | `z0` ÷ `off`, 1 worker | `z0-w8` ÷ `band-w8` | `z0-w8` ÷ `off-w8` | `off-w8` ÷ `band-w8` |
|---|--:|--:|--:|--:|--:|
| eco-13 | 1.656 (1.648–1.665), 11 | – | 0.997 (0.988–1.001), 11 | 0.998 (0.994–1.003), 11 | 0.999 (0.993–1.005), 11 |
| katsura-12 | 1.527 (1.512–1.552), 11 | – | 1.003 (0.991–1.010), 11 | 0.992 (0.979–1.008), 11 | 1.005 (1.002–1.026), 11 |
| gen-chandrasekhar-h-12 | 1.264 (1.251–1.275), 11 | – | 1.011 (0.991–1.020), 11 | 1.000 (0.994–1.014), 11 | 1.005 (0.997–1.014), 11 |
| mq-full-12-s0 | 0.987 (0.982–0.995), 11 | – | 0.992 (0.982–0.997), 11 | 0.999 (0.989–1.018), 11 | 0.980 (0.978–1.004), 11 |
| noon-9 | 0.996 (0.994–1.003), 11 | 1.001 (1.000–1.010), 11 | 1.010 (0.994–1.013), 11 | 1.005 (0.990–1.013), 11 | 1.004 (0.998–1.012), 11 |

Kernel rows slower than 1.02x of Z0 with the band on: none.

## The 64-bit guard (w59), one worker, above 1 is faster

| Row | Z0 (s) | `z0` ÷ `band` | `z0` ÷ `off` | `off` ÷ `band` (one binary) |
|---|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | 0.795 | 1.003 (0.995–1.010), 11 | 1.007 (0.998–1.010), 11 | 0.997 (0.994–1.004), 11 |
| katsura-12 | 2.463 | 1.006 (0.995–1.011), 11 | 1.005 (0.998–1.011), 11 | 0.997 (0.991–1.004), 11 |
| eco-12 | 1.314 | 1.001 (0.998–1.008), 11 | 1.001 (0.999–1.009), 11 | 0.999 (0.990–1.004), 11 |
| noon-9 | 0.919 | 1.007 (1.001–1.015), 11 | 1.010 (1.005–1.014), 11 | 0.995 (0.991–1.002), 11 |

64-bit rows slower than 1.02x of Z0 and of the switch-off arm: none.

Basis digests: equal across arms on every row.

- off arm: no interval wholly above 1.01: yes
- two families at 1.10x on m31: yes
- two families at 1.10x on koalabear: yes
- no kernel row slower than 1.02x at 1 or 8 workers: yes
- no 64-bit row slower than 1.02x: yes
- every basis digest equal: yes
- no void session: yes
- at least 9 pairs in every ratio (least 10): yes

OFF-ARM RULE: passes
ADOPTION GATE: met
