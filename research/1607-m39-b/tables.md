850 attempts, 31 flagged and left out; jobs f13fbf073ecf; void sessions: none.

## The off arm (babybear, one worker): arm ÷ arm, above 1 is slower

| Row | Z0 (s) | `off` ÷ `z0` | `main` ÷ `z0` | `off` ÷ `main` |
|---|--:|--:|--:|--:|
| noon-10 | 6.314 | 1.177 (1.168–1.186), 10 | 1.172 (1.166–1.179), 10 | 0.998 (0.993–1.015), 10 |
| noon-9 | 0.880 | 1.096 (1.088–1.102), 10 | 1.087 (1.084–1.111), 10 | 1.006 (0.987–1.014), 10 |
| gen-chandrasekhar-h-12 | 3.123 | 1.025 (1.003–1.030), 10 | 1.012 (1.003–1.022), 10 | 1.008 (0.999–1.013), 10 |
| katsura-12 | 1.508 | 0.987 (0.983–0.996), 10 | 0.997 (0.991–1.007), 10 | 0.990 (0.982–1.002), 10 |
| eco-12 | 0.979 | 1.015 (1.007–1.020), 10 | 1.010 (1.001–1.016), 10 | 1.004 (1.002–1.011), 10 |
| mq-full-11-s0 | 0.916 | 1.029 (1.010–1.044), 10 | 1.025 (1.011–1.049), 10 | 0.994 (0.978–1.013), 10 |

Rows whose interval lies wholly above 1.01: against Z0 noon-10, noon-9; against `main` none.

## m31, one worker: Z0 ÷ arm (median, 95%, pairs)

| Family | Row | Z0 (s) | `band` | `off` |
|---|---|--:|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.657 | 1.074 (1.055–1.107), 8 | – |
| Chandrasekhar-H | gen-chandrasekhar-h-12 | 3.124 | 1.214 (1.205–1.227), 9 | 0.969 (0.950–0.974), 9 |
| **Chandrasekhar-H** | geometric mean | | **1.142** (passes: least row 1.074) | |
| Katsura | katsura-12 | 1.515 | 1.533 (1.504–1.544), 9 | 1.001 (0.987–1.016), 9 |
| Katsura | katsura-13 | 11.830 | 2.014 (1.995–2.020), 9 | – |
| **Katsura** | geometric mean | | **1.757** (passes: least row 1.533) | |
| Eco | eco-12 | 0.971 | 1.389 (1.378–1.410), 8 | – |
| Eco | eco-13 | 6.099 | 1.630 (1.602–1.637), 9 | 0.989 (0.977–0.997), 9 |
| **Eco** | geometric mean | | **1.505** (passes: least row 1.389) | |
| dense MQ | mq-full-11-s0 | 0.901 | 0.967 (0.957–0.972), 9 | – |
| dense MQ | mq-full-12-s0 | 6.219 | 0.995 (0.987–0.998), 9 | 0.999 (0.992–1.010), 9 |
| **dense MQ** | geometric mean | | **0.981** (does not pass: least row 0.967) | |
| Noon | noon-9 | 0.909 | 0.915 (0.904–0.923), 10 | 0.914 (0.910–0.920), 10 |
| **Noon** | geometric mean | | **0.915** (does not pass: least row 0.915) | |

Families at 1.10x with no row below 1.00x: Chandrasekhar-H, Katsura, Eco.

## koalabear, one worker: Z0 ÷ arm (median, 95%, pairs)

| Family | Row | Z0 (s) | `band` | `off` |
|---|---|--:|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.649 | 1.060 (1.053–1.095), 9 | – |
| Chandrasekhar-H | gen-chandrasekhar-h-12 | 3.118 | 1.229 (1.217–1.242), 9 | – |
| **Chandrasekhar-H** | geometric mean | | **1.141** (passes: least row 1.060) | |
| Katsura | katsura-12 | 1.521 | 1.561 (1.548–1.588), 9 | – |
| Katsura | katsura-13 | 11.716 | 2.027 (2.004–2.051), 9 | – |
| **Katsura** | geometric mean | | **1.779** (passes: least row 1.561) | |
| Eco | eco-12 | 0.984 | 1.416 (1.396–1.436), 9 | – |
| Eco | eco-13 | 6.072 | 1.627 (1.617–1.639), 10 | – |
| **Eco** | geometric mean | | **1.518** (passes: least row 1.416) | |
| dense MQ | mq-full-11-s0 | 0.922 | 0.963 (0.956–0.992), 10 | – |
| dense MQ | mq-full-12-s0 | 6.347 | 1.000 (0.998–1.006), 10 | – |
| **dense MQ** | geometric mean | | **0.981** (does not pass: least row 0.963) | |
| Noon | noon-9 | 0.875 | 0.908 (0.903–0.914), 10 | – |
| **Noon** | geometric mean | | **0.908** (does not pass: least row 0.908) | |

Families at 1.10x with no row below 1.00x: Chandrasekhar-H, Katsura, Eco.

## Kernel rows at 2^31 - 1: Z0 ÷ arm

| Row | `band`, 1 worker | `off`, 1 worker | `band-w8` ÷ `z0-w8` |
|---|--:|--:|--:|
| eco-13 | 1.630 (1.602–1.637), 9 | 0.989 (0.977–0.997), 9 | 0.996 (0.992–0.999), 10 |
| katsura-12 | 1.533 (1.504–1.544), 9 | 1.001 (0.987–1.016), 9 | 1.012 (0.984–1.014), 9 |
| gen-chandrasekhar-h-12 | 1.214 (1.205–1.227), 9 | 0.969 (0.950–0.974), 9 | 0.961 (0.954–0.973), 9 |
| mq-full-12-s0 | 0.995 (0.987–0.998), 9 | 0.999 (0.992–1.010), 9 | 1.009 (0.987–1.015), 9 |
| noon-9 | 0.915 (0.904–0.923), 10 | 0.914 (0.910–0.920), 10 | 0.910 (0.902–0.925), 9 |

Kernel rows slower than 1.02x of Z0: gen-chandrasekhar-h-12 at 8 workers, noon-9 at 1 worker, noon-9 at 8 workers.

## The 64-bit guard (w59), one worker: Z0 ÷ arm

| Row | Z0 (s) | Z0 ÷ `band` |
|---|--:|--:|
| gen-chandrasekhar-h-11 | 0.798 | 0.923 (0.917–0.930), 10 |
| gen-chandrasekhar-h-12 | 3.946 | 0.976 (0.971–0.981), 10 |
| katsura-12 | 2.448 | 0.989 (0.985–0.996), 10 |
| eco-12 | 1.323 | 0.988 (0.979–0.996), 10 |
| eco-13 | 8.617 | 0.980 (0.969–0.984), 10 |
| mq-full-11-s0 | 2.771 | 0.979 (0.975–0.983), 10 |
| mq-full-12-s0 | 19.061 | 0.989 (0.987–0.993), 10 |
| noon-9 | 0.919 | 0.924 (0.918–0.928), 10 |

64-bit rows slower than 1.02x (a miss is re-read from one binary before it counts, #1488): gen-chandrasekhar-h-11, gen-chandrasekhar-h-12, eco-13, mq-full-11-s0, noon-9.

Basis digests: equal across arms on every row.

- off arm against Z0: no interval wholly above 1.01: NO
- off arm against main: no interval wholly above 1.01: yes
- two families at 1.10x on m31: yes
- two families at 1.10x on koalabear: yes
- no kernel row slower than 1.02x at 1 or 8 workers: NO
- no 64-bit row slower than 1.02x: NO
- every basis digest equal: yes
- no void session: yes
- at least 9 pairs a scored cell (least 8): NO

ADOPTION GATE: not met
