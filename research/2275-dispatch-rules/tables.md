# #2275 tables: the dispatch rules

1414 attempts, 1347 complete and unflagged, 38 flagged.

## Ledger

| Job | Label | Attempts | Complete | Stopped at the wall | Other | Flagged | Child wall (h) |
|---|---|--:|--:|--:|--:|--:|--:|
| `1b4d78f903ea` | m45-s-dispatch-guards | 432 | 432 | 0 | 0 | 1 | 0.979 |
| `94a947edacad` | m45-s-dispatch-r1 | 83 | 81 | 1 | 1 | 0 | 0.068 |
| `ca7201738645` | m45-s-dispatch-r1-small | 135 | 135 | 0 | 0 | 14 | 0.001 |
| `440abc3c590b` | m45-s-dispatch-r2 | 270 | 255 | 15 | 0 | 2 | 1.409 |
| `f61dc1c154a5` | m45-s-dispatch-r1-slow | 36 | 29 | 7 | 0 | 0 | 0.411 |
| `cacefb73bc76` | m45-s-dispatch-r2-heldout | 48 | 43 | 5 | 0 | 0 | 0.326 |
| `8dfdec8c9004` | m45-s-dispatch-r1-rest | 381 | 381 | 0 | 0 | 21 | 0.227 |
| `0bda976b9fe4` | m45-s-dispatch-guard-reread | 29 | 29 | 0 | 0 | 0 | 0.284 |

**3.71 h of child wall of the 4.3 h budget**, every attempt counted.

## Guards: `both ÷ off`, one binary

| Row | Workers | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |
|---|--:|--:|--:|--:|--:|--:|
| `babybear/eco-12` | 1 | 3 | 0.6252 | 0.6230 | 0.995 [0.993, 1.014] | 0.999 / 1.001 |
| `babybear/eco-12` | 8 | 3 | 0.3466 | 0.3461 | 0.998 [0.993, 1.015] | 1.018 / 1.041 |
| `babybear/eco-13` | 1 | 3 | 3.43 | 3.44 | 1.003 [0.933, 1.015] | 1.003 / 1.008 |
| `babybear/eco-13` | 8 | 3 | 1.58 | 1.59 | 1.007 [1.005, 1.012] | 0.991 / 1.001 |
| `babybear/eco-14` | 1 | 3 | 24.16 | 24.05 | 0.998 [0.992, 1.002] | 1.001 / 1.001 |
| `babybear/eco-14` | 8 | 3 | 9.43 | 9.41 | 0.999 [0.994, 1.004] | 1.003 / 1.005 |
| `babybear/gen-chandrasekhar-h-11` | 1 | 7 | 0.5397 | 0.5417 | 1.002 [0.989, 1.012] | 1.001 / 2.081 |
| `babybear/gen-chandrasekhar-h-11` | 8 | 3 | 0.2724 | 0.2716 | 0.997 [0.994, 0.999] | 0.974 / 0.993 |
| `babybear/gen-chandrasekhar-h-12` | 1 | 3 | 2.23 | 2.23 | 0.997 [0.990, 1.010] | 0.993 / 1.000 |
| `babybear/gen-chandrasekhar-h-12` | 8 | 3 | 1.07 | 1.07 | 1.001 [0.995, 1.002] | 1.001 / 1.002 |
| `babybear/gen-chandrasekhar-h-13` | 1 | 3 | 10.90 | 10.84 | 0.996 [0.995, 1.002] | 0.999 / 1.000 |
| `babybear/gen-chandrasekhar-h-13` | 8 | 3 | 4.33 | 4.32 | 0.997 [0.996, 1.001] | 1.002 / 1.003 |
| `babybear/gen-chandrasekhar-h-14` | 1 | 8 | 54.59 | 55.04 | 1.009 [1.004, 1.013] | 1.000 / 1.000 |
| `babybear/gen-chandrasekhar-h-14` | 8 | 3 | 19.05 | 18.92 | 0.993 [0.991, 0.998] | 1.004 / 1.007 |
| `babybear/katsura-12` | 1 | 3 | 0.9339 | 0.9350 | 1.003 [0.985, 1.013] | 1.000 / 1.006 |
| `babybear/katsura-12` | 8 | 3 | 0.3618 | 0.3592 | 0.997 [0.993, 1.000] | 1.004 / 1.004 |
| `babybear/katsura-13` | 1 | 3 | 5.54 | 5.53 | 0.997 [0.981, 1.006] | 1.001 / 1.001 |
| `babybear/katsura-13` | 8 | 3 | 1.58 | 1.59 | 1.006 [1.002, 1.015] | 1.004 / 1.004 |
| `babybear/mq-full-11-s0` | 1 | 3 | 0.9062 | 0.9035 | 0.999 [0.990, 1.005] | 1.000 / 1.015 |
| `babybear/mq-full-11-s0` | 8 | 3 | 0.2295 | 0.2285 | 0.992 [0.990, 1.021] | 1.029 / 1.039 |
| `babybear/mq-full-12-s0` | 1 | 3 | 6.23 | 6.29 | 1.010 [1.004, 1.011] | 1.001 / 1.001 |
| `babybear/mq-full-12-s0` | 8 | 3 | 1.22 | 1.24 | 1.009 [1.001, 1.011] | 1.001 / 1.010 |
| `babybear/noon-10` | 1 | 3 | 6.07 | 6.06 | 1.003 [0.994, 1.007] | 1.000 / 1.000 |
| `babybear/noon-10` | 8 | 3 | 3.33 | 3.32 | 0.995 [0.995, 1.005] | 0.999 / 1.009 |
| `babybear/noon-9` | 1 | 3 | 0.8378 | 0.8364 | 0.998 [0.983, 1.006] | 1.000 / 1.001 |
| `babybear/noon-9` | 8 | 3 | 0.5464 | 0.5406 | 0.989 [0.987, 1.004] | 0.996 / 1.018 |
| `w59/eco-12` | 1 | 3 | 1.25 | 1.25 | 1.002 [0.988, 1.006] | 1.006 / 1.013 |
| `w59/eco-12` | 8 | 3 | 0.4546 | 0.4579 | 1.005 [1.005, 1.007] | 0.993 / 1.009 |
| `w59/eco-13` | 1 | 3 | 8.41 | 8.40 | 1.001 [0.994, 1.007] | 0.999 / 0.999 |
| `w59/eco-13` | 8 | 3 | 2.59 | 2.60 | 1.002 [1.000, 1.004] | 1.004 / 1.037 |
| `w59/gen-chandrasekhar-h-11` | 1 | 3 | 0.7821 | 0.7840 | 0.998 [0.993, 1.002] | 0.999 / 1.000 |
| `w59/gen-chandrasekhar-h-11` | 8 | 3 | 0.2876 | 0.2890 | 1.002 [1.000, 1.005] | 1.002 / 1.004 |
| `w59/gen-chandrasekhar-h-12` | 1 | 3 | 3.68 | 3.68 | 1.000 [0.995, 1.004] | 1.004 / 1.006 |
| `w59/gen-chandrasekhar-h-12` | 8 | 3 | 1.12 | 1.12 | 1.002 [0.997, 1.004] | 1.019 / 1.029 |
| `w59/gen-chandrasekhar-h-13` | 1 | 3 | 19.50 | 19.63 | 1.006 [1.006, 1.009] | 1.000 / 1.000 |
| `w59/gen-chandrasekhar-h-13` | 8 | 3 | 4.98 | 4.99 | 1.001 [0.996, 1.003] | 1.002 / 1.012 |
| `w59/katsura-12` | 1 | 3 | 2.40 | 2.40 | 0.998 [0.995, 1.006] | 1.000 / 1.000 |
| `w59/katsura-12` | 8 | 3 | 0.5341 | 0.5347 | 1.001 [1.000, 1.003] | 0.984 / 1.007 |
| `w59/katsura-13` | 1 | 3 | 18.52 | 18.60 | 1.003 [1.001, 1.005] | 1.000 / 1.002 |
| `w59/katsura-13` | 8 | 3 | 3.12 | 3.13 | 1.003 [1.000, 1.003] | 1.001 / 1.020 |
| `w59/mq-full-11-s0` | 1 | 3 | 2.77 | 2.77 | 0.997 [0.994, 1.010] | 0.999 / 1.000 |
| `w59/mq-full-11-s0` | 8 | 3 | 0.4568 | 0.4571 | 1.001 [0.999, 1.001] | 1.006 / 1.014 |
| `w59/mq-full-12-s0` | 1 | 3 | 18.90 | 18.88 | 0.998 [0.976, 1.003] | 1.001 / 1.001 |
| `w59/mq-full-12-s0` | 8 | 3 | 2.80 | 2.80 | 1.002 [1.001, 1.003] | 1.003 / 1.039 |
| `w59/noon-10` | 1 | 3 | 6.25 | 6.27 | 1.005 [1.001, 1.030] | 1.002 / 1.002 |
| `w59/noon-10` | 8 | 3 | 3.48 | 3.46 | 0.995 [0.990, 0.999] | 1.001 / 1.001 |
| `w59/noon-9` | 1 | 3 | 0.8787 | 0.8766 | 1.001 [0.989, 1.002] | 1.001 / 1.002 |
| `w59/noon-9` | 8 | 3 | 0.5603 | 0.5542 | 0.989 [0.986, 0.997] | 1.012 / 1.012 |

48 cells, worst `babybear/mq-full-12-s0` at 1: 1.010. Over 1.02: none. Median peak over 1.1: none.

## Guards: `both ÷ z0`

| Row | Workers | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |
|---|--:|--:|--:|--:|--:|--:|
| `babybear/eco-12` | 1 | 3 | 0.6284 | 0.6230 | 0.991 [0.988, 1.005] | 1.010 / 1.010 |
| `babybear/eco-12` | 8 | 3 | 0.3480 | 0.3461 | 0.990 [0.989, 1.002] | 1.018 / 1.020 |
| `babybear/eco-13` | 1 | 3 | 3.42 | 3.44 | 1.007 [1.005, 1.012] | 0.993 / 0.998 |
| `babybear/eco-13` | 8 | 3 | 1.60 | 1.59 | 0.992 [0.987, 1.000] | 0.995 / 0.997 |
| `babybear/eco-14` | 1 | 3 | 23.91 | 24.05 | 1.006 [1.005, 1.010] | 1.002 / 1.003 |
| `babybear/eco-14` | 8 | 3 | 9.51 | 9.41 | 0.989 [0.987, 0.996] | 1.001 / 1.006 |
| `babybear/gen-chandrasekhar-h-11` | 1 | 7 | 0.5401 | 0.5417 | 1.003 [0.996, 1.008] | 0.991 / 2.030 |
| `babybear/gen-chandrasekhar-h-11` | 8 | 3 | 0.2725 | 0.2716 | 0.996 [0.993, 1.002] | 1.024 / 1.042 |
| `babybear/gen-chandrasekhar-h-12` | 1 | 3 | 2.23 | 2.23 | 0.999 [0.999, 1.002] | 0.999 / 1.001 |
| `babybear/gen-chandrasekhar-h-12` | 8 | 3 | 1.07 | 1.07 | 1.000 [1.000, 1.004] | 1.001 / 1.001 |
| `babybear/gen-chandrasekhar-h-13` | 1 | 3 | 10.81 | 10.84 | 1.008 [1.002, 1.012] | 1.001 / 1.001 |
| `babybear/gen-chandrasekhar-h-13` | 8 | 3 | 4.32 | 4.32 | 0.999 [0.999, 1.005] | 0.999 / 1.000 |
| `babybear/gen-chandrasekhar-h-14` | 1 | 7 | 54.19 | 55.07 | 1.015 [1.013, 1.020] | 1.000 / 1.000 |
| `babybear/gen-chandrasekhar-h-14` | 8 | 3 | 18.97 | 18.92 | 0.997 [0.995, 1.008] | 1.003 / 1.006 |
| `babybear/katsura-12` | 1 | 3 | 0.9330 | 0.9350 | 1.002 [1.002, 1.011] | 0.981 / 0.987 |
| `babybear/katsura-12` | 8 | 3 | 0.3548 | 0.3592 | 1.012 [1.009, 1.023] | 1.007 / 1.010 |
| `babybear/katsura-13` | 1 | 3 | 5.54 | 5.53 | 0.999 [0.988, 1.005] | 0.998 / 1.000 |
| `babybear/katsura-13` | 8 | 3 | 1.58 | 1.59 | 1.005 [0.992, 1.013] | 1.002 / 1.002 |
| `babybear/mq-full-11-s0` | 1 | 3 | 0.8989 | 0.9035 | 1.003 [1.002, 1.013] | 1.007 / 1.008 |
| `babybear/mq-full-11-s0` | 8 | 3 | 0.2277 | 0.2285 | 1.003 [0.999, 1.008] | 0.993 / 0.997 |
| `babybear/mq-full-12-s0` | 1 | 3 | 6.20 | 6.29 | 1.014 [1.004, 1.017] | 1.000 / 1.002 |
| `babybear/mq-full-12-s0` | 8 | 3 | 1.22 | 1.24 | 1.009 [1.000, 1.019] | 1.005 / 1.010 |
| `babybear/noon-10` | 1 | 3 | 6.04 | 6.06 | 1.004 [0.992, 1.017] | 0.999 / 0.999 |
| `babybear/noon-10` | 8 | 3 | 3.32 | 3.32 | 0.999 [0.995, 1.013] | 1.006 / 1.012 |
| `babybear/noon-9` | 1 | 3 | 0.8398 | 0.8364 | 0.996 [0.991, 1.002] | 1.000 / 1.000 |
| `babybear/noon-9` | 8 | 3 | 0.5390 | 0.5406 | 1.004 [1.000, 1.004] | 1.006 / 1.022 |
| `w59/eco-12` | 1 | 3 | 1.25 | 1.25 | 1.006 [0.996, 1.013] | 0.999 / 1.008 |
| `w59/eco-12` | 8 | 3 | 0.4567 | 0.4579 | 1.004 [0.998, 1.006] | 0.989 / 1.017 |
| `w59/eco-13` | 1 | 3 | 8.38 | 8.40 | 1.002 [0.998, 1.005] | 0.995 / 0.996 |
| `w59/eco-13` | 8 | 3 | 2.60 | 2.60 | 1.000 [1.000, 1.001] | 1.004 / 1.050 |
| `w59/gen-chandrasekhar-h-11` | 1 | 3 | 0.7815 | 0.7840 | 0.995 [0.990, 1.004] | 0.999 / 1.000 |
| `w59/gen-chandrasekhar-h-11` | 8 | 3 | 0.2900 | 0.2890 | 0.997 [0.997, 0.998] | 0.981 / 1.001 |
| `w59/gen-chandrasekhar-h-12` | 1 | 3 | 3.68 | 3.68 | 1.001 [0.988, 1.005] | 1.004 / 1.004 |
| `w59/gen-chandrasekhar-h-12` | 8 | 3 | 1.12 | 1.12 | 1.001 [1.001, 1.003] | 0.996 / 1.029 |
| `w59/gen-chandrasekhar-h-13` | 1 | 3 | 19.58 | 19.63 | 1.005 [1.002, 1.007] | 1.000 / 1.000 |
| `w59/gen-chandrasekhar-h-13` | 8 | 3 | 4.98 | 4.99 | 1.003 [0.999, 1.006] | 1.001 / 1.005 |
| `w59/katsura-12` | 1 | 3 | 2.40 | 2.40 | 0.997 [0.996, 1.002] | 1.000 / 1.000 |
| `w59/katsura-12` | 8 | 3 | 0.5341 | 0.5347 | 1.000 [0.998, 1.006] | 0.998 / 1.001 |
| `w59/katsura-13` | 1 | 3 | 18.56 | 18.60 | 1.002 [0.994, 1.004] | 1.000 / 1.000 |
| `w59/katsura-13` | 8 | 3 | 3.12 | 3.13 | 1.001 [1.001, 1.003] | 0.996 / 1.003 |
| `w59/mq-full-11-s0` | 1 | 3 | 2.76 | 2.77 | 1.003 [0.996, 1.013] | 1.000 / 1.000 |
| `w59/mq-full-11-s0` | 8 | 3 | 0.4566 | 0.4571 | 1.001 [1.000, 1.002] | 1.004 / 1.012 |
| `w59/mq-full-12-s0` | 1 | 3 | 18.79 | 18.88 | 1.005 [0.999, 1.008] | 1.000 / 1.001 |
| `w59/mq-full-12-s0` | 8 | 3 | 2.80 | 2.80 | 1.002 [1.001, 1.002] | 1.004 / 1.038 |
| `w59/noon-10` | 1 | 3 | 6.22 | 6.27 | 1.009 [1.006, 1.027] | 1.001 / 1.001 |
| `w59/noon-10` | 8 | 3 | 3.48 | 3.46 | 0.997 [0.994, 1.006] | 1.006 / 1.007 |
| `w59/noon-9` | 1 | 3 | 0.8757 | 0.8766 | 0.997 [0.983, 1.005] | 1.002 / 1.002 |
| `w59/noon-9` | 8 | 3 | 0.5566 | 0.5542 | 0.993 [0.980, 1.000] | 1.009 / 1.011 |

48 cells, worst `babybear/gen-chandrasekhar-h-14` at 1: 1.015. Over 1.02: none. Median peak over 1.1: none.

## Guards: `off ÷ z0`: the S tree itself, no rule

| Row | Workers | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |
|---|--:|--:|--:|--:|--:|--:|
| `babybear/eco-12` | 1 | 3 | 0.6284 | 0.6252 | 0.993 [0.991, 0.998] | 1.011 / 1.024 |
| `babybear/eco-12` | 8 | 3 | 0.3480 | 0.3466 | 0.992 [0.988, 0.996] | 1.000 / 1.006 |
| `babybear/eco-13` | 1 | 3 | 3.42 | 3.43 | 1.002 [0.997, 1.080] | 0.990 / 0.990 |
| `babybear/eco-13` | 8 | 3 | 1.60 | 1.58 | 0.985 [0.983, 0.989] | 1.003 / 1.004 |
| `babybear/eco-14` | 1 | 3 | 23.91 | 24.16 | 1.012 [1.003, 1.013] | 1.001 / 1.003 |
| `babybear/eco-14` | 8 | 3 | 9.51 | 9.43 | 0.992 [0.988, 0.995] | 0.998 / 1.004 |
| `babybear/gen-chandrasekhar-h-11` | 1 | 8 | 0.5404 | 0.5390 | 1.001 [0.985, 1.007] | 0.982 / 1.002 |
| `babybear/gen-chandrasekhar-h-11` | 8 | 3 | 0.2725 | 0.2724 | 0.999 [0.999, 1.003] | 1.052 / 1.058 |
| `babybear/gen-chandrasekhar-h-12` | 1 | 3 | 2.23 | 2.23 | 1.002 [0.989, 1.013] | 1.004 / 1.005 |
| `babybear/gen-chandrasekhar-h-12` | 8 | 3 | 1.07 | 1.07 | 1.002 [0.999, 1.005] | 0.999 / 1.017 |
| `babybear/gen-chandrasekhar-h-13` | 1 | 3 | 10.81 | 10.90 | 1.012 [1.000, 1.017] | 1.001 / 1.001 |
| `babybear/gen-chandrasekhar-h-13` | 8 | 3 | 4.32 | 4.33 | 1.003 [1.003, 1.004] | 0.998 / 1.008 |
| `babybear/gen-chandrasekhar-h-14` | 1 | 7 | 54.19 | 54.69 | 1.007 [1.003, 1.010] | 1.000 / 1.001 |
| `babybear/gen-chandrasekhar-h-14` | 8 | 3 | 18.97 | 19.05 | 1.006 [1.002, 1.010] | 1.002 / 1.002 |
| `babybear/katsura-12` | 1 | 3 | 0.9330 | 0.9339 | 0.998 [0.989, 1.027] | 0.981 / 0.982 |
| `babybear/katsura-12` | 8 | 3 | 0.3548 | 0.3618 | 1.020 [1.012, 1.023] | 1.003 / 1.006 |
| `babybear/katsura-13` | 1 | 3 | 5.54 | 5.54 | 1.001 [1.000, 1.007] | 0.998 / 0.999 |
| `babybear/katsura-13` | 8 | 3 | 1.58 | 1.58 | 0.998 [0.991, 0.999] | 0.997 / 1.007 |
| `babybear/mq-full-11-s0` | 1 | 3 | 0.8989 | 0.9062 | 1.012 [0.998, 1.014] | 0.999 / 1.007 |
| `babybear/mq-full-11-s0` | 8 | 3 | 0.2277 | 0.2295 | 1.007 [0.988, 1.014] | 0.965 / 0.986 |
| `babybear/mq-full-12-s0` | 1 | 3 | 6.20 | 6.23 | 1.004 [0.999, 1.008] | 1.000 / 1.001 |
| `babybear/mq-full-12-s0` | 8 | 3 | 1.22 | 1.22 | 1.000 [0.999, 1.008] | 1.000 / 1.004 |
| `babybear/noon-10` | 1 | 3 | 6.04 | 6.07 | 1.001 [0.998, 1.010] | 0.999 / 0.999 |
| `babybear/noon-10` | 8 | 3 | 3.32 | 3.33 | 1.004 [1.000, 1.007] | 1.004 / 1.013 |
| `babybear/noon-9` | 1 | 3 | 0.8398 | 0.8378 | 0.998 [0.996, 1.008] | 0.999 / 1.002 |
| `babybear/noon-9` | 8 | 3 | 0.5390 | 0.5464 | 1.011 [1.000, 1.017] | 1.010 / 1.019 |
| `w59/eco-12` | 1 | 3 | 1.25 | 1.25 | 1.008 [1.000, 1.011] | 0.993 / 0.996 |
| `w59/eco-12` | 8 | 3 | 0.4567 | 0.4546 | 0.997 [0.993, 1.001] | 1.023 / 1.028 |
| `w59/eco-13` | 1 | 3 | 8.38 | 8.41 | 1.001 [0.998, 1.004] | 0.996 / 0.997 |
| `w59/eco-13` | 8 | 3 | 2.60 | 2.59 | 0.999 [0.996, 1.001] | 1.011 / 1.012 |
| `w59/gen-chandrasekhar-h-11` | 1 | 3 | 0.7815 | 0.7821 | 1.002 [0.987, 1.007] | 1.000 / 1.000 |
| `w59/gen-chandrasekhar-h-11` | 8 | 3 | 0.2900 | 0.2876 | 0.996 [0.992, 0.996] | 0.986 / 0.999 |
| `w59/gen-chandrasekhar-h-12` | 1 | 3 | 3.68 | 3.68 | 1.001 [0.994, 1.001] | 1.000 / 1.001 |
| `w59/gen-chandrasekhar-h-12` | 8 | 3 | 1.12 | 1.12 | 0.999 [0.997, 1.005] | 0.997 / 1.000 |
| `w59/gen-chandrasekhar-h-13` | 1 | 3 | 19.58 | 19.50 | 0.996 [0.996, 1.001] | 1.000 / 1.001 |
| `w59/gen-chandrasekhar-h-13` | 8 | 3 | 4.98 | 4.98 | 1.000 [0.998, 1.010] | 0.999 / 1.003 |
| `w59/katsura-12` | 1 | 3 | 2.40 | 2.40 | 1.002 [0.991, 1.004] | 1.000 / 1.006 |
| `w59/katsura-12` | 8 | 3 | 0.5341 | 0.5341 | 1.000 [0.997, 1.003] | 1.015 / 1.015 |
| `w59/katsura-13` | 1 | 3 | 18.56 | 18.52 | 0.999 [0.993, 0.999] | 0.999 / 1.000 |
| `w59/katsura-13` | 8 | 3 | 3.12 | 3.12 | 1.001 [0.998, 1.001] | 1.000 / 1.002 |
| `w59/mq-full-11-s0` | 1 | 3 | 2.76 | 2.77 | 1.003 [1.002, 1.005] | 1.001 / 1.593 |
| `w59/mq-full-11-s0` | 8 | 3 | 0.4566 | 0.4568 | 1.001 [0.999, 1.002] | 0.990 / 1.017 |
| `w59/mq-full-12-s0` | 1 | 3 | 18.79 | 18.90 | 1.005 [1.001, 1.030] | 0.999 / 1.000 |
| `w59/mq-full-12-s0` | 8 | 3 | 2.80 | 2.80 | 1.000 [0.999, 1.000] | 1.000 / 1.001 |
| `w59/noon-10` | 1 | 3 | 6.22 | 6.25 | 1.004 [0.997, 1.004] | 0.999 / 1.000 |
| `w59/noon-10` | 8 | 3 | 3.48 | 3.48 | 1.007 [0.999, 1.007] | 1.006 / 1.007 |
| `w59/noon-9` | 1 | 3 | 0.8757 | 0.8787 | 1.003 [0.981, 1.009] | 1.001 / 1.001 |
| `w59/noon-9` | 8 | 3 | 0.5566 | 0.5603 | 1.003 [0.990, 1.007] | 0.997 / 0.999 |

48 cells, worst `babybear/katsura-12` at 8: 1.020. Over 1.02: none. Median peak over 1.1: none.

## R1 `bilinear_conventional`: the rule beside every forced route

| Row | Workers | Fires | `f4` (s) | `off`, no rule (s) | Rule (s) | Faster forced | Regret [95%] | Pairs | `off ÷ rule` |
|---|--:|---|--:|--:|--:|---|--:|--:|--:|
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | yes | 0.0072 | 0.0539 | 0.0072 | `f4` | 1.009 [1.007, 1.010] | 4 | 7.458 |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | yes | 0.0074 | 0.0413 | 0.0074 | `f4` | 1.004 [0.989, 1.006] | 4 | 5.556 |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 32 | yes | 0.0074 | 0.0682 | 0.0074 | `f4` | 0.997 [0.994, 1.017] | 3 | 9.165 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | yes | 0.0201 | 0.2355 | 0.0201 | `f4` | 0.997 [0.997, 1.017] | 4 | 11.681 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | yes | 0.0182 | 0.1565 | 0.0182 | `f4` | 1.001 [0.998, 1.004] | 4 | 8.603 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 32 | yes | 0.0190 | 0.2159 | 0.0192 | `f4` | 1.008 [0.999, 1.017] | 4 | 11.270 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | yes | 0.0202 | 0.2082 | 0.0201 | `f4` | 1.000 [0.994, 1.002] | 4 | 10.339 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | yes | 0.0196 | 0.1344 | 0.0198 | `f4` | 1.004 [1.001, 1.007] | 4 | 6.799 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 32 | yes | 0.0208 | 0.1931 | 0.0206 | `f4` | 0.986 [0.955, 1.024] | 4 | 9.353 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | yes | 0.0897 | 1.46 | 0.0892 | `f4` | 1.001 [0.993, 1.001] | 3 | 16.422 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | yes | 0.0612 | 0.6786 | 0.0611 | `f4` | 0.997 [0.990, 1.005] | 3 | 11.086 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 32 | yes | 0.0675 | 0.7053 | 0.0674 | `f4` | 0.997 [0.979, 1.026] | 4 | 10.472 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | yes | 0.0581 | 0.6433 | 0.0584 | `f4` | 1.002 [1.000, 1.023] | 4 | 11.012 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | yes | 0.0348 | 0.3677 | 0.0350 | `f4` | 1.004 [0.995, 1.012] | 4 | 10.535 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 32 | yes | 0.0355 | 0.4161 | 0.0350 | `f4` | 0.984 [0.964, 1.004] | 2 | 11.933 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | yes | 11.72 | stopped at 120 s (1 of 1) | 11.65 | `f4` | 0.998 [0.991, 1.005] | 5 | over 10 (`off` stopped) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | yes | 2.49 | stopped at 120 s (1 of 1) | 2.48 | `f4` | 0.998 [0.997, 0.999] | 5 | over 48 (`off` stopped) |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 32 | yes | 1.38 | stopped at 120 s (1 of 1) | 1.37 | `f4` | 0.996 [0.987, 1.010] | 4 | over 87 (`off` stopped) |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | yes | 0.1118 | 1.16 | 0.1079 | `f4` | 0.975 [0.970, 0.980] | 2 | 10.762 |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | yes | 0.0596 | 0.5338 | 0.0589 | `f4` | 0.980 [0.978, 0.998] | 3 | 9.066 |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 32 | yes | 0.0557 | 0.5501 | 0.0565 | `f4` | 1.014 [1.000, 1.027] | 2 | 9.731 |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | yes | 1.14 | stopped at 120 s (1 of 1) | 1.14 | `f4` | 1.000 [0.977, 1.003] | 4 | over 105 (`off` stopped) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | yes | 0.5789 | stopped at 120 s (1 of 1) | 0.5775 | `f4` | 0.998 [0.996, 1.007] | 4 | over 208 (`off` stopped) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 32 | yes | 0.5137 | stopped at 120 s (1 of 1) | 0.5132 | `f4` | 0.999 [0.990, 1.006] | 4 | over 234 (`off` stopped) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | yes | 0.2095 | 17.01 | 0.2084 | `f4` | 0.994 [0.992, 1.005] | 3 | 81.443 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | yes | 0.1207 | 6.18 | 0.1205 | `f4` | 0.998 [0.980, 1.010] | 3 | 51.298 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 32 | yes | 0.1207 | 4.88 | 0.1192 | `f4` | 0.987 [0.971, 0.992] | 3 | 40.990 |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | yes | 24.62 | 112.91 | 24.57 | `f4` | 0.998 [0.988, 1.001] | 4 | 4.588 |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | yes | 8.26 | 71.23 | 8.28 | `f4` | 1.003 [0.998, 1.005] | 4 | 8.622 |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 32 | yes | 6.38 | 45.97 | 6.37 | `f4` | 0.995 [0.990, 1.010] | 4 | 7.213 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | yes | 0.0614 | 0.6769 | 0.0619 | `f4` | 1.008 [0.986, 1.017] | 3 | 10.902 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | yes | 0.0354 | 0.3889 | 0.0355 | `f4` | 1.002 [0.991, 1.025] | 4 | 11.009 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 32 | yes | 0.0350 | 0.4291 | 0.0358 | `f4` | 1.022 [0.960, 1.054] | 4 | 12.004 |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | yes | 0.1615 | 35.67 | 0.1626 | `f4` | 1.007 [0.990, 1.010] | 4 | 220.216 |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | yes | 0.1122 | 15.96 | 0.1115 | `f4` | 0.993 [0.991, 0.998] | 4 | 143.026 |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 32 | yes | 0.1163 | 12.20 | 0.1164 | `f4` | 1.000 [0.977, 1.006] | 3 | 104.789 |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | yes | 2.28 | stopped at 120 s (1 of 1) | 2.28 | `f4` | 0.998 [0.962, 1.003] | 4 | over 53 (`off` stopped) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | yes | 1.38 | 114.87 | 1.37 | `f4` | 0.988 [0.985, 1.003] | 3 | 83.970 |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 32 | yes | 1.28 | 100.19 | 1.29 | `f4` | 1.001 [0.992, 1.010] | 4 | 77.721 |
| `p31/gen-phosphorylation-7` | 1 | no | 0.0079 | 0.0059 | 0.0058 | `off` | 0.995 [0.978, 1.008] | 15 | 1.005 |
| `p31/gen-phosphorylation-7` | 8 | no | 0.0085 | 0.0080 | 0.0080 | `off` | 0.993 [0.988, 0.998] | 15 | 1.008 |
| `p31/gen-phosphorylation-7` | 32 | no | 0.0084 | 0.0156 | 0.0151 | `f4` | 1.807 [1.668, 1.906] | 9 | 1.023 |

Fires on 39 cells; regret within 1.1 on 39; a gain of 1.05 or more over `off` on 39; unread (no forced route finished) 0. On the cells it does not fire on, the worst rule ÷ faster forced route is 1.807.

## R2 `sparse_bilinear_conventional`: the rule beside every forced route

| Row | Workers | Fires | `f4` (s) | `off`, no rule (s) | Rule (s) | Faster forced | Regret [95%] | Pairs | `off ÷ rule` |
|---|--:|---|--:|--:|--:|---|--:|--:|--:|
| `babybear/bilinear-6x8-s6-m17-d150` | 1 | no | 8.98 | 4.00 | 4.17 | `off` | 1.044 [1.044, 1.044] | 1 | 0.958 |
| `babybear/bilinear-6x8-s6-m17-d150` | 8 | no | 2.29 | 2.39 | 2.44 | `f4` | 1.065 [1.065, 1.065] | 1 | 0.980 |
| `babybear/bilinear-6x8-s6-m19-d150` | 1 | no | 2.78 | 0.9812 | 0.9833 | `off` | 1.002 [1.002, 1.002] | 1 | 0.998 |
| `babybear/bilinear-6x8-s6-m19-d150` | 8 | no | 0.7517 | 0.6531 | 0.6592 | `off` | 1.009 [1.009, 1.009] | 1 | 0.991 |
| `babybear/bilinear-6x8-s6-m21-d150` | 1 | yes | 0.5402 | 0.5453 | 0.5451 | `f4` | 1.001 [0.998, 1.011] | 3 | 1.008 |
| `babybear/bilinear-6x8-s6-m21-d150` | 8 | yes | 0.2056 | 0.3744 | 0.2045 | `f4` | 0.993 [0.990, 0.996] | 3 | 1.834 |
| `babybear/bilinear-7x7-s3-m17-d150` | 1 | yes | 6.73 | 27.22 | 6.72 | `f4` | 1.000 [0.993, 1.003] | 3 | 4.050 |
| `babybear/bilinear-7x7-s3-m17-d150` | 8 | yes | 1.92 | 17.91 | 1.92 | `f4` | 0.996 [0.978, 0.999] | 3 | 9.332 |
| `babybear/bilinear-7x7-s3-m17-d50` | 1 | yes | 6.47 | 3.09 | 6.52 | `off` | 2.100 [2.085, 2.121] | 3 | 0.476 |
| `babybear/bilinear-7x7-s3-m17-d50` | 8 | yes | 1.09 | 2.29 | 1.09 | `f4` | 1.000 [0.997, 1.002] | 3 | 2.104 |
| `babybear/bilinear-7x7-s3-m21-d150` | 1 | yes | 0.3290 | 74.61 | 0.3230 | `f4` | 0.989 [0.975, 1.003] | 2 | 230.976 |
| `babybear/bilinear-7x7-s3-m21-d150` | 8 | yes | 0.1419 | 47.66 | 0.1421 | `f4` | 1.001 [0.996, 1.006] | 3 | 336.647 |
| `babybear/bilinear-7x7-s3-m21-d50` | 1 | yes | 0.3188 | 0.6131 | 0.3123 | `f4` | 0.985 [0.971, 0.992] | 3 | 1.972 |
| `babybear/bilinear-7x7-s3-m21-d50` | 8 | yes | 0.0811 | 0.4616 | 0.0817 | `f4` | 1.008 [0.998, 1.008] | 3 | 5.648 |
| `babybear/bilinear-7x7-s3-m28-d150` | 1 | yes | 0.0416 | 10.47 | 0.0414 | `f4` | 0.995 [0.993, 0.997] | 2 | 253.388 |
| `babybear/bilinear-7x7-s3-m28-d150` | 8 | yes | 0.0304 | 5.81 | 0.0308 | `f4` | 1.018 [0.988, 1.024] | 3 | 188.878 |
| `babybear/bilinear-7x7-s3-m28-d50` | 1 | yes | 0.0206 | 0.1186 | 0.0205 | `f4` | 0.999 [0.998, 0.999] | 3 | 5.777 |
| `babybear/bilinear-7x7-s3-m28-d50` | 8 | yes | 0.0133 | 0.1049 | 0.0135 | `f4` | 1.015 [0.979, 1.018] | 3 | 7.776 |
| `babybear/bilinear-7x7-s4-m17-d100` | 1 | yes | 6.80 | 31.19 | 6.80 | `f4` | 1.001 [0.994, 1.003] | 3 | 4.586 |
| `babybear/bilinear-7x7-s4-m17-d100` | 8 | yes | 1.82 | 18.57 | 1.83 | `f4` | 1.007 [0.998, 1.013] | 3 | 10.109 |
| `babybear/bilinear-7x7-s4-m19-d100` | 1 | yes | 2.92 | 37.81 | 2.91 | `f4` | 0.995 [0.991, 1.001] | 3 | 13.003 |
| `babybear/bilinear-7x7-s4-m19-d100` | 8 | yes | 0.7408 | 23.06 | 0.7427 | `f4` | 0.999 [0.991, 1.008] | 3 | 31.045 |
| `babybear/bilinear-7x7-s4-m21-d100` | 1 | yes | 0.3607 | 9.45 | 0.3635 | `f4` | 1.005 [0.999, 1.008] | 3 | 26.167 |
| `babybear/bilinear-7x7-s4-m21-d100` | 8 | yes | 0.1499 | 6.04 | 0.1502 | `f4` | 1.000 [0.993, 1.004] | 3 | 40.294 |
| `babybear/bilinear-7x7-s5-m17-d100` | 1 | yes | 6.81 | 101.69 | 6.79 | `f4` | 0.996 [0.994, 1.018] | 3 | 14.953 |
| `babybear/bilinear-7x7-s5-m17-d100` | 8 | yes | 1.86 | 82.30 | 1.87 | `f4` | 1.008 [1.002, 1.008] | 3 | 43.910 |
| `babybear/bilinear-7x7-s5-m19-d100` | 1 | yes | 5.37 | stopped at 120 s (3 of 3) | 5.37 | `f4` | 1.000 [0.999, 1.004] | 3 | over 22 (`off` stopped) |
| `babybear/bilinear-7x7-s5-m19-d100` | 8 | yes | 1.03 | stopped at 120 s (3 of 3) | 1.03 | `f4` | 1.002 [0.998, 1.002] | 3 | over 116 (`off` stopped) |
| `babybear/bilinear-7x7-s5-m21-d100` | 1 | yes | 0.9078 | 106.71 | 0.9060 | `f4` | 0.995 [0.994, 1.019] | 3 | 117.625 |
| `babybear/bilinear-7x7-s5-m21-d100` | 8 | yes | 0.2096 | 85.76 | 0.2081 | `f4` | 0.997 [0.993, 0.999] | 3 | 412.038 |
| `babybear/bilinear-7x7-s6-m18-d150` | 1 | no | 9.79 | 3.74 | 3.73 | `off` | 0.998 [0.998, 0.998] | 1 | 1.002 |
| `babybear/bilinear-7x7-s6-m18-d150` | 8 | no | 2.19 | 2.35 | 2.36 | `f4` | 1.080 [1.080, 1.080] | 1 | 0.993 |
| `babybear/bilinear-7x7-s6-m18-d250` | 1 | no | 9.56 | 2.08 | 2.03 | `off` | 0.973 [0.973, 0.973] | 1 | 1.027 |
| `babybear/bilinear-7x7-s6-m18-d250` | 8 | no | 2.15 | 1.32 | 1.33 | `off` | 1.010 [1.010, 1.010] | 1 | 0.990 |
| `babybear/bilinear-7x7-s6-m20-d150` | 1 | no | 0.5830 | 14.51 | 14.55 | `f4` | 24.965 [24.965, 24.965] | 1 | 0.997 |
| `babybear/bilinear-7x7-s6-m20-d150` | 8 | no | 0.2764 | 9.19 | 9.21 | `f4` | 33.331 [33.331, 33.331] | 1 | 0.998 |
| `babybear/bilinear-7x7-s6-m20-d250` | 1 | no | 1.25 | 0.5753 | 0.5788 | `off` | 1.006 [1.006, 1.006] | 1 | 0.994 |
| `babybear/bilinear-7x7-s6-m20-d250` | 8 | no | 0.3357 | 0.3964 | 0.4009 | `f4` | 1.194 [1.194, 1.194] | 1 | 0.989 |
| `babybear/bilinear-8x8-s4-m22-d100` | 1 | yes | 51.75 | stopped at 120 s (3 of 3) | 51.89 | `f4` | 1.003 [1.001, 1.008] | 3 | over 2 (`off` stopped) |
| `babybear/bilinear-8x8-s4-m22-d100` | 8 | yes | 9.43 | 97.17 | 9.42 | `f4` | 0.999 [0.996, 1.004] | 3 | 10.316 |
| `babybear/bilinear-8x8-s4-m24-d100` | 1 | yes | 10.58 | stopped at 120 s (3 of 3) | 10.60 | `f4` | 1.001 [1.000, 1.010] | 3 | over 11 (`off` stopped) |
| `babybear/bilinear-8x8-s4-m24-d100` | 8 | yes | 2.40 | stopped at 120 s (3 of 3) | 2.40 | `f4` | 1.004 [0.989, 1.008] | 3 | over 50 (`off` stopped) |
| `babybear/bilinear-8x8-s6-m20-d150` | 1 | no | stopped at 120 s (1 of 1) | stopped at 120 s (1 of 1) | stopped at 120 s (1 of 1) | neither finished | unread | 0 | - |
| `babybear/bilinear-8x8-s6-m20-d150` | 8 | no | 64.02 | stopped at 120 s (1 of 1) | stopped at 120 s (1 of 1) | `f4` | unbounded: the signature route stopped | 0 | - |
| `babybear/bilinear-8x8-s6-m23-d150` | 1 | no | 17.67 | 105.89 | 106.24 | `f4` | 6.013 [6.013, 6.013] | 1 | 0.997 |
| `babybear/bilinear-8x8-s6-m23-d150` | 8 | no | 3.77 | 57.99 | 58.01 | `f4` | 15.382 [15.382, 15.382] | 1 | 1.000 |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 1 | no | 0.0072 | 0.0539 | 0.0529 | `f4` | 7.368 [7.368, 7.368] | 1 | 1.020 |
| `gf31/minrank-ks-m6-n6-k4-r3-s1` | 8 | no | 0.0074 | 0.0413 | 0.0412 | `f4` | 5.589 [5.589, 5.589] | 1 | 1.006 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 1 | yes | 0.0201 | 0.2355 | 0.0200 | `f4` | 1.000 [0.993, 1.014] | 4 | 11.757 |
| `gf31/minrank-ks-m6-n6-k5-r3-s1` | 8 | yes | 0.0182 | 0.1565 | 0.0181 | `f4` | 0.997 [0.992, 1.004] | 4 | 8.641 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 1 | yes | 0.0202 | 0.2082 | 0.0201 | `f4` | 1.000 [0.996, 1.003] | 4 | 10.313 |
| `gf31/minrank-ks-m6-n6-k5-r3-s2` | 8 | yes | 0.0196 | 0.1344 | 0.0197 | `f4` | 1.004 [0.999, 1.006] | 4 | 6.801 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 1 | yes | 0.0897 | 1.46 | 0.0903 | `f4` | 1.006 [0.998, 1.008] | 3 | 16.219 |
| `gf31/minrank-ks-m6-n6-k6-r3-s1` | 8 | yes | 0.0612 | 0.6786 | 0.0614 | `f4` | 1.007 [0.981, 1.009] | 4 | 11.058 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 1 | yes | 0.0581 | 0.6433 | 0.0582 | `f4` | 1.000 [0.996, 1.003] | 3 | 11.146 |
| `gf31/minrank-ks-m7-n7-k4-r4-s1` | 8 | yes | 0.0348 | 0.3677 | 0.0350 | `f4` | 1.008 [1.000, 1.016] | 2 | 10.511 |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 1 | no | 11.72 | stopped at 120 s (1 of 1) | stopped at 120 s (1 of 1) | `f4` | unbounded: the signature route stopped | 0 | - |
| `gf31/minrank-ks-m7-n7-k6-r4-s1` | 8 | no | 2.49 | stopped at 120 s (1 of 1) | - | `f4` | unread | 0 | - |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 1 | yes | 0.1118 | 1.16 | 0.1134 | `f4` | 1.014 [1.002, 1.037] | 3 | 10.271 |
| `gf31/minrank-ks-m8-n8-k4-r4-s1` | 8 | yes | 0.0596 | 0.5338 | 0.0609 | `f4` | 1.023 [1.005, 1.026] | 3 | 8.819 |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 1 | yes | 1.14 | stopped at 120 s (1 of 1) | 1.14 | `f4` | 1.002 [0.977, 1.031] | 3 | over 105 (`off` stopped) |
| `gf31/minrank-ks-m8-n8-k6-r4-s1` | 8 | yes | 0.5789 | stopped at 120 s (1 of 1) | 0.5776 | `f4` | 0.998 [0.997, 1.001] | 3 | over 208 (`off` stopped) |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 1 | yes | 0.2095 | 17.01 | 0.2133 | `f4` | 1.022 [1.007, 1.025] | 3 | 79.748 |
| `gf31/minrank-ks-m9-n9-k4-r5-s1` | 8 | yes | 0.1207 | 6.18 | 0.1220 | `f4` | 1.011 [0.989, 1.022] | 3 | 50.662 |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 1 | yes | 24.62 | 112.91 | 24.56 | `f4` | 0.995 [0.988, 1.003] | 3 | - |
| `gf31/minrank-ks-m9-n9-k6-r5-s1` | 8 | yes | 8.26 | 71.23 | 8.27 | `f4` | 1.002 [1.001, 1.002] | 3 | - |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 1 | yes | 0.0614 | 0.6769 | 0.0610 | `f4` | 0.993 [0.992, 1.003] | 3 | 11.041 |
| `gf32003/minrank-ks-m7-n7-k4-r4-s2` | 8 | yes | 0.0354 | 0.3889 | 0.0353 | `f4` | 0.997 [0.992, 1.021] | 4 | 11.024 |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 1 | yes | 0.1615 | 35.67 | 0.1606 | `f4` | 0.993 [0.987, 1.024] | 4 | 222.322 |
| `m31/minrank-ks-m8-n8-k5-r4-s1` | 8 | yes | 0.1122 | 15.96 | 0.1100 | `f4` | 0.980 [0.976, 0.984] | 4 | 145.004 |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 1 | yes | 2.28 | stopped at 120 s (1 of 1) | 2.29 | `f4` | 1.004 [1.002, 1.043] | 3 | over 52 (`off` stopped) |
| `m31/minrank-ks-m9-n9-k5-r5-s1` | 8 | yes | 1.38 | 114.87 | 1.37 | `f4` | 0.995 [0.992, 0.996] | 3 | - |

Fires on 52 cells; regret within 1.1 on 51; a gain of 1.05 or more over `off` on 47; unread (no forced route finished) 0. On the cells it does not fire on, the worst rule ÷ faster forced route is 33.331.

Fired cells outside the bound:

- `babybear/bilinear-7x7-s3-m17-d50` at 1: 2.100, a 6.52 s call

## Verdicts

| Rule | Fired cells | Within 1.10 | Worst fired cell | Cells gaining 1.05 | Guards (shared `both` arm) | Reads as |
|---|--:|--:|---|--:|---|---|
| R1 `bilinear_conventional` | 39 | 39 | none over the bound | 39 | worst `both ÷ off` 1.010 (`babybear/mq-full-12-s0` at 1), worst `both ÷ z0` 1.015 (`babybear/gen-chandrasekhar-h-14` at 1) | default |
| R2 `sparse_bilinear_conventional` | 52 | 51 | `babybear/bilinear-7x7-s3-m17-d50` at 1: 2.100 | 47 | worst `both ÷ off` 1.010 (`babybear/mq-full-12-s0` at 1), worst `both ÷ z0` 1.015 (`babybear/gen-chandrasekhar-h-14` at 1) | kept opt-in |

## Routes taken

| Arm | Route | Clean attempts |
|---|---|--:|
| `both` | Signature | 153 |
| `f4` | None | 292 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3000024592, limit: 3000000000 })) | 1 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3000084448, limit: 3000000000 })) | 1 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3000177224, limit: 3000000000 })) | 1 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3151298592, limit: 3000000000 })) | 6 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3531136808, limit: 3000000000 })) | 2 |
| `off` | Shipping(Fallback(TooManyLiveBytes { bytes: 3722505072, limit: 3000000000 })) | 6 |
| `off` | Shipping(Fallback(TooManyRows { limit: 2000000 })) | 17 |
| `off` | Signature | 352 |
| `r1` | Shipping(Bilinear) | 144 |
| `r1` | Signature | 39 |
| `r2` | Shipping(Fallback(TooManyRows { limit: 2000000 })) | 2 |
| `r2` | Shipping(SparseBilinear) | 164 |
| `r2` | Signature | 14 |
| `z0` | Signature | 153 |

## Cells where the signature route gave up and the call fell back to conventional F4

The time of such an attempt is the signature attempt up to its budget plus the fallback.

- `babybear/bilinear-7x7-s3-m21-d150` `off` at 1: TooManyLiveBytes (3 attempts)
- `babybear/bilinear-7x7-s3-m21-d150` `off` at 8: TooManyLiveBytes (3 attempts)
- `babybear/bilinear-7x7-s4-m19-d100` `off` at 1: TooManyRows (3 attempts)
- `babybear/bilinear-7x7-s4-m19-d100` `off` at 8: TooManyRows (3 attempts)
- `babybear/bilinear-7x7-s5-m17-d100` `off` at 1: TooManyLiveBytes (3 attempts)
- `babybear/bilinear-7x7-s5-m17-d100` `off` at 8: TooManyLiveBytes (3 attempts)
- `babybear/bilinear-7x7-s5-m21-d100` `off` at 1: TooManyRows (3 attempts)
- `babybear/bilinear-7x7-s5-m21-d100` `off` at 8: TooManyRows (3 attempts)
- `babybear/bilinear-8x8-s4-m22-d100` `off` at 1: TooManyRows (3 attempts)
- `babybear/bilinear-8x8-s4-m22-d100` `off` at 8: TooManyRows (3 attempts)
- `babybear/bilinear-8x8-s6-m20-d150` `off` at 8: TooManyLiveBytes
- `babybear/bilinear-8x8-s6-m20-d150` `r2` at 8: TooManyLiveBytes
- `babybear/bilinear-8x8-s6-m23-d150` `off` at 1: TooManyRows
- `babybear/bilinear-8x8-s6-m23-d150` `off` at 8: TooManyRows
- `babybear/bilinear-8x8-s6-m23-d150` `r2` at 1: TooManyRows
- `babybear/bilinear-8x8-s6-m23-d150` `r2` at 8: TooManyRows
- `gf31/minrank-ks-m9-n9-k6-r5-s1` `off` at 1: TooManyLiveBytes
- `gf31/minrank-ks-m9-n9-k6-r5-s1` `off` at 8: TooManyLiveBytes
- `gf31/minrank-ks-m9-n9-k6-r5-s1` `off` at 32: TooManyLiveBytes
- `m31/minrank-ks-m9-n9-k5-r5-s1` `off` at 1: TooManyLiveBytes
- `m31/minrank-ks-m9-n9-k5-r5-s1` `off` at 8: TooManyLiveBytes
- `m31/minrank-ks-m9-n9-k5-r5-s1` `off` at 32: TooManyLiveBytes

## Verification

61 rows completed an attempt; 61 returned one basis digest from every arm at every count.

## Not timed

- `babybear/bilinear-7x7-s3-m21-d150` `f4` at 1: flagged ['bench clock 4046490 kHz is 4.6% off the session median']
- `babybear/bilinear-7x7-s3-m28-d150` `f4` at 1: flagged ['bench clock 3490875 kHz is 9.4% off the session median']
- `babybear/bilinear-7x7-s5-m19-d100` `off` at 1: stopped at the 120 s wall (3 attempts)
- `babybear/bilinear-7x7-s5-m19-d100` `off` at 8: stopped at the 120 s wall (3 attempts)
- `babybear/bilinear-8x8-s4-m22-d100` `off` at 1: stopped at the 120 s wall (3 attempts)
- `babybear/bilinear-8x8-s4-m24-d100` `off` at 1: stopped at the 120 s wall (3 attempts)
- `babybear/bilinear-8x8-s4-m24-d100` `off` at 8: stopped at the 120 s wall (3 attempts)
- `babybear/bilinear-8x8-s6-m20-d150` `f4` at 1: stopped at the 120 s wall
- `babybear/bilinear-8x8-s6-m20-d150` `off` at 1: stopped at the 120 s wall
- `babybear/bilinear-8x8-s6-m20-d150` `off` at 8: stopped at the 120 s wall
- `babybear/bilinear-8x8-s6-m20-d150` `r2` at 1: stopped at the 120 s wall
- `babybear/bilinear-8x8-s6-m20-d150` `r2` at 8: stopped at the 120 s wall
- `babybear/gen-chandrasekhar-h-11` `both` at 1: flagged ['bench clock 4152721 kHz is 3.8% off the session median']
- `gf31/minrank-ks-m6-n6-k4-r3-s1` `off` at 8: flagged ['bench clock 2147135 kHz is 15.9% off the session median']
- `gf31/minrank-ks-m6-n6-k4-r3-s1` `off` at 8: flagged ['bench clock 2958236 kHz is 15.9% off the session median']
- `gf31/minrank-ks-m6-n6-k4-r3-s1` `off` at 32: flagged ['bench clock 2000593 kHz is 8.7% off the session median']
- `gf31/minrank-ks-m6-n6-k4-r3-s1` `r1` at 32: flagged ['bench clock 1471827 kHz is 3.1% off the session median']
- `gf31/minrank-ks-m6-n6-k6-r3-s1` `f4` at 1: flagged ['bench clock 4216398 kHz is 4.5% off the session median']
- `gf31/minrank-ks-m6-n6-k6-r3-s1` `r1` at 8: flagged ['bench clock 3409447 kHz is 3.9% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `f4` at 32: flagged ['bench clock 2903206 kHz is 64.2% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `f4` at 32: flagged ['bench clock 632264 kHz is 64.2% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `off` at 32: flagged ['bench clock 1944205 kHz is 3.9% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `r1` at 32: flagged ['bench clock 1148131 kHz is 14.5% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `r1` at 32: flagged ['bench clock 1538357 kHz is 14.5% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `r2` at 1: flagged ['bench clock 4022477 kHz is 5.7% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `r2` at 8: flagged ['bench clock 1009094 kHz is 41.3% off the session median']
- `gf31/minrank-ks-m7-n7-k4-r4-s1` `r2` at 8: flagged ['bench clock 2429997 kHz is 41.3% off the session median']
- `gf31/minrank-ks-m7-n7-k6-r4-s1` `off` at 1: stopped at the 120 s wall
- `gf31/minrank-ks-m7-n7-k6-r4-s1` `off` at 8: stopped at the 120 s wall
- `gf31/minrank-ks-m7-n7-k6-r4-s1` `off` at 32: stopped at the 120 s wall
- `gf31/minrank-ks-m7-n7-k6-r4-s1` `r2` at 1: stopped at the 120 s wall
- `gf31/minrank-ks-m7-n7-k6-r4-s1` `r2` at 8: no-reply
- `gf31/minrank-ks-m8-n8-k4-r4-s1` `f4` at 32: flagged ['bench clock 3284525 kHz is 4.7% off the session median']
- `gf31/minrank-ks-m8-n8-k4-r4-s1` `r1` at 1: flagged ['bench clock 3898516 kHz is 5.1% off the session median']
- `gf31/minrank-ks-m8-n8-k4-r4-s1` `r1` at 32: flagged ['bench clock 3297603 kHz is 3.9% off the session median']
- `gf31/minrank-ks-m8-n8-k6-r4-s1` `off` at 1: stopped at the 120 s wall
- `gf31/minrank-ks-m8-n8-k6-r4-s1` `off` at 8: stopped at the 120 s wall
- `gf31/minrank-ks-m8-n8-k6-r4-s1` `off` at 32: stopped at the 120 s wall
- `gf32003/minrank-ks-m7-n7-k4-r4-s2` `r1` at 1: flagged ['bench clock 3977326 kHz is 3.5% off the session median']
- `gf32003/minrank-ks-m7-n7-k4-r4-s2` `r2` at 1: flagged ['bench clock 3833304 kHz is 3.3% off the session median']
- `m31/minrank-ks-m8-n8-k5-r4-s1` `f4` at 32: flagged ['bench clock 3399312 kHz is 4.2% off the session median']
- `m31/minrank-ks-m9-n9-k5-r5-s1` `off` at 1: stopped at the 120 s wall
- `m31/minrank-ks-m9-n9-k5-r5-s1` `r1` at 8: flagged ['bench clock 4099122 kHz is 3.3% off the session median']
- `p31/gen-phosphorylation-7` `f4` at 32: flagged ['bench clock 1568898 kHz is 3.2% off the session median']
- `p31/gen-phosphorylation-7` `f4` at 32: flagged ['bench clock 1957325 kHz is 28.7% off the session median']
- `p31/gen-phosphorylation-7` `f4` at 32: flagged ['sibling cpu 79 busy 6.0%', 'bench clock 1606593 kHz is 5.7% off the session median']
- `p31/gen-phosphorylation-7` `off` at 32: flagged ['bench clock 1568956 kHz is 3.2% off the session median']
- `p31/gen-phosphorylation-7` `off` at 32: flagged ['sibling cpu 96 busy 54.6%']
- `p31/gen-phosphorylation-7` `off` at 32: flagged ['sibling cpu 97 busy 29.9%', 'bench clock 1598937 kHz is 5.2% off the session median']
- `p31/gen-phosphorylation-7` `off` at 32: flagged ['sibling cpu 97 busy 35.9%', 'bench clock 1598948 kHz is 5.2% off the session median']
- `p31/gen-phosphorylation-7` `off` at 32: flagged ['sibling cpu 97 busy 6.6%', 'bench clock 1598939 kHz is 5.2% off the session median']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['bench clock 1567677 kHz is 3.8% off the session median']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['bench clock 1568924 kHz is 3.9% off the session median']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['bench clock 1782753 kHz is 18.0% off the session median']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['sibling cpu 96 busy 22.1%']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['sibling cpu 97 busy 34.5%', 'bench clock 1837175 kHz is 21.6% off the session median']
- `p31/gen-phosphorylation-7` `r1` at 32: flagged ['sibling cpu 97 busy 40.5%', 'bench clock 1598811 kHz is 5.8% off the session median']
