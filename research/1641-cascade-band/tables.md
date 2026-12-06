## `m40-p-off-arm`

Job `0fc1892fa6ec`: 84 attempts, 0 incomplete, 0 flagged and excluded; session not void.

Basis digests: equal across arms and worker counts on every row.

| Row | `z0` (s) | `p-off` ÷ `z0` (95%) | Interval wholly above 1.01 |
|---|--:|--:|---|
| noon-10 | 5.993 | 0.992 (0.990–0.994) | no |
| noon-9 | 0.828 | 0.997 (0.996–1.004) | no |
| gen-chandrasekhar-h-12 | 2.239 | 0.993 (0.984–1.002) | no |
| katsura-12 | 0.948 | 0.987 (0.982–0.995) | no |
| eco-12 | 0.635 | 0.988 (0.984–0.998) | no |
| mq-full-11-s0 | 0.932 | 0.970 (0.965–0.991) | no |

Off-arm rule: **pass**.

## `m40-p-adoption`

Job `076e8bb11838`: 450 attempts, 0 incomplete, 2 flagged and excluded; session not void.

Basis digests: equal across arms and worker counts on every row.

### `z0` ÷ `p-on`: speedup of the band over Z0

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.000 (0.997–1.006) | 1.085 (1.072–1.096) | 1.053 (1.048–1.054) |
| m31 | katsura-13 | 0.995 (0.992–1.005) | 1.232 (1.223–1.241) | 1.092 (1.088–1.098) |
| m31 | gen-chandrasekhar-h-13 | 1.007 (1.005–1.031) | 1.009 (1.006–1.031) | 1.005 (0.992–1.010) |
| m31 | mq-full-12-s0 | 1.004 (0.997–1.012) | 1.009 (0.996–1.021) | 1.004 (0.985–1.010) |
| m31 | noon-9 | 1.004 (0.992–1.031) | 1.001 (0.989–1.011) | 0.993 (0.980–0.995) |
| koalabear | eco-13 | 1.003 (0.998–1.020) | 1.087 (1.083–1.094) | 1.053 (1.045–1.054) |
| koalabear | katsura-13 | 0.988 (0.960–1.001) | 1.254 (1.229–1.273) | 1.101 (1.090–1.112) |
| koalabear | gen-chandrasekhar-h-13 | 0.996 (0.991–1.002) | 1.012 (1.009–1.024) | 0.999 (0.996–1.012) |
| koalabear | mq-full-12-s0 | 1.013 (1.009–1.016) | 1.000 (0.998–1.028) | 1.001 (0.998–1.033) |
| koalabear | noon-9 | 0.990 (0.988–0.995) | 0.999 (0.991–1.005) | 1.003 (0.995–1.037) |

### `p-off` ÷ `p-on`: speedup of the band over its own off arm

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.005 (1.000–1.008) | 1.085 (1.077–1.095) | 1.052 (1.043–1.067) |
| m31 | katsura-13 | 1.001 (0.994–1.016) | 1.235 (1.215–1.243) | 1.095 (1.087–1.100) |
| m31 | gen-chandrasekhar-h-13 | 1.001 (0.997–1.004) | 1.011 (0.997–1.026) | 1.007 (0.974–1.018) |
| m31 | mq-full-12-s0 | 0.995 (0.991–1.003) | 1.008 (0.994–1.150) | 0.998 (0.973–1.008) |
| m31 | noon-9 | 1.005 (0.990–1.014) | 0.991 (0.984–1.007) | 0.994 (0.987–1.004) |
| koalabear | eco-13 | 1.004 (0.985–1.010) | 1.089 (1.080–1.094) | 1.049 (1.043–1.059) |
| koalabear | katsura-13 | 0.982 (0.967–1.008) | 1.258 (1.240–1.321) | 1.102 (1.098–1.114) |
| koalabear | gen-chandrasekhar-h-13 | 0.997 (0.992–1.024) | 1.019 (0.994–1.022) | 0.997 (0.993–1.009) |
| koalabear | mq-full-12-s0 | 0.998 (0.993–1.004) | 1.001 (0.992–1.005) | 1.007 (0.988–1.024) |
| koalabear | noon-9 | 1.000 (0.989–1.009) | 1.002 (0.986–1.007) | 0.999 (0.997–1.025) |

### `p-off` ÷ `z0`: the off arm against Z0, above 1 is slower

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.003 (0.999–1.008) | 1.001 (0.999–1.005) | 1.000 (0.995–1.014) |
| m31 | katsura-13 | 1.006 (0.997–1.013) | 0.999 (0.993–1.010) | 1.003 (0.992–1.011) |
| m31 | gen-chandrasekhar-h-13 | 0.991 (0.971–0.999) | 0.998 (0.988–1.003) | 0.997 (0.982–1.010) |
| m31 | mq-full-12-s0 | 0.994 (0.991–0.995) | 1.003 (0.985–1.126) | 0.989 (0.988–1.007) |
| m31 | noon-9 | 0.997 (0.983–1.005) | 0.996 (0.980–1.006) | 1.003 (0.994–1.015) |
| koalabear | eco-13 | 0.992 (0.983–1.007) | 1.000 (0.996–1.002) | 0.998 (0.995–1.014) |
| koalabear | katsura-13 | 1.007 (0.982–1.010) | 1.000 (0.992–1.050) | 1.002 (0.997–1.011) |
| koalabear | gen-chandrasekhar-h-13 | 1.005 (0.995–1.022) | 1.004 (0.982–1.010) | 0.999 (0.981–1.011) |
| koalabear | mq-full-12-s0 | 0.989 (0.977–0.991) | 1.001 (0.974–1.004) | 0.994 (0.961–1.009) |
| koalabear | noon-9 | 1.010 (0.995–1.014) | 1.002 (0.988–1.011) | 0.995 (0.988–1.004) |

### `p-on` ÷ `z0`: the band against Z0, above 1 is slower

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.000 (0.994–1.003) | 0.922 (0.912–0.933) | 0.950 (0.949–0.954) |
| m31 | katsura-13 | 1.005 (0.995–1.008) | 0.812 (0.806–0.818) | 0.915 (0.911–0.919) |
| m31 | gen-chandrasekhar-h-13 | 0.994 (0.970–0.995) | 0.991 (0.969–0.994) | 0.995 (0.990–1.008) |
| m31 | mq-full-12-s0 | 0.996 (0.988–1.003) | 0.991 (0.979–1.004) | 0.996 (0.990–1.015) |
| m31 | noon-9 | 0.996 (0.970–1.008) | 0.999 (0.990–1.011) | 1.007 (1.005–1.021) |
| koalabear | eco-13 | 0.997 (0.981–1.002) | 0.920 (0.914–0.923) | 0.950 (0.949–0.957) |
| koalabear | katsura-13 | 1.012 (0.999–1.042) | 0.797 (0.786–0.814) | 0.908 (0.899–0.917) |
| koalabear | gen-chandrasekhar-h-13 | 1.004 (0.998–1.009) | 0.988 (0.977–0.991) | 1.001 (0.988–1.004) |
| koalabear | mq-full-12-s0 | 0.987 (0.984–0.991) | 1.000 (0.973–1.002) | 0.999 (0.968–1.002) |
| koalabear | noon-9 | 1.010 (1.005–1.012) | 1.001 (0.995–1.009) | 0.997 (0.964–1.005) |

### Seconds, median

| Field | Row | Workers | `z0` | `p-off` | `p-on` |
|---|---|--:|--:|--:|--:|
| m31 | eco-13 | 1 | 3.442 | 3.452 | 3.432 |
| m31 | eco-13 | 8 | 4.664 | 4.666 | 4.298 |
| m31 | eco-13 | 16 | 4.389 | 4.395 | 4.176 |
| m31 | katsura-13 | 1 | 5.646 | 5.679 | 5.664 |
| m31 | katsura-13 | 8 | 3.851 | 3.862 | 3.124 |
| m31 | katsura-13 | 16 | 3.274 | 3.278 | 2.998 |
| m31 | gen-chandrasekhar-h-13 | 1 | 10.958 | 10.854 | 10.817 |
| m31 | gen-chandrasekhar-h-13 | 8 | 8.787 | 8.767 | 8.685 |
| m31 | gen-chandrasekhar-h-13 | 16 | 8.247 | 8.266 | 8.218 |
| m31 | mq-full-12-s0 | 1 | 6.170 | 6.137 | 6.137 |
| m31 | mq-full-12-s0 | 8 | 2.604 | 2.594 | 2.584 |
| m31 | mq-full-12-s0 | 16 | 2.455 | 2.438 | 2.453 |
| m31 | noon-9 | 1 | 0.857 | 0.854 | 0.852 |
| m31 | noon-9 | 8 | 0.862 | 0.859 | 0.865 |
| m31 | noon-9 | 16 | 0.904 | 0.906 | 0.911 |
| koalabear | eco-13 | 1 | 3.481 | 3.469 | 3.457 |
| koalabear | eco-13 | 8 | 4.682 | 4.679 | 4.297 |
| koalabear | eco-13 | 16 | 4.423 | 4.408 | 4.204 |
| koalabear | katsura-13 | 1 | 5.572 | 5.613 | 5.635 |
| koalabear | katsura-13 | 8 | 3.842 | 3.850 | 3.078 |
| koalabear | katsura-13 | 16 | 3.289 | 3.292 | 2.990 |
| koalabear | gen-chandrasekhar-h-13 | 1 | 10.773 | 10.831 | 10.825 |
| koalabear | gen-chandrasekhar-h-13 | 8 | 8.695 | 8.737 | 8.597 |
| koalabear | gen-chandrasekhar-h-13 | 16 | 8.373 | 8.331 | 8.365 |
| koalabear | mq-full-12-s0 | 1 | 6.357 | 6.281 | 6.277 |
| koalabear | mq-full-12-s0 | 8 | 2.726 | 2.719 | 2.720 |
| koalabear | mq-full-12-s0 | 16 | 2.634 | 2.621 | 2.605 |
| koalabear | noon-9 | 1 | 0.828 | 0.831 | 0.834 |
| koalabear | noon-9 | 8 | 0.838 | 0.834 | 0.836 |
| koalabear | noon-9 | 16 | 0.883 | 0.886 | 0.881 |

### The gate

A family passes when the geometric mean of its read rows is at least 1.10 and no read row is below 1.00. One row a family is read, so the mean is the row.

| Field | Family | `z0` ÷ `p-on`, 8 workers | Passes |
|---|---|--:|---|
| m31 | Eco | 1.085 | no |
| m31 | Katsura | 1.232 | yes |
| m31 | Chandrasekhar-H | 1.009 | no |
| m31 | MQ | 1.009 | no |
| m31 | Noon | 1.001 | no |
| koalabear | Eco | 1.087 | no |
| koalabear | Katsura | 1.254 | yes |
| koalabear | Chandrasekhar-H | 1.012 | no |
| koalabear | MQ | 1.000 | no |
| koalabear | Noon | 0.999 | no |

Families passing: m31 1, koalabear 1. Rows slower than 1.02× of Z0 with the band on: none.

P's adoption gate: **NOT met**.

