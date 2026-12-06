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

## `m40-p-corrective`

Job `7e3f30111535`: 450 attempts, 0 incomplete, 0 flagged and excluded; session not void.

Basis digests: equal across arms and worker counts on every row.

### `z0` ÷ `p-on`: speedup of the band over Z0

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.004 (0.999–1.024) | 2.143 (2.133–2.164) | 2.063 (2.039–2.066) |
| m31 | katsura-13 | 1.001 (0.990–1.008) | 1.953 (1.935–1.976) | 1.861 (1.830–1.876) |
| m31 | gen-chandrasekhar-h-13 | 1.005 (0.999–1.010) | 1.255 (1.231–1.262) | 1.271 (1.262–1.286) |
| m31 | mq-full-12-s0 | 1.002 (0.999–1.017) | 1.263 (1.255–1.275) | 1.348 (1.343–1.373) |
| m31 | noon-9 | 1.000 (0.986–1.005) | 1.134 (1.122–1.142) | 1.091 (1.085–1.098) |
| koalabear | eco-13 | 1.001 (0.990–1.024) | 2.118 (2.104–2.141) | 2.028 (2.012–2.038) |
| koalabear | katsura-13 | 1.000 (0.984–1.006) | 1.935 (1.932–1.985) | 1.860 (1.834–1.893) |
| koalabear | gen-chandrasekhar-h-13 | 1.000 (0.994–1.009) | 1.232 (1.219–1.247) | 1.247 (1.236–1.259) |
| koalabear | mq-full-12-s0 | 1.006 (1.001–1.009) | 1.241 (1.236–1.250) | 1.317 (1.313–1.338) |
| koalabear | noon-9 | 1.010 (0.987–1.047) | 1.119 (1.102–1.142) | 1.087 (1.078–1.112) |

### `p-off` ÷ `p-on`: speedup of the band over its own off arm

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.008 (0.998–1.008) | 1.170 (1.160–1.178) | 1.098 (1.097–1.111) |
| m31 | katsura-13 | 1.009 (0.988–1.018) | 1.412 (1.362–1.420) | 1.163 (1.144–1.187) |
| m31 | gen-chandrasekhar-h-13 | 1.000 (0.997–1.014) | 1.013 (0.999–1.021) | 1.005 (0.994–1.021) |
| m31 | mq-full-12-s0 | 0.999 (0.995–1.007) | 1.000 (0.993–1.001) | 1.003 (0.990–1.006) |
| m31 | noon-9 | 1.003 (0.988–1.014) | 1.004 (0.985–1.009) | 1.001 (0.974–1.011) |
| koalabear | eco-13 | 0.993 (0.986–1.015) | 1.159 (1.154–1.164) | 1.094 (1.082–1.100) |
| koalabear | katsura-13 | 0.994 (0.984–1.006) | 1.394 (1.386–1.423) | 1.159 (1.139–1.183) |
| koalabear | gen-chandrasekhar-h-13 | 1.001 (1.000–1.009) | 1.016 (0.996–1.029) | 1.007 (0.994–1.014) |
| koalabear | mq-full-12-s0 | 0.996 (0.993–1.001) | 0.999 (0.996–1.005) | 0.993 (0.991–1.004) |
| koalabear | noon-9 | 1.000 (0.981–1.021) | 0.998 (0.990–1.003) | 1.010 (0.991–1.015) |

### `p-off` ÷ `z0`: the off arm against Z0, above 1 is slower

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 1.004 (0.984–1.007) | 0.545 (0.541–0.548) | 0.532 (0.531–0.540) |
| m31 | katsura-13 | 1.006 (0.998–1.010) | 0.719 (0.704–0.723) | 0.625 (0.620–0.632) |
| m31 | gen-chandrasekhar-h-13 | 0.997 (0.991–1.009) | 0.812 (0.803–0.816) | 0.791 (0.783–0.796) |
| m31 | mq-full-12-s0 | 0.996 (0.983–1.000) | 0.788 (0.784–0.793) | 0.737 (0.733–0.746) |
| m31 | noon-9 | 1.006 (0.996–1.011) | 0.881 (0.878–0.891) | 0.912 (0.897–0.926) |
| koalabear | eco-13 | 0.989 (0.985–1.002) | 0.548 (0.544–0.549) | 0.539 (0.538–0.542) |
| koalabear | katsura-13 | 1.000 (0.994–1.002) | 0.717 (0.714–0.721) | 0.621 (0.615–0.633) |
| koalabear | gen-chandrasekhar-h-13 | 1.000 (0.992–1.010) | 0.819 (0.812–0.827) | 0.805 (0.804–0.808) |
| koalabear | mq-full-12-s0 | 0.992 (0.986–0.999) | 0.805 (0.801–0.810) | 0.752 (0.742–0.765) |
| koalabear | noon-9 | 1.008 (0.937–1.011) | 0.890 (0.879–0.901) | 0.917 (0.893–0.940) |

### `p-on` ÷ `z0`: the band against Z0, above 1 is slower

| Field | Row | 1 workers | 8 workers | 16 workers |
|---|---|--:|--:|--:|
| m31 | eco-13 | 0.996 (0.977–1.001) | 0.467 (0.462–0.469) | 0.485 (0.484–0.490) |
| m31 | katsura-13 | 0.999 (0.992–1.010) | 0.512 (0.506–0.517) | 0.537 (0.533–0.546) |
| m31 | gen-chandrasekhar-h-13 | 0.995 (0.990–1.001) | 0.797 (0.793–0.813) | 0.787 (0.778–0.792) |
| m31 | mq-full-12-s0 | 0.998 (0.983–1.001) | 0.792 (0.785–0.797) | 0.742 (0.728–0.745) |
| m31 | noon-9 | 1.000 (0.995–1.014) | 0.882 (0.876–0.892) | 0.916 (0.911–0.921) |
| koalabear | eco-13 | 0.999 (0.977–1.010) | 0.472 (0.467–0.475) | 0.493 (0.491–0.497) |
| koalabear | katsura-13 | 1.000 (0.994–1.016) | 0.517 (0.504–0.518) | 0.538 (0.528–0.545) |
| koalabear | gen-chandrasekhar-h-13 | 1.000 (0.991–1.006) | 0.812 (0.802–0.820) | 0.802 (0.794–0.809) |
| koalabear | mq-full-12-s0 | 0.994 (0.991–0.999) | 0.805 (0.800–0.809) | 0.759 (0.747–0.762) |
| koalabear | noon-9 | 0.990 (0.955–1.013) | 0.893 (0.876–0.907) | 0.920 (0.899–0.928) |

### Seconds, median

| Field | Row | Workers | `z0` | `p-off` | `p-on` |
|---|---|--:|--:|--:|--:|
| m31 | eco-13 | 1 | 3.453 | 3.458 | 3.434 |
| m31 | eco-13 | 8 | 4.671 | 2.544 | 2.179 |
| m31 | eco-13 | 16 | 4.440 | 2.369 | 2.154 |
| m31 | katsura-13 | 1 | 5.637 | 5.680 | 5.625 |
| m31 | katsura-13 | 8 | 3.838 | 2.761 | 1.956 |
| m31 | katsura-13 | 16 | 3.264 | 2.033 | 1.759 |
| m31 | gen-chandrasekhar-h-13 | 1 | 10.865 | 10.822 | 10.820 |
| m31 | gen-chandrasekhar-h-13 | 8 | 8.817 | 7.138 | 7.044 |
| m31 | gen-chandrasekhar-h-13 | 16 | 8.212 | 6.521 | 6.492 |
| m31 | mq-full-12-s0 | 1 | 6.141 | 6.135 | 6.134 |
| m31 | mq-full-12-s0 | 8 | 2.597 | 2.045 | 2.052 |
| m31 | mq-full-12-s0 | 16 | 2.444 | 1.804 | 1.808 |
| m31 | noon-9 | 1 | 0.856 | 0.861 | 0.862 |
| m31 | noon-9 | 8 | 0.857 | 0.757 | 0.756 |
| m31 | noon-9 | 16 | 0.911 | 0.826 | 0.834 |
| koalabear | eco-13 | 1 | 3.471 | 3.428 | 3.453 |
| koalabear | eco-13 | 8 | 4.696 | 2.569 | 2.218 |
| koalabear | eco-13 | 16 | 4.416 | 2.386 | 2.183 |
| koalabear | katsura-13 | 1 | 5.593 | 5.585 | 5.600 |
| koalabear | katsura-13 | 8 | 3.819 | 2.736 | 1.971 |
| koalabear | katsura-13 | 16 | 3.286 | 2.043 | 1.771 |
| koalabear | gen-chandrasekhar-h-13 | 1 | 10.751 | 10.752 | 10.738 |
| koalabear | gen-chandrasekhar-h-13 | 8 | 8.715 | 7.126 | 7.001 |
| koalabear | gen-chandrasekhar-h-13 | 16 | 8.332 | 6.710 | 6.671 |
| koalabear | mq-full-12-s0 | 1 | 6.344 | 6.284 | 6.300 |
| koalabear | mq-full-12-s0 | 8 | 2.728 | 2.199 | 2.197 |
| koalabear | mq-full-12-s0 | 16 | 2.601 | 1.960 | 1.974 |
| koalabear | noon-9 | 1 | 0.835 | 0.833 | 0.833 |
| koalabear | noon-9 | 8 | 0.830 | 0.741 | 0.742 |
| koalabear | noon-9 | 16 | 0.882 | 0.817 | 0.811 |

### The gate

A family passes when the geometric mean of its read rows is at least 1.10 and no read row is below 1.00. One row a family is read, so the mean is the row.

| Field | Family | `p-off` ÷ `p-on`, 8 workers | Passes |
|---|---|--:|---|
| m31 | Eco | 1.170 | yes |
| m31 | Katsura | 1.412 | yes |
| m31 | Chandrasekhar-H | 1.013 | no |
| m31 | MQ | 1.000 | no |
| m31 | Noon | 1.004 | no |
| koalabear | Eco | 1.159 | yes |
| koalabear | Katsura | 1.394 | yes |
| koalabear | Chandrasekhar-H | 1.016 | no |
| koalabear | MQ | 0.999 | no |
| koalabear | Noon | 0.998 | no |

Families passing: m31 2, koalabear 2. Rows slower than 1.02× of Z0 with the band on: none.

P's adoption gate: **met**.

