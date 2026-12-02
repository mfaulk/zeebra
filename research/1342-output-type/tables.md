| Row | Z0 library | `adaptive` | `adaptive+columns` | `sig` | `sig+columns` | `sig+ids` | `sig+ids+columns` |
|---|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@w59` | 411 MiB | 415 MiB | 415 MiB | 415 MiB | 415 MiB | 229 MiB | 228 MiB |
| `gen-chandrasekhar-h-13@w59` | 1303 MiB | 1301 MiB | 1301 MiB | 1301 MiB | 1301 MiB | 1130 MiB | 675 MiB |
| `katsura-12@w59` | 185 MiB | 185 MiB | 185 MiB | 185 MiB | 185 MiB | 155 MiB | 114 MiB |
| `eco-13@m31` | 393 MiB | 394 MiB | 394 MiB | 394 MiB | 394 MiB | 221 MiB | 215 MiB |
| `gen-chandrasekhar-h-13@m31` | 1303 MiB | 1265 MiB | 1264 MiB | 1264 MiB | 1264 MiB | 1139 MiB | 629 MiB |
| `katsura-12@m31` | 181 MiB | 181 MiB | 180 MiB | 180 MiB | 180 MiB | 160 MiB | 112 MiB |

| Row | Arm | Polynomials | Column basis | Cut | Cut against Z0 | Call (s) | Column ÷ polynomials, paired |
|---|---|--:|--:|--:|--:|--:|--:|
| `eco-13@w59` | `adaptive` | 415 MiB | 415 MiB | 0.0% | -0.9% | 9.45 s | 0.999 |
| `eco-13@w59` | `sig` | 415 MiB | 415 MiB | -0.0% | -0.9% | 9.70 s | 0.991 |
| `eco-13@w59` | `sig+ids` | 229 MiB | 228 MiB | 0.4% | 44.6% | 9.50 s | 0.990 |
| `gen-chandrasekhar-h-13@w59` | `adaptive` | 1301 MiB | 1301 MiB | -0.0% | 0.1% | 21.26 s | 0.988 |
| `gen-chandrasekhar-h-13@w59` | `sig` | 1301 MiB | 1301 MiB | -0.0% | 0.1% | 22.25 s | 0.986 |
| `gen-chandrasekhar-h-13@w59` | `sig+ids` | 1130 MiB | 675 MiB | 40.3% | 48.2% | 21.17 s | 0.980 |
| `katsura-12@w59` | `adaptive` | 185 MiB | 185 MiB | 0.0% | -0.1% | 2.63 s | 0.979 |
| `katsura-12@w59` | `sig` | 185 MiB | 185 MiB | 0.0% | -0.0% | 2.63 s | 0.983 |
| `katsura-12@w59` | `sig+ids` | 155 MiB | 114 MiB | 27.0% | 38.6% | 2.56 s | 0.981 |
| `eco-13@m31` | `adaptive` | 394 MiB | 394 MiB | -0.0% | -0.2% | 6.54 s | 0.990 |
| `eco-13@m31` | `sig` | 394 MiB | 394 MiB | -0.0% | -0.2% | 6.45 s | 1.010 |
| `eco-13@m31` | `sig+ids` | 221 MiB | 215 MiB | 2.9% | 45.3% | 6.20 s | 0.999 |
| `gen-chandrasekhar-h-13@m31` | `adaptive` | 1265 MiB | 1264 MiB | 0.1% | 3.0% | 16.59 s | 0.981 |
| `gen-chandrasekhar-h-13@m31` | `sig` | 1264 MiB | 1264 MiB | -0.0% | 3.0% | 16.59 s | 0.980 |
| `gen-chandrasekhar-h-13@m31` | `sig+ids` | 1139 MiB | 629 MiB | 44.8% | 51.7% | 16.10 s | 0.972 |
| `katsura-12@m31` | `adaptive` | 181 MiB | 180 MiB | 0.5% | 0.4% | 1.55 s | 0.974 |
| `katsura-12@m31` | `sig` | 180 MiB | 180 MiB | -0.0% | 0.5% | 1.56 s | 0.984 |
| `katsura-12@m31` | `sig+ids` | 160 MiB | 112 MiB | 30.3% | 38.3% | 1.57 s | 0.937 |

Largest spread of the peak within a cell: 1.7 MiB. Attempts: 108. One digest per row.
