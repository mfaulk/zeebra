# M44 A: Z0 reference tables (#2145)

Written by `tables.py tables` from `records.jsonl.gz`; the note is [`docs/research/m44-z0.md`](../../docs/research/m44-z0.md). Zeebra `9b61b171` (Z0), `--release`; grobx 0.202.1 `0ac297af` through the driver `2258840b…`. Publication mode on reserved CCDs 1–4 (CPUs 8–39). Ratios are medians of per-repetition ratios with the paired bootstrap's 95% interval and the pairs; `ᵐ` is median over median.

## 0. Jobs and contamination

| Job | Label | Mode | Attempts | Complete | Flagged | Flag reasons | Child wall (min) | Load1 | Rest load | Median MHz |
|---|---|---|--:|--:|--:|---|--:|---|---|---|
| `c5e70279d407` | m44-a-air | publication | 99 | 99 | 0 | – | 32.9 | 0.9–2.6 | 0.11–1.43 | 1569–4538 |
| `88b2816413ca` | m44-a-point | publication | 12 | 12 | 0 | – | 50.7 | 11.3–14.9 | 0.22–0.73 | 3129–3991 |

Child wall in all: 1.39 hours.

## 1. AIR chain, heights 1–3

Median of the clean attempts, seconds; process wall and the largest peak beside it. A cell with no sample shows what its attempts did.

| Row | Arm | Workers | n | Call (s) | Range (s) | Process wall (s) | CPU ÷ call | Peak GiB | Route |
|---|---|--:|--:|--:|---|--:|--:|--:|---|
| poseidon2-air-chain-1 | zeebra-z0 | 1 | 3 | 2.064 | 2.058–2.064 | 4.44 | 1.0 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0 | 8 | 3 | 1.897 | 1.897–1.905 | 4.29 | 1.2 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0 | 32 | 3 | 1.952 | 1.946–1.965 | 4.33 | 1.2 | 2.4 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h | 1 | 3 | 2.090 | 2.064–2.160 | 4.47 | 1.0 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h | 8 | 3 | 1.909 | 1.902–1.920 | 4.30 | 1.2 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h | 32 | 3 | 1.959 | 1.956–1.960 | 4.35 | 1.2 | 2.4 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h-stages | 1 | 3 | 2.072 | 2.072–2.193 | 4.46 | 1.0 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h-stages | 8 | 3 | 1.924 | 1.915–1.929 | 4.32 | 1.2 | 2.3 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | zeebra-z0h-stages | 32 | 3 | 1.967 | 1.966–1.970 | 4.36 | 1.2 | 2.4 | Shipping(SparseCubic) |
| poseidon2-air-chain-1 | grobx-gb | 1 | 3 | 0.106 | 0.106–0.107 | 3.15 | – | 0.1 |  |
| poseidon2-air-chain-1 | grobx-gb | 8 | 3 | 0.108 | 0.107–0.111 | 3.19 | – | 0.1 |  |
| poseidon2-air-chain-1 | grobx-gb | 32 | 3 | 0.120 | 0.120–0.123 | 3.21 | – | 0.1 |  |
| poseidon2-air-chain-2 | zeebra-z0 | 1 | 3 | 14.621 | 14.206–15.000 | 23.02 | 1.0 | 8.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0 | 8 | 3 | 11.412 | 11.379–11.536 | 19.82 | 1.3 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0 | 32 | 3 | 12.427 | 12.425–12.689 | 20.86 | 1.2 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h | 1 | 3 | 14.736 | 14.108–15.089 | 23.10 | 1.0 | 8.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h | 8 | 3 | 11.538 | 11.475–11.567 | 19.92 | 1.3 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h | 32 | 3 | 12.689 | 12.417–12.870 | 21.10 | 1.2 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h-stages | 1 | 3 | 14.249 | 14.158–14.397 | 22.63 | 1.0 | 8.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h-stages | 8 | 3 | 11.608 | 11.523–11.755 | 19.97 | 1.3 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | zeebra-z0h-stages | 32 | 3 | 12.620 | 12.552–12.866 | 21.06 | 1.2 | 8.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-2 | grobx-gb | 1 | 3 | 0.313 | 0.311–0.314 | 10.68 | – | 0.1 |  |
| poseidon2-air-chain-2 | grobx-gb | 8 | 3 | 0.302 | 0.299–0.304 | 10.70 | – | 0.1 |  |
| poseidon2-air-chain-2 | grobx-gb | 32 | 3 | 0.320 | 0.317–0.336 | 10.73 | – | 0.1 |  |
| poseidon2-air-chain-3 | zeebra-z0h | 1 | 3 | 42.666 | 42.569–43.255 | 59.07 | 1.0 | 14.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | zeebra-z0h | 8 | 3 | 31.715 | 31.656–32.033 | 48.16 | 1.4 | 14.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | zeebra-z0h | 32 | 3 | 36.286 | 35.721–36.387 | 52.72 | 1.2 | 14.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | zeebra-z0h-stages | 1 | 3 | 42.693 | 42.385–42.825 | 59.10 | 1.0 | 14.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | zeebra-z0h-stages | 8 | 3 | 31.866 | 31.733–31.925 | 48.30 | 1.4 | 14.7 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | zeebra-z0h-stages | 32 | 3 | 35.890 | 35.862–35.906 | 52.41 | 1.2 | 14.8 | Shipping(SparseCubic) |
| poseidon2-air-chain-3 | grobx-gb | 1 | 3 | 0.643 | 0.642–0.647 | 21.78 | – | 0.2 |  |
| poseidon2-air-chain-3 | grobx-gb | 8 | 3 | 0.581 | 0.571–0.594 | 21.82 | – | 0.2 |  |
| poseidon2-air-chain-3 | grobx-gb | 32 | 3 | 0.623 | 0.612–0.632 | 21.83 | – | 0.2 |  |

## 2. The harness control: `zeebra-z0h` ÷ `zeebra-z0`

Within [0.98, 1.02] at every count on heights 1 and 2 keeps height 3's Z0 figure a reference (note §1.6).

| Row | Ratio | 1 | 8 | 32 |
|---|---|--:|--:|--:|
| poseidon2-air-chain-1 | zeebra-z0h ÷ zeebra-z0 | 1.013 [1.000, 1.050] (3) | 1.006 [1.003, 1.008] (3) | 1.004 [0.997, 1.005] (3) |
| poseidon2-air-chain-2 | zeebra-z0h ÷ zeebra-z0 | 1.006 [0.965, 1.037] (3) | 1.008 [1.000, 1.014] (3) | 1.021 [0.979, 1.036] (3) |

## 3. Z0 ÷ grobx default on the AIR chain

Zeebra's `call_ns` over grobx's `solve_ns`; above 1 grobx is faster.

| Row | Ratio | 1 | 8 | 32 |
|---|---|--:|--:|--:|
| poseidon2-air-chain-1 | zeebra-z0h ÷ grobx-gb | 19.698 [19.515, 20.166] (3) | 17.731 [17.246, 17.732] (3) | 16.261 [15.927, 16.304] (3) |
| poseidon2-air-chain-1 | zeebra-z0 ÷ grobx-gb | 19.452 [19.213, 19.511] (3) | 17.618 [17.117, 17.679] (3) | 16.183 [15.978, 16.239] (3) |
| poseidon2-air-chain-2 | zeebra-z0h ÷ grobx-gb | 46.880 [45.013, 48.590] (3) | 38.229 [38.051, 38.385] (3) | 39.136 [38.322, 39.651] (3) |
| poseidon2-air-chain-2 | zeebra-z0 ÷ grobx-gb | 46.650 [45.193, 48.303] (3) | 38.062 [37.542, 38.222] (3) | 38.833 [36.999, 39.995] (3) |
| poseidon2-air-chain-3 | zeebra-z0h ÷ grobx-gb | 66.378 [66.269, 66.882] (3) | 54.610 [53.319, 56.070] (3) | 58.398 [56.529, 59.271] (3) |

## 4. Where the AIR call goes at Z0 (`zeebra-z0h-stages`), seconds

Medians of the staged attempts. The remainder is the call outside the named stages, split by `remainder_stages`.

| Row | Workers | Staged call | symbolic | elimination | interreduction | selection | pairs | criteria | extraction | update | other | Staged ÷ unstaged |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| poseidon2-air-chain-1 | 1 | 2.072 | 0.508 | 0.028 | 0.125 | – | – | – | – | – | – | 0.991 [0.959, 1.062] (3) |
| poseidon2-air-chain-1 | 8 | 1.924 | 0.301 | 0.021 | 0.126 | – | – | – | – | – | – | 1.008 [0.998, 1.014] (3) |
| poseidon2-air-chain-1 | 32 | 1.967 | 0.371 | 0.022 | 0.126 | – | – | – | – | – | – | 1.004 [1.003, 1.007] (3) |
| poseidon2-air-chain-2 | 1 | 14.249 | 5.176 | 0.077 | 0.550 | – | – | – | – | – | – | 0.977 [0.938, 1.010] (3) |
| poseidon2-air-chain-2 | 8 | 11.608 | 2.175 | 0.064 | 0.553 | – | – | – | – | – | – | 1.004 [1.003, 1.019] (3) |
| poseidon2-air-chain-2 | 32 | 12.620 | 3.368 | 0.064 | 0.554 | – | – | – | – | – | – | 0.989 [0.981, 1.036] (3) |
| poseidon2-air-chain-3 | 1 | 42.693 | 17.439 | 0.146 | 1.323 | – | – | – | – | – | – | 0.996 [0.990, 1.001] (3) |
| poseidon2-air-chain-3 | 8 | 31.866 | 6.297 | 0.122 | 1.332 | – | – | – | – | – | – | 1.001 [0.997, 1.007] (3) |
| poseidon2-air-chain-3 | 32 | 35.890 | 10.741 | 0.124 | 1.316 | – | – | – | – | – | – | 0.990 [0.986, 1.005] (3) |

## 5. Poseidon2 R_P = 3 at Goldilocks: the basis and the point task, seconds

Medians of the clean attempts. The point task's stages: *basis* the grevlex basis, *operators* the multiplication matrices, *sequence* and *dependence* the conversion, *extraction* root recovery, *check* substitution into the original equations.

| Row | Arm | Workers | n | Call | basis | operators | sequence | dependence | extraction | check | Peak GiB |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| poseidon2-rf2-rp3-s0 | zeebra-gb | 16 | 3 | 170.2 (169.8–172.1) | – | – | – | – | – | – | 7.6 |
| poseidon2-rf2-rp3-s0 | zeebra-gb | 32 | 3 | 111.0 (110.4–113.0) | – | – | – | – | – | – | 7.6 |
| pt-poseidon2-rf2-rp3-s0 | zeebra-point | 16 | 3 | 375.2 (375.1–379.4) | 168.4 | 1.8 | 131.2 | 71.6 | 2.6 | 0.0 | 7.6 |
| pt-poseidon2-rf2-rp3-s0 | zeebra-point | 32 | 3 | 321.7 (321.6–323.4) | 111.1 | 1.8 | 133.6 | 72.3 | 2.6 | 0.0 | 7.6 |

32 ÷ 16, paired: basis 0.652 [0.650, 0.656] (3); point task 0.858 [0.848, 0.862] (3).

## 6. Digests

Distinct basis digests over the completed attempts of a row, by arm.

| Row | Arm | Digests |
|---|---|---|
| poseidon2-air-chain-1 | grobx-gb | 4e12d9b7aafd |
| poseidon2-air-chain-1 | zeebra-z0 | 4e12d9b7aafd |
| poseidon2-air-chain-1 | zeebra-z0h | 4e12d9b7aafd |
| poseidon2-air-chain-1 | zeebra-z0h-stages | 4e12d9b7aafd |
| poseidon2-air-chain-2 | grobx-gb | fb8d35abb195 |
| poseidon2-air-chain-2 | zeebra-z0 | fb8d35abb195 |
| poseidon2-air-chain-2 | zeebra-z0h | fb8d35abb195 |
| poseidon2-air-chain-2 | zeebra-z0h-stages | fb8d35abb195 |
| poseidon2-air-chain-3 | grobx-gb | 3c98edf312ab |
| poseidon2-air-chain-3 | zeebra-z0h | 3c98edf312ab |
| poseidon2-air-chain-3 | zeebra-z0h-stages | 3c98edf312ab |
| poseidon2-rf2-rp3-s0 | zeebra-gb | 063b306bfd18 |
| pt-poseidon2-rf2-rp3-s0 | zeebra-point | 5a19eea56abd |

