# #2201 tables

432 attempts, 432 complete and unflagged, 0 flagged, 0.80 h of child wall.

## Call, paired per repetition (engine `call_ns`, unstaged arms)

| Row | Workers | Pairs | Before (s) | Fix (s) | Fix ÷ before [95%] | Verdict at 1.02 | #1936 ÷ before |
|---|--:|--:|--:|--:|--:|---|--:|
| `babybear/poseidon2-air-chain-1` | 1 | 9 | 2.000 | 1.978 | 0.992 [0.982, 0.998] | no-regression | 1.037 [0.999, 1.043] |
| `babybear/poseidon2-air-chain-1` | 8 | 9 | 1.848 | 1.800 | 0.973 [0.970, 0.978] | no-regression | 1.028 [1.024, 1.032] |
| `babybear/poseidon2-air-chain-2` | 1 | 9 | 14.352 | 12.178 | 0.844 [0.834, 0.860] | inconclusive | 0.940 [0.917, 0.993] |
| `babybear/poseidon2-air-chain-2` | 8 | 9 | 11.597 | 9.303 | 0.803 [0.799, 0.807] | no-regression | 0.900 [0.893, 0.910] |
| `m31/cyclic-5` | 1 | 9 | 0.001 | 0.001 | 1.022 [0.986, 1.048] | inconclusive | 1.053 [1.015, 1.150] |
| `m31/cyclic-5` | 8 | 9 | 0.001 | 0.001 | 1.010 [0.998, 1.040] | inconclusive | 1.040 [1.021, 1.055] |
| `m31/cyclic-7` | 1 | 9 | 0.210 | 0.212 | 1.006 [0.994, 1.020] | inconclusive | 1.087 [1.067, 1.090] |
| `m31/cyclic-7` | 8 | 9 | 0.093 | 0.094 | 1.013 [1.004, 1.017] | no-regression | 1.166 [1.163, 1.175] |
| `m31/katsura-11` | 1 | 9 | 6.610 | 6.607 | 1.000 [0.998, 1.001] | no-regression | 1.027 [1.025, 1.030] |
| `m31/katsura-11` | 8 | 9 | 1.208 | 1.212 | 1.001 [1.000, 1.006] | no-regression | 1.004 [1.004, 1.007] |
| `m31/katsura-7` | 1 | 9 | 0.004 | 0.004 | 0.997 [0.992, 1.001] | no-regression | 1.012 [1.008, 1.023] |
| `m31/katsura-7` | 8 | 9 | 0.003 | 0.003 | 0.996 [0.990, 1.005] | no-regression | 1.015 [1.008, 1.026] |

Worst fix ÷ before medians: `m31/cyclic-5` at 1 workers 1.022 (upper 1.048); `m31/cyclic-7` at 8 workers 1.013 (upper 1.017); `m31/cyclic-5` at 8 workers 1.010 (upper 1.040).

## Staged arms: the pair update (`pairs_ns`) and the staged call

| Row | Workers | Pairs | Pair update before / #1936 / fix (s) | Fix ÷ before [95%] | Fix ÷ #1936 [95%] | Staged call fix ÷ before [95%] |
|---|--:|--:|--:|--:|--:|--:|
| `babybear/poseidon2-air-chain-1` | 1 | 9 | 0.430 / 0.472 / 0.384 | 0.896 [0.893, 0.898] | 0.816 [0.806, 0.820] | 0.978 [0.955, 1.005] |
| `babybear/poseidon2-air-chain-1` | 8 | 9 | 0.461 / 0.498 / 0.409 | 0.888 [0.878, 0.895] | 0.820 [0.812, 0.830] | 0.972 [0.961, 0.981] |
| `babybear/poseidon2-air-chain-2` | 1 | 9 | 4.716 / 3.532 / 2.483 | 0.528 [0.511, 0.543] | 0.704 [0.699, 0.707] | 0.851 [0.825, 0.859] |
| `babybear/poseidon2-air-chain-2` | 8 | 9 | 4.895 / 3.632 / 2.580 | 0.526 [0.517, 0.538] | 0.711 [0.709, 0.712] | 0.800 [0.789, 0.807] |

## Verification

| Row | Basis digests over clean attempts |
|---|---|
| `babybear/poseidon2-air-chain-1` | consistent (1) |
| `babybear/poseidon2-air-chain-2` | consistent (1) |
| `m31/cyclic-5` | consistent (1) |
| `m31/cyclic-7` | consistent (1) |
| `m31/katsura-11` | consistent (1) |
| `m31/katsura-7` | consistent (1) |
