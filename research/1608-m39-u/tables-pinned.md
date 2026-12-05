## Pinned read: `row_reuse` against Z0

Job `eac8e2bde019`: 312 attempts, 312 completed, 2 flagged (bench clock kHz is off the session median ×2); void: False. First attempt 2026-12-05T11:16:24.221Z, last ended 2026-12-05T11:49:10.806Z.

Basis digests: one a row across every arm.

Work counters across the two configurations: one set a row.

### `reuse`

| Row | `z0` (s) | `z0 ÷ arm` [95%] | pairs | `z0` peak RSS (MiB) | arm (MiB) | arm ÷ `z0` | Terms served | Buffer peak (MiB) |
|---|--:|---|--:|--:|--:|--:|--:|--:|
| m31/katsura-12 | 1.512 | 1.034 [1.028, 1.041] | 13 | 164 | 170 | 1.034 | 65% | 11 |
| m31/katsura-13 | 11.806 | 1.043 [1.039, 1.047] | 13 | 678 | 696 | 1.027 | 68% | 43 |
| m31/mq-full-11-s0 | 0.896 | 1.039 [1.033, 1.047] | 13 | 149 | 151 | 1.015 | 58% | 5 |
| m31/mq-full-12-s0 | 6.199 | 1.016 [1.010, 1.020] | 13 | 492 | 509 | 1.034 | 60% | 19 |
| m31/noon-9 | 0.907 | 1.007 [1.000, 1.009] | 13 | 223 | 225 | 1.009 | 25% | 5 |
| w59/katsura-12 | 2.454 | 1.024 [1.021, 1.028] | 13 | 157 | 162 | 1.034 | 65% | 11 |
| w59/mq-full-11-s0 | 2.776 | 1.016 [1.014, 1.019] | 13 | 147 | 150 | 1.024 | 58% | 5 |
| w59/eco-12 | 1.319 | 1.027 [1.018, 1.037] | 11 | 58 | 58 | 1.008 | 52% | 4 |

| Family at 2^31 − 1 | Rows | Geometric mean of `z0 ÷ arm` | Worst row | Passes 1.05 |
|---|--:|--:|---|---|
| Katsura | 2 | 1.038 | 1.034 (m31/katsura-12) | no |
| dense MQ | 2 | 1.028 | 1.016 (m31/mq-full-12-s0) | no |
| Noon | 1 | 1.007 | 1.007 (m31/noon-9) | no |

Speed: 0 families at the bar (none); needs 2: fail. 64-bit guard: pass. Memory within 1.10: pass. Fewer than 9 clean pairs: no row. **Verdict: reject.**

### `reuse-pk`

| Row | `z0` (s) | `z0 ÷ arm` [95%] | pairs | `z0` peak RSS (MiB) | arm (MiB) | arm ÷ `z0` | Terms served | Buffer peak (MiB) |
|---|--:|---|--:|--:|--:|--:|--:|--:|
| m31/katsura-12 | 1.512 | 1.044 [1.041, 1.058] | 13 | 164 | 172 | 1.046 | 65% | 11 |
| m31/katsura-13 | 11.806 | 1.059 [1.052, 1.061] | 13 | 678 | 699 | 1.031 | 68% | 43 |
| m31/mq-full-11-s0 | 0.896 | 1.051 [1.048, 1.060] | 13 | 149 | 152 | 1.019 | 58% | 5 |
| m31/mq-full-12-s0 | 6.199 | 1.023 [1.019, 1.026] | 13 | 492 | 509 | 1.035 | 60% | 19 |
| m31/noon-9 | 0.907 | 0.985 [0.980, 0.991] | 13 | 223 | 238 | 1.072 | 25% | 5 |
| w59/katsura-12 | 2.454 | 1.031 [1.028, 1.034] | 13 | 157 | 163 | 1.040 | 65% | 11 |
| w59/mq-full-11-s0 | 2.776 | 1.021 [1.015, 1.024] | 13 | 147 | 151 | 1.034 | 58% | 5 |
| w59/eco-12 | 1.319 | 1.030 [1.023, 1.036] | 13 | 58 | 59 | 1.024 | 52% | 4 |

| Family at 2^31 − 1 | Rows | Geometric mean of `z0 ÷ arm` | Worst row | Passes 1.05 |
|---|--:|--:|---|---|
| Katsura | 2 | 1.051 | 1.044 (m31/katsura-12) | yes |
| dense MQ | 2 | 1.037 | 1.023 (m31/mq-full-12-s0) | no |
| Noon | 1 | 0.985 | 0.985 (m31/noon-9) | no |

Speed: 1 families at the bar (Katsura); needs 2: fail. 64-bit guard: pass. Memory within 1.10: pass. Fewer than 9 clean pairs: no row. **Verdict: reject.**

