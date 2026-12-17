# #2201 tables

108 attempts, 108 complete and unflagged, 0 flagged, 0.00 h of child wall.

## Call, paired per repetition (engine `call_ns`, unstaged arms)

| Row | Workers | Pairs | Before (s) | Fix (s) | Fix ÷ before [95%] | Verdict at 1.02 | #1936 ÷ before |
|---|--:|--:|--:|--:|--:|---|--:|
| `m31/cyclic-5` | 1 | 27 | 0.001 | 0.001 | 1.000 [0.996, 1.006] | no-regression | - |
| `m31/cyclic-5` | 8 | 27 | 0.001 | 0.001 | 1.005 [0.996, 1.015] | no-regression | - |

Worst fix ÷ before medians: `m31/cyclic-5` at 8 workers 1.005 (upper 1.015); `m31/cyclic-5` at 1 workers 1.000 (upper 1.006).

## Staged arms: the pair update (`pairs_ns`) and the staged call

| Row | Workers | Pairs | Pair update before / #1936 / fix (s) | Fix ÷ before [95%] | Fix ÷ #1936 [95%] | Staged call fix ÷ before [95%] |
|---|--:|--:|--:|--:|--:|--:|

## Verification

| Row | Basis digests over clean attempts |
|---|---|
| `m31/cyclic-5` | consistent (1) |
