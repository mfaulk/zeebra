# M45 S, the combined read: tables (#2277)

120 attempts, 120 complete and unflagged, 0 flagged, 1865 s (0.52 h) of child wall against a budget of 21600 s.

## 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `m49-c-second-ab` | `2a1e5dc23918` | dev | 120 | 120 | 1865 | 0.52 |
| **total** | | | 120 | 120 | 1865 | 0.52 |

## 1. Ratios

`cand` is the candidate tree with no flag, `ranked` the same binary under `--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

### F1: AIR chain heights 1–4, basis (`air`)

| Row | Workers | Ratio | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Worst pair | Peak ratio (median / worst) | Gate |
|---|--:|---|--:|--:|--:|--:|--:|--:|---|
| `babybear/poseidon2-air-chain-1` | 1 | `cand` ÷ `z0` | 5 | 0.220 | 0.174 | 0.789 [0.772, 0.795] | 0.795 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-1` | 8 | `cand` ÷ `z0` | 5 | 0.177 | 0.114 | 0.646 [0.638, 0.650] | 0.650 | 1.000 / 1.001 | pass |
| `babybear/poseidon2-air-chain-1` | 32 | `cand` ÷ `z0` | 5 | 0.177 | 0.111 | 0.632 [0.619, 0.643] | 0.643 | 1.001 / 1.002 | pass |
| `babybear/poseidon2-air-chain-2` | 1 | `cand` ÷ `z0` | 5 | 0.710 | 0.519 | 0.731 [0.728, 0.733] | 0.733 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-2` | 8 | `cand` ÷ `z0` | 5 | 0.626 | 0.377 | 0.603 [0.600, 0.606] | 0.606 | 1.000 / 1.001 | pass |
| `babybear/poseidon2-air-chain-2` | 32 | `cand` ÷ `z0` | 5 | 0.620 | 0.358 | 0.576 [0.570, 0.589] | 0.589 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-3` | 1 | `cand` ÷ `z0` | 5 | 1.540 | 1.015 | 0.659 [0.654, 0.663] | 0.663 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-3` | 8 | `cand` ÷ `z0` | 5 | 1.387 | 0.754 | 0.543 [0.532, 0.545] | 0.545 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-3` | 32 | `cand` ÷ `z0` | 5 | 1.364 | 0.708 | 0.519 [0.514, 0.523] | 0.523 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 1 | `cand` ÷ `z0` | 5 | 2.776 | 1.747 | 0.629 [0.618, 0.637] | 0.637 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 8 | `cand` ÷ `z0` | 5 | 2.509 | 1.355 | 0.541 [0.536, 0.543] | 0.543 | 1.000 / 1.000 | pass |
| `babybear/poseidon2-air-chain-4` | 32 | `cand` ÷ `z0` | 5 | 2.474 | 1.260 | 0.507 [0.506, 0.519] | 0.519 | 1.000 / 1.000 | pass |

- `cand` ÷ `z0`: 12 cells; worst 0.789 (`babybear/poseidon2-air-chain-1` at 1); 0 over 1.02, 0 with the interval above it; worst median peak 1.001, worst pair peak 1.002.

### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|

## 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - | - |

## 3. Not timed

Every attempt completed unflagged.
