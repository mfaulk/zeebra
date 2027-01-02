# #2755 tables

Section A is `research/2277-combined/tables.py tables records.jsonl.gz` (the A/B); section B is `tools/guard_protocol.py gate --num cand --den z0 --floor research/2752-baseline/floor.json screen-records.jsonl.gz` (the screen and its re-read).

## A. The A/B against Z0

## M45 S, the combined read: tables (#2277)

120 attempts, 120 complete and unflagged, 0 flagged, 1865 s (0.52 h) of child wall against a budget of 21600 s.

### 0. Ledger

| Job | Id | Mode | Attempts | Complete and unflagged | Child wall (s) | Hours |
|---|---|---|--:|--:|--:|--:|
| `m49-c-second-ab` | `2a1e5dc23918` | dev | 120 | 120 | 1865 | 0.52 |
| **total** | | | 120 | 120 | 1865 | 0.52 |

### 1. Ratios

`cand` is the candidate tree with no flag, `ranked` the same binary under `--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0. Seconds are medians of the engine's `call_ns`. Gate: *over* is a median above 1.02; **FAIL** is an interval wholly above it; **PEAK** is a median peak ratio above 1.1 or a pair above 1.25.

#### F1: AIR chain heights 1–4, basis (`air`)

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

#### Bilinear 4×12: T32 ÷ T8, paired by repetition

| Row | Arm | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|

### 2. Verification

| Group | Row | Basis or lex digest across arms and clean attempts | Point | Ranked rule in the census |
|---|---|---|---|---|
| `air` | `babybear/poseidon2-air-chain-1` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-2` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-3` | one digest (2 arms) | - | - |
| `air` | `babybear/poseidon2-air-chain-4` | one digest (2 arms) | - | - |

### 3. Not timed

Every attempt completed unflagged.

## B. The guard gate

| Row | Workers | Default links, `cand` ÷ `z0` [95%] (pairs) | Layout-averaged [95%] (pairs) | Spread | Limit | Stage | Outcome |
|---|--:|--:|--:|--:|--:|---|---|
| `babybear/eco-12` | 1 | 1.002 [0.991, 1.019] (3) | - | - | - | screen | pass |
| `babybear/eco-12` | 8 | 0.988 [0.985, 0.990] (3) | - | - | - | screen | pass |
| `babybear/eco-12` | 32 | 0.996 [0.991, 1.003] (3) | - | - | - | screen | pass |
| `babybear/eco-13` | 1 | 0.992 [0.987, 0.997] (3) | - | - | - | screen | pass |
| `babybear/eco-13` | 8 | 1.002 [0.994, 1.002] (3) | - | - | - | screen | pass |
| `babybear/eco-13` | 32 | 0.995 [0.972, 1.005] (3) | - | - | - | screen | pass |
| `babybear/eco-14` | 1 | 0.996 [0.994, 1.000] (3) | - | - | - | screen | pass |
| `babybear/eco-14` | 8 | 1.009 [1.001, 1.010] (3) | - | - | - | screen | pass |
| `babybear/eco-14` | 32 | 0.999 [0.995, 1.006] (4) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-11` | 1 | 0.999 [0.990, 1.001] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-11` | 8 | 1.009 [1.003, 1.009] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-11` | 32 | 1.007 [0.972, 1.056] (4) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-12` | 1 | 1.002 [0.992, 1.003] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-12` | 8 | 0.982 [0.965, 0.988] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-12` | 32 | 1.014 [1.006, 1.017] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-13` | 1 | 0.982 [0.979, 0.992] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-13` | 8 | 0.981 [0.976, 0.981] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-13` | 32 | 0.989 [0.985, 1.003] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-14` | 1 | 0.976 [0.972, 0.982] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-14` | 8 | 0.979 [0.974, 0.982] (3) | - | - | - | screen | pass |
| `babybear/gen-chandrasekhar-h-14` | 32 | 0.999 [0.997, 1.000] (3) | - | - | - | screen | pass |
| `babybear/katsura-12` | 1 | 0.976 [0.976, 0.997] (3) | - | - | - | screen | pass |
| `babybear/katsura-12` | 8 | 1.002 [0.993, 1.021] (3) | - | - | - | screen | pass |
| `babybear/katsura-12` | 32 | 1.009 [0.991, 1.011] (3) | - | - | - | screen | pass |
| `babybear/katsura-13` | 1 | 0.995 [0.993, 0.995] (3) | - | - | - | screen | pass |
| `babybear/katsura-13` | 8 | 0.989 [0.987, 0.993] (3) | - | - | - | screen | pass |
| `babybear/katsura-13` | 32 | 0.994 [0.993, 1.015] (3) | - | - | - | screen | pass |
| `babybear/mq-full-11-s0` | 1 | 0.871 [0.870, 0.873] (3) | - | - | - | screen | pass |
| `babybear/mq-full-11-s0` | 8 | 0.965 [0.962, 0.974] (3) | - | - | - | screen | pass |
| `babybear/mq-full-11-s0` | 32 | 0.993 [0.982, 0.995] (3) | - | - | - | screen | pass |
| `babybear/mq-full-12-s0` | 1 | 0.697 [0.685, 0.702] (3) | - | - | - | screen | pass |
| `babybear/mq-full-12-s0` | 8 | 0.771 [0.767, 0.784] (3) | - | - | - | screen | pass |
| `babybear/mq-full-12-s0` | 32 | 0.910 [0.900, 0.920] (3) | - | - | - | screen | pass |
| `babybear/noon-10` | 1 | 0.957 [0.954, 0.962] (3) | - | - | - | screen | pass |
| `babybear/noon-10` | 8 | 0.985 [0.984, 0.991] (3) | - | - | - | screen | pass |
| `babybear/noon-10` | 32 | 0.989 [0.977, 0.993] (3) | - | - | - | screen | pass |
| `babybear/noon-9` | 1 | 0.973 [0.936, 0.989] (3) | - | - | - | screen | pass |
| `babybear/noon-9` | 8 | 0.994 [0.991, 1.002] (3) | - | - | - | screen | pass |
| `babybear/noon-9` | 32 | 1.003 [0.992, 1.005] (3) | - | - | - | screen | pass |
| `w59/eco-12` | 1 | 0.999 [0.996, 1.000] (3) | - | - | - | screen | pass |
| `w59/eco-12` | 8 | 1.006 [0.999, 1.007] (3) | - | - | - | screen | pass |
| `w59/eco-12` | 32 | 0.995 [0.992, 1.015] (4) | - | - | - | screen | pass |
| `w59/eco-13` | 1 | 1.000 [0.997, 1.000] (3) | - | - | - | screen | pass |
| `w59/eco-13` | 8 | 0.997 [0.995, 0.998] (3) | - | - | - | screen | pass |
| `w59/eco-13` | 32 | 0.999 [0.997, 1.001] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-11` | 1 | 0.991 [0.986, 0.996] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-11` | 8 | 0.999 [0.998, 1.011] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-11` | 32 | 1.002 [0.997, 1.030] (4) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-12` | 1 | 1.010 [1.001, 1.015] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-12` | 8 | 1.002 [0.998, 1.003] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-12` | 32 | 1.010 [0.995, 1.010] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-13` | 1 | 0.992 [0.990, 0.996] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-13` | 8 | 0.988 [0.986, 0.991] (3) | - | - | - | screen | pass |
| `w59/gen-chandrasekhar-h-13` | 32 | 0.992 [0.987, 0.992] (3) | - | - | - | screen | pass |
| `w59/katsura-12` | 1 | 0.997 [0.985, 1.005] (3) | - | - | - | screen | pass |
| `w59/katsura-12` | 8 | 0.998 [0.995, 1.001] (3) | - | - | - | screen | pass |
| `w59/katsura-12` | 32 | 0.985 [0.978, 1.000] (3) | - | - | - | screen | pass |
| `w59/katsura-13` | 1 | 1.006 [0.998, 1.009] (3) | - | - | - | screen | pass |
| `w59/katsura-13` | 8 | 0.998 [0.997, 1.001] (3) | - | - | - | screen | pass |
| `w59/katsura-13` | 32 | 0.998 [0.990, 1.003] (3) | - | - | - | screen | pass |
| `w59/mq-full-11-s0` | 1 | 0.996 [0.993, 0.998] (3) | - | - | - | screen | pass |
| `w59/mq-full-11-s0` | 8 | 1.000 [0.998, 1.000] (3) | - | - | - | screen | pass |
| `w59/mq-full-11-s0` | 32 | 0.993 [0.983, 1.025] (3) | - | - | - | screen | pass |
| `w59/mq-full-12-s0` | 1 | 0.994 [0.991, 0.998] (3) | - | - | - | screen | pass |
| `w59/mq-full-12-s0` | 8 | 1.000 [0.996, 1.000] (3) | - | - | - | screen | pass |
| `w59/mq-full-12-s0` | 32 | 0.993 [0.985, 0.993] (3) | - | - | - | screen | pass |
| `w59/noon-10` | 1 | 0.971 [0.966, 0.972] (3) | - | - | - | screen | pass |
| `w59/noon-10` | 8 | 0.986 [0.983, 0.997] (3) | - | - | - | screen | pass |
| `w59/noon-10` | 32 | 1.000 [0.983, 1.001] (3) | - | - | - | screen | pass |
| `w59/noon-9` | 1 | 0.966 [0.966, 0.982] (3) | - | - | - | screen | pass |
| `w59/noon-9` | 8 | 0.990 [0.990, 1.004] (3) | - | - | - | screen | pass |
| `w59/noon-9` | 32 | 1.015 [0.992, 1.020] (3) | - | - | - | screen | pass |

- 1 workers, 24 cells: geometric mean 0.9701 against 1.01, set pass; 24 pass.
- 8 workers, 24 cells: geometric mean 0.9829 against 1.01, set pass; 24 pass.
- 32 workers, 24 cells: geometric mean 0.9948 against 1.01, set pass; 24 pass.
