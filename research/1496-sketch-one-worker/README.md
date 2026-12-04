# #1496: the sketch zero test on `main`, one worker only (laptop stage)

The data behind [`docs/research/m38-sketch-one-worker.md`](../../docs/research/m38-sketch-one-worker.md).

## Rows the batch gate was not tuned on

Declared before any of them was run. The gate (`SketchZeros::min_reuse`, `sample`) was shaped on
Eco-12, Eco-13, Katsura-12, Chandrasekhar-H 12, dense MQ 11 and 12, and Noon-9 at 2^31 − 1 and
2^64 − 59 (`research/1496-lane-sketch/`). These rows were not looked at in shaping it:

| Row | Variables | Source | Why |
|---|---:|---|---|
| `gen-chandrasekhar-h-11` | 11 | public corpus | a tuned family, one size down |
| `gen-chandrasekhar-h-13` | 13 | public corpus | a tuned family, one size up |
| `mq-full-13-s0` | 13 | M37 panel, frontier | a tuned family, one size up |
| `gen-phosphorylation-3` | 12 | public corpus | a family not tuned on |
| `sd-hairer-2` | 13 | public corpus | a family not tuned on |
| `sd-verschelde-chemkin` | 13 | public corpus | a family not tuned on |
| `sd-signaltheory-f744` | 12 | public corpus | a family not tuned on |
| `sd-singular-schwarz-11` | 11 | public corpus | a family not tuned on |
| `sd-robot-romin` | 12 | public corpus | a family not tuned on |

Each at 2^31 − 1 (`@p31` in `research/m34-public-corpus/catalog.json`) and 2^64 − 59 (`@p64`), the
exact arm and the default gate at seed 1, one worker, a wall of 900 s. The variable counts are the
narrow harness's shapes (`m34-narrow-shapes`, #1574). A row whose exact arm does not finish inside
the wall is reported as not read, not dropped.
