SHA-256 of runs.jsonl.gz is `13da1e90a4ffb9772ca281165056005767bc30a62765b8b0a3bb373d70ffb559`.

| Fixture | Arm | Dimension | Route | Attempts | Fallback |
|---|---|---|---|---|---|
| powers | wiedemann | 3125 | Classical | 1 | NonCyclicProjection |
| cyclic-7 | wiedemann | 924 | Classical | 1 | NonCyclicProjection |
| wd-4-8 | wiedemann | 4096 | Wiedemann | 1 | — |
| powers | adaptive | 3125 | Classical | 1 | NonCyclicProjection |
| cyclic-7 | adaptive | 924 | Classical | 1 | NonCyclicProjection |
| wd-4-8 | adaptive | 4096 | Wiedemann | 1 | — |

| Attempts | Rows | Wiedemann successes | Scalar µs | Pair µs | Scalar / pair |
|---|---|---|---|---|---|
| 1 | 15 | 15 | — | — | — |
| 2 | 7 | 7 | 120.1 | 180.5 | 0.666 |
| 3 | 10 | 4 | 322.6 | 257.4 | 1.253 |

Across all retries the ratio of sums is 1.011×.
