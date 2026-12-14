Records: `runs.jsonl.gz`, 6 attempts, SHA-256 `c1ed7fe4bff90c057b89d68aa9b487d2c86eee306dcb0da6841412c739830c43`.

| Attempt | Workers | Status | Flagged | Process wall, s | Call, s | Solver peak, GiB | Cgroup peak, GiB | `rest_load` | `load1` | Bench foreign | Worst sibling | Mode wait, s | Clock, MHz |
|---|--:|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `cf92af6a3f4e:0:0` | 32 | ok | no | 60.58 | 18.71 | 10.54 | 10.57 | 1.01 | 5.53 | 0.25% | 0.26% | 1 | 3515 |
| `cf92af6a3f4e:1:0` | 56 | ok | no | 56.21 | 15.35 | 10.54 | 10.58 | 0.52 | 6.51 | 0.27% | 0.16% | 1 | 2953 |
| `cf92af6a3f4e:2:0` | 32 | ok | no | 60.59 | 18.34 | 10.54 | 10.57 | 0.61 | 5.99 | 0.22% | 0.08% | 1 | 3569 |
| `cf92af6a3f4e:3:0` | 56 | ok | no | 57.66 | 16.05 | 10.54 | 10.58 | 0.67 | 10.88 | 0.27% | 0.12% | 1 | sampled |
| `cf92af6a3f4e:4:0` | 32 | ok | no | 58.73 | 18.24 | 10.54 | 10.57 | 0.28 | 9.29 | 0.22% | 0.13% | 1 | 3558 |
| `cf92af6a3f4e:5:0` | 56 | ok | no | 58.11 | 16.59 | 10.53 | 10.58 | 0.78 | 7.44 | 0.29% | 0.19% | 1 | 3029 |

| Job | Workers | Unflagged of | Median wall, s | Min–max, s | Spread | Median call, s | Call spread | Largest solver peak, GiB | Digests |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| `cf92af6a3f4e` | 32 | 3 of 3 | 60.58 | 58.73–60.59 | 3.07% | 18.34 | 2.56% | 10.54 | `a9298cc59dc6` |
| `cf92af6a3f4e` | 56 | 3 of 3 | 57.66 | 56.21–58.11 | 3.28% | 16.05 | 7.74% | 10.54 | `a9298cc59dc6` |

| Job | Repetition | 56 ÷ 32 process wall | 56 ÷ 32 call | 56 ÷ 32 solver peak |
|---|--:|--:|--:|--:|
| `cf92af6a3f4e` | 0 | 0.928 | 0.820 | 1.000 |
| `cf92af6a3f4e` | 1 | 0.952 | 0.875 | 1.000 |
| `cf92af6a3f4e` | 2 | 0.989 | 0.910 | 0.999 |
| `cf92af6a3f4e` | median of 3 | 0.952 | 0.875 | 1.000 |
