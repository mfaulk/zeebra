## Sparse-arm products by run length (deterministic)

| Row | Sparse ÷ lane products | Applications | Runs | Mean run | 1 | 2 | 3 | 4–7 | 8–15 | 16–31 | 32–63 | ≥ 64 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12@m31 | 0.900 | 3,153,033 | 169,452,757 | 3.06 | 6.2% | 18.2% | 21.1% | 47.2% | 5.9% | 1.1% | 0.4% | 0.0% |
| eco-13@m31 | 0.941 | 13,845,001 | 1,273,075,683 | 3.18 | 5.1% | 17.4% | 20.7% | 48.5% | 7.5% | 0.5% | 0.2% | 0.0% |
| katsura-12@m31 | 0.610 | 1,061,907 | 174,400,537 | 5.08 | 4.8% | 6.2% | 8.5% | 28.5% | 15.0% | 27.2% | 9.8% | 0.0% |
| gen-chandrasekhar-h-12@m31 | 0.897 | 4,201,218 | 517,065,496 | 2.58 | 18.1% | 12.7% | 15.1% | 40.5% | 9.9% | 2.6% | 0.5% | 0.5% |
| mq-full-11-s0@m31 | 0.027 | 114,975 | 2,651,077 | 17.47 | 2.6% | 0.0% | 0.0% | 1.3% | 12.7% | 6.6% | 27.9% | 48.8% |

## Share of sparse-arm products in runs of at least 4, 8 and 16 columns

| Row | Family | ≥ 4 | ≥ 8 | ≥ 16 | ≥ 8 at least half |
|---|---|---:|---:|---:|---|
| eco-12@m31 | Eco | 54.5% | 7.4% | 1.5% | no |
| eco-13@m31 | Eco | 56.8% | 8.2% | 0.8% | no |
| katsura-12@m31 | Katsura | 80.5% | 52.0% | 37.0% | yes |
| gen-chandrasekhar-h-12@m31 | Chandrasekhar-H | 54.1% | 13.6% | 3.7% | no |
| mq-full-11-s0@m31 | dense MQ | 97.3% | 96.0% | 83.3% | yes |

Go rule (≥ 8 holds at least half on two families): families passing: Katsura, dense MQ; met.

## What runs of 8 or more could save (#1414's `arms` shares, median of 3)

| Row | Sparse arm, of the call | Of it, products in runs ≥ 8 | Bound: runs free | Bound: runs 4× faster |
|---|---:|---:|---:|---:|
| eco-12@m31 | 44.0% | 7.4% | 1.03× | 1.02× |
| eco-13@m31 | 58.0% | 8.2% | 1.05× | 1.04× |
| katsura-12@m31 | 41.1% | 52.0% | 1.27× | 1.19× |
| gen-chandrasekhar-h-12@m31 | 33.9% | 13.6% | 1.05× | 1.04× |
| mq-full-11-s0@m31 | 3.2% | 96.0% | 1.03× | 1.02× |
