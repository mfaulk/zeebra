## 0. Jobs

| Job | Label | Mode | CPUs | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |
|---|---|---|---|--:|--:|--:|--:|---|
| `8f716f7b373c` | m43-n-n-w32 | publication | 8-39 | 36 | 36 | 0 | 4.0 | 1–2 |
| `8a6fe97c91de` | m43-n-n-w8-w16 | publication | 8-39 | 24 | 24 | 0 | 5.3 | 0–2 |
| `80bc97499c09` | m43-n-n-w1 | publication | 8-39 | 2 | 2 | 0 | 3.4 | 0–0 |

Child wall in all: 0.21 hours.

## 1. Cells

| Row | Workers | Arm | Kept / run | Call (s) | Remainder (s) | Criteria (s) | Pairs (s) | Team (s) | Peak GiB | Route | Digests |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|---|---|
| `gf31/mq-dense-20-s20` | 1 | stages | 1 / 1 | 82.2517 | 6.11 | 5.30 | 0.51 | 0.00 | 0.65 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | stages | 3 / 3 | 12.724 | 1.23 | 0.69 | 0.23 | 0.43 | 0.73 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | wall | 3 / 3 | 12.581 | – | – | – | – | 0.73 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | stages | 3 / 3 | 7.910 | 1.13 | 0.59 | 0.23 | 0.26 | 0.89 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | wall | 3 / 3 | 7.822 | – | – | – | – | 0.87 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | stages | 9 / 9 | 5.373 | 1.09 | 0.56 | 0.22 | 0.21 | 0.90 | Signature | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | wall | 9 / 9 | 5.349 | – | – | – | – | 0.90 | Signature | ad533735dd05 |
| `m31/mq-dense-20-s20` | 1 | stages | 1 / 1 | 120.7748 | 6.08 | 5.25 | 0.49 | 0.00 | 1.09 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | stages | 3 / 3 | 20.103 | 1.26 | 0.69 | 0.21 | 0.42 | 1.24 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | wall | 3 / 3 | 19.959 | – | – | – | – | 1.25 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | stages | 3 / 3 | 11.722 | 1.13 | 0.59 | 0.20 | 0.26 | 1.27 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | wall | 3 / 3 | 11.559 | – | – | – | – | 1.22 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | stages | 9 / 9 | 7.871 | 1.12 | 0.55 | 0.21 | 0.21 | 1.55 | Signature | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | wall | 9 / 9 | 7.768 | – | – | – | – | 1.55 | Signature | 0446f6014289 |

## 2. Ratios, paired by repetition inside a job

| Row | Workers | Arm ÷ baseline | Pairs | Call: median [95% interval] | min–max | Peak memory: median ratio | Remainder: median ratio |
|---|--:|---|--:|---|---|--:|--:|
| `gf31/mq-dense-20-s20` | 8 | stages ÷ wall | 3 | 1.011 [1.010, 1.011] | 1.010–1.011 | 1.000 | – |
| `gf31/mq-dense-20-s20` | 16 | stages ÷ wall | 3 | 1.011 [1.008, 1.015] | 1.008–1.015 | 1.000 | – |
| `gf31/mq-dense-20-s20` | 32 | stages ÷ wall | 9 | 1.004 [0.995, 1.042] | 0.990–1.047 | 0.999 | – |
| `m31/mq-dense-20-s20` | 8 | stages ÷ wall | 3 | 1.008 [1.007, 1.008] | 1.007–1.008 | 0.974 | – |
| `m31/mq-dense-20-s20` | 16 | stages ÷ wall | 3 | 1.015 [1.010, 1.016] | 1.010–1.016 | 1.022 | – |
| `m31/mq-dense-20-s20` | 32 | stages ÷ wall | 9 | 1.011 [0.984, 1.037] | 0.983–1.037 | 0.999 | – |

## 3. Digests

2 rows completed an attempt; 2 returned one basis digest from every arm and count.
