# M43 I: integration tables (#1911)

Written by `tables.py tables` from `records.jsonl.gz`; the note is [`docs/research/m43-i-integration.md`](../../docs/research/m43-i-integration.md). `zeebra-f` is the final tree and `zeebra-z0` is Z0 `9b61b171`, both `--release`; grobx 0.202.1 `0ac297af`, msolve 0.11.0. The commit of the final tree is in the README beside this file.

## 0. Jobs

| Job | Label | Mode | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |
|---|---|---|--:|--:|--:|--:|---|
| `89ea8e592851` | m43-i-level | publication | 54 | 54 | 0 | 10.5 | 0.2–1.4 |
| `a027fd7a1b91` | m43-i-stages | publication | 12 | 12 | 0 | 2.3 | 0.1–0.6 |
| `26fdca12b8a0` | m43-i-grobx-mode | dev | 6 | 6 | 0 | 1.2 | 0.1–0.6 |
| `2979722ad821` | m43-i-l-memory | publication | 18 | 18 | 0 | 10.4 | 0.2–0.7 |
| `6d77c1630052` | m43-i-level-heldout | publication | 27 | 27 | 0 | 5.4 | 0.1–1.0 |

Child wall in all: 0.50 hours.

## 1. Cells

Median library call in seconds over the kept attempts (kept / run); peak is the largest attempt's, GiB.

| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB |
|---|---|--:|--:|--:|--:|--:|
| `gf31/mq-dense-20-s1020` | grobx-gb | – | – | – | 10.57 (9/9) | 0.29 |
| `gf31/mq-dense-20-s1020` | zeebra-f | – | – | – | 5.29 (9/9) | 0.88 |
| `gf31/mq-dense-20-s1020` | zeebra-z0 | – | – | – | 19.36 (9/9) | 0.87 |
| `gf31/mq-dense-20-s20` | grobx-gb | – | – | – | 10.64 (12/12) | 0.29 |
| `gf31/mq-dense-20-s20` | zeebra-f | – | 12.63 (9/9) | – | 5.26 (9/9) | 0.90 |
| `gf31/mq-dense-20-s20` | zeebra-f-stages | – | – | – | 5.44 (3/3) | 0.90 |
| `gf31/mq-dense-20-s20` | zeebra-z0 | – | 56.27 (9/9) | – | 19.51 (9/9) | 0.87 |
| `gf31/mq-dense-20-s20` | zeebra-z0-stages | – | – | – | 19.83 (3/3) | 0.87 |
| `m31/mq-dense-20-s20` | grobx-gb | – | – | – | 13.27 (12/12) | 0.33 |
| `m31/mq-dense-20-s20` | zeebra-f | – | – | – | 7.84 (9/9) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-f-stages | – | – | – | 7.93 (3/3) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-z0 | – | – | – | 12.74 (9/9) | 1.55 |
| `m31/mq-dense-20-s20` | zeebra-z0-stages | – | – | – | 12.96 (3/3) | 1.55 |

## 2. S32: 32 workers over 8, paired by repetition

| Row | zeebra-f (pairs) | zeebra-z0 (pairs) | grobx (pairs) | msolve (pairs) |
|---|---|---|---|---|
| `m31/mq-dense-20-s20` | not read | not read | not read | not read |
| `gf31/mq-dense-20-s20` | not read | not read | not read | not read |
| `babybear/mq-full-14-s0` | not read | not read | not read | not read |
| `goldilocks/mq-full-13-s0` | not read | not read | not read | not read |
| `gamba/gamba-minrank_d_3_p_2_q_8_r_2-15` | not read | not read | not read | not read |
| `babybear/bilinear-4x12-s1` | not read | not read | not read | not read |
| `goldilocks/poseidon2-rf2-rp3-s0` | not read | not read | not read | not read |

## 3. W at equal counts: Zeebra over the comparand, paired inside a job

| Row | Comparand | zeebra-f at 8 (pairs) | zeebra-f at 32 (pairs) | zeebra-z0 at 32 (pairs) | Fastest ÷ fastest, medians (zeebra-f at, comparand at) |
|---|---|---|---|---|---|
| `m31/mq-dense-20-s20` | grobx | – | 0.592 [0.577, 0.632] (9) | 0.952 [0.939, 1.022] (9) | 0.59 (32, 32) |
| `gf31/mq-dense-20-s20` | grobx | – | 0.491 [0.483, 0.526] (9) | 1.832 [1.791, 1.935] (9) | 0.49 (32, 32) |
| `gf31/mq-dense-20-s1020` | grobx | – | 0.497 [0.437, 0.520] (9) | 1.846 [1.605, 1.869] (9) | 0.50 (32, 32) |

## 4. The final tree over Z0, paired by repetition

| Row | Workers | Pairs | Call: median [95% interval] | min–max | Peak: median ratio | Peak: largest attempt ÷ Z0's cell | Peak final, Z0 (GiB) |
|---|--:|--:|---|---|--:|--:|---|
| `gf31/mq-dense-20-s1020` | 32 | 9 | 0.273 [0.269, 0.278] | 0.269–0.280 | 1.031 | 1.032 | 0.88, 0.85 |
| `gf31/mq-dense-20-s20` | 8 | 9 | 0.224 [0.224, 0.225] | 0.224–0.225 | 1.006 | 1.117 | 0.70, 0.69 |
| `gf31/mq-dense-20-s20` | 32 | 9 | 0.270 [0.268, 0.272] | 0.268–0.274 | 1.008 | 1.031 | 0.88, 0.87 |
| `m31/mq-dense-20-s20` | 32 | 9 | 0.617 [0.613, 0.621] | 0.610–0.635 | 1.002 | 1.003 | 1.55, 1.55 |

## 5. The remainder at 32 workers (staged arms)

| Row | Arm | Kept | Call | Elimination | Remainder | Selection | Pairs | Criteria | Extraction | Update |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `gf31/mq-dense-20-s20` | zeebra-z0-stages | 3 | 19.83 | 13.36 | 6.18 | 0.29 | 0.54 | 5.28 | 0.06 | 0.01 |
| `gf31/mq-dense-20-s20` | zeebra-f-stages | 3 | 5.44 | 4.02 | 1.10 | 0.27 | 0.23 | 0.56 | 0.02 | 0.00 |
| `m31/mq-dense-20-s20` | zeebra-z0-stages | 3 | 12.96 | 6.49 | 6.18 | 0.28 | 0.53 | 5.29 | 0.06 | 0.01 |
| `m31/mq-dense-20-s20` | zeebra-f-stages | 3 | 7.93 | 6.52 | 1.12 | 0.28 | 0.22 | 0.55 | 0.06 | 0.00 |

| Row | Pairs | Remainder, final ÷ Z0: median [95% interval] | Call, staged, final ÷ Z0 |
|---|--:|---|---|
| `gf31/mq-dense-20-s20` | 3 | 0.179 [0.175, 0.183] | 0.274 [0.269, 0.276] |
| `m31/mq-dense-20-s20` | 3 | 0.181 [0.178, 0.182] | 0.614 [0.595, 0.616] |

## 6. Guards: M40's rows, final ÷ Z0

| Row | Workers | Pairs | Call: median [95% interval] | min–max | Peak: median ratio | Peak: largest attempt ÷ Z0's cell | Peak final, Z0 (GiB) |
|---|--:|--:|---|---|--:|--:|---|


## 7. L's memory cell: planted MQ-20 at GF(31), 8 workers

- zeebra-z0: 9 attempts, MiB: 709, 711, 711, 711, 711, 711, 711, 711, 711; median 711
- zeebra-f: 9 attempts, MiB: 689, 691, 691, 692, 715, 716, 743, 769, 794; median 715

## 8. Digests

3 rows returned a digest; 3 returned one digest from every arm, count and repetition (msolve reports none).

| Row | Digest | Arms |
|---|---|---|
| `gf31/mq-dense-20-s1020` | `ec3e8a59f2cbe553` | grobx-gb, zeebra-f, zeebra-z0 |
| `gf31/mq-dense-20-s20` | `ad533735dd05288c` | grobx-gb, zeebra-f, zeebra-f-stages, zeebra-z0, zeebra-z0-stages |
| `m31/mq-dense-20-s20` | `0446f60142894f71` | grobx-gb, zeebra-f, zeebra-f-stages, zeebra-z0, zeebra-z0-stages |

