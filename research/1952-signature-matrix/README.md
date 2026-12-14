# Signature matrix inputs (#1952)

Use the [capture and replay commands](../../docs/guide/f4-matrix-files.md#signature-claim-matrices).
These are input recipes. The two MQ-20 sizes refer to degrees 5 and 6
on each field. Confirm the printed degree before a timing comparison.
The largest captures belong on the bench host.

| Case | Field | Input | Batch |
|---|---|---|---|
| mq20-31 | GF(31) | planted dense MQ-20 | 4, 5 |
| mq20-m31 | Mersenne31 | planted dense MQ-20 | 4, 5 |
| minrank | GF(32003) | gamba MinRank d=3, p=2, q=8, r=2 | 9 |
| mq12 | BabyBear | planted dense MQ-12 | 3 |
| mq14 | BabyBear | planted dense MQ-14 | 3 |
| katsura12 | BabyBear | benchmark_systems::katsura | 4 |
| eco13 | BabyBear | benchmark_systems::eco | 4 |

All runs use grevlex in generator order. MQ uses `dense_mq_instance`
with seed N, 2N equations and planted=true, matching #1787 on MQ-20.
For MinRank set `ZEEBRA_MINRANK` to
`minrank_d_3_p_2_q_8_r_2-15.txt` from the
[fixture source](../../docs/research/minrank-fixtures.md).
The driver checks the #1787 SHA-256 before parsing.

The acceptance test is a replay time within 5% of the recorded claim
time on each pinned batch, after exact row verification. Compare the
same band setting and worker count. A single laptop run does not
establish that result. Keep generated files out of version control.
