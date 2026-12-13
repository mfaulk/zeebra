**Measured at:** counts `af0b488b`, live read `adcfba20`. [Protocol](README.md).

SHA-256 of runs.jsonl.gz is `3ebd0dd1c8711f3b913984fa8d5b7080c92eac230cd39a629b9126f58d086d03`.

| Row | Rows | Columns | Entries | Products | Products/entry | Entries/column | Pack |
|---|---|---|---|---|---|---|---|
| noon-6@gf32003 | 187 | 881 | 13,090 | 4,726 | 0.36 | 14.9 | no |
| noon-7@gf32003 | 495 | 2,592 | 75,959 | 55,122 | 0.73 | 29.3 | no |
| noon-8@gf32003 | 1,338 | 7,646 | 454,833 | 584,751 | 1.29 | 59.5 | no |
| noon-9@gf32003 | 3,682 | 22,639 | 2,788,026 | 5,858,772 | 2.10 | 123.2 | no |
| gamba/minrank_d_3_p_2_q_7_r_2-15 | 1,212 | 6,315 | 5,300,631 | 471,732,002 | 89.00 | 839.4 | yes |
| gamba/minrank_d_3_p_2_q_8_r_2-15 | 3,885 | 21,381 | 57,754,073 | 15,623,029,082 | 270.51 | 2701.2 | yes |
| mq-dense-18-s18@gf31 | 18 | 19 | 184 | 895 | 4.86 | 9.7 | no |
| mq-dense-20-s20@gf31 | 20 | 21 | 222 | 1,192 | 5.37 | 10.6 | no |
| katsura-11@gf32003 | 537 | 1,561 | 387,357 | 1,429,853 | 3.69 | 248.1 | no |
| eco-12@gf32003 | 2,229 | 3,253 | 471,878 | 23,058,699 | 48.87 | 145.1 | no |

| Noon-7 | Allocations | Requested bytes | Workspaces | Payload bytes | Charged bytes | Lane batches | Call ms | Sweep stage ms |
|---|---|---|---|---|---|---|---|---|
| off | 29,436 | 25,999,601 | 13 | 124,460 | 125,476 | 0 | 18.490 | 1.825 |
| never | 29,436 | 25,999,601 | 13 | 124,460 | 125,476 | 0 | 18.410 | 1.828 |
| default | 29,436 | 25,999,601 | 13 | 124,460 | 125,476 | 0 | 18.734 | 1.835 |
| pack | 30,917 | 27,093,217 | 13 | 124,460 | 125,476 | 0 | 19.169 | 2.410 |
| gate | 29,436 | 25,999,601 | 13 | 124,460 | 125,476 | 0 | 18.414 | 1.829 |

| MinRank | Arm | Call s | Final stage s | Basis SHA-256 prefix |
|---|---|---|---|---|
| gamba/minrank_d_3_p_2_q_7_r_2-15 | default | 2.551 | 0.919 | `dbdcf3f71d882c47` |
| gamba/minrank_d_3_p_2_q_7_r_2-15 | gate | 1.767 | 0.104 | `dbdcf3f71d882c47` |
| gamba/minrank_d_3_p_2_q_8_r_2-15 | default | 76.522 | 28.834 | `5920f1052b47a0d9` |
| gamba/minrank_d_3_p_2_q_8_r_2-15 | gate | 49.800 | 2.160 | `5920f1052b47a0d9` |
