**Measured at:** Zeebra `0ac54f2b`, Apple M4 Pro, one worker. [Protocol](README.md).

SHA-256 of runs.jsonl.gz is `fe2e5792f792d2e1a6c3e2937c869aa4f11bf646677743055079363605f3c9d3`.

| Batch | Queries | High | Blind | Cached | Scan | Trie | Nodes | Children |
|---|---|---|---|---|---|---|---|---|
| 1 | 33 | 0 | 0 | 33 | 0 | 0 | 0 | 0 |
| 2 | 7,109 | 5,804 | 5,788 | 0 | 7,109 | 0 | 0 | 0 |
| 3 | 36,834 | 36,770 | 36,770 | 0 | 36,833 | 1 | 340 | 343 |
| 4 | 406,658 | 402,968 | 398,154 | 0 | 406,658 | 0 | 0 | 0 |
| All | 450,634 | 445,542 | 440,712 | 33 | 450,600 | 1 | 340 | 343 |

| Stage (s) | Run 1 | Run 2 | Run 3 | Median |
|---|---|---|---|---|
| wall | 26.0710 | 25.8736 | 25.9908 | 25.9908 |
| symbolic | 24.3908 | 24.1938 | 24.3202 | 24.3202 |
| elimination | 0.5288 | 0.5264 | 0.5264 | 0.5264 |
| selection | 0.0036 | 0.0035 | 0.0036 | 0.0036 |
| criteria | 0.8817 | 0.8829 | 0.8785 | 0.8817 |
| pairs | 0.0201 | 0.0207 | 0.0196 | 0.0201 |
| update | 0.0018 | 0.0020 | 0.0018 | 0.0018 |
| extraction | 0.0020 | 0.0021 | 0.0026 | 0.0021 |
| setup | 0.0000 | 0.0000 | 0.0000 | 0.0000 |
| other | 0.2422 | 0.2422 | 0.2381 | 0.2422 |
| intern | 16.1428 | 15.8676 | 16.0674 | 16.0674 |
| lookup | 7.3683 | 7.4482 | 7.3768 | 7.3768 |
| ordering | 0.8386 | 0.8368 | 0.8339 | 0.8368 |

The last three rows are inside symbolic.

| Final allocation | Bytes |
|---|---|
| table | 679,477,248 |
| work | 510,762,448 |
| columns | 510,762,448 |
| handles | 453,473,436 |
| inputs | 165,167,948 |
| syzygies | 112,654,168 |
| rows | 97,707,008 |
| terms | 22,994,392 |
| positions | 6,977,048 |
| queue | 3,907,584 |
| metadata | 1,351,152 |
| trie | 692,432 |
| Total | 2,565,927,312 |

| Pair counter | Count |
|---|---|
| visited | 83,436 |
| singular | 0 |
| created | 83,436 |
| product | 77,938 |
| koszul | 1,322 |
| zero | 0 |
| rewrite | 342 |
| duplicate | 215 |
| pushed | 4,176 |
| targets | 1,613 |
