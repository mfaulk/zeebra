| Row | D | direct-lex | adaptive | planned | grobx | grobx-f4lex | digests | planner |
|---|--:|--:|--:|--:|--:|--:|---|---|
| `wd-4-10` | 10000 | 7 (n=3) | 321 (n=3) | 374 (n=3) | 1,298 (n=3) | 5 (n=3) | 1 | point, Wiedemann |
| `wdsq-4-10` | 20000 | 2,132 (n=3) | 1,236 (n=3) | 1,346 (n=3) | 11,375 (n=3) | stopped: memory | 1 | point, Wiedemann |
| `wd-6-6` | 46656 | 208 (n=3) | 5,251 (n=3) | 5,538 (n=3) | 299,756 (n=1) | 176 (n=3) | 1 | point, Wiedemann |
| `wd-3-30` | 27000 | 8 (n=3) | 1,500 (n=3) | 1,647 (n=3) | 4,493 (n=3) | 6 (n=3) | 1 | point, Wiedemann |
| `wd-4-12` | 20736 | 13 (n=3) | 1,251 (n=3) | 2,631 (n=3) | 8,374 (n=3) | 9 (n=3) | 1 | point, Wiedemann |
| `wdsq-5-6` | 15552 | 4,130 (n=3) | 947 (n=3) | 1,021 (n=3) | 12,344 (n=3) | stopped: memory | 1 | point, Wiedemann |
| `wdns-4-10` | 20000 | 7 (n=3) | 118,229 (n=3) | stopped: QuotientDimensionExceeded | 2,803 (n=3) | 6 (n=3) | 1 | inconclusive, QuotientDimensionExceeded |
| `wdnr-4-10` | 20000 | 7 (n=3) | 118,213 (n=3) | stopped: QuotientDimensionExceeded | 2,793 (n=3) | 6 (n=3) | 1 | inconclusive, QuotientDimensionExceeded |
| `wd-5-10` | 100000 | stopped: TooManyNonzeros | 19,098 (n=3) | 19,516 (n=3) | 289 (n=3) | 277 (n=3) | 1 | point, Wiedemann |
| `wd-4-6` | 1296 | 3 (n=3) | 15 (n=3) | 21 (n=3) | 14 (n=3) | 3 (n=3) | 1 | point, Wiedemann |
| `cyclic-7` | 924 | stopped: TooManyNonzeros | 307 (n=3) | 240 (n=3) | 49 (n=3) | stopped: memory | 1 | point, Classical |
| `katsura-11` | 1024 | stopped: TooManyNonzeros | 1,242 (n=3) | 1,593 (n=3) | 587 (n=3) | stopped: memory | 1 | point, Classical |
| `pquad-10-1` | 1024 | stopped: TooManyNonzeros | 1,384 (n=3) | 1,285 (n=3) | 423 (n=3) | stopped: memory | 1 | point, Wiedemann |

| Row | Zeebra F4 | quotient basis | operators | Wiedemann (seq+rec+cert) | classical walk | route | grobx grevlex | grobx FGLM | grobx lex |
|---|--:|--:|--:|--:|--:|---|--:|--:|--:|
| `wd-4-10` | 0.1 | 0.8 | 1.8 | 315.4 | 0.2 | Wiedemann | 0.1 | 1,210.1 | 0.0 |
| `wdsq-4-10` | 0.1 | 1.6 | 2.2 | 1,226.9 | 0.5 | Wiedemann | 0.1 | 11,369.0 | 0.0 |
| `wd-6-6` | 0.2 | 5.7 | 7.3 | 5,236.1 | 1.0 | Wiedemann | 0.2 | 299,745.8 | 0.0 |
| `wd-3-30` | 0.1 | 2.0 | 2.1 | 1,482.6 | 0.5 | Wiedemann | 0.1 | 4,489.2 | 0.0 |
| `wd-4-12` | 0.1 | 1.7 | 2.2 | 1,244.5 | 0.2 | Wiedemann | 0.1 | 8,369.4 | 0.0 |
| `wdsq-5-6` | 0.1 | 1.6 | 2.7 | 936.1 | 0.5 | Wiedemann | 0.1 | 12,337.0 | 0.0 |
| `wdns-4-10` | 0.1 | 2.1 | 4.8 | 1,830.1 | 115,872.6 | Classical (NonCyclicProjection) | 0.1 | 2,799.3 | 0.0 |
| `wdnr-4-10` | 0.1 | 2.2 | 4.7 | 1,834.1 | 115,855.4 | Classical (NonCyclicProjection) | 0.1 | 2,788.3 | 0.0 |
| `wd-5-10` | 0.1 | 11.0 | 9.5 | 19,069.3 | 2.1 | Wiedemann | 0.2 | 12.3 | 270.6 |
| `wd-4-6` | 0.1 | 0.2 | 0.3 | 12.3 | 0.0 | Wiedemann | 0.1 | 10.9 | 0.0 |
| `cyclic-7` | 132.5 | 1.4 | 5.4 | 124.9 | 39.1 | Classical (NonCyclicProjection) | 31.5 | 13.1 | 0.0 |
| `katsura-11` | 425.3 | 15.5 | 226.7 | 0.0 | 555.6 | Classical (DenseOperator) | 139.9 | 440.0 | 0.0 |
| `pquad-10-1` | 530.6 | 9.1 | 8.1 | 827.0 | 0.2 | Wiedemann | 96.9 | 320.8 | 0.0 |
