| Run | Stopped at (s) | Phase A rows | Phase A rows all counted by (s) | Cascade rows by 400 s | Cascade rows by 450 s | Cascade rows by 500 s | Cascade rows by 550 s | Cascade rows by 600 s | Cascade rows by 650 s | Cascade rows by 700 s |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `y-9x9-shipped` | 706 | 61,176 | 421 | 0 | 3,080 | 5,028 | 5,876 | 6,728 | 9,012 | 10,196 |
| `y-9x9-blocked` | 701 | 61,176 | 429 | 0 | 2,144 | 4,096 | 5,056 | 5,776 | 6,392 | 6,940 |
| `y-9x9-blocked` ÷ `y-9x9-shipped` | | | | – | 0.696 | 0.815 | 0.860 | 0.859 | 0.709 | 0.681 |

| Run | Cascade sweeps | Cascade rows | Cascade products (G) | Cascade thread-seconds in sweeps | ns / product |
|---|--:|--:|--:|--:|--:|
| `y-9x9-shipped` | 2,639 | 10,556 | 1,443.6 | 9,288 | 6.434 |
| `y-9x9-blocked` | 1,744 | 6,976 | 806.3 | 8,759 | 10.863 |
