# M38 package G: grobx at 4 and 8 threads, its bounded checker, and GF(65521) (#1566)

The note is [`docs/research/m38-g-reads.md`](../../docs/research/m38-g-reads.md). Nothing in this
directory has been measured yet: every read is the bench host's.

| File | What |
|---|---|
| `reads.py` | the threads read's rows; the GF(65521) rows' records and inputs; the three manifests; `extract` and `tables` |
| `test_reads.py` | `reads.py` on synthetic inputs: rows, manifests, reply parsing and the guarantee classes |
| `gf65521-digests.json` | the four GF(65521) rows' `normalized_input_digest` and input-file SHA-256, so a regeneration is checkable |

## The three jobs

| Job | Rows | Arms | Workers | Repetitions |
|---|---|---|--:|--:|
| `threads` | the 17 rows of #1549's job where 16 threads took more than 0.90 of one thread's time on either grobx arm (`reads.py rows`) | `grobx-0202`, `grobx-0202-exact`, each at 1, 4, 8 and 16 threads | 1, 4, 8, 16 | 3 |
| `checker` | M37's 11 development rows at `m31` and `w59` | `grobx-0202` (default), `grobx-0202-checker` (default reduction, bounded checker ε = 2⁻³², no cofactors), `zeebra-prob` (`m34_matrix --engine mc`) | 1 | 3 |
| `gf65521` | Chandrasekhar-H 12 (R1), Katsura-12 (R2), dense MQ-12 (R3), Noon-9 (R4) | `zeebra-cli` (`zeebra --engine adaptive`), `grobx-0202`, `grobx-0202-exact`, `msolve-exact`, `msolve-prob-42`, `msolve-prob-44` | 1 | 5 |

Every arm states its guarantee class, as M36's scoreboard does, and the grobx driver's reply
states its own (`guarantee`, `failure_bound`). A table keeps the classes apart.

## Clocks

`ns` in an extracted record is the arm's in-process clock: grobx's `solve_ns`, `m34_matrix`'s
`call_ns`, `zeebra -v`'s `basis` stage and msolve `-v 2`'s F4 `overall(elapsed)`, the last two read
from standard error. `process_wall_ns` is the harness's. In the GF(65521) column the command line
and msolve print the basis in msolve's layout (58 MB on Noon-9) and grobx prints its own, more
compact, text, so the process walls there carry unequal output and the in-process clocks are the
comparison.

## Reproducing

The session is in the note, *What the bench host runs*. `tables` prints the medians per row and arm:

```sh
python3 research/1566-m38-g/reads.py tables threads.jsonl.gz
```
