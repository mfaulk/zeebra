# M38 package G: grobx at 4 and 8 threads, its bounded checker, and GF(65521) (#1566)

The note is [`docs/research/m38-g-reads.md`](../../docs/research/m38-g-reads.md). The records
here were measured at `e1afad9d` (tag `measured/1566-m38-g`) on the bench host, in publication
mode, every binary built with `--release`.

| File | What |
|---|---|
| `reads.py` | the threads read's rows; the GF(65521) rows' records and inputs; the three manifests; `extract`, `tables` and `ratios` |
| `test_reads.py` | `reads.py` on synthetic inputs: rows, manifests, reply parsing, ratios and the guarantee classes |
| `gf65521-digests.json` | the four GF(65521) rows' `normalized_input_digest` and input-file SHA-256, so a regeneration is checkable |
| `threads.jsonl.gz` | job `af6e6150c318`: grobx default and exact at 1, 4 and 8 threads, 204 attempts |
| `threads-t16.jsonl.gz` | job `50861bc44d07`: both arms at 16 threads on the `m31` rows, 22 attempts |
| `checker.jsonl.gz` | job `ce209eb3aed6`: the bounded checker, 132 attempts. **Void session**: 34 attempts flagged by the clock rule |
| `gf65521.jsonl.gz` | job `c8d2552c96a8`: the GF(65521) column, 48 attempts |

## The jobs as run

| Job | Rows | Arms | Workers | Repetitions |
|---|---|---|--:|--:|
| `threads` | the 17 rows of #1549's job where 16 threads took more than 0.90 of one thread's time on either grobx arm (`reads.py rows`) | `grobx-0202`, `grobx-0202-exact`, each at 1, 4 and 8 threads (`--threads 1,4,8`) | 1, 4, 8 | 2 |
| 16-thread control | the 11 `m31` rows of `threads` | `grobx-0202-t16`, `grobx-0202-exact-t16` | 16 | 1 |
| `checker` | M37's 11 development rows at `m31` and `w59` | `grobx-0202` (default), `grobx-0202-checker` (default reduction, bounded checker ε = 2⁻³², no cofactors), `zeebra-prob` (`m34_matrix --engine mc`) | 1 | 2 |
| `gf65521` | Chandrasekhar-H 12 (R1), Katsura-12 (R2), dense MQ-12 (R3), Noon-9 (R4) | `zeebra-cli` (`zeebra --engine adaptive`), `grobx-0202`, `grobx-0202-exact`, `msolve-exact`, `msolve-prob-42`, `msolve-prob-44` | 1 | 2 |

`reads.py manifest` defaults to the laptop's sizing: 3, 3 and 5 repetitions and the threads read
at 1, 4, 8 and 16. The bench host cut it to fit the plan's 1.5 hours (the note's §2). The control's
manifest is `manifest threads --threads 1,16 --repetitions 1` with the one-thread arms and the
`w59` rows removed by hand.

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

The session is in the note, *The session*. `tables` prints the medians per row and arm, and
`ratios` each arm's median over one arm's:

```sh
python3 research/1566-m38-g/reads.py tables research/1566-m38-g/threads.jsonl.gz
python3 research/1566-m38-g/reads.py ratios research/1566-m38-g/threads.jsonl.gz \
    research/1566-m38-g/threads-t16.jsonl.gz --base grobx-0202
python3 research/1566-m38-g/reads.py tables research/1566-m38-g/checker.jsonl.gz --flagged
python3 research/1566-m38-g/test_reads.py
```

Both leave out an attempt that was flagged contaminated, stopped, or returned no basis.
`--flagged` reads the flagged ones too, which is the only way to tabulate the void checker
session; what it prints is a direction and not a figure.
