# #1656: `Adaptive` against conventional F4, digest for digest

The note is [`docs/research/adaptive-equality-corpus.md`](../../docs/research/adaptive-equality-corpus.md).

**Measured at:** see the note's header. Digests, limit stops, routes and work counters only: no
file here holds a timing.

| File | What |
|---|---|
| `rows.tsv` | One line per (instance, field, order, worker count): the verdict, `Adaptive`'s route, each engine's basis as `digest[..12]:elements` or the limit it stopped on, and each engine's batch count |
| `routes.tsv` | `signature_route`'s rule for every case under grevlex and graded-lex at 1, 4, 8 and 16 workers, with the features it read |
| `limits.tsv` | The limit ladders: one line per run of limit values with the same pair of outcomes |
| `work.tsv` | Conventional F4 and the forced signature engine on the rows the dispatch keeps from it: batches, products, largest matrix |
| `tables.py` | Renders `tables.md` from the four files |
| `tables.md` | What `python3 tables.py` writes |

The files are written by the ignored test in `src/grobner/sigf4/equality_corpus.rs`:

```sh
ZEEBRA_EQUALITY_OUT=research/1656-adaptive-equality ZEEBRA_EQUALITY_JOBS=6 \
  cargo test --release --lib -- --ignored --nocapture \
  sigf4::equality_corpus::test_the_laptop_sweep_finds_no_difference
python3 research/1656-adaptive-equality/tables.py
```

The verdicts and digests reproduce on any machine. The rows marked `t` are solves past the wall
budget (`ZEEBRA_EQUALITY_WALL_S`, 120 s here), so which rows carry it depends on the machine and
its load.
