# The lead index on the bench host (#1434)

The note is [`docs/research/m37-reducer-index.md`](../../../docs/research/m37-reducer-index.md), §4
to §6.

**Measured at:** Zeebra `cf893e9f` (before the index), `eeb26560` (the index as merged), `c7bb6d43`
(the switch, `VISIT_COST = 8`) and `4af48b1e` (lone prefixes in a leaf); `m34_matrix` and
`sig_f4_study` built `--release` (thin LTO, 16 codegen units) from the working tree at each commit.
Threadripper PRO 5995WX, **development mode**: one worker, `taskset` to one CPU (40, or 72 for the
two-commit reads run beside them), no CCD reservation, other sessions building on the machine
(1-minute load 0.4 to 79 across the logs), 2026-12-02. Ratios are paired within a round and hold
under that load; the seconds are not publication figures.

Rows are the M37 panel's, from the catalog [`research/1424-m37-panel`](../../1424-m37-panel/README.md)
builds: Noon-9, Noon-10, Katsura-12, Eco-13 and `mq-full-12-s0`, each at 2⁶⁴ − 59 (`w59`) and
2³¹ − 1 (`m31`).

| File | What |
|---|---|
| `switch-4af48b1e.jsonl.gz` | One binary (`--features research-sigf4`, `--engine sig`), `--no-lead-index` against the default; 5 rounds, arm order alternating. The read the verdict rests on |
| `switch-c7bb6d43.jsonl.gz` | The same read one commit earlier, before the leaves |
| `commits-cf893e9f-*.jsonl.gz` | Two binaries, default features, `--engine adaptive`: `cf893e9f` against `eeb26560`, `c7bb6d43` and `4af48b1e` |
| `counts-4af48b1e.jsonl.gz` | `counts.sh` on a `research-sigf4-usage` build: digest, statistics, lookups and entries examined on the laptop stage's six rows |
| `sweep-trie-noon9.txt`, `sweep-leaves-noon9.txt` | `sweep.sh` on a knob build: Noon-9's symbolic stage against `VISIT_COST`. The first is the trie as merged (`0388c0b2`, whose `sigf4` is `eeb26560`'s, with the knob lines but no visit print); the second is `4af48b1e` with `knobs.py` |
| `ab.sh`, `sweep.sh`, `counts.sh` | The reads |
| `summarize.py`, `counts.py` | Print the note's tables; `counts.py` also asserts the digest and every shared statistic equal the laptop's base arm |
| `knobs.py` | Scratch patch for `engine.rs`: `SCAN_AT_MOST` and `VISIT_COST` from the environment. Not in `src/` |

## Reproducing

```sh
export RUSTC_WRAPPER="" CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1434
cargo build --release -j24 --features research-sigf4 --example m34_matrix     # T, at 4af48b1e
cargo build --release -j24 --example m34_matrix                               # OLD at cf893e9f, NEW at 4af48b1e
ROWS="noon-9@w59 noon-9@m31 noon-10@w59 noon-10@m31 katsura-12@w59 katsura-12@m31 \
      eco-13@w59 eco-13@m31 mq-full-12-s0@w59 mq-full-12-s0@m31"
CATALOG=<catalog.json> ./ab.sh switch.jsonl 40 5 sig "scan $T --no-lead-index" "index $T" $ROWS
CATALOG=<catalog.json> ./ab.sh commits.jsonl 72 5 adaptive "old $OLD" "new $NEW" $ROWS
python3 summarize.py switch-4af48b1e.jsonl.gz scan index
python3 summarize.py commits-cf893e9f-4af48b1e.jsonl.gz old new
python3 counts.py
```

`commits-cf893e9f-eeb26560.jsonl.gz` was taken without `--stages` by an earlier form of `ab.sh`;
its records carry the same fields.
