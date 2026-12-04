# M38 package A: Z0 and the 31-bit stage attribution against grobx (#1568)

The note is [`docs/research/m38-stage-attribution.md`](../../docs/research/m38-stage-attribution.md).

**Measured at:** Zeebra `a70aa22a` (tag `measured/1568-z0`), three `m34_matrix` binaries built
from one `git archive` of that commit with `--release`; grobx 0.202.1 `0ac297af` through
`tools/external/grobx-driver`, built with `--release`. `tools/bench-job` in publication mode on
CPUs 8–23 of the reserved bench host (Threadripper PRO 5995WX), 2026-12-03. Two sessions of one
plan: job `4866bb130ad1` is void under the 20% rule (99 of 440 attempts flagged by the clock
rule); job `ff0c8984703a` (14 of 440 flagged) is the one `tables.md` reads. `records.jsonl.gz`
holds both, and `tables.md` §0 compares them.

| File | What |
|---|---|
| `manifest.py` | writes the job's inputs and manifest from #1549's saved requests; `--job NAME` names a re-run |
| `records.jsonl.gz` | one line per attempt, extracted from both jobs' journals: job, arm, row, repetition, call time, basis digest, Zeebra's stage clocks and lane census, grobx's report summed by run |
| `table.py` | `extract` writes the records; `tables` writes `tables.md` from them |
| `tables.md` | every table the note quotes, and the two §6 rules applied |

## Arms

All at one worker, five repetitions, arm order rotated.

| Arm | Binary | Flags or request | Rows |
|---|---|---|---|
| `zeebra-exact` | `m34_matrix`, no feature | `--engine adaptive` (the scored arm, M37's) | 11 at each field |
| `grobx-exact` | grobx driver 0.202.1 | #1549's `grobx_exact.json`: `exact_reduction`, one thread, digest-only | 11 at each field |
| `zeebra-sig` | `m34_matrix --features research-sigf4` | `--engine sig --stages`: the signature engine forced, with its stage clocks | 11 at each field |
| `census-arms` | `m34_matrix --features research-lane-census` | `--engine sig --stages --lane-census arms` | 11 at 2³¹ − 1 |
| `census-batches` | the same binary | `--engine sig --stages --lane-census batches` | 11 at 2³¹ − 1 |

The dispatcher takes the signature route on all 22 rows, so `zeebra-sig`'s clocks are the scored
arm's stages; `tables.md` §3 gives `zeebra-sig` ÷ `zeebra-exact` by row.

## Reproducing

```sh
python3 research/1568-m38-attribution/table.py tables research/1568-m38-attribution/records.jsonl.gz
```

`tables` reads the sessions that are not void; name a job after the records file to read that
session instead (`... records.jsonl.gz 4866bb130ad1`). `table.py extract JOB_DIR... OUT` reads
the jobs' journals under `/buildcache/bench-jobs`, which is pruned; its output is committed. The binaries:

```sh
git archive a70aa22a | tar -x -C "$SRC" && cd "$SRC"
cargo build -j24 --release --locked --example m34_matrix
cargo build -j24 --release --locked --example m34_matrix --features research-sigf4
cargo build -j24 --release --locked --example m34_matrix --features research-lane-census
```

each in its own `CARGO_TARGET_DIR` under `/buildcache`, with `RUSTC_WRAPPER=""` and
`CARGO_INCREMENTAL=0`.
