# grobx 0.155.1 against 0.202.1, one thread and sixteen (#1549)

The note is [`docs/research/grobx-0202-read.md`](../../docs/research/grobx-0202-read.md).

**Measured at:** Zeebra `c2f02439` (tag `measured/1549-grobx-0202`), grobx 0.155.1 `8005a2a1` and
grobx 0.202.1 `0ac297af`, all built with `--release`; `tools/bench-job` job `db6b4aaaf6a0` in
publication mode on CPUs 8–23, 2026-12-03.

| File | What |
|---|---|
| `manifest.py` | writes the job's inputs and manifest from M37's saved requests |
| `records.jsonl.gz` | one line per attempt, extracted from the job's journal: arm, row, solve time, basis digest, peak memory |
| `table.py` | `extract` writes the records; `tables` writes `tables.md` from them |
| `tables.md` | every per-row table and the ranges the note quotes |

The manifest asked for 5 repetitions. The job was stopped at 3 (528 attempts) at the owner's
request; the one attempt of a fourth repetition that had started was cancelled and is left out.
Publication mode refused twice on machine load (at attempts 270 and 512) and the job was resumed
each time.

## Arms

| Arm | Driver | Threads | Request |
|---|---|--:|---|
| `grobx-0155` | 0.155.1 | 1 | M37's `grobx.json` |
| `grobx-0155-gated` | 0.155.1 with the #1332 gate patch | 1 | the same |
| `grobx-0202` | 0.202.1 | 1 | the same |
| `grobx-0202-exact` | 0.202.1 | 1 | with `exact_reduction` |
| `grobx-0202-t16` | 0.202.1 | 16 | with `workers: 16` |
| `grobx-0202-exact-t16` | 0.202.1 | 16 | both |
| `zeebra-exact@1`, `@16` | `m34_matrix --engine adaptive` | 1, 16 | M37's `record.json` |

## Reproducing

```sh
python3 research/1549-grobx-0202/table.py tables research/1549-grobx-0202/records.jsonl.gz
```

`table.py extract` reads the job's journal under `/buildcache/bench-jobs`, which is pruned; its
output is committed.
