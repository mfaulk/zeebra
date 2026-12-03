# M37 package I: the untouched rows at ZF, the memory re-read and msolve (#1425)

The report is §13 of
[`docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../../docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md#13-integration-report-1425).

**Measured at:** Zeebra `66549b26` (tag `measured/1425-zf`) and grobx `8005a2a1`, both built with
`--release`; `tools/bench-job` in publication mode on CPUs 8–23, 2026-12-02 to 2026-12-03. The
memory job's `z0` arm is Zeebra `3778ffd4` (tag `measured/1424-z0`), and its grobx column is
package A's `research/1424-m37-z0/grobx-call-peak.jsonl`.

| File | What |
|---|---|
| `probe.jsonl.gz` | job `548a9d64089d`: one exact attempt per untouched row (29 rows) |
| `r-5.jsonl.gz` | job `2e510c602e59`: 24 rows, 5 repetitions; `zeebra-exact` at 1 and 16 workers, `grobx`, `grobx-gated` |
| `r-3.jsonl.gz` | job `3ff60ea21d94`: the five rows over 60 s; stopped at 44 of 60 attempts, so 2 or 3 repetitions a cell |
| `certified.jsonl.gz` | job `3dd0125f4cba`: `grobx-certified` to twice Zeebra's probe time |
| `score.md` | `m37_scoreboard.py score --split untouched` over `r-5`, `r-3` and `certified` |
| `tables.md` | `tables.py`: the per-row scoreboard in seconds and the ranges the report quotes |
| `memory-manifest.json`, `memory_manifest.py` | job `d5e55f705997`: Z0, ZF and ZF with `--column-basis` on the eight memory cells, one worker, 5 repetitions |
| `memory.md`, `memory_table.py` | the library's peak against grobx's at return, from that job's journal |
| `memory-report.md` | `bench-job report d5e55f705997 --baseline z0 --bound 1.02` |
| `msolve.md`, `msolve_walls.py` | job `e1d9d68d9af1`: msolve `-l 2`, `-l 42`, `-l 44` on the untouched BabyBear rows, one attempt a cell, by process wall from the journal |

4.62 bench hours of the package's 6.

## Reproducing

The manifests come from `research/m37-scoreboard/m37_scoreboard.py manifest --split untouched
--profile release --issue 1425`, as that directory's README describes, with package A's catalog.

```sh
S=research/m37-scoreboard/m37_scoreboard.py; P=research/1424-m37-panel/panel.json; D=research/1425-m37-i
python3 $S score --panel $P --split untouched $D/r-5.jsonl.gz $D/r-3.jsonl.gz $D/certified.jsonl.gz
python3 $D/tables.py
python3 $D/memory_table.py /buildcache/bench-jobs/d5e55f705997 research/1424-m37-z0/grobx-call-peak.jsonl
python3 $D/msolve_walls.py /buildcache/bench-jobs/e1d9d68d9af1 $D/r-5.jsonl.gz $D/r-3.jsonl.gz
```

The last two read a job's journal under `/buildcache/bench-jobs`, which is pruned; their outputs
are committed.

## What stopped

- `3ff60ea21d94` and `e1d9d68d9af1` each stopped with `mode-refused` when the machine's load passed
  publication mode's limit. A job stopped that way cannot be resumed, and neither was resubmitted.
- `m37_scoreboard.py extract` on the msolve job did not finish, so there is no
  `comparands.jsonl.gz` and msolve's bases were not digested. `msolve_walls.py` reads the walls and
  verdicts the journal already holds.
