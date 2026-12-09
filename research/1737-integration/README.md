# M41 integration read: the final tree beside Z0 (#1737)

Records behind §13 of [`docs/MILESTONE-WORKSTATION-SCALE.md`](../../docs/MILESTONE-WORKSTATION-SCALE.md).
No package of M41 adopted an engine change, so the read asks whether the tree the milestone ends
on (`ec045bdb`, tag `measured/1737-f`) is the Z0 that package A scored (`8acc419b`, tag
`measured/1732-z0`). No comparand was run: grobx's and msolve's figures are package A's
([`../1732-z0/`](../1732-z0/README.md)).

## Files

| File | What |
|---|---|
| `manifest.py` | Rewrites one of package A's `bench-job` directories into a two-arm job, `zeebra-z0` and `zeebra-final`, keeping its rows, limits, session and command line and using the job's own verified copy of each record |
| `tables.py` | `extract` keeps one line per attempt; `tables` pairs the arms by repetition |
| `records.jsonl.gz` | 460 attempts, all complete; the 38 at 64 workers are flagged (#1762) |
| `tables.md` | Generated: `tables.py tables records.jsonl.gz` |

## Jobs

Bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-09 UTC. Both binaries are
`m34_matrix` built from a `git archive` of their commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`
(sha256 `b7ec817c…` for Z0, `ff76ef67…` for the final tree). Arm order is rotated each
repetition.

| Job | Label | Source job of package A | Rows | Workers | Repetitions | Session and mode |
|---|---|---|--:|---|--:|---|
| `5babc56675b8` | guard-e31 | `947d56fd303a` | 13 | 1, 8 | 3 | CPUs 8–23, publication |
| `fa8ad57c6c6b` | guard-e64 | `99e3599fd817` | 11 | 1, 8 | 3 | CPUs 8–23, publication |
| `451c0bdac1dc` | short | `b4cb9d752e0e` | 3 | 1, 8, 16 | 3 | CPUs 8–23, publication |
| `be4e777aa5b8` | long | `a5ca4b74dbe9` | 3 | 8, 16 | 3 | CPUs 8–23, publication |
| `39d6c538fcbf` | long-w1 | `6fa9e1b7af79` | 3 | 1 | 1 | CPUs 8–23, publication |
| `42c95444707b` | wb-wide | `66356ebdf533` | 6 | 32, 64 | 3 | whole box, dev |
| `94040a97a52e` | wb-deep | `450746361a4b` | 1 | 32, 64 | 1 | whole box, dev |

The whole-box jobs ran in a window declared on #1738 (22:00–22:56Z) and in dev mode, because
the reservation's park thread flags every 64-worker attempt; `tables.md` marks those cells.

## Reproduce

```sh
python3 research/1737-integration/manifest.py /buildcache/bench-jobs/<source job> \
    --z0 <Z0 m34_matrix> --final <final m34_matrix> --final-commit ec045bdb \
    --agent "$(scripts/agent/zb-claim.sh id)" --label short --budget-s 7200 > job.json
tools/bench-job submit job.json     # prints the job id
tools/bench-job run <job id>        # submit only queues
python3 research/1737-integration/tables.py extract /buildcache/bench-jobs/<job>... \
    --out research/1737-integration/records.jsonl.gz
python3 research/1737-integration/tables.py tables research/1737-integration/records.jsonl.gz \
    > research/1737-integration/tables.md
```

`manifest.py` needs package A's job directories, which live on the bench host and are not
committed; the records here are what remains of the read without them.

## What it found

- Every cell returns one basis digest from both trees.
- Z0 ÷ final is 0.985–1.041 on the guard rows and 0.988–1.016 on the panel, at every count.
- Every MinRank attempt above 8 workers reports a team of 8 (`reply.team`): the dispatcher's
  small-input cap (#1784).
