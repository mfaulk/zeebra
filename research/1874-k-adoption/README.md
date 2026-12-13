# #1874: M43 package K, the pinned adoption read of the pair loop's team

The finding is [`docs/research/m43-k-adoption.md`](../../docs/research/m43-k-adoption.md), which
declares the rows, arms and repetitions before any timing (its §1).

**Measured at:** Zeebra `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (Z0, tag `measured/1908-z0`).
Every arm is package A's frozen `m34_matrix` (`--release`, SHA-256
`61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36`) under other flags. Nothing
was built for this read.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), every
job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved), an attempt on the first *w* of
them with the SMT siblings idle. Each job's mode is in `tables.md` §0. A ratio is paired by
repetition inside one job.

| File | What |
|---|---|
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz`, `tables.md` | the read |

The jobs are the `k-*` entries of [`../1843-l-adoption/plan.py`](../1843-l-adoption/plan.py), and
the records and tables come from [`../1843-l-adoption/tables.py`](../1843-l-adoption/tables.py).

## Reproduce

```sh
python3 research/1843-l-adoption/plan.py k-w32 --agent "$(scripts/agent/zb-claim.sh id)" > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1843-l-adoption/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1843-l-adoption/tables.py tables records.jsonl.gz --pair team=z0 --pair lane=z0 \
    --pair lane-team=lane --pair lane-team=z0 --pair team-stages=z0-stages \
    --pair lane-team-stages=lane-stages --pair lane-team-stages=z0-stages > tables.md
```
