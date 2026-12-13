# #1845: M43 package V, the pinned adoption read

The finding is [`docs/research/m43-v-adoption.md`](../../docs/research/m43-v-adoption.md).

**Measured at:** Zeebra `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (Z0, tag `measured/1908-z0`),
`--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`). Every arm is that binary under
other flags; nothing was built.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-13 UTC, CCDs 1–4 reserved (CPUs 8–39), every job through `tools/bench-job` in dev mode,
pinned beside other sessions.

| File | What |
|---|---|
| `plan.py` | the jobs as declared before the read: rows, arms, repetitions, budgets |
| `small_base.py` | the records of Katsura-10 to -12 as conversion rows, and their base manifest |

## Reproduce

```sh
python3 research/1845-v-adoption/small_base.py <Z0 sig_f4_study> 9b61b171 /buildcache/bench-jobs/a0773ea59f70 <inputs dir> > small-base.json
python3 research/1845-v-adoption/plan.py --list
python3 research/1845-v-adoption/plan.py v-point --agent "$(scripts/agent/zb-claim.sh id)" > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
```
