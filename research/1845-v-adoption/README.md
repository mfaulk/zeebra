# #1845: M43 package V, the pinned adoption read

The finding is [`docs/research/m43-v-adoption.md`](../../docs/research/m43-v-adoption.md).

**Measured at:** Zeebra `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (Z0, tag `measured/1908-z0`),
`--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`). Every arm is that binary under
other flags; nothing was built. The record of each attempt carries its binary's commit, SHA-256
and argv.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-13 UTC, CCDs 1–4 reserved (CPUs 8–39), every job through `tools/bench-job` in dev mode,
pinned beside other sessions. A ratio is paired by repetition inside one job; absolute seconds
are not quiet-box figures. 185 attempts in nine jobs, 3.66 hours of child wall.

| File | What |
|---|---|
| `plan.py` | the jobs as declared before the read, and as amended: rows, arms, repetitions, budgets |
| `small_base.py` | the records of Katsura-10 to -12 as conversion rows, and their base manifest |
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz` | one line per attempt: the cell, the harness's verdict, the reply's clocks, route, digest and peak |
| `tables.py`, `tables.md` | the tables the note quotes |

The records were extracted with `research/1805-r-adoption/adoption_tables.py extract`. The third
repetition's 32-worker cells of the D = 16,807 row are in `8bf25783a907`, a corrective job (the
note's §1.6); `tables.py` pairs them with `66ad786e9097`'s third 16-worker cells where it is told to.

## Reproduce

```sh
python3 research/1845-v-adoption/small_base.py <Z0 sig_f4_study> 9b61b17146f98443ad2b1c0fb4346b9183c4b0ba \
  /buildcache/bench-jobs/a0773ea59f70 <inputs dir> > small-base.json
python3 research/1845-v-adoption/plan.py --list
python3 research/1845-v-adoption/plan.py v-point --agent "$(scripts/agent/zb-claim.sh id)" > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
python3 research/1805-r-adoption/adoption_tables.py extract /buildcache/bench-jobs/<job> ... --out records.jsonl.gz
python3 research/1845-v-adoption/tables.py records.jsonl.gz 8bf25783a907:0=66ad786e9097:2 > tables.md
```
