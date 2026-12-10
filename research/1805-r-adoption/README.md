# #1805: M42 package R, the pinned adoption read

The finding is [`docs/research/m42-r-adoption.md`](../../docs/research/m42-r-adoption.md).

**Measured at:** Zeebra `8d7c24db0f2fff710b40f3a9806d70edc9366e5b` (#1846's commit on `main` at
`b0ee9d31`) and `91b9929fc457c384464727a194e085480e0ca6f3` (the same commit on `main` at
`e32594ca`, after #1852 and #1857), against Z0 `610eb940` (tag `measured/1804-z0`, its frozen
binary, SHA-256 `772262ed…`). Each candidate was built twice from a `git archive` of its commit in
an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release
--locked --example m34_matrix -j24`: once with `--features research-sigf4`, which the forced
signature arm needs (every panel arm is that one binary), and once without, as Z0 was built (the
guard arms). The record of each attempt carries its binary's commit and SHA-256.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10 UTC, every job through `tools/bench-job` in **dev mode beside other sessions**. CCDs
1–6 were reserved; package A's jobs held CCDs 1–4 for all but one gap, so the 8- and 16-worker
cells ran on CCDs 5–6 (a lane of CPUs 40–47, 48–55 or 40–55; the record's `lane`) and the
32-worker cells on CPUs 8–39 in the gap. Absolute seconds are beside other sessions; a ratio is
paired by repetition inside one job, and both of its arms ran on the same lane.

| File | What |
|---|---|
| `adoption_manifest.py` | derives a job's manifest from one of package A's Z0 jobs: same rows, records, limits and command line, other arms |
| `adoption_tables.py` | `extract` (one line an attempt) and `tables` |
| `guard_arms.py` | each candidate commit over the Z0 binary on each guard cell, worst first |
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz`, `tables.md` | the read |
| `equality-corpus.log` | the equality corpus on `8d7c24db`, optimized |

## Reproduce

```sh
python3 research/1805-r-adoption/adoption_manifest.py --base /buildcache/bench-jobs/<Z0 panel job> \
    --issue 1805 --label r-main-w16 --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 5400 \
    --repetitions 3 --workers 16 --cpus 8-23 \
    --arm 'dispatcher|<m34_matrix>|<commit>|research-sigf4|' \
    --arm 'sig|<m34_matrix>|<commit>|research-sigf4|--engine sig' > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
python3 research/1805-r-adoption/adoption_tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1805-r-adoption/adoption_tables.py tables records.jsonl.gz --baseline sig
```

A forced-F4 arm does not stop at `--wall-s` on every row (it checks between degrees), so those
arms are their own jobs with a low job wall and are read only as *did not finish inside the
bound*.
