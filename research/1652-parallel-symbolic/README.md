# Symbolic preprocessing on the team: the off-arm and pinned reads (#1652)

The note is [`docs/research/1652-parallel-symbolic.md`](../../docs/research/1652-parallel-symbolic.md).

**Measured at:** Z0 `ddee8418` (tag `measured/1651-z0`), and the arms `6d8b9e0e` (tag
`measured/1652-parallel-symbolic`) and `f2ebe42c` (tag `measured/1652-parallel-symbolic-rows`).
Each was built from a `git archive` with `--release` in an empty target directory. `tools/bench-job`
ran in publication mode on CPUs 8–23 of the reserved bench host, 2026-12-06.

| File | What |
|---|---|
| `manifest.py` | writes the off-arm and pinned manifests |
| `tables.py` | `extract` writes `records.jsonl.gz` from job directories; `tables` writes `tables.md` |
| `records.jsonl.gz` | one line per attempt of jobs `05b081d2ba8c` (off-arm), `cf5833b60b72` (first pinned) and `bd11eddd482e` (corrective pinned) |
| `tables.md` | every ratio, the adoption table, the slowest row, the peak-RSS bound and the digests |

## Reproducing

```sh
R=/buildcache/cargo-target/zeebra-1652
P=research/1652-parallel-symbolic/manifest.py
# inputs: <dir>/<row>/record.json; BabyBear from #1573's inputs, m31 from package A's, KoalaBear
# from #1641's
python3 $P off-arm --babybear <babybear dir> --z0 <Z0 m34_matrix> --arm <arm m34_matrix> \
  --commit <arm commit> --agent "$(scripts/agent/zb-claim.sh id)" > off.json
python3 $P pinned --m31 <dir> --koalabear <dir> --z0 <Z0 m34_matrix> --arm <arm m34_matrix> \
  --commit <arm commit> --agent "$(scripts/agent/zb-claim.sh id)" [--repetitions 4] > pinned.json
tools/bench-job submit --unattended off.json
tools/bench-job submit --unattended pinned.json
python3 research/1652-parallel-symbolic/tables.py extract /buildcache/bench-jobs/<job>... \
  research/1652-parallel-symbolic/records.jsonl.gz
python3 research/1652-parallel-symbolic/tables.py tables \
  research/1652-parallel-symbolic/records.jsonl.gz > research/1652-parallel-symbolic/tables.md
```
