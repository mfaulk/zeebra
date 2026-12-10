# #1806: M42 package T, the idle-time count and the pair loop's team

The finding is
[`docs/research/m42-t-team-idle-count.md`](../../docs/research/m42-t-team-idle-count.md).

**Measured at:** the count at Zeebra `9b409cbc` (`main` after #1846), `m34_matrix` built
`--release --locked --features research-team-idle` (SHA-256 `ea398dc28bd2de6f…`). The build's
reads at `d3a2bfdb` (tag `measured/1806-pairs-team`, SHA-256 `e528bcc948f42170…`) and the first
experiment at `b4ce22a9` (tag `measured/1806-pairs-team-first`, `a773936d9566dc0a…`), both built
`--release --locked --features research-sigf4`. Every build from a `git archive` of its commit in
an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build -j24`, rustc
1.99.1. Each record carries its binary's commit and SHA-256.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10, every job through `tools/bench-job` in **dev mode beside other sessions** under a
reservation of CCDs 1–6: 8 workers on CPUs 40–47, 16 on 40–55, 32 on 8–39 (the record's `lane`).
A `--team-idle` reply is a count, and its shares are ratios inside one attempt. A speed ratio is
paired by repetition inside one job; absolute seconds are not quiet-box figures.

| File | What |
|---|---|
| `extract.py` | one line per attempt of a job's arm: the fields `research/1798-team-idle/table.py` reads, with the job, the lane and the harness's verdict |
| `records.jsonl` | the count: six rows at 8, 16 and 32 workers, `--engine sig --team-idle`, two attempts a cell (36) |
| `tables.md` | `table.py table records.jsonl`; its last section is the go rule |
| `adaptive.jsonl`, `adaptive-tables.md` | the same at 32 workers under `--engine adaptive` (12 attempts) |
| `pairs-records.jsonl.gz` | the build's reads: `--pairs-team` on and off under `--engine adaptive`, 144 attempts, from `research/1805-r-adoption/adoption_tables.py extract` |
| `pairs-tables.md` | the second build (`d3a2bfdb`): 32 workers, nine pairs on three rows and three on three; 16 workers, three pairs a row |
| `pairs-first-tables.md` | the first experiment (`b4ce22a9`): 16 workers, three pairs a row |
| `jobs/` | the manifests as submitted, named by job id |

The rows, their records, the discovery tier's limits and the command line are package A's panel
job's (`research/1804-z0/`, job `19d1c3b42b95`); the manifests were derived from it with
`research/1805-r-adoption/adoption_manifest.py`, which is why their job names begin
`m42-adoption-`.

## Reproduce

```sh
python3 research/1805-r-adoption/adoption_manifest.py --base /buildcache/bench-jobs/19d1c3b42b95 \
    --issue 1806 --label t-count-w32 --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 3600 \
    --repetitions 2 --workers 32 --cpus 8-39 \
    --arm 'sig|<m34_matrix, research-team-idle>|<commit>|research-team-idle|--engine sig --team-idle' \
    --arm 'adaptive|<the same binary>|<commit>|research-team-idle|--team-idle' > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
python3 research/1806-team-idle/extract.py /buildcache/bench-jobs/<job>... --arm sig > records.jsonl
python3 research/1798-team-idle/table.py table records.jsonl

# the build's read: one binary, the switch on and off
    --arm 'off|<m34_matrix, research-sigf4>|<commit>|research-sigf4|' \
    --arm 'on|<the same binary>|<commit>|research-sigf4|--pairs-team'
python3 research/1805-r-adoption/adoption_tables.py extract /buildcache/bench-jobs/<job>... \
    --out pairs-records.jsonl.gz
python3 research/1805-r-adoption/adoption_tables.py tables pairs-records.jsonl.gz --baseline off \
    --label t-pairs2
```

The instrument (`research-team-idle`, `--team-idle`) was retired with this study: build the count's
binary from `9b409cbc`, or from the tag `measured/1806-pairs-team`.
