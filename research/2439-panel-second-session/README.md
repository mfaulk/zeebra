# #2439: the standing panel's second 32-worker session

Protocol §7.5 rule 4 (`docs/research/external-comparison-protocol.md`) withholds a ranking at 16
or more workers until a second session on another day repeats the cell. #2279's panel
([`docs/research/m45-l-panel.md`](../../docs/research/m45-l-panel.md)) read its 32-worker cells in
one session on 2026-12-26. This directory repeats them on 2026-12-27; the result is in
[`docs/research/m46-a-baseline.md`](../../docs/research/m46-a-baseline.md) §5.

**Binaries:** the first session's, by hash, from the pinned store. Zeebra
`1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`), `m34_matrix` SHA-256
`3ae82ea4…2101`, with no flag. grobx 0.202.2 `4062aef6` through the scored driver
(`eba286ec…456d`). msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`), as it ships and with
`--signature-f4 0`. `comparand_arm` at `559a2b7f` (`7256d4c4…548e`). Nothing is built.

**Machine and mode:** the bench host (Threadripper PRO 5995WX), `tools/bench-job` publication mode
on CPUs 8–39 (CCDs 1–4 reserved), arms rotated one place a repetition, no retries, attended,
2026-12-27 09:08Z to 10:14Z.

| Job | First session's job | This session's job | Repetitions | Estimate (s) | Child wall (s) | Flagged |
|---|---|---|--:|--:|--:|--:|
| `w32` | `b44b8e940552` | `596a44ef5152` | 3 | 1,700 | 1,431 | 1 |
| `w32-held` | `fb570defebb9` | `3c787398b31a` | 9 | 500 | 265 | 3 |
| `w32-long` | `95237a1a41f3` | `d3ea821377a6` | 1 | 2,500 | 1,050 | 0 |

`plan.py` calls `research/2279-panel/plan.py` for each manifest and changes two things: the job's
context (issue 2439) and the directory the comparands' kept output goes to
(`/buildcache/bench-jobs/work-2439`). Arms, rows, records, command lines and limits are equal to
the manifests #2279 submitted (`research/2279-panel/jobs/w32*.json`), compared key by key when
these were staged.

```sh
python3 research/2439-panel-second-session/plan.py w32 --agent "$(scripts/agent/zb-claim.sh id)" > jobs/w32.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit jobs/w32.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
```

`jobs/<job>-<job id>.json` is each manifest as submitted. `records.jsonl.gz` holds one line an
attempt (`tables.py extract <job id>... --out records.jsonl.gz`); `tables.md` sets the two
sessions side by side (`tables.py tables records.jsonl.gz`), reading the first from
`research/2279-panel/records.jsonl.gz`. 105 attempts, 93 samples, 2,746 s (0.76 h) of child wall;
the four flagged attempts (a busy SMT sibling) are not timed and their cells were not re-read.
