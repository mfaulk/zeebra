# #2279: M45 package L, the standing panel

The note is [`docs/research/m45-l-panel.md`](../../docs/research/m45-l-panel.md). This directory
holds the jobs as declared before any attempt (`plan.py`), the inputs' hashes (`inputs.json`), the
manifests as submitted (`jobs/`), the records and the tables.

**Measured at:** Zeebra `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`),
`m34_matrix` SHA-256 `3ae82ea4…2101`, a `--release` build from a `git archive` of the commit
(`research/2277-combined/build.sh`), run with no flag. grobx 0.202.2 `4062aef6` through the scored
driver of #2304 (SHA-256 `eba286ec…456d`). msolve 0.12.0 `ee8e27aa` (SHA-256 `dd49faeb…242f`), in
two arms: `msolve` as it ships (signature F4) and `msolve-f4` (`--signature-f4 0`). The comparands
run through `comparand_arm` built at `559a2b7f` (`comparand-arm-v3`, SHA-256 `7256d4c4…548e`).
Every binary but msolve's is run from the pinned store; nothing was built for this study.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
`tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4 reserved), an attempt on the first *w*
of them, arms rotated one place a repetition, no retries.

## The panel

The rows are M43's ([`m43-i-integration.md`](../../docs/research/m43-i-integration.md) §2.6,
`research/1911-integration/plan.py`), from the bytes those jobs read: planted MQ-20 at 2³¹ − 1 and
GF(31), the held-out GF(31) seed, dense MQ-14 at BabyBear and MQ-13 at Goldilocks, MinRank d=3 q=8,
bilinear 4×12 at BabyBear and Poseidon2 R_P = 3 at Goldilocks, with the Poseidon2 AIR chain at
heights 1–4. A basis row runs M43's command lines under the `discovery` tier (a 1,740 s wall on
the solve, 64 GiB), a comparand with 300 s of output grace (#2163). The AIR point is #2276's `air`
job with the new driver: Zeebra's default point entry against grobx's lex request.

```sh
python3 research/2279-panel/plan.py --list
python3 research/2279-panel/plan.py inputs                      # pin the records, write inputs.json
python3 research/2279-panel/plan.py w32 --agent "$(scripts/agent/zb-claim.sh id)" > jobs/w32.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit jobs/w32.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/2279-panel/tables.py extract <job id>... --out research/2279-panel/records.jsonl.gz
python3 research/2279-panel/tables.py tables research/2279-panel/records.jsonl.gz > research/2279-panel/tables.md
```

## What ran

Fourteen publication jobs on 2026-12-26, 443 attempts, none flagged, 17,397 s (4.83 hours) of
child wall against a cap of 7.0. `tables.md` §0 lists them; `jobs/<label>-<job id>.json` is each
manifest as submitted. `records.jsonl.gz` holds one line an attempt, cut from the jobs' journals
by `tables.py extract`, and `tables.py check` passes on it.

Differences from `plan.py` as first committed (`a771f3cb`):

- The msolve arms' configuration names became `default` and `no-signature-f4`, since
  `bench-job submit` takes a plain name. No attempt had run.
- The jobs ran attended (`bench-job run`, and `resume` for three the drain had started and
  dropped at rc 64, #2421), in the declared order but for `w32-long`, which started first of the
  three 32-worker jobs.
- The two conditional jobs, `w1-mq14-msolve` and `w1-poseidon`, ran after the declared twelve.

Two dev-mode jobs proved the manifests first (`fb7b49a5fbea`, `877e7d70f45b`, 0.06 hours) and are
not in the records.
