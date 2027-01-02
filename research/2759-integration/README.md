# #2759: M49 I, the pre-freeze check and the integration read on the final tree

The plan is `docs/MILESTONE-EVERY-CELL.md` §3 I, §4 and §5; the §6 report will be appended to it.
This directory holds the jobs as declared before any attempt, the manifests as submitted, the
records and the tables. It follows M48 I (`research/2631-integration/`).

- **Final tree (`final`):** `ca5e56c3a`, `main` after every M49 build merged (#2772 PR #2778,
  #2754 PR #2782, #2758 PR #2768, #2755 PR #2785). `build-final.json` holds its three links from
  `tools/guard_protocol.py build`.
- **Z0 (`z0`):** `8e34a8d0`, tag `v0.13.0`, M49 A's three links (`research/2752-baseline/build-z0.json`),
  from the pinned store, not rebuilt. The floor is A's (`research/2752-baseline/floor.json`).
- **Comparands:** grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`, msolve 0.12.0
  `ee8e27aa` as it ships, through `comparand_arm` `7256d4c4…548e`: M48 A's panel arms by hash
  (`research/2631-integration/comparand-arms.json`) and M45's panel (`research/2279-panel/plan.py`).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode through the unattended drain on CPUs 8–39 (CCDs 1–4), an
  attempt on the first *w* of them, arms rotated one place a repetition, no retries.

## Declared before any attempt

No arm passes a flag. `plan.py --list` and `panel.py --list` print the jobs; every manifest is
committed and pushed before its first attempt, and kept as submitted in `jobs/`.

(Filled in as the jobs run.)

## Files

| File | What |
|---|---|
| `plan.py` | the pre-freeze jobs and the scored Zeebra jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `panel.py` | the panel on the final tree, M48 A's panel jobs with the final tree's arm |
| `reread.py` | a screen re-read of the cells a flagged attempt left short |
| `build-final.json` | the candidate's three links, as `guard_protocol.py build` wrote it |
| `jobs/` | every manifest as submitted |
