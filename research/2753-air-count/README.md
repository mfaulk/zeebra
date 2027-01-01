# #2753: M49 package C's count, the AIR chain per monomial by stage against grobx

The note is [`docs/research/m49-c-air-count.md`](../../docs/research/m49-c-air-count.md); the plan
is `docs/MILESTONE-EVERY-CELL.md` §3 C.

- **Z0:** `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1`, tag `v0.13.0`, release link `l0`
  `59cf4c56f4f019332539923a232a00023bf90320bca80916dc01a953cee3e2f4` from the pinned store
  (package A's `research/2752-baseline/build-z0.json`, PR #2764).
- **`main`:** `e710e287e`, which is `main` at `923d31af` plus this study's one instrument commit
  (`m34_matrix --stages` reports the interreduction split and construction's four phases, which
  `F4Statistics` already kept). `main` at `923d31af` carries #2749's counters. One link from
  `python3 tools/guard_protocol.py build e710e287e --tree main --layouts 1` (`build-main.json`),
  pinned. Package A read `main` level with Z0 on every AIR cell (`m49-a-baseline.md` §5); this job
  reads it again beside Z0.
- **grobx:** 0.202.2 `4062aef6` through the scored driver (`eba286ec…456d`) and
  `comparand_arm` (`7256d4c4…548e`), M48 I's panel arm (`research/2279-panel/plan.py`). The
  driver keeps its full call report under `/buildcache/bench-jobs/work-2753/kept/`; `tables.py
  extract` parses it into the records (per-run round sums, phase clocks, peak).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved
  by the drain), an attempt on the first *w* of them, no retries.

## Declared before any attempt

`plan.py` declares the job; its manifest is `jobs/count.json` as submitted, committed and pushed
before its first attempt.

| Job | Rows | Workers | Attempts a cell | Arms |
|---|---|---|--:|---|
| `count` | Poseidon2 AIR chain heights 1–4, basis | 1, 8, 32 | 3 | `z0` (the timing), `main`, `main-staged` (`--stages`: stage clocks and counters, never a timing), `grobx` |

## Changed after staging

Nothing in the job: 144 attempts, none flagged, no re-read. One finding about the instrument: the
interreduction split it adds reads zero on this route, because the matrix interreduction does not
fill `F4Statistics`' split (only the division route does). `tables.py` therefore takes
minimization's share of the stage from #2749's profile, and leaves the two keys out of its tables.
The construction split is filled and is used.

## Files

| File | What |
|---|---|
| `build-main.json` | `guard_protocol.py build`'s record for `main` |
| `plan.py` | the declared job |
| `jobs/` | every manifest as submitted |
| `records.jsonl.gz` | job `9f011051e8aa`, one line an attempt: the cell, flags, Z0's and `main`'s replies (stages, remainder stages, counters) and grobx's parsed report |
| `tables.py`, `tables.md` | ledger, calls, peaks, work, the stage split, costs a unit, grobx by phase, projections |

## Run

```sh
R=research/2753-air-count; ID=$(scripts/agent/zb-claim.sh id)
tools/bench-job quiet-needed   # rc 1 before the build
python3 tools/guard_protocol.py build e710e287e --tree main --layouts 1 \
  --dir /buildcache/cargo-target/zeebra-2753/layout-main --out $R/build-main.json
python3 $R/plan.py count --agent "$ID" > $R/jobs/count.json
tools/bench-job submit --unattended $R/jobs/count.json
python3 $R/tables.py extract 9f011051e8aa --out $R/records.jsonl.gz
python3 $R/tables.py tables > $R/tables.md
```

`tables.py` also reads `research/2749-air-stage-attribution/grobx/h*-e0.txt.gz`, grobx's plain F4
reports from #2749 (counts are machine-independent), for the work comparison and `G_min`'s size.
