# #2754: M49 package C's first build, `G_min` for the pair update and the reducer search

The note is [`docs/research/m49-c-gmin.md`](../../docs/research/m49-c-gmin.md); the plan is
`docs/MILESTONE-EVERY-CELL.md` §3 C; the count that ranked this build is #2753
(`docs/research/m49-c-air-count.md`).

- **Z0:** `v0.13.0` (`8e34a8d0`), M49 A's three links (`research/2752-baseline/build-z0.json`).
- **`cand`:** `8dcdc5b7214b2515e789ca3018f40c36ba6e5f23`, this branch's change, three links from
  `python3 tools/guard_protocol.py build 8dcdc5b72 --tree cand` (`build-cand.json`): `l0`
  `d65c7bea…06e9`, `l1` `bec0c9e7…5515`, `l2` `88ebc15b…71e9`, all in the pinned store.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved by the drain),
  no retries. Development mode for the A/B; publication mode for the guard screen.

## Declared before any attempt

`plan.py` declares the A/B; `tools/guard_protocol.py manifest screen` writes the screen and
`reread.py` its re-reads. Every manifest is in `jobs/<job>.json` as submitted, committed and pushed
before its first attempt.

| Job | Id | Rows | Workers | Attempts a cell | Arms |
|---|---|---|---|--:|---|
| `ab` | `e243f26be60b` | Poseidon2 AIR chain heights 1–4, basis | 1, 8, 32 | 3 | `z0`, `cand` |
| `screen` | `e55e124139d6` | M40's 24 guard rows | 1, 8, 32 | 3 | `z0`, `cand` default links |
| `ab-reread` | `be89dbd89072` | the AIR chain, heights 1–4 | 8, 32 | 2 | `z0`, `cand` |
| `screen-reread` | `34fb62652bef` | the 4 short guard cells | 32 | 2 | `z0`, `cand` default links |
| `screen-reread2` | `481bae09c39d` | `babybear/eco-13`, still short | 32 | 2 | `z0`, `cand` default links |

## Changed after staging

- `ab` left six of the eight 8- and 32-worker cells short of three clean pairs (busy SMT siblings
  of CPUs 8–39, off-median bench clocks: 17 of 72 attempts flagged). `ab-reread` was added to
  `plan.py` and committed before it ran.
- The screen left four 32-worker cells short. `reread.py` wrote `screen-reread`, committed before
  it ran. That left `babybear/eco-13` at 32 workers short, and `reread.py` wrote `screen-reread2`
  from `screen` plus `screen-reread`, also committed before it ran.
- `cand` was measured at `8dcdc5b72` (tag `measured/2754-gmin`). The branch was then rebased onto
  #2778, which touches only `src/grobner/sigf4/`, so the rebased code commit has a new hash.

## Files

| File | What |
|---|---|
| `build-cand.json` | `guard_protocol.py build`'s record for `cand` |
| `plan.py`, `reread.py`, `jobs/` | the declared jobs |
| `records.jsonl.gz` | `ab` and `ab-reread`, #2277's extract |
| `screen-records.jsonl.gz` | `screen` and `screen-reread`, #2277's extract |
| `tables.md` | the A/B tables and the guard gate (sections A and B) |

## Run

```sh
R=research/2754-gmin; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
$G build 8dcdc5b72 --tree cand --dir /buildcache/cargo-target/zeebra-2754/layout-cand --out $R/build-cand.json
python3 $R/plan.py ab --agent "$ID" > $R/jobs/ab.json
$G manifest screen --build research/2752-baseline/build-z0.json --build $R/build-cand.json --agent "$ID" --issue 2754 > $R/jobs/screen.json
tools/bench-job submit --unattended $R/jobs/<job>.json
python3 research/2277-combined/tables.py extract $B/e243f26be60b $B/be89dbd89072 --out $R/records.jsonl.gz
python3 research/2277-combined/tables.py extract $B/e55e124139d6 $B/34fb62652bef $B/481bae09c39d --out $R/screen-records.jsonl.gz
python3 $R/plan.py ab-reread --agent "$ID" > $R/jobs/ab-reread.json
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread-cand --repetitions 2 > $R/jobs/screen-reread.json
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread2-cand --repetitions 2 > $R/jobs/screen-reread2.json
python3 research/2277-combined/tables.py tables $R/records.jsonl.gz
$G gate --num cand --den z0 --floor research/2752-baseline/floor.json $R/screen-records.jsonl.gz
tools/bench-job hours C=2753,2754
```

`tables.md` is the last two table outputs under one header. Each re-read manifest was written from the
records extracted before it ran. A manifest names its agent, so one regenerated from another checkout is a
different job.
