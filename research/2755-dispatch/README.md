# #2755: M49 package C's second build, the dispatcher's feature scan read once, on the team

The note is [`docs/research/m49-c-dispatch.md`](../../docs/research/m49-c-dispatch.md); the plan
is `docs/MILESTONE-EVERY-CELL.md` §3 C; the count that ranked this build is #2753
(`docs/research/m49-c-air-count.md`), and the first build #2754 (`docs/research/m49-c-gmin.md`).

- **Z0:** `v0.13.0` (`8e34a8d0`), M49 A's three links (`research/2752-baseline/build-z0.json`).
- **`main`:** `b6d67ae429d924c11517a38685a28e539b54be9b`, `main` after #2754 (PR #2782) and #2769
  (PR #2784), one link from `python3 tools/guard_protocol.py build b6d67ae42 --tree main --layouts 1`
  (`build-main.json`, `l0` `575f7f10…f366`), pinned. It reads with and without `--stages`.
- **`cand`:** `484ba8196d0f5de11e1152d3ee02403a3d78ea8b` (tag `measured/2755-dispatch`), this branch's
  code change on that `main`, three links from `python3 tools/guard_protocol.py build 484ba8196 --tree cand`
  (`build-cand.json`): `l0` `66e7c2b8…a5b0`, `l1` `ff4e82f6…b0a4`, `l2` `e207b7c2…9c06`, all pinned.
  `main` is tagged `measured/2755-main`.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved by the drain),
  no retries. Development mode for the re-projection, the A/B and the staged read; publication
  mode for the guard screen.

## Declared before any attempt

`plan.py` declares the re-projection, the A/B and the staged read; `tools/guard_protocol.py
manifest screen` writes the screen. Every manifest is in `jobs/<job>.json` as submitted,
committed and pushed before its first attempt.

| Job | Id | Rows | Workers | Attempts a cell | Arms |
|---|---|---|---|--:|---|
| `reproject` | `7d799c10792a` | Poseidon2 AIR chain heights 1–4, basis | 8, 32 | 3 | `main`, `main-staged` |
| `ab` | `2a1e5dc23918` | the AIR chain, heights 1–4 | 1, 8, 32 | 5 | `z0`, `cand` |
| `staged` | `88279ad2495b` | the AIR chain, heights 1–4 | 1, 8, 32 | 2 | `main-staged`, `cand-staged` |
| `screen` | `27a0d3f7cf4f` | M40's 24 guard rows | 1, 8, 32 | 3 | `z0`, `cand` default links |
| `screen-reread` | `80371c68e013` | the 6 short guard cells | 32 | 2 | `z0`, `cand` default links |

## Changed after staging

- The re-projection cleared the gate (the dispatcher's scan 1.00, 1.12, 1.18, 1.19× at 8 workers), so
  the build, the A/B, the staged read and the screen were declared after it, each committed before it ran.
- The screen left six 32-worker cells short of three clean pairs (8 of 432 attempts flagged).
  `reread.py` (#2754's, with this study's paths) wrote `screen-reread` from the screen's records,
  committed before it ran. No attempt of the re-projection, the A/B or the staged read was flagged.
- `cand` was measured at `484ba8196` (tag `measured/2755-dispatch`). The branch was then rebased onto
  #2768, which touches only the signature engine's ranked pass, so the rebased code commit has a new hash.

## Files

| File | What |
|---|---|
| `build-main.json`, `build-cand.json` | `guard_protocol.py build`'s records |
| `plan.py`, `jobs/` | the declared jobs |
| `reproject.py`, `reproject.md` | the count's `tables.py` re-run on `main`'s records, and its tables |
| `reproject-records.jsonl.gz` | job `7d799c10792a`, the count's extract |
| `staged-records.jsonl.gz`, `staged.md` | job `88279ad2495b`, the count's extract, and `reproject.py staged`'s tables |
| `records.jsonl.gz` | `ab`, #2277's extract |
| `screen-records.jsonl.gz` | `screen` and `screen-reread`, #2277's extract |
| `reread.py` | the screen's re-read |
| `tables.md` | the A/B tables and the guard gate (sections A and B) |

## Run

```sh
R=research/2755-dispatch; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
tools/bench-job quiet-needed   # rc 1 before each build
$G build b6d67ae42 --tree main --layouts 1 --dir /buildcache/cargo-target/zeebra-2755/layout-main --out $R/build-main.json
python3 $R/plan.py reproject --agent "$ID" > $R/jobs/reproject.json
tools/bench-job submit --unattended $R/jobs/reproject.json
python3 $R/reproject.py extract 7d799c10792a --out $R/reproject-records.jsonl.gz
python3 $R/reproject.py tables > $R/reproject.md
$G build 484ba8196 --tree cand --dir /buildcache/cargo-target/zeebra-2755/layout-cand --out $R/build-cand.json
python3 $R/plan.py ab --agent "$ID" > $R/jobs/ab.json
python3 $R/plan.py staged --agent "$ID" > $R/jobs/staged.json
$G manifest screen --build research/2752-baseline/build-z0.json --build $R/build-cand.json --agent "$ID" --issue 2755 > $R/jobs/screen.json
tools/bench-job submit --unattended $R/jobs/<job>.json
python3 research/2277-combined/tables.py extract $B/2a1e5dc23918 --out $R/records.jsonl.gz
python3 $R/reproject.py extract 88279ad2495b --out $R/staged-records.jsonl.gz
python3 $R/reproject.py staged > $R/staged.md
python3 research/2277-combined/tables.py extract $B/27a0d3f7cf4f --out $R/screen-records.jsonl.gz
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread-cand --repetitions 2 > $R/jobs/screen-reread.json
python3 research/2277-combined/tables.py extract $B/27a0d3f7cf4f $B/80371c68e013 --out $R/screen-records.jsonl.gz
python3 research/2277-combined/tables.py tables $R/records.jsonl.gz
$G gate --num cand --den z0 --floor research/2752-baseline/floor.json $R/screen-records.jsonl.gz
tools/bench-job hours C=2753,2754,2755
```

`tables.md` is the last two table outputs under one header. The re-read manifest was written from the
screen's records before it ran; a manifest names its agent, so one regenerated from another checkout
is a different job.
