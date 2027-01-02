# #2755: M49 package C's second build, the dispatcher's feature scan read once, on the team

The note is [`docs/research/m49-c-dispatch.md`](../../docs/research/m49-c-dispatch.md); the plan
is `docs/MILESTONE-EVERY-CELL.md` §3 C; the count that ranked this build is #2753
(`docs/research/m49-c-air-count.md`), and the first build #2754 (`docs/research/m49-c-gmin.md`).

- **Z0:** `v0.13.0` (`8e34a8d0`), M49 A's three links (`research/2752-baseline/build-z0.json`).
- **`main`:** `b6d67ae429d924c11517a38685a28e539b54be9b`, `main` after #2754 (PR #2782) and #2769
  (PR #2784), one link from `python3 tools/guard_protocol.py build b6d67ae42 --tree main --layouts 1`
  (`build-main.json`, `l0` `575f7f10…f366`), pinned. It reads with and without `--stages`.
- **`cand`:** `484ba8196`, this branch's code change on that `main`, three links from
  `python3 tools/guard_protocol.py build 484ba8196 --tree cand` (`build-cand.json`), pinned.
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
| `ab` | | the AIR chain, heights 1–4 | 1, 8, 32 | 5 | `z0`, `cand` |
| `staged` | | the AIR chain, heights 1–4 | 1, 8, 32 | 2 | `main-staged`, `cand-staged` |
| `screen` | | M40's 24 guard rows | 1, 8, 32 | 3 | `z0`, `cand` default links |

## Changed after staging

Nothing yet.

## Files

| File | What |
|---|---|
| `build-main.json`, `build-cand.json` | `guard_protocol.py build`'s records |
| `plan.py`, `jobs/` | the declared jobs |
| `reproject.py`, `reproject.md` | the count's `tables.py` re-run on `main`'s records, and its tables |
| `reproject-records.jsonl.gz` | job `7d799c10792a`, the count's extract |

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
```
