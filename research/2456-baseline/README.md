# #2456: M46 package A, Z0 at 0.11.0 and the baseline cells

The note is [`docs/research/m46-a-baseline.md`](../../docs/research/m46-a-baseline.md); the plan is
`docs/MILESTONE-WORKING-CORES.md` §3 A.

- **Z0:** `4d6333aef628e448ea94102e3d7349cbfdd85b01`, tag `v0.11.0`. `build-z0.json` holds its
  `m34_matrix` SHA-256, `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`.
- **Build:** `build.sh v0.11.0`, the recipe of `research/2161-integration/build.sh`: an archive of
  the commit into an empty `/buildcache/cargo-target/zeebra-2456`, `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`, under the shared
  build lock, on 2026-12-26 with `bench-job quiet-needed` at 1. The binary is in the pinned store
  (`tools/pinned_store.py get 13aef68bbaa3`). Every record comes from the store, so
  M45's `sig_f4_study` generator is not built. The build took 20 minutes beside other sessions'
  compiles.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4 reserved), an attempt on the first *w*
  of them, no retries, attended, 2026-12-26 22:18Z to 2026-12-27 00:27Z.

## Declared before any attempt

One arm, `z0`, with no flag. Rows, records and command lines are M45's; `plan.py` imports them
from `research/2277-combined/plan.py` and generates nothing.

| Job | Rows | Workers | Attempts a cell | Estimate (s) | Attempt cap (s) |
|---|---|---|--:|--:|--:|
| `guards` | M40's 24 guard rows | 1, 8, 32 | 3 | 1,500 | 330 |
| `h412` | bilinear 4×12 s8014 at BabyBear, the held-out row | 8, 32 | 9 | 450 | 270 |
| `air` | Poseidon2 AIR chain heights 1–4, the basis | 8 | 3 | 450 | 630 |
| `b8x8-bb` | bilinear 8×8 s1 at BabyBear, #2277's `b8x8` line | 32 | 2 | 1,700 | 3,630 |
| `b8x8-gl` | bilinear 8×8 s1 at Goldilocks, #2278's selected-tier line (256 GiB) | 32 | 1 | 2,800 | 14,400 |

The five estimates sum to 6,900 s (1.92 h). With #2439's three jobs
([`../2439-panel-second-session`](../2439-panel-second-session/README.md), 4,700 s declared) the
package is 11,600 s (3.22 h) against a budget of 14,400 s (4.0 h).

- **The 8×8 cells are a reference, not pairs.** A pair is two arms in one job, so the five pairs
  the plan's §4 asks of a long row are read in C's scored job, with Z0 beside the candidate. Five
  Z0 attempts at each field here would cost about 4.9 h alone (811 s and 2,691 s a call).
- **`b8x8-gl` is run attended.** Its cap is the selected tier's 14,400 s, the line M45 read it
  with, and it was to be cancelled past 3,400 s (1.25 of M45's 2,691 s).
- **A 32-worker cell here is one session.** It sets a target and ranks nothing.

## What ran

Seven publication jobs, 262 attempts, 249 timed, 6,237 s (1.73 h) of child wall.
`tables.md` has the ledger and every cell; `jobs/<job>-<job id>.json` is each manifest as
submitted; `records.jsonl.gz` has one line an attempt, cut from the jobs' journals.

| Job | Id | Attempts | Flagged | Child wall (s) |
|---|---|--:|--:|--:|
| `guards` | `98fe30ae1dbb` | 216 | 9 | 1,293 |
| `h412` | `0567bfeb7551` | 18 | 0 | 274 |
| `air` | `23e91a4fa884` | 12 | 0 | 238 |
| `b8x8-bb` | `4d1ea8a08d75` | 2 | 0 | 1,683 |
| `guards-reread` | `5e9c63a3cf13` | 9 | 0 | 41 |
| `b8x8-gl` | `34ac22ddf09f` | 1 | 0 | 2,702 |
| `guards-overlap` | `4dd078bb1878` | 4 | 0 | 7 |

## Changed after staging

- **`guards-reread`, added after `guards` ran.** Nine attempts were flagged (two for a busy SMT
  sibling, seven for a bench clock 3.0–7.4% off the session median), in nine cells. One more
  attempt of each cell, one arm a worker count (`plan.py guards-reread --rows`), staged and pushed
  before its attempts. Every guard cell then holds three unflagged attempts.
- **`guards` waited 1,701 s for publication conditions** (25 refusals on load and compiler
  processes) before its first attempt at 22:18:41Z. No attempt of any job started before 22:01Z,
  when the other sessions' builds and a pinned run on CPUs 8–39 had ended.
- **`guards-overlap`, added on 2026-12-27.** Another session reported that its unpinned run
  overlapped attempts 0–5 of `guards` (`eco-12` and `eco-13` at BabyBear). Two of those were
  already flagged and re-read. The other four are listed in `excluded.json`, which `tables.py`
  reads, and their cells got one more attempt each, staged and pushed first.
- `b8x8-gl` completed in 2,674 s and was not cancelled.

## Run

```sh
id="$(scripts/agent/zb-claim.sh id)"
for j in guards h412 air b8x8-bb b8x8-gl; do
  python3 research/2456-baseline/plan.py "$j" --agent "$id" > "research/2456-baseline/jobs/$j.json"
done
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit research/2456-baseline/jobs/guards.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/2456-baseline/tables.py extract /buildcache/bench-jobs/<job id>... \
    --out research/2456-baseline/records.jsonl.gz
python3 research/2456-baseline/tables.py tables research/2456-baseline/records.jsonl.gz \
    > research/2456-baseline/tables.md
```

A manifest names its agent, so one regenerated from another checkout is a different job.
