# #2624: M48 package A, Z0 at 0.12.0, the guards under the protocol and the baseline cells

The note is [`docs/research/m48-a-baseline.md`](../../docs/research/m48-a-baseline.md); the plan is
`docs/MILESTONE-PRODUCT-RATE.md` §3 A.

- **Z0:** `8c8b6836a0e582c626f75b365193806cadbd0fe6`, tag `v0.12.0`. `build-z0.json` holds its
  `m34_matrix` SHA-256, `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`, built
  by `build.sh v0.12.0` and in the pinned store. The guard protocol's three links of the same
  tree are #2590's `research/2590-guard-protocol/build-z0.json`, whose `l0` is this binary byte
  for byte; they were not rebuilt.
- **`v0.11.0` in three links:** `build-m46.json`, from `python3 tools/guard_protocol.py build
  v0.11.0 --tree m46 --expect-sha256 13aef68b…441b` (M46's pinned Z0). It is the denominator of
  the guards and of the `katsura-13@babybear` cell.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved by the drain for each job),
  an attempt on the first *w* of them, no retries. The jobs ran through the unattended drain.

## Declared before any attempt

`plan.py` declares the baseline cells; `tools/guard_protocol.py manifest` writes the floor, the
screen and the layout reads. Every manifest is in `jobs/<job>-<job id>.json` as submitted, and was
committed and pushed before its first attempt.

| Job | Rows | Workers | Attempts a cell | Estimate (s) |
|---|---|---|--:|--:|
| `floor` | M40's 24 guard rows, Z0's three links | 1, 8, 32 | 3 | the manifest's aggregate wall, 9,076 |
| `screen` | the 24 rows, `v0.11.0` and Z0 `l0` | 1, 8, 32 | 3 | the manifest's |
| `layout` | the cells `due` names, six arms | as named | 9 | the manifest's |
| `k13` | `babybear/katsura-13`, six arms, declared into a layout read | 8 | 9 | the manifest's |
| `mq20` | planted MQ-20 at 2^31 − 1 (`m31/mq-dense-20-s20`) | 1, 8, 32 | 9 | 900 |
| `h412` | bilinear 4×12 s8014 at BabyBear, the held-out row | 8, 32 | 9 | 400 |
| `air` | Poseidon2 AIR chain heights 1–4, the basis | 8 | 3 | 300 |
| `b8x8-bb` | bilinear 8×8 s1 at BabyBear | 32 | 2 | 1,100 |

## What ran

Fourteen publication jobs, 1,295 attempts, 2.44 hours of child wall, 2026-12-30 03:25Z to
15:07Z, through the drain. `tables.md` §0 has the ledger and every cell.

| Job | Id | Attempts | Flagged |
|---|---|--:|--:|
| `floor` | `20f98754113e` | 648 | 10 |
| `floor-reread` | `c5a8dde4c898` | 24 | 1 |
| `floor-reread2` | `7716e67006d8` | 3 | 1 |
| `floor-reread3` | `b8c2b5a33b45` | 6 | 0 |
| `screen` | `e52da6fa497d` | 432 | 4 |
| `screen-reread` | `da99e3170efb` | 8 | 0 |
| `layout` (`w59/eco-13` at 32) | `ff341e5cf1cf` | 54 | 1 |
| `layout-reread` | `3268010600c5` | 6 | 0 |
| `k13` | `5eb24a63b571` | 54 | 0 |
| `mq20` | `2f2c056ebf0e` | 27 | 1 |
| `mq20-reread` | `af6a8d553928` | 1 | 0 |
| `h412` | `684c8b9bf59a` | 18 | 0 |
| `air` | `4488de5c9575` | 12 | 0 |
| `b8x8-bb` | `d38cd1bdf01e` | 2 | 0 |

## Changed after staging

Every re-read below was written, committed and pushed before its first attempt.

- **The floor's re-reads.** Ten flagged attempts left eight cells short of three repetitions
  holding all three links; `reread.py floor` (then named `floor_reread.py`) wrote one repetition
  of those cells. `eco-13` at
  BabyBear, 32 workers, was flagged for a busy SMT sibling in that re-read and again in a second;
  the third read it on two repetitions so that another link ran first, and it completed clean.
  The floor has no pass or fail, so reading it again selects no outcome.
- **The screen's re-read.** Four flagged attempts left four 32-worker cells at two pairs;
  `reread.py screen` read them once more.
- **The layout read of `w59/eco-13` at 32 workers** lost one attempt to a flag and held eight
  repetitions of six links; it was read once more on one repetition (`manifest layout
  --repetitions 1`). `gate` had already called the cell `pass` on its pooled default links; the
  guide says it stays `due`, which is #2658.
- **`mq20`** had one flagged attempt at 32 workers, re-read once (`plan.py mq20 --repetitions 1`,
  edited to 32 workers).
- **The `k13` manifest's `context.job`** was renamed `guard-layout-k13-m46-z0` before submission,
  so the ledger tells it from the other layout read.
- The drain ran the jobs in its own order beside other sessions' development jobs, which held
  publication jobs until their start conditions held.

## Files

| File | What |
|---|---|
| `floor-records.jsonl.gz`, `floor.json` | the floor jobs' attempts; `guard_protocol.py floor`'s output |
| `build-m46.json` | `v0.11.0`'s three links, as `guard_protocol.py build` wrote it |
| `reread.py` | the floor and screen re-read manifests: the stage's manifest cut to the short cells |
| `jobs/` | every manifest as submitted, `<job>-<job id>.json` |
| `guard-records.jsonl.gz` | the screen and layout reads' attempts, pooled for `gate` |
| `k13-records.jsonl.gz` | the `katsura-13` layout read's attempts |
| `records.jsonl.gz` | the baseline cells' attempts |
| `tables.md` | `tables.py tables`: ledger, floor, the two gates, the baseline cells |

## Run

```sh
R=research/2624-baseline; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id)
$G build v0.11.0 --tree m46 --dir /buildcache/cargo-target/zeebra-2624/layout-m46 --out $R/build-m46.json \
  --expect-sha256 13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b
$G manifest floor --build research/2590-guard-protocol/build-z0.json --agent "$ID" --issue 2624 > $R/jobs/floor.json
$G manifest screen --build $R/build-m46.json --build research/2590-guard-protocol/build-z0.json \
  --agent "$ID" --issue 2624 > $R/jobs/screen.json
for j in mq20 h412 air b8x8-bb; do python3 $R/plan.py $j --agent "$ID" > $R/jobs/$j.json; done
tools/bench-job submit --unattended $R/jobs/<job>.json          # the drain runs it
python3 $R/reread.py floor --records $R/floor-records.jsonl.gz --agent "$ID" --job <name> > $R/jobs/<name>.json
python3 $R/tables.py extract /buildcache/bench-jobs/<floor ids>... --out $R/floor-records.jsonl.gz
$G floor $R/floor-records.jsonl.gz --tree z0 --out $R/floor.json
python3 $R/tables.py extract /buildcache/bench-jobs/<screen and layout ids>... --out $R/guard-records.jsonl.gz
$G due $R/guard-records.jsonl.gz --num z0 --den m46     # the cells for `manifest layout --rows`
$G manifest layout --build $R/build-m46.json --build research/2590-guard-protocol/build-z0.json \
  --rows babybear/katsura-13:8 --agent "$ID" --issue 2624 > $R/jobs/k13.json
$G gate $R/guard-records.jsonl.gz $R/k13-records.jsonl.gz --num z0 --den m46 --floor $R/floor.json
python3 $R/tables.py tables > $R/tables.md
```

A manifest names its agent, so one regenerated from another checkout is a different job.
