# #2757: M49 package S, #2725's read against Z0, the guards and the census on top of it

The note is [`docs/research/m49-s-serial-pass.md`](../../docs/research/m49-s-serial-pass.md); the
plan is `docs/MILESTONE-EVERY-CELL.md` §3 S.

- **Z0:** `v0.13.0` (`8e34a8d0`), M49 A's three links (`research/2752-baseline/build-z0.json`).
- **`cand`:** `2b87c3b9a826ff0065e6c417714a77b77ddcb7bf`, #2725's merge (PR #2733), three links from
  `python3 tools/guard_protocol.py build 2b87c3b9a --tree cand` (`build-cand.json`): `l0`
  `7711dfce…aca8`, all in the pinned store.
- **Census binary:** `cand`'s tree plus #2627's instrument, `--features research-one-thread`
  (`build-census.sh`, `build-census.json`: `5803edd3…e962`).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved by the drain),
  no retries, 2027-01-01 16:14Z–18:38Z. Publication mode for the guard screen; development mode
  for the A/B and the census.

## Declared before any attempt

`plan.py` declares the A/B and census jobs; `tools/guard_protocol.py manifest screen` writes the
screen and `reread.py` its re-read. Every manifest is in `jobs/<job>.json` as submitted, committed
and pushed before its first attempt.

| Job | Id | Rows | Workers | Attempts a cell | Arms |
|---|---|---|---|--:|---|
| `ab` | `65ba7c83449a` | held-out 4×12 s8014; the panel's seed 4×12 s1 at 32 | 8, 32 | 5 | `z0`, `cand` |
| `b8` | `4252e152b014` | `bilinear-8x8-s1@babybear` | 32 | 2 | `z0`, `cand` |
| `l412` | `4ed9291aec92` | held-out 4×12 s8014 | 32 | 3 | #2627's census arms: `z0`, `base` (= `cand`), `idle`, `levels` |
| `screen` | `ab5c43176ce5` | M40's 24 guard rows | 1, 8, 32 | 3 | `z0`, `cand` default links |
| `screen-reread` | `5c9471341369` | the 7 screen cells left short | 1, 32 | 2 | as `screen` |
| `ab32-reread` | `ac1add947d07` | `ab`'s 32-worker cells | 32 | 4 | as `ab` |
| `l412-reread` | `dcce7f057aca` | as `l412` | 32 | 3 | as `l412` |

The three re-reads were staged after the first read: off-median bench clocks left seven screen
cells short of clean pairs, and busy SMT siblings of CPUs 32–39 (96–103) flagged 12 of the A/B's 20
attempts at 32 workers and 11 of the census's 12. The re-reads were flagged as often (22 of 50 and
19 of 24 in all), so the 32-worker A/B holds three clean pairs a row and the census one clean
attempt of `idle` and `levels` and none of `z0`.

## Files

| File | What |
|---|---|
| `plan.py`, `reread.py`, `jobs/` | the declared jobs |
| `build-*.json`, `build-census.sh` | the measured binaries |
| `records.jsonl.gz` | `ab`, `b8`, `ab32-reread`, #2277's extract |
| `screen-records.jsonl.gz` | `screen`, `screen-reread`, #2277's extract |
| `census-records.jsonl.gz` | `l412`, `l412-reread`, #2627's extract |
| `tables.md` | the A/B, the guard gate and the census |

## Run

```sh
R=research/2757-serial-pass; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
$G build 2b87c3b9a --tree cand --dir /buildcache/cargo-target/zeebra-2757/layout-cand --out $R/build-cand.json
bash $R/build-census.sh 2b87c3b9a    # then pin the binary and write build-census.json
$G manifest screen --build research/2752-baseline/build-z0.json --build $R/build-cand.json --agent "$ID" --issue 2757 > $R/jobs/screen.json
for j in ab b8 l412; do python3 $R/plan.py $j --agent "$ID" > $R/jobs/$j.json; done
tools/bench-job submit --unattended $R/jobs/<job>.json
python3 research/2277-combined/tables.py extract $B/65ba7c83449a $B/4252e152b014 $B/ac1add947d07 --out $R/records.jsonl.gz
python3 research/2277-combined/tables.py extract $B/ab5c43176ce5 $B/5c9471341369 --out $R/screen-records.jsonl.gz
python3 research/2627-one-thread/tables.py extract $B/4ed9291aec92 $B/dcce7f057aca --out $R/census-records.jsonl.gz
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread-cand --repetitions 2 > $R/jobs/screen-reread.json
for j in ab32-reread l412-reread; do python3 $R/plan.py $j --agent "$ID" > $R/jobs/$j.json; done
$G gate --num cand --den z0 --floor research/2752-baseline/floor.json $R/screen-records.jsonl.gz
python3 research/2277-combined/tables.py tables $R/records.jsonl.gz
python3 research/2627-one-thread/tables.py tables $R/census-records.jsonl.gz
```

`tables.md` is the last three outputs under one header (sections A, B, C). A manifest names its
agent, so one regenerated from another checkout is a different job.
