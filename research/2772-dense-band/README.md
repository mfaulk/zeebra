# #2772: M49 package D's build, the dense band against Z0

Records for [`docs/research/m49-d-dense-band.md`](../../docs/research/m49-d-dense-band.md); the plan
is `docs/MILESTONE-EVERY-CELL.md` §3 D and §4.

- **Z0:** tag `v0.13.0`, `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1`, package A's three links
  (`build-z0.json`, copied from `research/2752-baseline/`): `l0` `59cf4c56…e2f4`. Not
  rebuilt here. Its layout floor is A's (`floor-z0.json`, copied from the same place).
- **cand:** `5e911b818d4034e98be2628b8055cc2fcba6af27`, this branch's change alone
  (`band_min_sparse_percent` 50 → 0), in three links from
  `python3 tools/guard_protocol.py build 5e911b81… --tree cand --dir /buildcache/cargo-target/zeebra-2772/layout-cand`
  (`build-cand.json`, tag `measured/2772-dense-band`, since the branch was rebased after the build): `l0` `0e4d627c…caa6`, `l1` `a62c8696…301f`, `l2` `4d83d3d2…4f20`, all pinned.
  Both trees are `m34_matrix` built `--release --locked` with no feature, thin LTO, 16 codegen units.
- **Ledger:** 1.90 P620 hours of attempts: `pairs` 0.66, `b8x8` 0.52, the screen and its re-reads
  0.71. D's total is 2.34 of its 3 with #2756's 0.44 (`tools/bench-job hours D=2756,2772`).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), `tools/bench-job` through the
  unattended drain, publication mode on CPUs 8–39, an attempt on the first *w* of them, no retries.
  No arm carries a flag: each tree's default route, `--engine adaptive`.

## Declared before any attempt

Every manifest is in `jobs/` as submitted, committed and pushed before its first attempt.

| Job | Id | Rows | Workers | Pairs a cell | Declared by |
|---|---|---|---|--:|---|
| `pairs` | `40ebe55be1f3` | `mq-full-14-s0@babybear`; MinRank `gamba-minrank_d_3_p_2_q_8_r_2-15`; held-out `bilinear-4x12-s8014@babybear` | 1, 8 (MQ-14, MinRank); 8, 32 (4×12) | 3 | `plan.py pairs` |
| `screen` | `36c285c9ae96` | M40's 24 guard rows | 1, 8, 32 | 3 | `guard_protocol.py manifest screen` |
| `b8x8` | `5329bdb280ac` | `bilinear-8x8-s1@babybear` | 32 | 2 | `plan.py b8x8` |

## Changed after staging

- **`screen-reread`** (`06b55b8d3212`). Flagged screen attempts left nine cells at two clean pairs
  (`babybear/eco-12` at 1 and 32 workers; `w59/katsura-13` at 8; six more rows at 32).
  `reread.py` (S's, #2757) reads those cells on two more repetitions. It was written, committed and
  pushed before its first attempt, and it selects no outcome: a short cell passes or fails only on
  pairs it does not yet have.
- **`screen-reread2`** (`40a27ae686af`). In `screen-reread`, both `cand` attempts of `babybear/eco-12` at 32
  workers (0.5 s a call) were flagged for the bench clock, 3.4% off the session median, leaving that
  cell at two clean pairs. `reread.py` reads it on three more repetitions, staged the same way.

## Files

| File | What |
|---|---|
| `build-z0.json`, `floor-z0.json` | package A's Z0 build record and layout floor |
| `build-cand.json` | `guard_protocol.py build`'s record of the candidate |
| `plan.py`, `reread.py` | the declared jobs and the screen re-read |
| `jobs/` | every manifest as submitted |
| `records.jsonl.gz` | the `pairs` and `b8x8` attempts (#2277's extract) |
| `screen-records.jsonl.gz` | the `screen`, `screen-reread` and `screen-reread2` attempts |
| `tables.md` | the paired ratios and digests (#2277's `tables.py`) and the guard gate |

## Run

```sh
R=research/2772-dense-band; G="python3 tools/guard_protocol.py"; T="python3 research/2277-combined/tables.py"
ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
$G build 5e911b818d4034e98be2628b8055cc2fcba6af27 --tree cand --dir /buildcache/cargo-target/zeebra-2772/layout-cand --out $R/build-cand.json
python3 $R/plan.py pairs --agent "$ID" > $R/jobs/pairs.json
python3 $R/plan.py b8x8 --agent "$ID" > $R/jobs/b8x8.json
$G manifest screen --build $R/build-z0.json --build $R/build-cand.json --agent "$ID" --issue 2772 > $R/jobs/screen.json
tools/bench-job submit --unattended $R/jobs/<job>.json
$T extract $B/36c285c9ae96 --out $R/screen-records.jsonl.gz
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread-z0-cand --repetitions 2 > $R/jobs/screen-reread.json
$T extract $B/36c285c9ae96 $B/06b55b8d3212 --out $R/screen-records.jsonl.gz   # then reread.py again, --repetitions 3, for screen-reread2
$T extract $B/36c285c9ae96 $B/06b55b8d3212 $B/40a27ae686af --out $R/screen-records.jsonl.gz
$T extract $B/40ebe55be1f3 $B/5329bdb280ac --out $R/records.jsonl.gz
$G due $R/screen-records.jsonl.gz --num cand --den z0
$G gate $R/screen-records.jsonl.gz --num cand --den z0 --floor $R/floor-z0.json
$T tables $R/records.jsonl.gz
```
