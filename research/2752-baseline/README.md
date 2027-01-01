# #2752: M49 package A, Z0 at 0.13.0, the floor, the baseline cells, `main` and the short grobx cells

The note is [`docs/research/m49-a-baseline.md`](../../docs/research/m49-a-baseline.md); the plan is
`docs/MILESTONE-EVERY-CELL.md` §3 A.

- **Z0:** `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1`, tag `v0.13.0`, in three links from
  `python3 tools/guard_protocol.py build v0.13.0 --tree z0 --expect-sha256 07956ecf…f083`
  (`build-z0.json`): `l0` `59cf4c56…e2f4`, `l1` `cfbfd36f…a207`, `l2` `42018ddb…9bde`, all in the
  pinned store. `l0` does not reproduce the measured tree `f68e790b`'s `07956ecf…f083`
  (`reproduces_expected: false`): the tag differs from it in compiled input only by the version
  bump in `Cargo.toml` and `Cargo.lock`, which changes the crate's metadata hash.
- **`main`:** `c44997c05e56aa504d91114c1ced6a4fa4e66440`, the commit where the M49 plan merged
  (#2762), one link (`--layouts 1`, `build-main.json`): `e4274b23…7d59`.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved by the drain),
  an attempt on the first *w* of them, no retries. Publication mode for the floor, the baseline
  cells and the short cells; development mode for `main-*`.

## Declared before any attempt

`plan.py` declares the baseline, `main` and short-cell jobs; `tools/guard_protocol.py manifest floor`
writes the floor. Every manifest is in `jobs/<job>.json` as submitted, committed and pushed
before its first attempt.

| Job | Rows | Workers | Attempts a cell | Arms |
|---|---|---|--:|---|
| `floor` | M40's 24 guard rows | 1, 8, 32 | 3 | Z0's three links |
| `air` | Poseidon2 AIR chain heights 1–4, basis | 1, 8, 32 | 3 | Z0 |
| `h412` | held-out `bilinear-4x12-s8014@babybear` | 8, 32 | 9 | Z0 |
| `mq14` | `mq-full-14-s0@babybear` | 8 | 3 | Z0 (its one-worker cell is `short-w1`'s) |
| `b8x8-bb` | `bilinear-8x8-s1@babybear` | 32 | 2 | Z0 |
| `main-air`, `main-h412`, `main-mq14`, `main-b8x8` | the same cells, MQ-14 at 1 and 8 | as above | 3, 3, 1, 1 | Z0 and `main`, dev |
| `short-w1` | planted MQ-20 at 2³¹ − 1 and GF(31), MQ-14, MQ-13, MinRank, bilinear 4×12 s1 | 1 | 3 | Z0 (panel line) and grobx 0.202.2 |
| `short-w8` | bilinear 4×12 s1 | 8 | 3 | Z0 and grobx |
| `short-air` | AIR chain heights 3 and 4 | 1, 8, 32 | 3 | Z0 and grobx |

The `short-*` jobs are M48 I's panel jobs (`research/2631-integration/panel.py` on M45's
`research/2279-panel/plan.py`) with Z0's `l0` in place of the final tree and only the Zeebra and
grobx arms. `short-w8` adds bilinear 4×12 s1 at 8 workers (grobx on one pair in M48 I's panel),
which the plan's list of short cells left out.

## Changed after staging

Each re-read was written, committed and pushed before its first attempt.

- **`floor-reread`.** Ten flagged floor attempts (nine for the bench clock 3.0–6.9% off the session
  median, one for rest load 4.13) left eight cells short of three repetitions holding all three
  links (`babybear/eco-12` at 1 worker; seven rows at 32). `reread.py floor` reads those cells on
  one more repetition of the three links. The floor has no pass or fail, so reading it again
  selects no outcome.
- **`floor-reread2`.** In `floor-reread`, `babybear/eco-12` at 32 workers was flagged on two links
  for a busy SMT sibling (CPU 96, 15–16%), leaving it at two full repetitions, and
  `babybear/katsura-12` at 32, whose flags had broken two of its three first repetitions, held
  two after one re-read. `reread.py floor` reads those two cells once more.
- **`air-reread`.** One `air` attempt (height 1 at 8 workers) was flagged for the bench clock, 5.8%
  off; that cell was read once more (`plan.py air-reread`).

## Files

| File | What |
|---|---|
| `build-z0.json`, `build-main.json` | `guard_protocol.py build`'s records |
| `plan.py`, `reread.py` | the declared jobs and the floor re-read |
| `jobs/` | every manifest as submitted |
| `floor-records.jsonl.gz`, `floor.json` | the floor jobs' attempts; `guard_protocol.py floor`'s output |
| `records.jsonl.gz` | the baseline cells' attempts |
| `main-records.jsonl.gz` | `main` beside Z0 |
| `short-records.jsonl.gz` | the short cells, #2279's extract |
| `m48-short-cells.json` | M48 I's ratios on the same cells, copied from `research/2631-integration/panel-tables.md` §2.1 |
| `tables.py`, `tables.md` | ledger, floor, cells, `main ÷ z0`, short cells |

## Run

```sh
R=research/2752-baseline; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
$G build v0.13.0 --tree z0 --dir /buildcache/cargo-target/zeebra-2752/layout-z0 --out $R/build-z0.json \
  --expect-sha256 07956ecfaa07ba7179c2c79282842b90f63f242760ec35f7ebbc27c5e062f083
$G build c44997c05 --tree main --layouts 1 --dir /buildcache/cargo-target/zeebra-2752/layout-main --out $R/build-main.json
$G manifest floor --build $R/build-z0.json --agent "$ID" --issue 2752 > $R/jobs/floor.json
for j in $(python3 $R/plan.py --list | grep -o '^[a-z0-9-]*:' | tr -d :); do python3 $R/plan.py $j --agent "$ID" > $R/jobs/$j.json; done
tools/bench-job submit --unattended $R/jobs/<job>.json
python3 $R/tables.py extract $B/<floor ids> --out $R/floor-records.jsonl.gz
python3 $R/reread.py floor --records $R/floor-records.jsonl.gz --agent "$ID" --job guard-floor-reread-z0 > $R/jobs/floor-reread.json
$G floor $R/floor-records.jsonl.gz --tree z0 --out $R/floor.json
python3 $R/tables.py extract $B/<air h412 mq14 b8x8-bb air-reread ids> --out $R/records.jsonl.gz
python3 $R/tables.py extract $B/<main-* ids> --out $R/main-records.jsonl.gz
python3 $R/tables.py extract-panel <short-* ids> --out $R/short-records.jsonl.gz
python3 $R/tables.py tables > $R/tables.md
```

A manifest names its agent, so one regenerated from another checkout is a different job.
