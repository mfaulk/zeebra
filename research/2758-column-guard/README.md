# #2758: the column-local head guard, its development A/B and its gate read against Z0

Note: [`docs/research/m49-s-column-guard.md`](../../docs/research/m49-s-column-guard.md).

Bench host (Threadripper PRO 5995WX), `tools/bench-job` on CPUs 8–39. The development A/B ran
2027-01-01 15:22Z; the gate read and the guard screen 2027-01-02 00:29Z onward.

## Builds

Each is built by `tools/guard_protocol.py build` from a `git archive` of its commit into an empty
directory (`--release --locked -j24`, `CARGO_INCREMENTAL=0`, under `bench-job build-lock`), and
pinned.

| File | Commit | Role |
|---|---|---|
| `build-base.json` | `main` at `70e1ff98` (#2725 in) | the development A/B's denominator, one link |
| `build-cand.json` | the guard's first commit | the development A/B's numerator, one link |
| `build-guard.json` | `31e043a96` (tag `measured/2758-column-guard`), the guard rebased on #2757 | the gate read's numerator, three links |

Z0 (`v0.13.0`) is `research/2752-baseline/build-z0.json`.

## Files

| File | What |
|---|---|
| `plan.py`, `jobs/ab.json` | the development A/B, `cand` ÷ `base` |
| `ab-records.jsonl.gz` | its records (`feadd35e4c1d`), #2277's extract |
| `gate.py`, `jobs/gate-*.json` | the gate read, `guard` ÷ Z0: `ab`, `b8` and their re-reads |
| `gate-records.jsonl.gz` | its records, #2277's extract |
| `jobs/screen.json`, `jobs/screen-reread*.json`, `jobs/layout.json` | the guard screen, its re-reads of short cells, and the layout read of due cells |
| `reread.py` | writes a screen re-read of the cells short of clean pairs |
| `screen-records.jsonl.gz` | the screen's records, #2277's extract |
| `gate.md` | `guard_protocol.py gate --num guard --den z0` over the screen records |

## Run

```sh
R=research/2758-column-guard; G="python3 tools/guard_protocol.py"; ID=$(scripts/agent/zb-claim.sh id); B=/buildcache/bench-jobs
$G build 31e043a96 --tree guard --dir /buildcache/cargo-target/zeebra-2758/layout-guard --out $R/build-guard.json
$G manifest screen --build research/2752-baseline/build-z0.json --build $R/build-guard.json --agent "$ID" --issue 2758 > $R/jobs/screen.json
$G manifest layout --build research/2752-baseline/build-z0.json --build $R/build-guard.json --rows babybear/eco-13:1,babybear/mq-full-12-s0:32 --agent "$ID" --issue 2758 > $R/jobs/layout.json
for j in ab b8 ab32-reread b8-reread; do python3 $R/gate.py $j --agent "$ID" > $R/jobs/gate-$j.json; done
python3 $R/reread.py --records $R/screen-records.jsonl.gz --agent "$ID" --job guard-screen-reread-guard --repetitions 2 > $R/jobs/screen-reread.json
tools/bench-job submit --unattended $R/jobs/<job>.json
python3 research/2277-combined/tables.py extract $B/8451efae6be1 $B/23739db59d3e $B/e582bead7996 $B/2bfa155ccb58 --out $R/gate-records.jsonl.gz
python3 research/2277-combined/tables.py extract $B/0eb18e25bd52 $B/fa5a2b086071 $B/44fd05fbb9c0 $B/3015781056e4 $B/c20b1cc03f6a --out $R/screen-records.jsonl.gz
$G gate --num guard --den z0 --floor research/2752-baseline/floor.json $R/screen-records.jsonl.gz > $R/gate.md
python3 research/2277-combined/tables.py tables $R/gate-records.jsonl.gz
```

The second and third screen re-reads (`screen-reread2.json`, `screen-reread3.json`) are the same
command with 4 and 8 repetitions: busy SMT siblings (#2780) kept flagging eco-13 at 32 workers.
