# #2627: what one thread holds on bilinear 4×12 (M48 package S)

**Status: run on 2026-12-30.** Note: [`docs/research/m48-s-census.md`](../../docs/research/m48-s-census.md).
Plan: `docs/MILESTONE-PRODUCT-RATE.md` §3 S.

| | |
|---|---|
| Commit | `04571a22b0cbc6e796f2eeb4a49bba400819a179` (tag `measured/2627-census`): `651f608f` (0.12.0 and M48's plan) plus the instrument |
| Machine | bench host, Threadripper PRO 5995WX, CCDs 1–4 reserved by the drain (CPUs 8–39), 2026-12-30 |
| Build | `build.sh`: an archive of the commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `cargo build --release --locked -j24 --example m34_matrix` |
| Binaries | `census` `830404831cd7c50fa140b5f378d008aab3a263d34f1e0a5b9126f017a2bf022c` (`--features research-one-thread`), `base` `3f31d7e3106ef82d562d44296fd35af03afeaec16fdb6252e4a5eba41bb58f95`, Z0 `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387` (`v0.12.0`, #2624); all in the pinned store |
| Jobs | `s412` `7d8e102222f6`; `s8` `248408dd60d3` and `s32r` `d1a745e4cb0b` cancelled unstarted (below); manifests in `jobs/` |
| Child wall | 695 s (0.19 h) over 48 attempts, of the 10,800 s budget (`tables.py ledger`) |
| Records | `records.jsonl.gz`, one line an attempt of `s412` (`tables.py extract`); `tables.md` from it |

**Flagged attempts.** The harness flagged five of `s412`'s 48 attempts (a busy SMT sibling,
rest-of-box load 4.04, compiler processes on the box); they are in the records with `flagged: true`
and the reason, and no table uses them. **Cancelled.** `s8` and `s32r` were submitted after `s412`
and cancelled before they started: they were queued behind about 2.9 h of other publication jobs,
all held on rest-of-box load.

## The question

At 32 workers the held-out bilinear 4×12 call runs on one thread for part of its wall. Which
stages hold that thread, what keeps each serial, and would moving one onto the team bring the call
to 0.90 of Z0 (#2628's gate)?

## The instrument

`research-one-thread` (`Cargo.toml` at the measured commit, owner #2627; it never reached `main`), read through `m34_matrix --team-idle
--one-thread`. It extends the kept `research-team-idle` recording: with levels on, every seat,
wait and span is kept with its thread, and after the call a sweep charges each instant to its
stage by the number of threads computing (alive and in no wait). The ranked cascade pass gains the
wait marks the one-row pass had, a `Tail` span from a row's head to its final row, and a `Guarded`
span for a finished-row wait while the earlier row's head exists and does not serve the waiting
row. The marks compile to nothing without the feature; `base` ÷ Z0 prices them.

## Declared before any attempt

**Arms.** Every arm passes `--stages` and M44's wide command line (`plan.py`).

| Arm | Binary | Flags | Reads |
|---|---|---|---|
| `z0` | Z0 | none | the denominator of #2628's gate |
| `base` | `base` | none | the reference clock and digest; `base` ÷ Z0 prices the off-build marks |
| `idle` | `census` | `--team-idle` | the stage split without the interval log |
| `levels` | `census` | `--team-idle --one-thread` | each stage's wall by the number of threads computing |

**Jobs** (`plan.py --list`). `tools/bench-job` publication mode, unattended through the drain,
arms rotated one place a repetition.

| Job | Rows | Workers | Arms | Repetitions | Estimate (s) |
|---|---|---|---|--:|--:|
| `s412` | `bilinear-4x12-s8014@babybear` (held out), `bilinear-4x12-s1@babybear` | 8, 32 | all four | 3 | 800 |
| `s8` | `bilinear-8x8-s1@babybear` | 32 | `levels` | 1 | 700 |
| `s32r` | as `s412`, re-read after five of its attempts were flagged | 32 | all four | 3 | 450 |

Budget: 10,800 s of child wall (3.0 h of package S's 8).

**What is and is not a timing.** An armed arm reads a clock at every claim and wait, so its
`call_ns` is not a timing; the census's figures are shares of one attempt's wall. `--stages` costs
every arm alike, so `base` ÷ Z0 is a ratio of like attempts. Every arm of a row must return one
basis digest.

## Running it

```sh
tools/bench-job quiet-needed                     # exit 1 = no publication job a build would hold
tools/bench-job build-lock -- research/2627-one-thread/build.sh <commit> census
tools/bench-job build-lock -- research/2627-one-thread/build.sh <commit> base
for j in s412 s8 s32r; do
    python3 research/2627-one-thread/plan.py $j --agent "$(scripts/agent/zb-claim.sh id)" > research/2627-one-thread/jobs/$j.json
    tools/bench-job submit --unattended research/2627-one-thread/jobs/$j.json
done
python3 research/2627-one-thread/tables.py extract /buildcache/bench-jobs/7d8e102222f6 \
    --out research/2627-one-thread/records.jsonl.gz
python3 research/2627-one-thread/tables.py tables research/2627-one-thread/records.jsonl.gz > research/2627-one-thread/tables.md
```

`build.sh` and `plan.py` need the measured commit's tree (the feature); `tables.py` reads the
committed records on any.

## Files

| File | What |
|---|---|
| `build.sh` | one arm's binary from a commit, pinned |
| `plan.py` | the jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `tables.py` | `extract`, `ledger`, `tables`, `json`; tested by `tools/test/one-thread-tables-test.py` |
| `build-*.json` | the two binaries' digests |
