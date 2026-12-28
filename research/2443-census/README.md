# #2443, #2444: the cascade census (M46 package C)

**Status: run on 2026-12-27.** Note: [`docs/research/m46-c-census.md`](../../docs/research/m46-c-census.md).
Plan: `docs/MILESTONE-WORKING-CORES.md` §3 C.

| | |
|---|---|
| Commit | `f23bc525` (tag `measured/2443-census`), `main` at `228a1463` plus the instrument |
| Machine | bench host, Threadripper PRO 5995WX, CCDs 1–4 reserved (CPUs 8–39), 2026-12-27 |
| Build | `build.sh`: an archive of the commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `cargo build --release --locked -j24 --example m34_matrix` |
| Binaries | `census` `eea49f22867526935e112bc562e31d76c50db70a2b01db6c8f6891e0323e5c2f`, `base` `7886c1bcb0deb54faf721b24a9f8d6fd2e84b7bdf460c9f2e53db71a1acda80f` (`build-*.json`), in the pinned store |
| Jobs | `c412` `5c2f6013bab0`, `c8bb` `2adb9149ce50`, `c8gl` `e8c1f93445e8`, re-reads `c412r` `9c5a707075bf` and `c412g` `decd64ee1e68`; manifests in `jobs/` |
| Records | `records.jsonl.gz`, one line an attempt (`tables.py extract`); `tables.md` from it |
| Child wall | 6,464 s (1.80 h) over 60 attempts, of the 7,200 s budget (`tables.py ledger`) |

**Excluded attempts.** Other sessions ran on the bench CPUs during `c412`. Every attempt that ran
in 00:50:23Z–00:58:30Z or 01:09:00Z–01:11:30Z and every attempt the harness flagged is excluded:
attempts 0–9, 11 and 26–31. They are in the records with `flagged: true` and the reason. Each
cell was re-read once by `c412r` and `c412g`.

## The question

How many of the 32 workers compute at once in the signature engine's ranked cascade, and where do
the others wait (#2443)? Where do the 24 added workers' thread-seconds go on bilinear 4×12
between 8 and 32 workers, stage by stage (#2444)? The census decides #2457's one build: park a
waiting worker, or give it more rows to take.

## The instrument

`research-cascade-census` (`src/grobner/sigf4/census.rs`), read through
`m34_matrix --cascade-census`. `--team-idle` (the kept `research-team-idle`) gives the stage split
from the same run. The feature left the tree with the study: `335808ed` is the last commit of
`main` that carried it (`54ab064d` already has every field), and its `docs/guide/benchmarking.md`, *Who computes in the ranked cascade*, lists the
reply's fields. `build.sh` and `plan.py` here need that tree; `tables.py` reads the committed
records on any.

## Declared before any attempt

**Binaries**, two of one commit, by `build.sh` (an archive of the commit, an empty target
directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `cargo build --release --locked -j24`), put in
the pinned store; `build-census.json` and `build-base.json` hold their SHA-256:

| Binary | Build | Arms |
|---|---|---|
| `census` | `--features research-cascade-census` | `plain`, `idle`, `census`, `sleep` |
| `base` | as the tree ships | `base` |

**Arms.** Every arm passes `--stages`.

| Arm | Flags | Reads |
|---|---|---|
| `base` | none | the reference clock and digest |
| `plain` | none, on the census binary | what the compiled-in, unarmed marks cost |
| `idle` | `--team-idle` | #2444's stage split, without the census's clock reads |
| `census` | `--team-idle --cascade-census` | #2443's census |
| `sleep` | `census` and `--cascade-sleep-us 50` | a wait sleeps where it would yield: the stand-in for parking |

**Jobs** (`plan.py --list`). CCDs 1–4 reserved, CPUs 8–39, `tools/bench-job` publication mode,
attended, arms rotated one place a repetition. The command line is M44's wide one, as #2273 and
#2277 ran these rows.

| Job | Rows | Workers | Arms | Repetitions | Estimate (s) |
|---|---|---|---|--:|--:|
| `c412` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | `base`, `plain`, `idle`, `census`, `sleep` | 3 | 1,000 |
| | `bilinear-4x12-s1@goldilocks` | 8, 32 | `plain`, `census` | 3 | |
| `c8bb` | `bilinear-8x8-s1@babybear` | 32 | `plain`, `census`, `sleep` | 1 | 2,600 |
| `c8gl` | `bilinear-8x8-s1@goldilocks` | 32 | `census` | 1 | 3,000 |
| `c412r` | the BabyBear 4×12 row, re-read | 8, 32 | as `c412` | 1 | 250 |
| `c412g` | the Goldilocks 4×12 row, re-read | 8, 32 | `plain`, `census` | 1 | 200 |

Budget: 7,200 s of child wall (2.0 h of package C's 18); the estimates sum to 7,050 s.

**What is and is not a timing.** An armed arm reads a clock at every claim and wait, so its
`call_ns` is not a timing read. `plain ÷ base` prices the marks; `census ÷ plain` prices the
log. The census's own figures are shares of one attempt's wall and thread time. Every arm of a
row must return one basis digest.

## Running it

```sh
tools/bench-job quiet-needed                     # exit 1 = no publication job a build would hold
tools/bench-job build-lock -- research/2443-census/build.sh <commit> census
tools/bench-job build-lock -- research/2443-census/build.sh <commit> base
mkdir -p research/2443-census/jobs
for j in c412 c8bb c8gl; do
    python3 research/2443-census/plan.py $j --agent "$(scripts/agent/zb-claim.sh id)" > research/2443-census/jobs/$j.json
    tools/bench-job submit research/2443-census/jobs/$j.json     # prints the job id
done
# commit and push the manifests and build-*.json, then:
tools/bench-reserve.sh reserve 1,2,3,4
research/2443-census/run.sh c412=<id> c8bb=<id> c8gl=<id>
tools/bench-reserve.sh release
python3 research/2443-census/tables.py extract /buildcache/bench-jobs/<id>... --out research/2443-census/records.jsonl.gz \
    --exclude 2026-12-27T00:50:23,2026-12-27T00:58:30 --exclude 2026-12-27T01:09:00,2026-12-27T01:11:30
python3 research/2443-census/tables.py tables research/2443-census/records.jsonl.gz > research/2443-census/tables.md
```

## Files

| File | What |
|---|---|
| `build.sh` | one arm's binary from a commit, pinned |
| `plan.py` | the jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `run.sh` | runs the submitted jobs in order under the budget |
| `tables.py` | `extract`, `ledger`, `tables`, and `reply` for a run made by hand; tested by `tools/test/cascade-census-tables-test.py` |
