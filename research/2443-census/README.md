# #2443, #2444: the cascade census (M46 package C)

**Status: staged, not run.** No pinned attempt has been taken. The reads wait on Phase 0
(#2442, #2421); this directory holds the instrument's scripts and the jobs as declared. The note
will be `docs/research/m46-c-cascade-census.md`. Plan: `docs/MILESTONE-WORKING-CORES.md` §3 C.

## The question

How many of the 32 workers compute at once in the signature engine's ranked cascade, and where do
the others wait (#2443)? Where do the 24 added workers' thread-seconds go on bilinear 4×12
between 8 and 32 workers, stage by stage (#2444)? The census decides #2457's one build: park a
waiting worker, or give it more rows to take.

## The instrument

`research-cascade-census` (`src/grobner/sigf4/census.rs`), read through
`m34_matrix --cascade-census`; the fields are in `docs/guide/benchmarking.md`, *Who computes in
the ranked cascade*. `--team-idle` (the kept `research-team-idle`) gives the stage split from the
same run. The feature leaves with the note.

## Declared before any attempt

**Binaries**, two of one commit, by `build.sh` (an archive of the commit, an empty target
directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `cargo build --release --locked -j24`), put in
the pinned store; `build-census.json` and `build-base.json` will hold their SHA-256:

| Binary | Build | Arms |
|---|---|---|
| `census` | `--features research-cascade-census` | `plain`, `idle`, `census` |
| `base` | as the tree ships | `base` |

**Arms.** Every arm passes `--stages`.

| Arm | Flags | Reads |
|---|---|---|
| `base` | none | the reference clock and digest |
| `plain` | none, on the census binary | what the compiled-in, unarmed marks cost |
| `idle` | `--team-idle` | #2444's stage split, without the census's clock reads |
| `census` | `--team-idle --cascade-census` | #2443's census |

**Jobs** (`plan.py --list`). CCDs 1–4 reserved, CPUs 8–39, `tools/bench-job` publication mode,
attended, arms rotated one place a repetition. The command line is M44's wide one, as #2273 and
#2277 ran these rows.

| Job | Rows | Workers | Arms | Repetitions | Estimate (s) |
|---|---|---|---|--:|--:|
| `c412` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | `base`, `plain`, `idle`, `census` | 3 | 900 |
| | `bilinear-4x12-s1@goldilocks` | 8, 32 | `plain`, `census` | 3 | |
| `c8bb` | `bilinear-8x8-s1@babybear` | 32 | `plain`, `census` | 1 | 1,800 |
| `c8gl` | `bilinear-8x8-s1@goldilocks` | 32 | `census` | 1 | 3,000 |

Budget: 7,200 s of child wall (2.0 h of package C's 18); the three estimates sum to 5,700 s.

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
python3 research/2443-census/tables.py extract /buildcache/bench-jobs/<id>... --out research/2443-census/records.jsonl.gz
python3 research/2443-census/tables.py tables research/2443-census/records.jsonl.gz > research/2443-census/tables.md
```

## Files

| File | What |
|---|---|
| `build.sh` | one arm's binary from a commit, pinned |
| `plan.py` | the jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `run.sh` | runs the submitted jobs in order under the budget |
| `tables.py` | `extract`, `ledger`, `tables`, and `reply` for a run made by hand; tested by `tools/test/cascade-census-tables-test.py` |
