# M39 package T: worker scaling by stage against grobx (#1609)

The note is
[`docs/research/m39-t-scaling-attribution.md`](../../docs/research/m39-t-scaling-attribution.md).

**Measured at:** Zeebra `33d3a80a` (tag `measured/1609-clocks`; M39's Z0 `6cf14a21` plus the
clocks of PR #1614 and two documentation commits), two `m34_matrix` binaries built from one
`git archive` of that commit with `--release`; M39's Z0 binary and its grobx 0.202.1 `0ac297af`
driver from `/buildcache/cargo-target/zb-m39/z0` (package A's, #1605), both `--release`.
`tools/bench-job` in publication mode on CPUs 8–23 of the reserved bench host (Threadripper PRO
5995WX), 2026-12-05. Job `88a6d46ee1f1`; the corrective off-arm job is `825019a1ff8c`
(`manifest.py --off-arm --repetitions 10`: `zeebra-exact` and `z0-exact` at one worker on
Katsura-13 and Noon-10).

| File | What |
|---|---|
| `manifest.py` | writes the job's inputs and manifest from #1549's saved requests |
| `records.jsonl.gz` | one line per attempt, extracted from the job's journal: arm, row, workers, repetition, call time, call CPU time, basis digest, Zeebra's stage clocks, grobx's report summed by run |
| `table.py` | `extract` writes the records; `tables` writes `tables.md` from them. It imports the report parser and stage mapping of `research/1568-m38-attribution/table.py` |
| `tables.md` | every table the note quotes |

## Arms

Ten rows at 2³¹ − 1, five repetitions, arm order rotated. A worker count `w` is pinned to the first
`w` CPUs of 8–23: 4 and 8 workers sit on one CCD, on physical cores whose siblings are idle.

| Arm | Binary | Flags or request | Counts |
|---|---|---|---|
| `zeebra-sig` | `m34_matrix --features research-sigf4` at `33d3a80a` | `--engine sig --stages`: the signature engine forced, with its stage clocks | 1, 4, 8 workers |
| `zeebra-exact` | `m34_matrix`, no feature, at `33d3a80a` | `--engine adaptive` (the scored arm) | 1, 4, 8 workers |
| `z0-exact` | M39's Z0 `m34_matrix`, no feature, at `6cf14a21` | `--engine adaptive` | 1 worker |
| `grobx-exact-t1`, `-t8` | grobx driver 0.202.1 | #1549's `grobx_exact.json` (`exact_reduction`, digest-only) with `workers` 1 and 8 | 1, 8 threads |

`z0-exact` is the off-arm control for PR #1614's clocks: `zeebra-exact` ÷ `z0-exact` at one worker
is `tables.md` §2, the one table that also reads the corrective job. Every other table reads the
first job alone.

## Reproducing

```sh
python3 research/1609-m39-t/table.py tables research/1609-m39-t/records.jsonl.gz
```

`table.py extract JOB_DIR... OUT` reads the job's journal under `/buildcache/bench-jobs`, which is
pruned; its output is committed. The binaries, each in its own `CARGO_TARGET_DIR` under
`/buildcache` with `RUSTC_WRAPPER=""` and `CARGO_INCREMENTAL=0`:

```sh
git archive 33d3a80a | tar -x -C "$SRC" && cd "$SRC"
cargo build -j24 --release --locked --example m34_matrix --features research-sigf4
cargo build -j24 --release --locked --example m34_matrix
```

The job:

```sh
python3 research/1609-m39-t/manifest.py --from /buildcache/cargo-target/zeebra-1568/inputs \
    --inputs "$SCRATCH/inputs" --commit 33d3a80a296b293428ad8aeb0c6c5dedae97cc36 \
    --sig "$BIN/sig/m34_matrix" --plain "$BIN/plain/m34_matrix" \
    --z0 /buildcache/cargo-target/zb-m39/z0/m34_matrix \
    --z0-commit 6cf14a21fa133651f8c22427ee98c29f25cac1fd \
    --grobx /buildcache/cargo-target/zb-m39/z0/grobx-driver --agent "$AGENT" > manifest.json
tools/bench-job submit --unattended manifest.json
```

The corrective job is the same command with `--off-arm --repetitions 10 --job m39-t-off-arm`.

```sh
python3 research/1609-m39-t/table.py extract /buildcache/bench-jobs/88a6d46ee1f1 \
    /buildcache/bench-jobs/825019a1ff8c research/1609-m39-t/records.jsonl.gz
```
