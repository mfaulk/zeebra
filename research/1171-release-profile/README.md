# #1171: build-time versus runtime cost of release profiles

The data behind [`docs/research/release-profile.md`](../../docs/research/release-profile.md).

**Measured at:** `079cf302` (tag `measured/1171-profiles`). Every arm is that one tree, built with a
different `CARGO_PROFILE_RELEASE_LTO` / `CARGO_PROFILE_RELEASE_CODEGEN_UNITS` override.
**Across profiles:** that is the subject. Each runtime figure is a ratio of one profile to P0
(`lto=fat`, `codegen-units=1`) inside one repetition; each build time is labelled with its profile.
Development mode only; the workstation was shared throughout.

| File | What it is |
|---|---|
| `profiles.sh` | The candidates as environment overrides, and the private target directory of each |
| `build-arms.sh` | Builds the runtime arms from one extracted tree |
| `job.py` | Writes the two `bench-job` manifests: `f4` (the 12 M33 rows) and `rest` (the M35 panel, field benches, sparse matvec, and the M33 rows for the arms `f4` did not carry) |
| `run-jobs.sh` | Submits and runs them in turn inside an existing CCD reservation |
| `build-times.sh` | The build-time lanes; one JSON record per step, with load and cpuset width |
| `timings.py` | Reads the `zeebra` unit, or the slowest units, out of a `cargo --timings` report |
| `add-inline.py` | The `#[inline]` experiment: annotates every function with a body under `src/fields/` |
| `summarize.py` | `extract` reduces a job journal to `runtime-*.json.gz`; `build` and `runtime` print the tables |
| `build-*.jsonl` | Every build-time record, failed steps included |
| `runtime-*.json.gz` | Every runtime attempt: arm, cell, repetition, status, contamination flag and figures |
| `tables-build.md` | `summarize.py build` output |
| `tables-runtime-{clean,unfenced,cycles}.md` | `summarize.py runtime` output three ways: wall over unflagged attempts, wall over every attempt, CPU cycles. Both sessions are void under the contamination rule, which is why there are three |

## Reproduce

Keep target, temporary and output directories on `/buildcache`, never `$HOME`.

```sh
R=/buildcache/cargo-target/zeebra-1171; mkdir -p $R/tmp $R/src-rt $R/src-bt
git archive -o $R/src.tar measured/1171-profiles
tar -xf $R/src.tar -C $R/src-rt; tar -xf $R/src.tar -C $R/src-bt

# Runtime: build the arms, then run the jobs inside a reservation (tools/bench-reserve.sh status).
research/1171-release-profile/build-arms.sh $R/src-rt 16
RP_ARM_IDS=P5 research/1171-release-profile/build-arms.sh $R/src-rt 16
# The #[inline] arms: the same tree, annotated, built as P1 and P2 into <id>-inl.
mkdir $R/src-inl; tar -xf $R/src.tar -C $R/src-inl
python3 research/1171-release-profile/add-inline.py $R/src-inl
RP_ARM_IDS="P1 P2" RP_ARM_SUFFIX=inl research/1171-release-profile/build-arms.sh $R/src-inl 16
cp <the M35 catalog named by research/1162-m35-baseline/catalog-digests.json> $R/m35-catalog.json
research/1171-release-profile/run-jobs.sh "$(scripts/agent/zb-claim.sh id)" f4:9 rest:7
python3 research/1171-release-profile/summarize.py extract <job-id> research/1171-release-profile/runtime-<kind>-<job-id>.json.gz

# Build times. The source directory is edited, so it must be an extracted tree, not a checkout.
research/1171-release-profile/build-times.sh $R/src-bt $R/build.jsonl 0 2
RP_INCREMENTAL=1 RP_SUFFIX=inc RP_STEPS="edit-fields edit-hot edit-example" \
  research/1171-release-profile/build-times.sh $R/src-bt $R/build-incremental.jsonl 0 2 P1 P2
# The warm edit loop, without and with incremental compilation.
RP_SUFFIX=warm RP_STEPS="edit-example edit-hot-example" \
  research/1171-release-profile/build-times.sh $R/src-bt $R/build-warm-loop.jsonl 0 0 P1 P2 P5
RP_INCREMENTAL=1 RP_SUFFIX=inc2 RP_STEPS="edit-example edit-hot-example" \
  research/1171-release-profile/build-times.sh $R/src-bt $R/build-warm-loop.jsonl 0 0 P1 P2 P5

python3 research/1171-release-profile/summarize.py build research/1171-release-profile/build-*.jsonl
python3 research/1171-release-profile/summarize.py runtime --clean research/1171-release-profile/runtime-*.json.gz
```

The serial profiles (P0, P4) take about eleven minutes per library build, so the committed records
came from separate lanes on separate copies of the tree: one each for P0 and P4, which occupy one
core, and one for the parallel profiles, which were never timed beside each other. The document's
*How shared the machine was* section lists what else ran.

`job.py` also defines `P1n`, P1 built with `CARGO_INCREMENTAL=1`. That arm was built and queued but
never run, so no record here carries it. The sparse-matvec CSVs each run wrote and criterion's own
estimates were not kept; the figures `summarize.py` reads are in `runtime-rest-*.json.gz`.
