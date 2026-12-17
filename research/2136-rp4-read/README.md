# #2136: the bounded P620 read of Poseidon2 R_P = 4

Run 2026-12-17: jobs `a` and `b` completed, `c` and `d` were not run (decision in `docs/research/2136-rp4-fit-read.md`). Records: `records/` (journals, manifests, heartbeats), `records.jsonl.gz` (`read.py extract`), `report-a-rp3.md` and `report-b-rp4.md` (`bench-job report`). The text below is the plan as staged.

Four `bench-job` manifests for M44 package B's host read of `poseidon2-rf2-rp3-s0@goldilocks` and
`poseidon2-rf2-rp4-s0@goldilocks`, submitted attended and not started. The results are in the note, not here.
The opt-in is `F4Reduction::fit_parallel_workers` (#2155, PR #2185, `docs/research/2155-parallel-reduction.md`).
`docs/research/quotient-117649-forecast.md` rules out an R_P = 4 conversion, so every job is `--task gb`.

**Builds.** `main` at `7e10f19d521df8a9479452d8543fb29b8d94b5f5`, `--release`, rustc from the pinned
toolchain, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`
into the empty `/buildcache/cargo-target/zeebra-2136` (15 m 50 s under load 40-50).
`m34_matrix` SHA-256 `426c708edf586d59fae662983406845460cf98bfb06b015b3f5e0ee4d9ba405f`: the shipped,
fitted and fitted-FL arms are this one binary and differ only in flags. The baseline is Z0's `m34_matrix`
(`9b61b171`, `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36`, from
`/buildcache/cargo-target/zeebra-1908/`, untouched). Z0 has no `--fit-parallel-workers`, so it is a
shipped arm only.

**Inputs.** `python3 tools/permutation_corpus.py` through `tools/campaign_manifest.py` (`plan.py`):
R_P = 3 record `5ddf6f91…` (`record.json`, SHA-256 `5ddf6f9106f85dd41b5ba46c5c05a81dd220874258ca40b7eb289260fc8156f3`),
R_P = 4 `92c16294…` (`92c1629497ea7a7eb15325298b1b46a72fa8413a1fa33c2148fde15498804efe`), both identity-checked against
`research/1442-campaign/manifest.json`.

**Placement.** Publication mode, CPUs 8-39 (32 physical cores, `whole-ccd`), 32 workers, no CCD reservation
(the manifests ask `bench-job` for the placement), `retries: 0`, `mode_wait_seconds: 3600`. A job has one
`wall_seconds`, so R_P = 3 and R_P = 4 are separate jobs.

| Job | Id | Purpose | Attempts | Cap per attempt | Worst-case child wall |
|---|---|---|---|---|---|
| `a-rp3` (required) | `dc361ade35b5` | R_P = 3 complete: equality and regression. Arms `z0-shipped`, `main-shipped`, `main-fit`, `main-fit-fl`; 3 repetitions, arms rotated; unstaged, so a timing record. 64 GiB tier | 12 | 900 s | 3 h cap, about 0.7 h expected (112 s a call, plus digest and gating) |
| `b-rp4` (required) | `172f07382a14` | R_P = 4 basis only, `main-shipped` against `main-fit`, same cap, `--stages --heartbeat` | 2 | 7,200 s (solver 6,720 s) | 4.0 h |
| `c-rp4-tier` (optional) | `4abe22a9704a` | `main-fit` at the selected tier's 4 h wall, the issue's "completion under the tier" | 1 | 14,400 s (solver 13,920 s) | 4.0 h |
| `d-rp4-z0` (optional) | `ce98a168ee77` | Z0 shipped at R_P = 4 under `b`'s cap, to read `main-shipped` against Z0 | 1 | 7,200 s | 2.0 h |

Required: about 4.7 h worst case. With `c` and `d`: 10.7 h, under the 12 h asked for, and above package
B's 8 h. Memory is the selected tier's ceiling (`rss_bytes` 256 GiB, cgroup cap 272 GiB); M43's stop was
53.4 GiB, the 2 h cap should stay near that, and a lower ceiling would risk a false memory stop.

**Why 2 hours.** M43's shipped call reached batch 30 at 12,348 s, spending most of it on batches 26-29 on
one thread; the 25 batches before are about 25 minutes. Fitted, batch 26 took 386 s on 27 workers (#2155 5a).
Two hours is enough for the fitted arm to cross the cap's batch and several after it, and for the shipped arm
to show where it sits; a full completion in `b` is possible but is not assumed. A stop at the cap is a
bounded read, not a tier outcome.

**Order and decision rule.** Run `a`, then `b`. Start `c` only if `b`'s fitted arm passed batch 26 on
the team and its last beat extrapolates under 4 h; otherwise a 4 h attempt buys a stop. Run `d` last, and only
if the shipped-against-Z0 comparison is wanted. Two-hour attempts cannot interleave inside one repetition,
so `b` runs shipped, then fitted: arm order is confounded with host state and the note must say so.

**Limits of the read.** The wall-stop record's heartbeat carries batches, the open stage and stage clocks, not
`parallel_fallback_batches`; those counters (always on) appear only in a completed reply, so on a stopped
shipped arm "fallback from batch 26" is inferred from the batch clock, not counted. A basis-digest
comparison needs a completed arm: `a` always, `b` and `c` only if the fitted arm completes.

## Running and reading

```sh
tools/bench-job quiet-needed            # exit 1 = nothing to hold; check free memory (>= 280 GiB) first
tools/bench-job run dc361ade35b5        # then 172f07382a14; c and d per the rule above
tools/bench-job report dc361ade35b5 --baseline z0-shipped
tools/bench-job report 172f07382a14 --baseline main-shipped
python3 -B research/2136-rp4-read/read.py extract /buildcache/bench-jobs/{dc361ade35b5,172f07382a14} --out records.jsonl.gz
python3 -B research/2136-rp4-read/read.py table records.jsonl.gz     # outcome, call, peak, digest, last beat
python3 -B research/2136-rp4-read/read.py equal records.jsonl.gz     # rc 0 equal, 1 differ, 2 nothing to compare
```

`extract` reuses `research/1910-frontier/records.py`. The job directory is where `bench-job status`
shows it. `plan.py JOB --commit … --main … --z0 … --work … --agent …` regenerates a manifest.
Batch-level candidate equality is already asserted by #2155's `pivot_dependency_map` arm runs and is
not repeated.
