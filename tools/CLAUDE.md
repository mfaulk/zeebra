# tools

Measurement, CI and repository tooling. None of it ships in the crate. Check here before writing
a new script: most needs already have one.

| Need | Use |
|---|---|
| Time something for the record | `bench-job` under a reservation (`bench-reserve.sh`); `docs/guide/benchmarking.md` |
| Read 32 or 64 workers | `bench_placement.py plan` for the manifest's run keys, then a whole-box `bench-job` inside a declared window (`bench-job window declare`) |
| Read above 32 workers on clean attempts | 56 workers on seven CCDs: `bench_placement.py plan --leave-ccds 1`, `campaign_manifest.py arms --park`, the same declared window (#1795; a 64-worker attempt is always flagged, #1762) |
| Keep a binary, driver or input a later job must run again | `pinned_store.py put`, then name the path `get` prints in the manifest; never a path under `/buildcache/cargo-target`, which two timers empty (#2272) |
| Know whether a build would disturb a measurement | `bench-job quiet-needed`: exit 0 lists the jobs and any open whole-box window |
| Build on the bench host without holding the queue, or being held by it | `bench-job build-lock -- cargo build …`: shared with other builds; a publication job, drained or attended, takes it exclusive for its life (#1696, #2492) |
| Say what a milestone has spent on the box | `bench-job hours PACKAGE=N,N …`: attempts (what a budget counts) and builds under `build-lock`, apart (#2729) |
| Run unattended jobs on current tooling | `git pull --ff-only` in the checkout the `zeebra-bench-drain` unit runs from: the drain execs changed code between passes and leaves queued a manifest it cannot run (#2421) |
| Bound a run's memory | `rss-guard.sh`. Never find the measured process with `pgrep -f` (#328) |
| Bound an attempt and all its children | `attempt_cgroup.py`: one capped cgroup for the solver, its children and the verifier |
| Describe the CPU a run saw | `cpu-context.sh`, `bench-clock.sh`, `bench-isolation-audit.sh` |
| Read the dispatcher beside every forced route at 1-32 workers | `campaign_manifest.py arms` (more than 32 workers needs `run.workers_reason`) |
| Run grobx or msolve on a rung under a tier's limits, with a typed outcome | `campaign_manifest.py comparand-arms`, which runs `examples/comparand_arm` |
| Audit saved frontier coverage | `frontier-audit.py JOB_DIR [--json]` or `frontier-audit.py jobs/JOB.json --records records.jsonl.gz` |
| Keep the split of an attempt killed at its wall | `{heartbeat}` in an arm's argv (`campaign_manifest.py arms --stages --heartbeat`); `bench-job` copies the last beat into the exit metadata |
| Decide a guard cell: a layout move or an engine regression | `guard_protocol.py build` (one tree in three links), `manifest` (the floor, screen and layout jobs), then `floor`, `due` and `gate` over a study's records (#2590; protocol section 7.6) |
| Statistics over attempts; campaign manifests and records | `bench_stats.py`, `campaign_manifest.py`, `campaign_record.py`, `bench_campaign.py` |
| A frozen permutation row: its committed record, its point rows, or verifying a point | `research/1442-campaign/catalog/` (`campaign_manifest.py check`), `point_pipeline.py run`; the generators that wrote the rows moved out (#2533) |
| A planted MinRank pencil: Kipnis–Shamir, minors or support-minors equations, or checking a point | `minrank_corpus.py` (catalog, msolve input, planted assignment), `minrank_pencil.py verify` |
| Install or drive another engine | `external/provision*.sh`, `external/env.sh`, the `external/*-driver` crates |
| What a diff makes CI run | `ci-scope.sh`; research feature sets are in `ci-research.sh` |
| The cargo flags for every tested target but the library | `ci-other-targets.py`: CI builds the lib harness in other jobs (#2386) |
| Build the lib's unit tests in four parts on CI | `ci-harness-part.py PART`: turns the other parts' test modules off in the runner's checkout (#2167) |
| What the lib test harness build took in memory on CI | `ci-harness-memory.sh -- COMMAND…`: peak RSS and peak swap to the step summary, a warning past 3 GiB of swap (#2167) |
| Repository checks | `check-agent-authorship.sh`, `check-measurement-provenance.sh`, `check-driver-profiles.py`, `check-research-features.py`, `check-research-imports.py`, `changelog.py check`, `research-index.py --check` |
| Size and readers of `research/` | `records-inventory.py` |

Conventions:

- **Three outcomes.** A check exits 0 for clean, 1 for a finding, 2 when it could not run. A new
  check follows this, and its caller branches on the status, never on empty output.
- **Every script has a test** in `tools/test/`, named `<script>-test.sh` or `-test.py`, run by the
  `agent-scripts` CI job. Tests cover the pure half over synthetic input; thin wrappers around
  `gh` are not mocked.
- **Linux first.** Much of this assumes the bench host (`taskset`, `/proc`, bash 5, GNU tools).
  On macOS several tests fail for that reason alone; run the suite in a Linux container to check
  a change.
- **Studies do not accumulate here.** A script for one study (`external/*-study.py`,
  `external/*-cohort.py`, `m34_*_corpus.py`) belongs beside its records under `research/<issue>-…/`
  unless a second study uses it. Shared logic goes in the modules above, not in a copy.
- Shell passes `shellcheck -S warning`.
