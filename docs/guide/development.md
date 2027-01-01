# Building, testing and CI

How to build and test Zeebra, what CI enforces, and how the build is configured.

Zeebra builds on stable Rust; no nightly toolchain or feature gates are required.

```sh
cargo build
cargo test
```

Development checks, matching what CI enforces. The "Format and lint" job runs
`scripts/ci-lint.sh`, one step per subcommand, so the same commands run locally:

```sh
scripts/ci-lint.sh all     # fmt clippy clippy-no-default proptest-graph rustdoc package
scripts/ci-lint.sh fmt rustdoc   # or any subset, in order
cargo test --doc
cargo +1.91.0 check --lib --all-features --locked   # the declared MSRV
```

`ci-lint.sh` honors the caller's `CARGO_TARGET_DIR` and `TMPDIR`. Off CI, an unset
`CARGO_TARGET_DIR` defaults to `/buildcache/cargo-target/zeebra-lint-<worktree>` when that
directory exists, never to the worktree under `$HOME`.

### Pre-push hook

`.githooks/pre-push` runs the cheap half of that job before a push, judged by the pushed commits'
diff against `origin/main`:

| Pushed diff touches | Runs |
|---|---|
| any `*.rs` | `fmt`, `rustdoc` |
| `Cargo.toml`, `Cargo.lock`, `.cargo/`, other files under `src/`, `README.md`, `docs/guide/*.md` | `rustdoc` |
| none of these (research prose, scripts, records) | nothing; exits at once |

Clippy is deliberately left out: it is too heavy to run on every push across concurrent agents,
so run it yourself before pushing Rust changes. The checks run on the working tree, so push from
a clean one. Enable the hook once per clone; the setting lives in the shared repository config,
so every worktree picks it up:

```sh
git config core.hooksPath .githooks
```

Keep the path relative. Git resolves it against the pushing worktree, so each branch runs its own
copy of the hook. An absolute path (`/…/zeebra/.githooks`) makes every worktree run the main
checkout's copy instead, and the hook stops running altogether when the main checkout is on a
branch without `.githooks/`. If the pushing branch predates `scripts/ci-lint.sh`, the hook prints
a notice and lets the push through, since CI runs the same checks.

Tag-only pushes skip the checks. For a branch push that needs lint, the hook runs
`tools/bench-job quiet-needed`. If the command lists publication jobs that need a quiet host,
the hook names them and skips the checks. If the queue check fails, lint runs as usual.

`git push --no-verify` skips the hook. `bash scripts/test/pre-push-test.sh` tests these decisions.

The shell tooling under `scripts/` and `tools/` is invisible to every Rust job, so CI's
`agent-scripts` job checks it separately. The job is one command, and the list of checks is in the
script and nowhere else:

```sh
bash scripts/agent-checks.sh          # every check; one PASS / FAIL / NOT RUN line each
bash scripts/agent-checks.sh --list   # the commands, without running them
```

It runs shellcheck, the tooling's unit tests, the research helpers' tests and table checks,
`tools/check-measurement-provenance.sh` (the documents, not the script) and
`tools/check-driver-profiles.py`. A failing check does not stop the ones after it. Shellcheck's
arguments and the unit tests are globs, so a new script, or a new `*-test.sh` or `*-test.py`
under `scripts/test/`, `scripts/agent/test/` or `tools/test/`, is checked without an edit to the
script. Two kinds of test are left out: one that a set in `tools/ci-research.sh` already runs
(it belongs to the nightly `Research artifacts` job), and `tools/test/bench-job-test.py`, which
`bench-job-test.sh` runs. The suite needs Linux; on macOS, `scripts/preflight --docker` runs it
in a container.

The Rust examples in `README.md` and in every file under `docs/guide/` are **compiled and run** by
`cargo test --doc`, through a `cfg(doctest)` item in `src/lib.rs`, so they cannot drift from the API
they document. Blocks that are illustrative rather than executable are fenced `text`. A guide file
added without its `include_str!` line in `src/lib.rs` would have examples nothing compiles, so
`tests/documentation.rs` asserts the list is complete in both directions.

The root `README.md` is a landing page, and pull requests for features, fixes or research do not
edit it. It was changed by 392 of about 1,300 commits in one month, nearly all appending a
sentence to one paragraph, which made it the usual merge-conflict site. A result goes in its own
note under `docs/research/`, behaviour in the relevant guide, and standing against other engines in
[`status.md`](status.md) at milestone integration. `tests/documentation.rs` holds the README to
120 lines with no paragraph over 6 lines.

The README's comparison chart and its figures are the one exception, refreshed at milestone
integration from that milestone's committed records: point `RECORDS`, `COMMIT` and the panels'
read names in `tools/readme-charts.py` at the new read, run `tools/readme-charts.py --write`, and
update the figures beside the chart in a `docs(readme)` PR. `tools/test/readme-charts-test.py`
fails CI if a committed SVG differs from what the script renders.

A measurement or differential-testing hook that an example or bench needs, but that is not API, is
named `*_unstable` and listed once: in the `unstable` submodule of the module that owns it
(`poly::univariate`, `poly::multivariate` or `fft`). `poly` and the crate root re-export those
modules by glob under `#[doc(hidden)]`, so the hook is reachable as `zeebra::<name>` with no edit to
`src/poly/mod.rs` or `src/lib.rs`.

Code that several examples share lives in `examples/support/`, and an example includes it with
`#[path = "support/<file>.rs"] mod <name>;`. `support/timing.rs` holds `millis`, `median` (the mean of
the two middle values on an even count) and `upper_median` (the value at `len / 2`). Use those rather
than a local copy (#1300).

CI runs the tests under [cargo-nextest](https://nexte.st) rather than the built-in harness, which
gives a process per test instead of a thread per test: a test that aborts or segfaults is reported
as that one test failing instead of taking the whole binary's results down with it. `--profile ci`
comes from `.config/nextest.toml` and turns off fail-fast, so a run reports every failure rather
than stopping at the first. It also kills a test at 20 minutes and fails it by name, as the `pr`
and `nightly` profiles do, so a hang ends the run instead of holding it (#1749); a hand run of a
longer `#[ignore]`d study goes through `cargo test`. `cargo test` remains fine for local use; to
match CI exactly:

```sh
cargo install cargo-nextest --locked
cargo nextest run --profile ci
```

Nextest cannot run doc examples — rustdoc owns that path — so `cargo test --doc` stays a separate
step in every job that wants them.

**A process per test is also why CI cannot see a test that mutates process-wide state.** Under
`cargo test` the whole suite is threads of one process, so a `std::env::set_var` anywhere races
every concurrent `getenv` and leaks its value into whatever else happens to be reading the
environment; under nextest each test owns its environment and the same code is green. That
asymmetry made `main` red locally and green in CI for the length of #418 — two adjacent tests, each
setting its own variable, each believing itself the sole writer, and a lookup that returns the
first variable set out of a list. `clippy.toml` therefore disallows `std::env::set_var`,
`remove_var` and `set_current_dir`, which puts the ban on the one check that does run in CI. Code
that needs to vary an environment-derived value takes it as a parameter instead — see
`SagebrushSolver`'s switch probe.

CI resolves its toolchain to `stable`, which moves. A clippy run that is clean on an older stable
is therefore **not** evidence that CI is clean — new lints arrive with new releases, and one did
during this project's history. `rustup update stable` before trusting a clean run, or name the
version explicitly:

```sh
rustup run stable cargo clippy --all-targets --all-features -- -D warnings
```

Keep large unit-test modules in separate files. In `foo.rs`, declare `#[cfg(test)] mod tests;`
and put the tests in `foo/tests.rs`. This keeps the tests in the same module hierarchy,
with access to private items through `super`. When moving a Proptest test, move its
checked-in regression seeds to the path that matches its new source file.

A test of a property that should hold over *every* field is written once and expanded per field by
`for_each_field!`, or by `for_each_small_field!` where the body enumerates the field. Each
expansion is named after its field, so a failure says which one:

```text
macros::field_types::tests::the_ring_laws_hold::gf13_pow_4 ... ok
macros::field_types::tests::the_ring_laws_hold::bn254_fr ... ok
```

The alternative was a trait law tested for whichever field the author had in mind, which is how the
coverage became uneven in the first place.

Some tests compare the optimized Gröbner engine against the naive reference implementation, or
factor large integers, on inputs slow enough to take minutes. They are `#[ignore]`d so the default
suite stays fast, and need release mode to finish in reasonable time:

```sh
cargo test --release -- --ignored test_optimized_agrees_with_reference_on_slow_systems
cargo test --release -- --ignored test_f4_on_larger_systems
cargo test --release -- --ignored test_factorization
```

One more is `#[ignore]`d because it needs a local Singular installation rather than because it is
slow. A test that silently passed when its oracle is absent would be worse than no test, so it is
opt-in:

```sh
cargo test --release --lib -- --ignored --exact \
    grobner::differential::tests::test_a_live_sweep_against_singular_agrees
```


Two other `#[ignore]`d tests are unimplemented placeholders — a `BigUInt` sampling distribution
check and a rare division branch — and they panic if run. A bare `cargo test -- --ignored`
therefore reports those two as failures; the commands above select the tests that are meant to
pass.

## CI coverage and runtime

PR CI is kept fast so agents are not blocked on it (#924). Agents build and test locally before
opening a PR (see *Before opening a PR* below), so PR CI is a backstop, and the slow checks run in
the nightly scheduled run (`17 9 * * *`, UTC) and on manual dispatch instead.

| Run | Checks |
|---|---|
| PR or push to `main`, code change | Debug tests (`--tests`, nextest profile `pr`), debug doctests in their own job, Clippy, Rustdoc, package, MSRV and shell/provenance checks |
| PR or push to `main`, only `README.md` or guide Markdown | Debug doctests, guide-inclusion test, formatting, Rustdoc, shell/provenance checks |
| PR or push to `main`, only other prose (`docs/` outside the guides, `research/` Markdown, `CHANGELOG.md`, `changelog.d/` fragments, a `CLAUDE.md` in any directory) | Shell/provenance checks and merge-staleness notice |
| Nightly and manual dispatch | Everything above, plus `cargo build --all-targets`, the optimized tests, the research-artifact checks, the comparand replay, the benchmark smoke run and the 2-attempt `bench-job` smoke (`tools/bench-job-smoke.sh`, timing ignored) |
| Manual, local only | Performance campaigns and gates (`tools/bench-job` under a reservation). No GitHub job times anything: there is no self-hosted runner, and shared-runner timing is meaningless |

PR and push runs use the nextest profile `pr`, which leaves out the 42 tests that took 10 s or
more unoptimized on the 4-vCPU runner: three quarters of the suite's test-seconds, and with the
doctest step the difference between a 15-minute job and a 7-minute one (926 s to 439 s; #1283). `--profile ci`,
the local pre-PR command, still runs every test, and the nightly run uses `nightly`, which drops
only the sampled test in `tests/m33_thread_cap.rs`. That test is a timing measurement that a shared
runner fails by chance, so it runs locally and in no GitHub job. The lists are in
`.config/nextest.toml`.

Building the tests at `opt-level = 1` was measured and rejected: the tests ran in a tenth of the
time (1114 to 107 CPU-seconds locally), but compiling the library once at that level took more
than three times the CPU of the whole unoptimized build, and a runner compiles it twice.

The README badge reports push runs on `main` only, so a nightly failure in a research feature set
opens its issue without showing the published crate as failing. The badge reads "failing" while the
newest finished push run is a cancelled one, so each push to `main` runs in a concurrency group of
its own and a later merge does not cancel it. Pull requests still cancel their superseded runs.

`Classify changes` reads the full PR diff with NUL-separated paths. `tools/ci-scope.sh` uses a
conservative allowlist; unknown paths, code, config, scripts and measurement JSON select the code
row. Empty or malformed input also selects it, and a failed git read fails CI. Pushes to `main`
select the code row; its `nightly` output is true only for the schedule and manual dispatch.

To run the nightly checks on a branch before merging — worth it for a change to release-only
arithmetic, a research feature or a benchmark — dispatch the workflow on it:
`gh workflow run rust.yml --ref <branch>`.

A scheduled run with a failed or cancelled job opens an issue titled `Nightly CI failed`, or
comments on the open one, so the failure reaches `orient` rather than only the owner's email. Close
it when main is green again. A hosted job is stopped at six hours, so the optimized unit tests, the
other test programs and the doctests are three jobs (#2386).

`CI complete` always runs and fails if any dependency failed or was cancelled. Intentionally
skipped jobs are accepted.

`main` is protected: every change lands through a pull request, and `CI complete` and
`No coding-agent authors or co-authors` must pass first. The rules bind admins too, which matters
because every agent works under the owner's admin token. Force-pushes and deleting `main` are
blocked. Branches need not be up to date with `main` before merging; see *Testing the merged
result* for why.

`Agent authorship` (`.github/workflows/agent-authorship.yml`) fails a pull request or a push to
`main` when a commit names a coding agent — Claude, Codex, Gemini, DeepSeek, Copilot and the like —
as author, committer or `Co-authored-by:`, or when the pull request body carries such a line, which
a squash merge would copy onto `main` (#1058). It is its own workflow so that editing the body
re-runs it without the test suite. `tools/check-agent-authorship.sh <base> <head>` runs the same
check locally; names a person can also have, such as Claude or Devin, count only when nothing but
product words or version numbers accompany them.

`Research artifacts` runs the research-instrument tests, artifact summaries and the delayed-reduction
pilot. It is a matrix with one runner per set in `tools/ci-research.sh` — `default`,
`delayed-reduction`, `comparand-replay` and one per `research-*` feature — because every feature set
recompiles the whole crate, and run in one job they took 15–38 minutes (#922). A set compiles only
under its own feature, and a new `research-*` feature needs a set of its own;
`tools/test/ci-research-test.sh` enforces both and that the workflow matrix matches the script.
The sets run nightly, so a pull request does not see one fail. `tools/check-research-imports.py`,
which the `agent-scripts` job runs on every pull request, reads the Python the sets run and every
repository file it reaches, and fails when a module-level import names a module the tree no
longer has (#2621): deleting a tool a committed study still imports is caught before the merge.
It does not read an import deferred into a function, so run the set itself for a change to a
study's scripts.
`Swatinem/rust-cache` saves caches only from `main` (scheduled runs included): PR saves overflowed
the repository's 10 GB cache quota and evicted `main`'s, which every PR restores from.

### Retiring a research instrument

A `research-*` feature is an instrument for one study, and it costs every later change: `cfg`
sites to read around in the engine, a module to keep compiling, and a nightly runner that rebuilds
the crate. So it leaves with its study.

- **Adding one.** The comment above the feature in `Cargo.toml` names the issue it serves,
  `# Owner: #1234` (several: `#1234, #1250`). A feature tied to no single issue says
  `# Standing: <reason>` instead. `tools/check-research-features.py` fails CI without one of them.
- **Closing the study.** The pull request that lands the note under `docs/research/` and closes
  the owner issue also deletes the instrument: its module, its `cfg` sites, the feature, its set in
  `tools/ci-research.sh` and the matrix entry. The note records the last commit that carried the
  instrument, so a later study can read it or bring it back from there.
- **Keeping one past its issue** takes a reason a reader can check, written beside the owner:
  `# Kept: #1607's kernel replays these traces`. "Might be useful" is not one; git keeps the code.

`python3 tools/check-research-features.py --online` asks GitHub for each owner's state and prints
the audit as a table: exit 1 names every feature whose owners are all closed with no `Kept:` line,
exit 2 means an issue could not be read, which is not a clean audit. Run it when closing a study
issue and at milestone integration. It is not a CI gate, since it reads GitHub. When the rule was
written 15 of the 19 features were past their issue; #1303 retired 14 of them (last carried by
`6f22e1e7`) and kept `research-zdd` for #1211, and the audit has been clean since.

The suite runs under Nextest in debug on every code change and under `ci-release` nightly. Both
matter: release arithmetic has `debug-assertions` and `overflow-checks` disabled. `ci-release` is
opt-level 2 without LTO, chosen for build time (#2386). Only the nightly unit tests are built as
`--release` is, with `CARGO_PROFILE_CI_RELEASE_OPT_LEVEL=3` and `CARGO_PROFILE_CI_RELEASE_LTO=thin`:
without LTO that harness loses the hosted runner. In debug, F4 additionally recomputes basis
leaders, monicity and ordering and validates the critical-pair queue each batch; optimized tests do
not run those checks.

CI sets `CARGO_PROFILE_DEV_DEBUG=0` for every job. The hosted runner has 16 GB, and the one rustc
that compiles the library's debug test harness peaks above that with the manifest's line tables:
the runner is shut down mid-compile and the job ends with exit code 143 and no test output (#1547).
A panic message keeps its `file:line`; only backtrace frames lose theirs.

The nightly optimized harness (opt 3, thin LTO) is larger still: 17.3 GiB for the one rustc on two
jobs and 14.9 GiB on one (#2065; bench host, December 2026). The peak is the front end, about five
minutes in, so 64 or 256 codegen units (16.8 GiB) and `lto = off` (16.5 GiB) do not bring it under
16. `release-tests` therefore adds 8 GiB of swap and builds the harness alone with
`cargo test --profile ci-release --lib --no-run -j1`. `release-other-tests` builds the remaining
test targets, which `tools/ci-other-targets.py` lists, on two jobs.

Without debuginfo the debug harness still peaks near the runner's limit (#2065; bench host,
December 2026): 12.2 GiB on one job, 13.8 on two and 15.7 on four. CI therefore sets
`CARGO_PROFILE_DEV_CODEGEN_UNITS=64`, which takes it to 13.0 GiB on two jobs and 14.1 on four at no
compile-time cost (128 and 256 units are no better; fewer units are worse). `Build and test`
builds the harness alone with `cargo test --lib --no-run -j1` before anything else, on pull
requests and nightly alike: together with the library and the `m34_matrix` example (8 GiB) it
summed to 21 GiB on four jobs. The research-artifact jobs set `CARGO_BUILD_JOBS=1`, since most of
their sets compile the harness with a research feature.

The harness has since outgrown the runner's memory (#2167; hosted runner, `f3f15702`, 2026-12-27,
the build's cgroup peak plus its swap peak): 16.8 GiB on two jobs and 16.1 on one, with 14.7
available. `Build and test` adds 8 GiB of swap, and the build puts 2 to 3 GiB in it. The swap file
is on the runner's only disk, and a build that pages against it can stop answering: 6 of 18 builds
on two jobs sat in the step for 48 minutes until the runner was declared lost, with no log, and
none of 9 on one job did. So the job also turns on zswap, which keeps swapped pages compressed in
memory (2 GiB in 0.6): on one job no page reaches the disk, and all 18 builds with it finished (12
on two jobs, 6 on one). One job costs about two minutes of the build. This is margin, not a fix:
the next gigabyte of tests spends it.
`tools/ci-swap.sh` is that swap and zswap, and every job that compiles the harness or the runtime
ring runs it. The research-artifact jobs had neither until #2386, and lost 20 runners in the six
nights to 2026-12-30.

`ZeebraSolver::dispatch` matches on the characteristic and the variable count, and each of its 47
arms compiles F4 and FGLM again; every lib test that runs the adapter reached all of them. Under
`cfg(test)` it now compiles only the 14 arms lib tests run (the widths after `harness` in its
`dispatch!` calls), and a lib test that reaches another fails with a message naming #2167.
Integration tests and the binaries link the library built without `cfg(test)`, with every arm.
That took the harness from 15.99 GiB to 14.99 on one job (bench host, `d9fdab76`, CI's settings,
`/usr/bin/time -v cargo test --lib --no-run -j1` after `touch src/lib.rs`). A test that needs
another width adds it after `harness`, or goes in an integration test.

`Build and test` runs the harness build under `tools/ci-harness-memory.sh`, which writes the
build's peak RSS and its peak swap to the step summary and warns when the swap passes 3 GiB.
Once the build swaps, its resident peak stops growing with it, so the swap is the figure that
grows, but it is noisy: with the dispatch change two hosted runs read 14.40 and 14.37 GiB RSS with
0.36 and 2.23 GiB of swap (`3cd00f0b`, run 52700825584; `e9447e61`, run 52704904567).
#2526's probe read 1.5 to 2.2 GiB of swap on one job before it (a cgroup figure, not this one).

A job that ends with exit code 143, loses its runner, or sits in its build step past an hour is
the harness having grown, not a flaky runner. Measure the compile before retrying it:
`/usr/bin/time -v cargo test --lib --no-run -j2` reports the harness's own peak (`Maximum resident
set size`), and a build of several targets needs the summed RSS of its concurrent `rustc`
processes, for example sampled from a `systemd-run --user --scope` cgroup.

What the harness's memory is made of is in
[`2167-harness-memory.md`](../research/2167-harness-memory.md): three quarters of it is the tests,
and it follows the number of (field, variable count) pairs they run an engine on, about 9,000
compiled functions a pair. A test whose field or variable count is incidental should use a pair
another test already compiles.

Both test jobs select `--tests`: the library, binary, integration tests and the examples marked
`test = true`. A bare `cargo test` also compiles every `test = false` example, which runs nothing
and was 60% of the optimized job's compile time (#921). Clippy checks all targets with all features
and again without default features, so those examples still compile-check on every code change;
the nightly `cargo build --all-targets --timings` catches example-only linker errors.

### Before opening a PR

Run `scripts/preflight`, with a private `CARGO_TARGET_DIR`. It classifies the branch's diff
against `origin/main` (uncommitted and untracked files included) with `tools/ci-scope.sh`, the
classifier CI uses, runs what that row needs, and prints the nightly-only suites the diff can
break:

```sh
scripts/preflight                 # run what the diff needs
scripts/preflight --list          # print the plan and run nothing
scripts/preflight --scripts-only  # only the checks that need no cargo
scripts/preflight --full          # also run the nightly-only suites it would print
scripts/preflight --wait          # wait out a publication job or whole-box window, then compile
scripts/preflight --docker        # off Linux: run the script suite in a container
```

| Diff | Runs |
|---|---|
| any | `bash tools/check-agent-authorship.sh origin/main HEAD`, `bash scripts/agent-checks.sh` |
| code row | `scripts/ci-lint.sh fmt rustdoc clippy clippy-no-default`, `cargo nextest run --profile ci --tests`, `cargo test --doc -j24 -- --test-threads=16` |
| only `README.md` or guide Markdown | `scripts/ci-lint.sh fmt rustdoc`, the doctests, `cargo test --test documentation` |
| only other prose | nothing more |

Every check ends as `PASS`, `FAIL` or `NOT RUN`, and the exit status is 0 only when each one ran
and passed: 1 means a check failed, 2 that none failed but one did not run. Cargo steps are
`NOT RUN` when `CARGO_TARGET_DIR` is unset, inside the checkout or, on Linux, under `$HOME`; they
run with `TMPDIR=$CARGO_TARGET_DIR/tmp`. Off Linux the script suite is `NOT RUN` without
`--docker`. `--allow-skips` exits 0 despite a `NOT RUN`, which the summary still shows.

`--docker` builds a local image, `zeebra-agent-checks`, from `python:3.12-slim` with git,
shellcheck, `jq`, `curl` and Debian's `cargo`, and mounts the checkout (and, from a linked
worktree, the main checkout) at the same path. Every check runs in it and none needs the
network: `fetch-eprint-test.sh` talks to its own local fixture server, and
`check-archive-reproducible-test.sh` builds a dependency-free crate `--offline`, which the distro
toolchain does without rustup (#2571). Docker rebuilds the image when its recipe changes.

On Linux each cargo step first asks `tools/bench-job quiet-needed`, so `preflight` does not
compile beside a measurement (#2442). While the command lists a publication job or an open
whole-box window, that step and every later cargo step is `NOT RUN`, the list is printed, and the
exit status is 2 even with `--allow-skips`; the checks that need no compiler still run. `--wait`
polls instead, every `ZB_PREFLIGHT_QUIET_POLL` seconds (default 30), and compiles once the host is
quiet. A `quiet-needed` that exits with anything but 0 or 1 could not be read, which is not a quiet
host: the cargo steps are `NOT RUN`, with or without `--wait`. The gate is `quiet-needed` and not
`bench-job build-lock` because `quiet-needed` also lists an open whole-box window, which takes no
build lock. Every publication job, attended or drained, does take it (#2492).

`bash scripts/test/preflight-test.sh` tests the plan, the target-directory rule and the quiet
gate, the last over a stubbed `quiet-needed`.

The suites it prints under "also run before opening the PR" are chosen from the changed paths:
the optimized suite for `src/`, the equality corpus and the comparand coverage assertion for
`src/grobner/`, the benchmark smoke run for `benches/`, and the research sets for records,
examples, the comparand tooling and each `research-*` feature the diff names. `--full` runs them.
The reference list of what PR CI no longer runs, for the change at hand:

```sh
cargo nextest run --profile ci --tests                    # always, for a code change
cargo test --doc -j24 -- --test-threads=16
scripts/ci-lint.sh clippy clippy-no-default
# Arithmetic, F4 or linear-algebra kernels: the optimized suite
cargo nextest run --profile ci --cargo-profile ci-release --tests
# A research feature, record or summary: its set (list them with --sets)
bash tools/ci-research.sh <set>
# A benchmark target
cargo bench --profile ci-release -- --test
# The dispatcher, either F4 engine, or a default in `F4Options`: Adaptive against conventional F4
cargo nextest run --profile ci --cargo-profile ci-release --lib --run-ignored=only \
  -E 'test(=grobner::sigf4::equality_corpus::test_adaptive_equals_conventional_on_the_nightly_corpus)'
```

The last of these is the equality corpus of
[`adaptive-equality-corpus.md`](../research/adaptive-equality-corpus.md) (#1656): its quick tier
runs with the default tests, its nightly tier in the nightly optimized job, and the laptop sweep by
hand, as that note's header says.

**A change that merges behind a switch is read with the switch off first** (#1602). Build
`m34_matrix` with `--release` at the milestone's frozen baseline and at the branch, and run them
as paired one-worker arms of one development-mode job with
`research/1602-main-vs-z0/chain.py manifest` (its README has the commands; about fifteen bench
minutes). The change merges only if no row's interval lies wholly above 1.01 of the baseline.
M39's baseline is `6cf14a21` (tag `measured/1605-z0`); its binary hash and recipe are in
[`research/1605-m39-a/README.md`](../../research/1605-m39-a/README.md).
Equal digests do not show this: `packed_keys` merged off with equal digests and cost the default
route 1.0–4.6%.

Other CI commands:

```sh
CARGO_PROFILE_CI_RELEASE_OPT_LEVEL=3 CARGO_PROFILE_CI_RELEASE_LTO=thin \
  cargo test --profile ci-release --lib --no-run --timings -j1
cargo test --profile ci-release $(python3 tools/ci-other-targets.py) --no-run --timings -j2
cargo test --profile ci-release --doc -- --test-threads=4
cargo test --lib --no-run --timings -j1
cargo build --all-targets --timings
bash scripts/agent-checks.sh
```

Release compilation and execution are separate steps. Cargo's HTML build-timing reports are
uploaded as `release-build-timings`, `release-other-build-timings` and `debug-build-timings` from
nightly runs. Compare compiler
time plus test time when tuning a CI profile. Shared runners provide CI latency evidence, not
publishable algebra benchmark measurements. Local `cargo bench` and `cargo test --release` use
`release` (ThinLTO, 16 codegen units), and so does a figure for publication: everything is built
with `--release` (#1459), and `release-fat` only when the owner asks for a final read
([Build configuration](#build-configuration)).

The benchmark smoke run executes because compilation alone missed a setup panic in #586.
`cargo bench --profile ci-release -- --test` executes each case once and takes no samples;
`cargo test --benches` instead uses the unoptimized dev profile. `test = false` excludes benches
from a plain `cargo test`, while `bench = false` on the library and binary prevents duplicate unit
runs in the benchmark job. The isolated Nextest tests are important for process-wide peak-memory
checks; a shared-process benchmark harness cannot substitute for them.

The lint job also checks that the optional `proptest` dependency stays out of a default consumer's
normal dependency graph, builds Rustdoc with warnings denied, and runs `cargo package --locked`
to validate the packaged source in isolation. The MSRV job checks only the library at Rust 1.91.0;
tests, benches and dev-dependencies may use newer Rust. Raising that MSRV belongs in `CHANGELOG.md`.

Each PR and branch has one run per event in flight; a newer push cancels its predecessor. Main
receives the fast push checks and the nightly run. The suite is not sharded: duplicate compilation
would be the dominant cost, so splitting test execution is not the first optimization to apply.

### Work counts

`grobner::work_counts` (#2727, [note](../research/2727-work-counts.md)) compares exact work
counters of both engines, at one worker on six small BabyBear systems, with
`src/grobner/work_counts.txt`. A change that moves pairs, criteria, matrix shape or products
fails it, with each moved counter listed. If the change is meant, rewrite the file and say why on
its first line, in the same pull request:

```sh
ZEEBRA_UPDATE_WORK_COUNTS=1 cargo nextest run --lib -E 'test(work_counts)'
```

The update fails the test until the `# reason:` line is filled in. It does not see a change in the
cost of the same work, such as #2522's Cyclic-7 regression; that stays the guard read's job.

## Testing the merged result

A pull-request run **does** test a merged result, which is worth stating because the obvious
assumption is that it does not. `actions/checkout` on a `pull_request` event resolves
`refs/pull/N/merge` and logs `HEAD is now at <sha> Merge <head> into <base>`; the suite runs on that
merge commit, not on the branch tip. What nothing recomputes is the merge when `<base>` advances. A
green check therefore means "this change is consistent with `main` **as it was when this run was
queued**", and with several agents landing work in the same hour the gap between that and "as
`main` will be" is where a semantic conflict lives.

One landed. #324 took `corpus::ladder()` from 7 rungs to 19; #311 added a test that resolved each
rung through an exhaustive match over the 7 that existed when it was written. Each was green. The
merge of both panicked, and git saw no textual conflict because there was none. It then stayed
unnoticed for about forty minutes with every check green, because the test's comparand — msolve —
is absent on the runner, so the test returned early and passed. #338 fixed the instance and made
that early return say `NOT CHECKED` on stderr; #339 is about the class.

GitHub's **"Require branches to be up to date"** closes the gap exactly: it re-runs the suite
against the new base before each merge. It is not used here, and the cost is the reason rather than
an assertion. At the original 2026-11-07 decision, the release job averaged **806 s over 25
successful runs**, worst case 983 s, and the debug job took 318 s. That historical configuration
would admit
**4.5 merges an hour**. Against that, the week to 2026-11-07 merged 155 pull requests, **58 of them
on 2026-11-06 alone**, peaking at **14 in one hour**; the median gap between consecutive merges was
686 s, and **59 % of consecutive merges were less than one release job apart**. Re-running before
each of that day's 58 merges is **13.0 hours of CI inside a 24-hour day**. These figures explain the original decision; they are not a current latency estimate.

What is used instead is two cheaper things, neither of which subsumes the gate:

- **A staleness notice on every pull request.** `tools/merge-base-age.sh` compares the base this
  run's merge was computed from against the current tip of the base branch, and reports which files
  the pull request changes *also* changed in that gap. The overlap is the signal; a bare
  behind-count is nonzero on nearly every pull request here and would be ignored within a day. The
  `merge-staleness` job takes seconds, needs no toolchain, and is **advisory by construction** — an
  overlapping result is a workflow warning and the job still passes, because a required check would
  be the gate again with extra steps. A failed *read* does fail the job: a staleness check that
  could not read the repository must not be reported as a clean one.

  ```sh
  tools/merge-base-age.sh <tested-base-sha> <head-sha> origin/main
  # 0 current   1 behind   3 behind and overlapping   2 a git read failed   64 usage
  ```

- **A daily run on `main`.** Push runs on `main` already test the merged result within minutes of a
  merge, so they catch the combination after the fact. What they do not catch is a red `main` that
  nobody pushes to afterwards, or drift from resolving the toolchain to `stable`, which moves and
  has delivered a new clippy lint mid-project before. The `schedule` trigger bounds both to a day,
  with the full check set. Its current cost is visible in Actions; the earlier 20.7–25.9
  job-minute estimate predates the expanded suite and is not a current budget.

Neither covers the second half of the failure, which is that CI skipped the broken test entirely.
Provisioning the external comparands in ordinary CI is deliberately not done — building GMP, MPFR,
FLINT and msolve on every run is the cost #308 was told not to add, and the ordinary CI path must
not come to depend on an external binary being present. Asserting that coverage is therefore a
**local pre-merge step**, on a machine where `tools/external/provision.sh` has already run:

```sh
ZEEBRA_REQUIRE_MSOLVE=1 cargo nextest run --profile ci --lib -E 'test(/^grobner::external::/)'
```

`ZEEBRA_REQUIRE_MSOLVE=1` turns an absent msolve from a silent early return into a failure, so the
command either exercises the comparand or says it could not. It is 246 tests in 30s once built —
a debug build is enough, because every msolve comparison runs on a corpus rung at or below seven
variables, which `DEFAULT_ORACLE_WIDTH_CEILING` is what bounds; `cyclic-7`, added in #424, is almost
all of those thirty seconds and the rungs above it print `NO ORACLE` rather than being run. So this
is still cheap to run before merging anything that changes the corpus or
either engine's side of the comparison. The test that #339 is named for lives here:
`grobner::external::msolve::tests`, driven from `corpus::ladder()`.

## What a pull request validates in `benches/`

Code PRs get both all-target Clippy checks and actual benchmark smoke execution. These catch
different failures: a missing import fails compilation, but the impossible random-polynomial setup
in #586 compiled and then panicked. The smoke job runs on every code PR, so a benchmark remains
runnable when its commit becomes a measurement baseline. Documentation-only PRs skip it according
to the allowlist above; a changed benchmark source always selects the full suite.

CI never publishes benchmark figures: `--test` executes each case once without sampling. Real
measurements run under `tools/benchlock.sh` from a `--release` build (#1459): on a quiet machine
for a published absolute figure, or on a reserved CCD (`tools/bench-reserve.sh`) for an
interleaved development A/B ratio — see `docs/guide/benchmarking.md`, *Reserved CCDs* and *Which
profile a figure is built with*.

## Gating a performance candidate

A milestone plan or anchor issue fixes a candidate's gates before the read they govern; how a
ratio becomes a verdict is in [`benchmarking.md`](benchmarking.md), *Statistics and verdicts*.
This section is the shape those gates take. It comes from a review of about twenty rejected or
deferred candidates (#1195), several of which were rejected on a question they never asked.

Before the read, a plan's gate section states for each candidate: whether it is global or
conditional; for a conditional one, its regime rows, the properties its rule may read and its
controls; each gate's comparator; any bundle it belongs to; and the thresholds.

**Global or conditional.** A *global* candidate runs on every input its route accepts. Its
adverse controls are measured with it on, and a regression there is evidence against it. A
*conditional* candidate is meant to run only on a regime — a field band, an input shape, an order,
a batch size — and has two gates, scored and reported separately:

- **Regime gate.** It wins by its declared margin on development and held-out rows of the regime
  it claims.
- **Dispatch gate.** A frozen rule over properties known before the solve or per batch admits the
  regime rows and keeps the mechanism off the rows it hurts. The adverse controls are measured
  **with the rule applied**, and the rule's own cost — feature extraction, a discarded probe,
  conversion — is inside complete-task time. Variable count or family name alone is not a
  property a rule may read.

A control measured with a conditional mechanism forced on is diagnostic: it specifies the rule and
decides nothing. #945's lane kernel gained 2.8–3× on dense rows and lost 3.6–7.3% on Katsura-8 and
Cyclic-6 with the lane forced on. Those losses are #1123's specification, not a finding against the
kernel.

| Regime gate | Dispatch gate | Disposition |
|---|---|---|
| pass | pass | eligible for default adoption under the plan's adoption rule |
| pass | fail, or not yet scored | opt-in; the rule failed, not the mechanism |
| fail | — | rejected for that regime |
| untested | — | deferred |

**One comparator per rule.** Each gate names one comparator: the frozen Zeebra baseline, or the
best qualified Zeebra configuration, for an adoption claim; a named external route (grobx,
msolve) for a competitive claim. No rule requires both. The other ratio is reported beside the
verdict and decides nothing. #1030's M4GB reference was 5.8–16× faster than Zeebra's best qualified
arm on held-out dense MQ and was rejected because its rule also required beating grobx, which
answered whether M4GB is the fastest engine and left open whether its organization would help
Zeebra.

**Bundles.** A per-candidate wall threshold rejects independent gains that would clear it
together: M33's 8% Gate A bar stopped interreduction in column space at −5.2% on Eco-12 until a
different target row was named (G2-2, then adopted). A plan may declare, before the read, a bundle
of independent candidates — different stages or mechanisms — scored jointly against the wall
threshold. The bundle is measured as one build, never multiplied from its parts, and each
component's own paired ratio must have an upper 95% bound ≤ 1.0, so no component is carried by the
others. M35 §9.9 is the worked form.

**Untested is not rejected.** A conditional mechanism whose trigger fires on no held-out row has
produced no evidence about itself, and is recorded as *untested* with the rows it was tried on:
#1134's refusal fallback fired on none of 14 out-of-sample rows. A frozen rule that admits no
held-out regime row likewise leaves the regime gate untested. Both are deferrals, never rejections.
Insufficient precision at the budget cap is *inconclusive* under the plan's stopping rule, which
is also a deferral.

## Build configuration

`.cargo/config.toml` sets an instruction-set floor of `x86-64-v3` — the Haswell/Excavator feature
level, which brings AVX2, BMI2, FMA, LZCNT and MOVBE — for `x86_64` targets. `Cargo.toml` defines
two optimized profiles (#1173):

| profile | `lto` | `codegen-units` | built by | used for |
|---|---|---:|---|---|
| `release` | `"thin"` | 16 | `--release`, `cargo bench`, `cargo run --release` | everything: the edit loop, research examples, A/B reads, and from M37 on milestone baselines, scoreboard rows and comparand head-to-heads (#1459) |
| `release-fat` | `"fat"` | 1 | `--profile release-fat` | figures up to M36; a final read when the owner asks for one |

**A development or milestone build finishes in about ten minutes.** That is the rule `release`
serves and `release-fat` cannot: a cold fat build of one example took 80 minutes on 2026-12-01.
Do not start a `release-fat` build without being asked to.

`release-fat` is the build `release` was until #1173, under a new name. Its artifacts land in
`target/release-fat/`, beside `target/release/`, so the two never overwrite each other.

**Why two.** Field arithmetic is a handful of small generic functions called from inner loops in
other modules, so the elimination kernels need inlining across codegen units; both profiles do
link-time optimization for that reason. Fat LTO at one codegen unit does it most thoroughly and
keeps a figure from moving when an unrelated edit repartitions the crate, and it compiles the whole
crate on one core. [`docs/research/release-profile.md`](../research/release-profile.md) (#1171)
measured the trade at `079cf302`: `release` builds every step about nine times faster, a cold
`cargo build --lib` in 76 s against 668 s and every example in 671 s against 5154 s.

**What a build costs** (#1462, [`build-time.md`](../research/build-time.md)). Bench host, `-j24`,
at `0d33ead8` and, for the harness, `54885936`; a shared machine, so read these to the nearest 5%.
Cold is a build into an empty target directory, the library included. The edit is one line in the
body of `f4_reported`, then the same command.

| target | profile | `CARGO_INCREMENTAL` | cold | after a one-line library edit |
|---|---|---:|---:|---:|
| `--lib` | `dev` | 1 | 70 s | 10 s |
| | `ci-release` | 0 | 92 s | 90 s |
| | `release` | 0 | 80 s | 76 s |
| | `release` | 1 | 84 s | 30 s |
| `--example quickstart` | `dev` | 1 | 72 s | 10 s |
| | `ci-release` | 0 | 96 s | 93 s |
| | `release` | 0 | 84 s | 81 s |
| | `release` | 1 | 91 s | 34 s |
| `--features research-sigf4 --example sig_f4_study` | `dev` | 1 | 118 s | 18 s |
| | `ci-release` | 0 | 172 s | 170 s |
| | `release` | 0 | 207 s | 205 s |
| | `release` | 1 | 243 s | 92 s |
| `--example m34_matrix` | `dev` | 1 | 202 s | 28 s |
| | `ci-release` | 0 | 324 s | 320 s |
| | `release` | 0 | 387 s, 393 s | 383 s |
| | `release` | 1 | 445 s | 176 s |

Four things to take from it:

- **Without incremental compilation an edit is a full rebuild**, in every profile. With it a
  library edit is 30 s under `release` for `--lib` or a small example. So set `CARGO_INCREMENTAL=1`
  for an edit loop, and 0 for a build made once: incremental compilation costs a cold `release`
  build 5–19%, and a measured binary is built with 0 in any case (below).
- **`m34_matrix` is the one target near the ten-minute rule, and its cost is its shapes.** The
  harness compiles every engine once per (field, variable count) it accepts, about two seconds of
  build each, and that is four fifths of its build; the library is 77 s and the link 3 s. It took
  501–519 s cold before #1462 narrowed the list from 265 shapes to 201, and 585–595 s in a shell
  that exports `CARGO_INCREMENTAL=1`. Add a shape for a row that needs it and not otherwise
  (`docs/guide/benchmarking.md`, *Catalog records for generated rows*).
- **For a development read on M38's kernel rows, `--features m34-narrow-shapes`** builds 12 shapes
  instead of 201: 4.3× less CPU and 4× less wall from cold on the laptop
  ([`narrow-shape-set.md`](../research/narrow-shape-set.md)). Never for a milestone or publication
  read; `tools/bench-job` refuses it there (`docs/guide/benchmarking.md`, *Catalog records for
  generated rows*).
- **The ceiling to hold is 7 minutes** for a cold `--release --example m34_matrix` at `-j24` with
  `CARGO_INCREMENTAL=0`. Nothing enforces it. More codegen units, more jobs and another LTO mode
  were measured and do not move it, and the link is already mold; what would is in
  `build-time.md` §5.
- **Sort in generic code through `src/sorting.rs`** (#1546,
  [`sort-copies.md`](../research/sort-copies.md)). A `sort_by` written in a function generic over
  `N` and `F` is compiled once per shape even when it sorts indices or monomials, because the
  closure's type carries both. That was 36 sorts per shape and 40% of the harness's machine code.
  The helpers there take only the parameters their elements need. A polynomial sorted by leading
  monomial goes through `sort_by_monomial_descending`, which also computes each key once. On a
  laptop the change cut a fifth of the cold harness build's CPU and 8% of its wall. The table
  above is still the bench host's figures from before it.

At runtime `release` costs nothing measurable on a typical F4 row, 7–15% on `cyclic-7`, and
**20–39% on arithmetic over the multi-limb prime fields** (BN254, BLS12-381, the 68-bit primes).
Those ratios come from two sessions that were void under the contamination rule; #1350 re-reads
them on a quiet machine and looks for the inlining that recovers the losses. Until it does, a
figure on a multi-limb field says which profile it was built with.

**Which to build.**

- `--release`, for iterating, research examples, and anything published, frozen as a baseline or
  set beside a comparand. `tools/bench-job` takes either profile in publication mode and refuses a
  job whose arms mix them (`docs/guide/benchmarking.md`, *Which profile a figure is built with*).
- A comparand driver set beside a `release` arm is built with `--release` too. The provisioning
  scripts default to `--profile release-fat`, so rebuild the driver.
- `cargo bench` has no profile of its own: `bench` inherits `release`.
- A ratio never mixes the two. A document that sets a `release` figure beside a `release-fat` one
  declares it (**Across profiles:**, `docs/research/external-comparison-protocol.md` §10.4). Every
  figure up to M36 is `release-fat`.
- **Build anything measured with `CARGO_INCREMENTAL=0`.** The environment variable overrides the
  profile, and the development workstation's shells export `CARGO_INCREMENTAL=1`, which makes a
  `--release` build incremental (`-C incremental=…` in `cargo build -v`). #1171 measured that as
  30% slower to build under `release-fat` for no benefit. Under `release` it is a different
  binary of the same commit: #1626 read one 5–18% slower than the `CARGO_INCREMENTAL=0` build
  on rows of 9 to 11 variables, the monomial product left out of line
  ([`1626-main-vs-z0.md`](../research/1626-main-vs-z0.md)). The build stamp records it as
  `incremental=…` and `tools/bench-job` refuses an incremental arm beside a non-incremental one
  (#1629; `docs/guide/benchmarking.md`, *Incremental compilation*).
  Left at 1 it is fine for running tests and unmeasured examples, and the table above says what
  it saves per edit.
- **On the bench host, run `tools/bench-job quiet-needed` before starting a build.** Exit 0 lists
  the publication jobs that are running or that the drain is holding for a quiet machine; a
  compiler started then holds or contaminates them, so wait (#1623; `docs/guide/benchmarking.md`,
  *Submitting a benchmark job*). Exit 1 means none. `scripts/preflight` makes this check itself
  before each cargo step (*Before opening a PR*); a bare `cargo` command does not.

Observed on rustc 1.99.1 with `cargo build -v` (#1173, at `12d80b2b` with the profile change
applied): under `release` and `bench` the library
compiles with `-C opt-level=3 -C linker-plugin-lto -C codegen-units=16` (bitcode only) and each
binary links with `-C lto=thin -C codegen-units=16`; under `release-fat` the library compiles with
`-C opt-level=3 -C linker-plugin-lto -C codegen-units=1` and each binary with `-C lto=fat
-C codegen-units=1`.

`ci-release` (opt-level 2, no LTO, 16 units) is CI's test profile and takes no measurements.

Which profile a figure was taken under is recorded, not assumed: `build.rs` resolves the concrete
`lto`, `codegen-units`, `opt-level` and `incremental` of the profile being built, and `zeebra::util::build_profile()`
returns them for a measurement record's `build` field. Override profile settings through
`CARGO_PROFILE_<NAME>_<KEY>` or the manifest, which the stamp reads; a `--config` override is only
partly visible to it (`docs/research/external-comparison-protocol.md` §10.4). The same stamp is
embedded in every artifact that links the crate, as a `zeebra-build-profile: …` line, whether or
not the artifact prints it — `strings <binary> | grep zeebra-build-profile` — and that is what
`tools/bench-job` reads.

`x86-64-v3` rather than `native`: `native` makes a build artifact depend on the machine that
produced it, so the same commit benchmarks differently on two machines. To measure with everything
the local CPU has:

```sh
RUSTFLAGS="-C target-cpu=native" cargo bench
```

Note that `RUSTFLAGS` **replaces** the flags in `.cargo/config.toml` rather than adding to them —
cargo takes the first source it finds and does not merge them. Repeat any flag that is still
wanted. This is also why the CI workflow states `-C target-cpu=x86-64-v3` in its `RUSTFLAGS`
alongside `-D warnings`: setting only the latter would silently drop the ISA floor and build CI at
the baseline x86-64 level. Setting `RUSTFLAGS` to the **empty string** drops it too.

**This warning was not enough, so there are now two checks.** The trap cost #185 a crossover
constant and #231 a set of figures, both measured in shells that set `RUSTFLAGS="-D warnings"` or
`RUSTFLAGS=""` for unrelated reasons. Nothing in the output said so: a 4-byte Montgomery multiply
vectorizes and an 8-byte one does not, so only the narrow-field numbers moved and it looked like a
property of the kernel rather than of the build.

```sh
tools/vec_census.sh target/release/examples/multiplication_dispatch --require
```

counts vector multiplies in an artifact and exits nonzero when there are none — 65 in a build with
the floor, 0 without it. And every measurement example prints `util::isa_floor()` in its header, so
a figure and the ISA it was taken at are never separated:

```text
ISA: x86-64-v3 or better (AVX2)
ISA: baseline x86-64, NO AVX2 — RUSTFLAGS probably displaced the ISA floor
```

Neither is a test asserting AVX2, because the floor is deliberately not inherited by consumers and
such a test would fail for every downstream build.

`[profile.dev]` sets `debug = "line-tables-only"`, which `test` inherits. Full debuginfo made each
test and example binary about 1.4 GB, and `cargo test` links over a hundred of them, so linking
dominated the edit loop. On 2026-11-16, measured with mold and without sccache, `cargo test
--no-run` after a one-line edit fell from 73–103 s to 15–16 s, and `target/debug` shrank from 65 GB
to 24 GB. Backtraces still carry file and line. For a debugger session that needs local
variables, restore full debuginfo for that invocation:

```sh
CARGO_PROFILE_DEV_DEBUG=true cargo test --lib -- <filter>
```

While iterating, `cargo test --lib` or `cargo nextest run --lib` also skips building the ~90
examples that a plain `cargo test` compiles and links.

**On macOS the debug lib test binary is close to a load limit** (#2563). Near 2 GB dyld cannot map
the shared cache beside the image, and the process aborts before `main`, at random, depending on
the ASLR slide:

```text
dyld: dyld cache '(null)' not loaded: syscall to map cache into shared region failed
dyld: Library not loaded: /usr/lib/libiconv.2.dylib
```

Under nextest that shows as thousands of SIGABRTs, or exit 104 when the listing itself aborts.
More than half of the 1.97 GB binary at `335808ed` was `__LINKEDIT`: 5.3 million local symbols
for monomorphized generics, whose count moves by hundreds of thousands with codegen-unit
partitioning, and 12 million debug-map entries. `-Wl,-x` (drop the local symbols, keep the debug
map) took it to 1.51 GB under Apple's linker; the lld link below is 1.57 GB without it. If the
abort comes back, check `size -m` on the binary; `CARGO_PROFILE_TEST_STRIP=symbols` gets it under
1 GB at the cost of symbolized backtraces.

**On macOS the debug profile links with lld** (#2601). Xcode's linker, ld-prime, asserts on the lib
test harness at random as codegen-unit partitioning moves its layout:

```text
ld: Assertion failed: (false && "compact unwind compressed function offset doesn't fit in 24 bits"), function operator(), file Layout.cpp, line 7004.
```

Nearly every function in an unoptimized arm64 build gets a DWARF unwind entry, so `__eh_frame` is
130 MB and the compact unwind table's widest second-level pages sit within 50 KB of the 16 MB
their 24-bit offsets reach; ld-prime overruns one now and then. So `build.rs` gives this
package's debug-profile executables on Apple hosts `-fuse-ld=lld` and `-B` at the `ld64.lld` that
rustup ships with every toolchain (`$(rustc --print sysroot)/lib/rustlib/<host>/bin/gcc-ld`). lld
lays the table out correctly, links the harness in seconds, and panics, `#[should_panic]` and
backtraces with file and line all work. It writes debug-map entries only for symbols it keeps, so
it does not get `-Wl,-x`. A toolchain without that file falls back to Apple's linker with
`-Wl,-x`. Release builds and Linux are untouched.

Do not reach for the workarounds: `-Wl,-ld_classic` links, but two `#[should_panic]` tests then
crash instead of unwinding, and `-Wl,-no_compact_unwind` links but every panic aborts with
`failed to initiate panic`, because the precompiled standard library has no DWARF unwind for most
of its functions.

Each ld-prime assertion leaves a crash snapshot of every input, about 5 GB, at
`/tmp/<output>-<date>.ld-snapshot`; `ld` has no documented switch that turns it off. Read its
`assert_info` if it matters, then delete it: `rm -rf /tmp/zeebra-*.ld-snapshot`.

**A consumer of this crate inherits none of this.** `.cargo/config.toml` applies only when cargo
is invoked with this directory as the working directory, and profile settings come from the
workspace being built. A downstream build gets whatever that build configures, so a dependent
crate wanting these settings must set them itself.

### An out-of-tree measurement harness

That last paragraph is also **a third way to lose the ISA floor, and the only one with no mistake
to avoid.** A benchmark harness in its own crate outside this worktree, depending on `zeebra` by
path, inherits neither the `rustflags` nor the profiles — cargo resolves config from the invocation
directory upward, and `[profile.release]` and `[profile.release-fat]` come from the crate being
built, so `--profile release-fat` there is an error until the harness defines it. `RUSTFLAGS` need never
be set. The build succeeds, the tests pass, and the numbers are smooth and self-consistent.

It happened, and because both runs were kept the cost is measured rather than estimated
(#352, [`docs/research/structured-sylvester.md`](../research/structured-sylvester.md) §5.5.1):

| build | order-1 458 LU | order-1 458 Euclid | ratio |
|---|---:|---:|---:|
| no `target-cpu`, no LTO | 6.360 s | 3.295 ms | 1 930x |
| `x86-64-v3`, fat LTO, cgu 1 | **2.272 s** | **1.343 ms** | **1 692x** |
| what the flags were worth | **2.80x** | **2.45x** | — |

**2.80x on the determinant**, and 12 % on the ratio — small enough to look plausible, which is the
dangerous size. Nothing in the toolchain objected. What caught it was comparing the baseline column
against an independently measured figure for the same quantity: #312 puts the order-1 458
single-worker determinant at 2.404 s, the first harness said 6.360 s, and 2.6x apart is not a noise
story.

So, for a harness built anywhere but here, in order of what it buys:

1. **State the comparison.** A harness that measures a quantity something else in this repository
   already measures should print both and name the discrepancy. That is what found this, and it is
   the only item on this list that also catches the mistakes nobody has thought of yet.

2. **Print the ISA floor from inside the harness.** `zeebra::util::isa_floor()` is compiled as part
   of *your* build, so it reports your flags and not this repository's — one line in the header and
   a silent miss becomes a visible one:

   ```rust
   println!("ISA: {}", zeebra::util::isa_floor());
   ```

   `zeebra::util::has_isa_floor()` is the predicate, for a harness that would rather refuse to
   record a figure than label it.

3. **Pass the build configuration explicitly.** Restate both profiles in the harness's own
   `Cargo.toml`, exactly as the root manifest has them —

   ```toml
   [profile.release]
   lto = "thin"
   codegen-units = 16

   [profile.release-fat]
   inherits = "release"
   lto = "fat"
   codegen-units = 1
   ```

   — and pass the ISA floor on the invocation, or copy `.cargo/config.toml` into the harness crate:

   ```sh
   cargo build --profile release-fat \
     --config 'target."cfg(target_arch = \"x86_64\")".rustflags = ["-C", "target-cpu=x86-64-v3"]'
   ```

   The four comparand drivers under `tools/external/*-driver/` do exactly this, and
   `tools/check-driver-profiles.py` fails CI when one of them stops matching the root manifest. A
   one-off harness can instead put the profile on the invocation, for a publication build:

   ```sh
   cargo build --release \
     --config 'target."cfg(target_arch = \"x86_64\")".rustflags = ["-C", "target-cpu=x86-64-v3"]' \
     --config 'profile.release.lto = "fat"' \
     --config 'profile.release.codegen-units = 1'
   ```

   Copying the config file alone is not enough and is the trap inside the fix: profiles live in
   `Cargo.toml`, and this repository's `.cargo/config.toml` carries no `[profile]` section, so the
   copy brings the ISA floor and leaves the harness on cargo's default release profile — no
   cross-crate LTO at all, which is neither of this repository's builds. And the `--config` route
   is invisible to the build stamp: `zeebra::util::build_profile()` then reports the *root*
   manifest's `release`, so prefer the restated profiles for anything recorded.

   Verified on a throwaway out-of-tree crate, counting VEX-encoded instructions over SIMD registers
   in the resulting binary: **0** for a plain `cargo build --release`, **70** with
   `.cargo/config.toml` copied, **79** with all three settings passed by `--config` (measured
   before #1173, against the fat build). The profile half is visible in `cargo build -v`: the
   `--config` route shows `-C lto=fat` and `codegen-units=1` on the rustc command line, and the
   copied-config route shows neither.

   One trap while checking any of this, which cost a figure here before it was noticed: if the
   environment sets `CARGO_TARGET_DIR` — this workstation's `~/projects/.cargo/config.toml` does,
   to a shared build cache — then `target/release/<name>` does not exist and `objdump` on it
   silently reports nothing, which reads as "no AVX2". Pass `--target-dir` explicitly, or resolve
   the path with `cargo metadata --format-version 1 --no-deps`, and confirm the file exists before
   believing a census of it.

Note that `tools/vec_census.sh` will not catch this for an arbitrary harness. Its signal is vector
*multiplies*, which only exist for an artifact exercising a **4-byte** field — a 32-bit Montgomery
reduction is 64-bit arithmetic LLVM can put in a lane and a 64-bit one is 128-bit arithmetic it
cannot — so it reports zero for an 8-byte-field harness whether the floor is there or not. A
general static probe is harder than it looks, and #385 records the measurements that killed one:
the AVX2 and BMI2 instructions in a baseline-built binary's explicitly dispatched
`#[target_feature]` kernels are indistinguishable, instruction by instruction, from those a real
`x86-64-v3` build emits.

### No compiler cache, and why that is the measured choice

`.cargo/config.toml` sets `[build] rustc-wrapper = ""`, which **disables** any compiler cache
configured further up the directory tree — `sccache` typically. That is deliberate, and it is a
measurement rather than a preference. This crate is the wrong shape for a compiler cache: one large
crate whose cost is its own codegen, not many small crates compiled repeatedly.

First measured on 2026-11-06 under the old fat-LTO profile: 44 of 48 units hit a warm cache and the
wall clock did not move (83.1 s, 82.4 s, 79.4 s), because the unit that matters, `zeebra` itself,
missed. Re-measured on 2026-11-29 for #1173 under the thin-LTO `release`, at `12d80b2b` with that
profile change applied — sccache 0.17.0, rustc 1.99.1, `CARGO_INCREMENTAL=0`, `cargo build
--release --lib -j24`, on a shared machine at load 7–11:

| build | wall | cacheable units hit |
|---|---:|---:|
| no wrapper, fresh output directory | 80.3 s, 78.6 s | — |
| `sccache`, cache warm, fresh output directory | 83.5 s, 82.2 s, 80.8 s | 0 of 27 |
| `sccache`, the same output directory, rebuilt from nothing | 3.1 s | 27 of 27 |

The cache now hits only when the output directory is the one that filled it. Every agent here
builds into a private `CARGO_TARGET_DIR`, so across checkouts nothing hits — the leaf dependencies
included — and the wrapper costs 2–4 s. Its one win is a from-scratch rebuild of unchanged source
into the same directory, which cargo's own fingerprints already make rare. The profile switch
changed the build time and left this conclusion standing.

The second cost is the larger one. A compiler cache can only cache non-incremental builds, so using
one means `CARGO_INCREMENTAL=0`, and that is paid on every edit: `cargo check` after a one-line
change is **1.9 s** with incremental off against **0.7 s** with it on, and under the thin `release`
an incremental rebuild after an edit is 28 s against 78 s
([`release-profile.md`](../research/release-profile.md) §2.3). Under `release-fat` incremental
compilation buys nothing and costs 30% of the build.

Two things to know if a cache is enabled anyway:

- **The `RUSTC_WRAPPER` environment variable overrides this file.** Cargo takes the environment over
  config, so a shell that exports `RUSTC_WRAPPER=sccache` gets it regardless of what is written
  here. Prefix the command with `RUSTC_WRAPPER=""` in that case.
- **A stale cached `libzeebra` rlib does not look like a cache problem.** It surfaces as an example
  or binary failing to compile against `pub use` items that are plainly present in the source. The
  same symptom comes from sharing one `CARGO_TARGET_DIR` between two checkouts, which is why
  anything measured runs with a private target directory and an empty wrapper.


## Releasing

A new version goes to crates.io at the end of each milestone, as part of milestone integration,
unless there is a strong reason not to. Reasons that count: the milestone changed nothing a
consumer of the crate can see, or `main` is red. Say which in the milestone's integration report
when a release is skipped.

The release is the crate as the milestone left it, so cut it from the milestone's last commit and
not from wherever `main` has moved to since:

```bash
git switch -c release/<version> <last-commit-of-the-milestone>
# Cargo.toml `version`; the `zeebra` entry in Cargo.lock and in every lockfile with a path
# dependency on the crate (bindings/python, tools/external/ark-*-driver).
python3 tools/changelog.py assemble   # folds changelog.d/ into [Unreleased] and deletes the fragments
# In CHANGELOG.md: rename `[Unreleased]` to `[<version>] - <date>`, add a fresh `[Unreleased]` and
# the link reference.
# CITATION.cff: `version` and `date-released` (tests/documentation.rs checks the version).
cargo publish --dry-run --locked --allow-dirty
cargo nextest run --profile ci
git commit -m "chore(release): <version>"
git tag -a v<version> -m "zeebra <version>"
git push origin release/<version> v<version>
cargo publish --locked
```

Pushing the tag runs `.github/workflows/release.yml`, which checks the tag against the
`Cargo.toml` version and creates the GitHub Release, with the version's CHANGELOG section as its
notes (`scripts/release-notes <version>` prints them). If that run fails, create the release by
hand with the same notes: `gh release create v<version> --verify-tag --title "zeebra <version>"
--notes-file <(scripts/release-notes <version>)`.

While the version is `0.y.z`, a `Breaking` entry in the changelog means a new `y`. Afterwards,
carry the version, the changelog split and the fragment deletions to `main` in a `chore(release)`
PR; fragments merged after the cut stay in `changelog.d/` for the next release.

Between releases a pull request records a user-visible change as its own file,
`changelog.d/<issue>.md`, and leaves `CHANGELOG.md` alone: every pull request used to prepend to
the same list there, and 102 commits in three weeks conflicted on it for no reason of substance
(#1710). The format is in `changelog.d/README.md`; `python3 tools/changelog.py check` validates it
and runs in CI.

`cargo publish` reads its token from `$CARGO_HOME/credentials.toml`. On the development machine
`CARGO_HOME` is `/buildcache/cargo`, so a token saved under `~/.cargo` is not found; run
`cargo login` in the same shell, or set `CARGO_REGISTRY_TOKEN`. The token needs the
`publish-update` scope.

## Parallel Development

Several coding agents work this repository against one shared board, so issues double as the
coordination substrate: an agent claims an issue before starting, keeps the claim alive while it
works, and releases it when done. Claims carry a four-hour lease and expire, so an agent that dies
mid-task does not strand the work behind a label nobody can clear.

```sh
./scripts/agent/zb-claim.sh orient                 # open, unclaimed, unblocked, best first
./scripts/agent/zb-claim.sh claim 119 "<intent>"   # comment + label + board In Progress
./scripts/agent/zb-claim.sh heartbeat 119          # extend the lease
./scripts/agent/zb-claim.sh reap                   # claims whose lease expired
./scripts/agent/zb-claim.sh release 119            # finished; or --abandon to hand back
./scripts/agent/zb-claim.sh token                  # this checkout's claim token
```

An agent's id is `worktree@branch`, which is *derived* and so can change under it — a branch
rename, a rebase onto a new base, a retargeted PR. Each claim therefore also records a **claim
token**, minted once per checkout and kept in that worktree's own git directory, so ownership is
proved rather than re-derived. Without it a rename orphaned the agent's own markers and `verify`
reported `LOST RACE` against the agent itself, which is the dangerous direction for that signal to
fail in: agents are told to obey it, so a spurious one trains the operator to override a signal
that may next time be real.

The rules are in [CLAUDE.md](../../CLAUDE.md#multi-agent-coordination-claiming-work), and the
protocol in full, with the reason for each rule, is in
[`docs/agent-coordination.md`](../agent-coordination.md). The one invariant worth repeating
here: every read exits **0 = data, 1 = genuinely empty, 2 = the read failed**, because a
rate-limited `gh` prints nothing and exits 0, and treating that as "nothing is claimed" would hand
the same issue to every agent at once.

That invariant had to grow a fourth case it was not written against: **succeeded, returned data,
and was incomplete.** GraphQL caps `first:` at 100 per page, and once the repository passed 100
open issues `orient` returned the oldest 100 and exited 0 with a queue that looked whole — dropping
precisely the newest issues, which are the follow-ups agents file for each other (#448). It now
walks `pageInfo.hasNextPage`, and a walk it cannot finish — no cursor to resume from, or more than
`ZB_ORIENT_MAX_PAGES` pages (default 20) — is status **2**, never a short list. Silent truncation
was the bug, so the only safe way to be incomplete is loudly.

The nightly release job (`release-tests`, which no PR run includes) also runs the ignored
reduced-batch resource regression. It
checks the measured 109-element basis under the recommended live budget and confirms that an
explicit historical 20-million-entry cap still refuses. The debug suite leaves that workload
ignored for cost; run it locally with the command in
[`src/grobner/f4/test-data/README.md`](../../src/grobner/f4/test-data/README.md).

## Retrieving IACR ePrint papers

`eprint.iacr.org` answers HTTP 403 to automated PDF requests from agent sessions (its HTML abstract
pages still load). [`scripts/fetch-eprint`](../../scripts/fetch-eprint) fetches the PDF from the
public read-only mirror [eprint.iacr.asia](https://eprint.iacr.asia/about.html) instead, whose
`robots.txt` disallows only `/archive/`, and caches it for every checkout on the machine. When the
mirror fails, it tries the Internet Archive's snapshot of the paper's PDF.

```bash
scripts/fetch-eprint 2025/2340                              # prints ~/.cache/eprint/2025-2340.pdf
scripts/fetch-eprint https://eprint.iacr.org/2025/2340.pdf  # same paper, same file
scripts/fetch-eprint --text 2025/2340                       # prints a cached pdftotext -layout file
scripts/fetch-eprint --refresh 2025/2340                    # download again (a newer revision)
scripts/fetch-eprint --import ~/Downloads/paper.pdf 2025/2340  # install a copy found elsewhere
```

Accepted inputs are `YYYY/N` and `http(s)://eprint.iacr.org/YYYY/N[.pdf]` or the same on
`eprint.iacr.asia`; anything else is refused with status 64 before any request. The PDF path (or
text path) is the only stdout; diagnostics go to stderr.

**Cache.** `$XDG_CACHE_HOME/eprint/` (default `~/.cache/eprint/`), named `YYYY-NNN.pdf` with the
number zero-padded to three digits, so `2021/51` and `2021/051` are one file. A valid cached copy is
returned without a network request, including when the mirror is down. Downloads go to a `.part`
file in the cache directory, are validated, and are renamed into place, so a reader never sees a
partial file. A per-paper `flock` makes concurrent fetches of one paper download it once; the empty
`.YYYY-NNN.lock` files it leaves are harmless. A cached file that is not a complete PDF is discarded
and fetched again. Inspect with `ls ~/.cache/eprint`; clear with `rm -r ~/.cache/eprint`.
`EPRINT_CACHE_DIR` overrides the location.

**Archive fallback.** If the mirror does not serve the paper (it is down, or lacks the paper), the
script asks `web.archive.org` for its snapshot of `eprint.iacr.org/YYYY/N.pdf`. **A snapshot can
predate the paper's latest revision**, and many recent papers have none. The snapshot's date is
kept in `YYYY-NNN.source` beside the PDF and printed on stderr at the download and on every later
cache hit; compare it with the revision dates on the abstract page before relying on the copy.
`--refresh` tries the mirror again and replaces a snapshot when the mirror answers, but never
replaces a copy that came from the mirror or from `--import` with a snapshot. `--import` removes the
note. `EPRINT_ARCHIVE_BASE=""` turns the fallback off.

**Validation and retries.** A download is accepted only on HTTP 200 with a body that starts with
`%PDF-` and has `%%EOF` in its last 2 KiB. An HTML body served with 200 (an error or challenge
page) is rejected at once. 429, 5xx, timeouts, connection failures and truncated PDFs are retried up
to three attempts with 2 s / 4 s back-off (`EPRINT_RETRIES`, `EPRINT_RETRY_DELAY`); 403 and 404 are
not retried. Each source gets its own attempts.

| Exit | Meaning |
|---:|---|
| 0 | path printed |
| 1 | neither source has it (403, 404, HTML, not a PDF) |
| 2 | network or lock failure after the bounded retries, in either source |
| 3 | `--text` requested but `pdftotext` is missing or produced nothing; the PDF is cached |
| 64 | malformed id, URL, host or option |

A mirror outage with no snapshot is status 2. On status 1 or 2 the diagnostic gives each source's
failure, the paper's abstract URL and the next step: find an authorized copy (arXiv,
`tosc.iacr.org` / `tches.iacr.org`, HAL, an author's page) and install it with `--import`, which
validates it like a download.

**Dependencies.** `bash`, `curl`, `flock` (util-linux); `pdftotext` (poppler-utils) only for
`--text`. Tests: `bash scripts/test/fetch-eprint-test.sh` (needs `python3` for a local fixture
server; never touches the network).

**Text extraction is lossy.** `pdftotext -layout` keeps tables and paragraph layout well enough to
grep, but equations, subscripts, finite-field notation, algorithms set in pseudo-code and figures
come out mangled or missing. Read the PDF itself before quoting a formula, a complexity estimate or
a table entry.
