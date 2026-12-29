# CLAUDE.md

Rules for coding agents working on Zeebra, a Rust crate for computational algebra over finite
fields. The user-global policies (Red-Green TDD, Conventional Commits, README upkeep, sparse
source-file doc comments, rust-analyzer/LSP for semantic Rust work) apply, with the one exception
under *Where a change is documented*. The reason behind each rule, and the claim protocol in
full, is in [`docs/agent-coordination.md`](docs/agent-coordination.md).

## Quickstart

```bash
git fetch --prune && ./scripts/agent/zb-claim.sh orient    # what to work on (§2)
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-<issue> RUSTC_WRAPPER=""   # §1
cargo check --lib                                          # seconds
cargo nextest run --profile ci --lib -E 'test(<module>)'   # one module's tests
scripts/preflight                                          # before opening a PR: what the diff needs
```

## Where things live

| Area | Path | Read first |
|---|---|---|
| Fields, integers | `src/fields/`, `src/integers/` | `docs/guide/finite-fields.md` |
| Polynomials, NTT (private modules, re-exported at the crate root) | `src/poly/`, `src/fft/` | `docs/guide/polynomials.md`, `ntt.md` |
| Matrices and elimination kernels | `src/linalg/` | the table at the top of `src/linalg/mod.rs` |
| Gröbner bases, F4, signature F4, FGLM, solving | `src/grobner/` | `src/grobner/CLAUDE.md` |
| Other engines as subprocesses, the `zeebra` CLI adapter | `src/grobner/external/` | `docs/guide/external-engines.md` |
| Constraint-system importers | `src/r1cs.rs`, `ccs.rs`, `air.rs`, `acir.rs`, `halo2.rs` | `docs/guide/r1cs.md` |
| Shared non-algebra helpers (JSON, hashes, peak memory, worker teams) | `src/util/` | `src/util/mod.rs` |
| Research instruments, one question each | `examples/` | `examples/README.md` |
| Measurement, CI and repository tooling | `tools/`, `scripts/` | `tools/CLAUDE.md` |
| Findings: has this been tried, and what came of it | `docs/research/` | `docs/research/README.md`, the index |
| Committed measurement records | `research/` | `research/CLAUDE.md` |
| Milestone plans and reports | `docs/MILESTONE-*.md` | the milestone table in `docs/research/README.md` |

Before writing a helper, kernel or script, search for the existing one. The root `.ignore` keeps
ripgrep out of record payloads under `research/`; to search them on purpose use
`rg --no-ignore -g 'research/**' <pattern>`. `git grep` does not read `.ignore`.

## Where a change is documented

**Do not edit the root `README.md` in a feature, fix, perf or research PR** (this overrides the
global README policy). It is a landing page; `tests/documentation.rs` fails CI if it passes 120
lines or grows a paragraph longer than 6 lines, and those limits are not raised to fit a change.
A change to the landing page itself gets its own `docs(readme)` PR. Every other README is kept up.

| Change | Goes in |
|---|---|
| A measurement or research result | its own note under `docs/research/`, with a `**Verdict:**` header; then `python3 tools/research-index.py` |
| API, behaviour, a command or config | the relevant `docs/guide/*.md` page |
| A user-visible API change | a fragment, `changelog.d/<issue>.md` (see its README); not `CHANGELOG.md` |
| Standing against other engines, milestone status | `docs/guide/status.md`, at milestone integration only |

A document that publishes a timing or memory figure names its commit in its header
(`tools/check-measurement-provenance.sh`; `docs/research/external-comparison-protocol.md` §10).

## Platforms

The rules below are written for the Linux bench host. Some sessions run on a macOS laptop:

- There is no `/buildcache`. Put `CARGO_TARGET_DIR` in the session's scratch directory, never in
  the worktree, and delete it when the issue is done.
- There is no `taskset`, `/proc` or bench reservation. A timing taken there is a development
  figure: say so, and leave the pinned read to the bench host.
- macOS ships bash 3.2 and BSD tools, so part of the script suite cannot run natively;
  `scripts/preflight --docker` runs it in a Linux container.
- `clippy -D warnings` on the whole lib reports Linux-gated code in `external/process.rs` as
  unused. Lint the targets you touched and let CI confirm.
- The debug profile links with the toolchain's bundled lld (`build.rs`, #2601). Do not add
  `-Wl,-ld_classic`. An `ld` assertion leaves a ~5 GB `/tmp/zeebra-*.ld-snapshot`: delete it.

## Multi-agent coordination (claiming work)

Several agents share this repo and one board
([Zeebra, project #7](https://github.com/users/mfaulk/projects/7)). An agent claims an issue
before working it, keeps the claim alive, and releases it when done. Use
`scripts/agent/zb-claim.sh`, not hand-rolled `gh` calls.

### 0. Three outcomes, never two

Every read exits **0 = data, 1 = genuinely empty, 2 = the read FAILED**. A rate-limited `gh`
prints nothing and exits 0, which through a pipe looks like "nothing is claimed". **Branch on the
status, never on whether stdout was empty.** A new check or script follows the same convention.

```bash
rc=0; queue="$(./scripts/agent/zb-claim.sh orient)" || rc=$?
case $rc in
  0) echo "$queue" ;;
  1) echo "nothing open and unclaimed" ;;
  *) echo "BOARD READ FAILED — this is not an empty queue" >&2; exit 2 ;;
esac
```

### 1. One writer per checkout, one target directory per agent

- **One writer per checkout.** `Agent(..., isolation: "worktree")` does not guarantee it. Give
  each writing agent its own `git worktree` on its own branch and have it work only there.
  Read-only fan-out parallelizes safely; writes do not. After a parallel run, `git status` the
  orchestrator checkout.
- Work **sequentially** where files overlap. The contention magnets are `src/grobner/f4/`,
  `src/grobner/sigf4/`, `src/linalg/` and `src/fields/`.
- **Private `CARGO_TARGET_DIR`** per agent, `/buildcache/cargo-target/zeebra-<issue>`, with
  `RUSTC_WRAPPER=""`. **Never put a target directory or `TMPDIR` under `$HOME` or the worktree** on
  the bench host: that is the btrfs system drive, and link output there stalls every writer on
  the machine. Prefer an explicit file list to `git add -A`.
- **CPU reservations are shared state.** `tools/bench-reserve.sh reserve` removes CCDs from every
  agent's cpuset until `release`. Reserve only for a measurement session. If `taskset` fails with
  `Invalid argument`, run `tools/bench-reserve.sh status` (`docs/guide/benchmarking.md`,
  *Reserved CCDs*).
- **Check for a publication job before building.** On the bench host run
  `tools/bench-job quiet-needed` before a build: exit 0 lists the jobs a build would hold, so
  wait; exit 1 means none. It also lists an open whole-box window. `scripts/preflight` asks it
  before each cargo step and compiles nothing while it lists anything (`--wait` waits); a bare
  `cargo` command is still yours to check.
- **A whole-box session takes every CCD.** No other session can build, test or push through the
  pre-push hook while it runs. A job with `run.session: "whole-box"` runs only inside a window
  declared with `tools/bench-job window declare` and announced on the tracker; never start one
  from the queue without a window, and never call `bench-reserve.sh reserve --whole-box` outside
  one (`docs/guide/benchmarking.md`, *Whole-box sessions*).
- **Doctests:** run `cargo test --doc -j24 -- --test-threads=16` with
  `TMPDIR=$CARGO_TARGET_DIR/tmp` (create it first). Dozens of doctests failing at *varying* lines
  with `ld terminated with signal 7` is a full `/tmp`, not the diff; do not retry in a loop.
- **Pre-push hook.** `.githooks/pre-push` runs `fmt` and `rustdoc -D warnings`
  (`git config core.hooksPath .githooks` once). Clippy is not in it: run
  `scripts/ci-lint.sh clippy clippy-no-default` before pushing Rust. `--no-verify` is the escape
  hatch.

All agents commit as the same git user; an agent's identity is **worktree + branch**
(`zb-claim.sh id`), backed by a per-checkout **claim token** (`zb-claim.sh token`) that survives
a branch rename.

### 2. Orient before picking up work (every session start)

```bash
git fetch --prune
./scripts/agent/zb-claim.sh orient
```

`orient` lists open issues that are unclaimed and unblocked, ranked `High → Medium → Low → unset`.
Take the highest-priority one. Skip anything labeled `agent:claimed` unless its lease is stale
(§5) and anything a human assigned to someone else. An issue with an open blocker is not listed:
blocked means GitHub's native *blocked by* relationship, and there is no `blocked` label (#1810).
A prerequisite named only in an issue's body or under *Related* blocks nothing, so record it (§7).
Before claiming, check the work has not already landed:
`git log --grep='#N'` and `gh pr list --state all --search "#N in:title,body"`. A pagination walk
`orient` cannot finish is status 2; raise `ZB_ORIENT_MAX_PAGES` (default 20), do not read it as a
short queue.

### 3. Claim it, before writing any code

```bash
./scripts/agent/zb-claim.sh claim 119 "implement two-adicity and the two-adic root of unity"
./scripts/agent/zb-claim.sh verify 119      # rc 0 = yours, rc 1 = back off
```

A claim is a marker comment, the `agent:claimed` label, self-assignment and board Status = In
Progress, with a **4-hour lease**. Among live claims the earliest wins.

**If `verify` exits 1 you lost: `withdraw`, and do not `release`.** `release` removes the label,
assignee and board row, which belong to the winner (#544); it refuses when another agent holds the
claim.

```bash
./scripts/agent/zb-claim.sh withdraw 119    # retract your own claim only
```

Never write a claim marker by hand. If you rename a branch on an issue claimed before the token
existed, `heartbeat` once first.

### 4. Keep the claim alive

A claim is live while an open PR links the issue (`Closes #NNN`), or the newest marker's lease is
in the future, or a commit landed on the claim branch inside the lease. The cleanest heartbeat is
an early **draft PR** with `Closes #NNN`. Otherwise:

```bash
./scripts/agent/zb-claim.sh heartbeat 119
./scripts/agent/zb-claim.sh state 119       # live | stale
```

### 5. Reclaiming a stale claim

```bash
./scripts/agent/zb-claim.sh reap                 # every claimed issue whose lease expired
./scripts/agent/zb-claim.sh reclaim 119 "<intent>"
```

`reclaim` refuses a live lease. Before reusing or discarding the previous agent's branch, read
it (`git log origin/<their-branch>`) and salvage usable commits.

### 6. Release, and what a PR owes

- **Finished** → open the PR with `Closes #NNN`, then `zb-claim.sh release 119`. Leave the issue
  open until the PR merges.
- **Abandoning** → comment what was and was not done, then `zb-claim.sh release 119 --abandon`.
- **Lost a race** → `withdraw`, never `release` (§3).
- A `Refs #N` PR does not keep the issue live. Comment on the issue with the PR and what remains.

**Commits are the owner's, not an agent's.** Never add a coding agent as author, committer or
`Co-authored-by:` trailer, in a commit or a PR body (`tools/check-agent-authorship.sh origin/main
HEAD`).

**Test locally before opening the PR; PR CI is a backstop.** PR CI runs debug tests, doctests,
lint and MSRV. The optimized tests, research sets and benchmark smoke run nightly. Run
`scripts/preflight`, then whichever nightly suites it names for your diff, and say what you ran in
the PR body. A red nightly opens a `Nightly CI failed` issue; whoever picks it up fixes or bisects
it.

**A green check is not a green merge.** CI tested your branch against `main` as of when the run
was queued, and two green PRs have merged into a panic. If `main` has since changed files you
touched, rebase or `gh pr update-branch`, and let CI run again before merging. If your change
touches the external comparands or the corpus, run the coverage assertion from
`docs/guide/development.md`, *Testing the merged result*: CI has no msolve.

**Build with `--release`**, milestone and publication reads included, on both sides of a ratio
(#1459). Do not start a `--profile release-fat` build unless the owner asks.

**A research instrument leaves with its study.** A new `research-*` feature names its issue in the
comment above it in `Cargo.toml` (`# Owner: #NNN`). The PR that lands the study's note and closes
that issue deletes the instrument, its feature and its nightly set, and the note records the last
commit that carried it. Keeping one needs a `# Kept: <reason>` line
(`docs/guide/development.md`, *Retiring a research instrument*).

**Never find a measured process with `pgrep -f`** (#328); use `tools/rss-guard.sh`.

**Release at the end of each milestone** unless there is a strong reason not to
(`docs/guide/development.md`, *Releasing*).

### 7. Keep board state truthful

File issues for follow-ups, bugs and scope creep you discover; add them to the board, set
Priority, and link parent ↔ sub-issue both ways.

**Record every hard prerequisite as a native relationship**, and keep the sentence that explains
it in the body:

```bash
gh issue edit 1806 --add-blocked-by 1804      # #1806 cannot start until #1804 is done
gh issue edit 1808 --add-sub-issue 1806       # #1806 is part of #1808
gh issue view 1806 --json blockedBy,blocking
```

Sub-issues say what a piece of work consists of; *blocked by* says what order it runs in. The
indicator clears when the last blocker closes, and `orient` lists the issue again. A gate that is
an owner decision is an `owner-action` issue that blocks, not a label.

## Research-paper retrieval (IACR ePrint)

`eprint.iacr.org/*.pdf` returns 403 to agents. Run `scripts/fetch-eprint <YYYY/N or ePrint URL>`,
which prints the path of a cached copy (`--text` for a text extraction). Do not `WebFetch` an
ePrint PDF URL, and never retry a URL that returned 403. Read the whole paper; read equations and
tables in the PDF, since extraction mangles notation. If it reports an Internet Archive snapshot,
compare its date with the revisions on the abstract page: it may be an older version. On failure, find an authorized copy (arXiv,
tosc/tches.iacr.org, HAL, an author's page) and install it with
`scripts/fetch-eprint --import <file.pdf> <id>`; check `~/Downloads`, then ask the user. Details:
[`docs/guide/development.md`](docs/guide/development.md#retrieving-iacr-eprint-papers).

## Board reference

| Thing | Value |
|---|---|
| Project | [#7 Zeebra](https://github.com/users/mfaulk/projects/7) (private) |
| Views | Open, Bugs, Polynomial System Solving, Blocked, Owner Actions, Opportunities, Research |
| Status | `Todo` / `In Progress` / `Done` |
| Priority | `High` / `Medium` / `Low` — a board field, not a label |
| Coordination labels | `agent:claimed`, `owner-action`, `opportunity`, `research` |
| Blocked | a native *blocked by* relationship; the Blocked view filters on `is:blocked` |

Label an issue `research` when its output is a finding and not a code change. A view's group-by
is not settable through the GitHub API: set it by hand (View → Group by → Priority → Save view).

## Tests for the tooling

`scripts/preflight` runs what a diff needs; `bash scripts/agent-checks.sh` runs the script suite
alone, which is every check of CI's `agent-scripts` job. A new `*-test.sh` or `*-test.py` under
`scripts/test/`, `scripts/agent/test/` or `tools/test/` is picked up by its name. A finding from
`tools/check-measurement-provenance.sh` or `tools/check-driver-profiles.py` is a document or a
driver `Cargo.toml` to fix, not a broken script. The `zb-claim.sh` subcommands that call `gh` are
deliberately not unit-tested: a test that mocked `gh` would pin the mock, not the behaviour.
