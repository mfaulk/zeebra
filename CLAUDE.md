# CLAUDE.md

Repo-specific guidance for coding agents working on Zeebra. The user-global
policies (Red-Green TDD, Conventional Commits, README upkeep, sparse source-file
doc comments, rust-analyzer/LSP for semantic Rust work) apply here, with one
exception stated next; otherwise this file adds only what is specific to this
repository.

## The root README is a landing page (overrides the global README policy)

**Do not edit the root `README.md` in a feature, fix, perf or research PR.** It is the first thing
a visitor reads: what Zeebra is for and why it is worth their time, in short sections with no
dense text. It is not a status log. `tests/documentation.rs` fails CI if it passes 120 lines or
grows a paragraph longer than 6 lines; do not raise those limits to fit a change.

Where a change is documented instead:

| Change | Goes in |
|---|---|
| A measurement or research result | its own note under `docs/research/` |
| API, behaviour, a command or config | the relevant `docs/guide/*.md` page |
| A user-visible API change | a fragment, `changelog.d/<issue>.md` (see its README); not `CHANGELOG.md` |
| Standing against other engines, milestone status | `docs/guide/status.md`, at milestone integration only |

The global "README upkeep" policy still applies to every other README (guides, tools, research
directories). A change to the landing page itself gets its own `docs(readme)` PR.

## Multi-agent coordination (claiming work)

Several agents share this repo and the single board
([Zeebra, project #7](https://github.com/users/mfaulk/projects/7)). GitHub issues
are the **coordination substrate**: an agent claims an issue before working it,
keeps the claim alive while active, and releases it when done or abandoning.
This is what stops two agents doing the same work, and it makes the project
state self-describing for whoever — human or agent — looks next.

Everything below is implemented by `scripts/agent/zb-claim.sh`. Prefer the
script over hand-rolled `gh` calls; its reads distinguish failure from emptiness
(see §0) and hand-rolled ones usually do not.

### 0. Three outcomes, never two

Every read in the claim tooling exits **0 = data, 1 = genuinely empty, 2 = the
read FAILED**. This matters more than it looks: a rate-limited or
unauthenticated `gh` prints nothing and exits 0, and through a `| jq` pipeline
that empty output is indistinguishable from "nothing is claimed" — which would
hand the same issue to every agent at once.

**Branch on the status, never on whether stdout was empty.**

```bash
rc=0; queue="$(./scripts/agent/zb-claim.sh orient)" || rc=$?
case $rc in
  0) echo "$queue" ;;
  1) echo "nothing open and unclaimed" ;;
  *) echo "BOARD READ FAILED — this is not an empty queue" >&2; exit 2 ;;
esac
```

### 1. Never run file-mutating agents on a shared checkout

`Agent(..., isolation: "worktree")` is not a reliable guarantee of file
isolation for concurrent writers. Rules:

- **One writer per checkout.** If you fan out, give each agent its own real
  `git worktree` on its own branch (`git worktree add ../zb-<slug> -b <branch>
  origin/main`) and have it operate only there.
- Prefer **sequential** implementation where the work touches overlapping files.
  In this repo the contention magnets are `src/grobner/f4/`, `src/linalg/`, and
  `src/fields/` — several open issues touch each.
- Read-only fan-out (search, audit) parallelizes safely; **writes do not**.
- After any parallel run, `git status` the orchestrator checkout and confirm no
  agent touched files outside its scope.
- Give each agent a **private `CARGO_TARGET_DIR`** —
  `/buildcache/cargo-target/zeebra-<issue>`, with `RUSTC_WRAPPER=""` — so
  concurrent builds neither clobber each other nor link against a stale rlib.
  **Never put target dirs or `TMPDIR` under `$HOME` or the worktree:** that is
  the btrfs system drive, and heavy link output there exhausts btrfs metadata
  reservations and stalls every writer on the machine (desktop included). The
  `/buildcache` drive is XFS on a separate SSD and is pruned automatically.
  `.gitignore` still covers `/target-*`; prefer an explicit file list to
  `git add -A` regardless.

**CPU reservations are shared state.** `tools/bench-reserve.sh reserve` removes
CCDs from every agent's cpuset until `release` (see `docs/guide/benchmarking.md`,
*Reserved CCDs*). Reserve only for a measurement session and release when it
ends. If `taskset` fails with `Invalid argument`, run
`tools/bench-reserve.sh status`: measure inside the reservation with
`tools/bench-reserve.sh run`, or wait for it to be released.

**Pre-push hook.** `.githooks/pre-push` runs `fmt` and `rustdoc -D warnings` (via
`scripts/ci-lint.sh`, the same script CI's Format and lint job runs) when the pushed diff
against `origin/main` can affect them, and exits at once for research-only pushes. It needs
`git config core.hooksPath .githooks` once in the shared repo config. Clippy is not in it — run
`scripts/ci-lint.sh clippy clippy-no-default` yourself before pushing Rust changes, with your
private `CARGO_TARGET_DIR`. `--no-verify` is the escape hatch.

`cargo test --doc` is the one suite that fails for reasons that are not the
diff. `/tmp` here is a 252 G tmpfs, its pages are RAM, and when it is near full
the linker dies on its mapped temporaries — dozens of doctests failing at
*varying* line numbers with `ld terminated with signal 7 [Bus error]`. A real
breakage fails the same test every time. Check `df -h /tmp` and `uptime`, then
re-run with `TMPDIR` off tmpfs; one session went from 32/70 failing to 67/67
passing on that alone. Do not retry in a loop, which only adds load.

Use `TMPDIR=$CARGO_TARGET_DIR/tmp` (create it first), which keeps it on
`/buildcache`, not `~/.cache`. Also cap doctest concurrency: `-j` does not
bound it, and rustdoc compiles and links every doctest at once (67 concurrent
`rust-lld`s, about 1,000 threads). Run
`cargo test --doc -j24 -- --test-threads=16`.

All agents commit as the same git user, so the assignee cannot tell them apart.
The distinguishing identity is **worktree + branch**:

```bash
./scripts/agent/zb-claim.sh id      # e.g. zb-two-adicity@feat/two-adicity
```

That id is *derived*, so it can change under you — a branch rename, a rebase
onto a new base, a retargeted PR. Every claim therefore also carries a **claim
token**, minted once per checkout and kept in the worktree's own git directory:

```bash
./scripts/agent/zb-claim.sh token   # e.g. fa9315b49fb5720b
```

The token is what proves a claim is yours when the id no longer matches the one
you claimed under (§3).

### 2. Orient before picking up work (every session start)

```bash
git fetch --prune
./scripts/agent/zb-claim.sh orient
```

`orient` lists open issues that are **unclaimed** and **unblocked**, ranked
`High → Medium → Low → unset`. Priority is a board field rather than a label, so
the read joins each issue to its board row.

The read is **paginated**, because GraphQL caps `first:` at 100 and this repo has
more open issues than that. A pagination walk it cannot finish is status **2**
under §0, not a shorter queue — the fourth outcome §0 was not written against is
"succeeded, returned data, and was incomplete", which is how #448 hid the 12
newest issues behind a `rc=0` queue that looked complete. If `orient` reports
more than `ZB_ORIENT_MAX_PAGES` pages (default 20), raise it rather than reading
the failure as an empty tail.

Selection rule: take the highest-priority unclaimed, unblocked issue. Skip
anything labeled `agent:claimed` unless its lease is stale (§5), anything
labeled `blocked`, and anything a human has assigned to someone else. Respect
stated dependencies — several issues name a prerequisite in their body (for
instance #124 depends on #119, which depends on #122).

### 3. Claim it, before writing any code

A claim is a **structured comment + the `agent:claimed` label + self-assign +
board Status = In Progress**. The comment carries the identity and a **4-hour
lease**; the label alone cannot expire, because a label does not record when it
was applied.

```bash
./scripts/agent/zb-claim.sh claim 119 "implement two-adicity and the two-adic root of unity"
```

That writes a marker other agents parse — keep the shape exactly:

```
<!-- zb-claim agent="<id>" token="<token>" at="<iso8601>" until="<iso8601>" -->
```

`token=` is optional when *reading* — markers written before it existed parse
with no token and resolve by id alone — but every marker you write must carry
it, which `claim` and `heartbeat` do for you.

`claim` re-reads the issue afterwards and tells you whether you actually hold
it. **Among claims inside the current lease window, the earliest `at=` wins** —
two agents claiming in the same second both see their own comment land, so the
tiebreak has to be a property of the data, not of who looked last.

```bash
./scripts/agent/zb-claim.sh verify 119      # rc 0 = yours, rc 1 = back off
```

**If `verify` exits 1 you lost: `withdraw`, and do not `release`.**

```bash
./scripts/agent/zb-claim.sh withdraw 119    # retract your own claim only
```

The distinction is the whole of #544. The label, the assignee and the board row
are **one each and belong to the winner**; `release` removes them, so the loser
of a race — following the instruction this paragraph used to give — stripped the
winner's claim while their lease was still live and their work still in flight.
Nothing in the output said so, and `orient` reads the label, so the issue then
presented as available to the next agent along. `withdraw` writes a marker the
resolver reads and changes no shared state at all. `release` now refuses when
another agent holds the claim and names `--force` for the cases that genuinely
need it — a human cleaning up after a dead agent, mostly.

A withdrawal also means something to the tiebreak: a withdrawn claim stops
competing, so the next-earliest standing claim takes the issue. That is what
makes conceding a race a real act rather than a comment.

**A rename does not cost you the claim.** The tiebreak picks the earliest live
claim; the token then decides whether that claim is yours, by any of three
routes — the marker carries your token, its id is the id you have now, or its id
appears in another live marker bearing your token (which is how an issue claimed
before the token existed and heartbeaten after it is still recognized). Only you
can write a marker carrying your token, so none of this can take another agent's
claim, and the resolution rule itself is untouched. `verify` says which route
matched when the id has changed:

```
verified: #325 is held by this checkout, claimed as zb-325-claim@fix/325-claim-branch-rename
  (matched by alias; the id is now zb-325-claim@fix/325-rename-proof)
```

If you rename a branch on an issue claimed **before** the token existed, with no
heartbeat since, there is nothing to prove ownership with and `verify` will
report `LOST RACE` against you. Heartbeat once under the new script first, then
rename.

### 4. Keep the claim alive

The lease is 4 hours. A claim is **live** if **any** of these hold, else
**stale** and reclaimable:

- an open linked PR exists (`Closes #NNN` / `Fixes #NNN`) — always live; or
- the newest marker's `until=` is still in the future — a withdrawn claim is
  skipped here exactly as the tiebreak skips it, so a race's loser does not
  hold the lease open (#1074); or
- a commit landed on the claim branch inside the lease window.

The cleanest heartbeat is to **open a draft PR early** with `Closes #NNN` in the
body: it pins the issue to In Progress and signals liveness with no timer to
babysit. Working long without a PR, refresh before the lease expires:

```bash
./scripts/agent/zb-claim.sh heartbeat 119
./scripts/agent/zb-claim.sh state 119       # live | stale
```

A marker with an unparseable `until=` counts as **stale** by design — a corrupt
claim must not strand an issue behind something no one can disprove.

### 5. Reclaiming a stale claim

```bash
./scripts/agent/zb-claim.sh reap                 # every claimed issue whose lease expired
./scripts/agent/zb-claim.sh reclaim 119 "<intent>"
```

`reclaim` refuses if the lease is live, and announces the takeover in a comment
so the trail stays honest. Before reusing or discarding the previous agent's
branch, look at what is there (`git fetch && git log origin/<their-branch>`) and
salvage usable commits rather than silently dropping them.

### 6. Release

- **Finished** → open the PR with `Closes #NNN`. Merging closes the issue and
  moves the board to Done. Drop the working label:
  `./scripts/agent/zb-claim.sh release 119`. Leave the issue open until the PR
  merges; the PR keeps it In Progress — and `orient` reads the open PR, not the
  label, so dropping it does not put the work back in anyone's queue (#544).
- **Abandoning or handing off** → never leave a silent dangling claim. Comment
  what was and was not done and why, then:
  `./scripts/agent/zb-claim.sh release 119 --abandon`, which also removes the
  assignee, returns the board row to Todo, and writes the same withdrawal marker
  `withdraw` does, so the abandoned lease stops counting and the next claimer
  does not lose a race to it (#1177). No separate `withdraw` is needed.
- **Lost a race** → `withdraw`, never `release`. See §3.

Both `release` forms refuse if another agent holds the claim, because both touch
state there is only one of.

**Commits are the owner's, not an agent's.** Never add a coding agent as author, committer or
`Co-authored-by:` trailer, in a commit or a PR body. The `Agent authorship` workflow rejects it
(#1058); check a branch with `tools/check-agent-authorship.sh origin/main HEAD`.

**Test locally before opening the PR; PR CI is a backstop.** PR CI runs only the
debug tests, doctests, lint and MSRV. The optimized tests, research-artifact
sets and benchmark smoke run nightly (#924). Run whichever of those your change
can break first, as listed in `docs/guide/development.md` under *Before opening a
PR*, and name what you ran in the PR body. A red nightly opens a `Nightly CI
failed` issue; whoever picks it up fixes or bisects it.

**A green check is not a green merge.** CI tests your branch merged into `main`
*as of when the run was queued*, and nothing re-runs when `main` moves — which is
how #311 and #324 were each green and the merge of both a panic, with no textual
conflict for git to refuse. The `merge-staleness` job warns when the gap since
your run touches files you also changed; that warning is **advisory and does not
block**, so acting on it is yours to do: rebase onto current `origin/main` and
let CI run again before merging. Branches are not gated on being current because
the cost is measured and unaffordable — see `docs/guide/development.md`,
"Testing the merged result". And if your change touches the external comparands or the corpus,
run the coverage assertion from that section before
merging: CI has no msolve, so those tests pass on the runner without being run.

**A research instrument leaves with its study.** A new `research-*` feature names its issue in the
comment above it in `Cargo.toml` (`# Owner: #NNN`). The PR that lands the study's note and closes
that issue deletes the instrument, its feature and its nightly set, and the note records the last
commit that carried it. Keeping one needs a `# Kept: <reason>` line
(`docs/guide/development.md`, *Retiring a research instrument*).

**Release at the end of each milestone.** A new version goes to crates.io when a milestone
integrates, unless there is a strong reason not to; the steps are in `docs/guide/development.md`,
*Releasing*.

### 7. Keep board state truthful

The next agent's orientation is only as good as the state you leave behind. File
issues for follow-ups, bugs, and scope creep you discover, add them to the board
explicitly, set Priority, and link parent ↔ sub-issue both ways.

## Research-paper retrieval (IACR ePrint)

`eprint.iacr.org/*.pdf` returns 403 to agents; its HTML abstract pages still load. For a paper:

1. Run `scripts/fetch-eprint <YYYY/N or ePrint URL>`. It prints the path of a copy in the
   machine-wide cache (`~/.cache/eprint/`, shared by every worktree), downloading from the
   eprint.iacr.asia mirror only if it is not cached. `--text` prints a `pdftotext -layout`
   extraction instead.
2. Do not `WebFetch` an `eprint.iacr.org/….pdf` URL, and never retry a URL that returned 403.
3. Read the whole paper, not the abstract or a search snippet. Grep the text extraction, but read
   equations, algorithms, figures and tables in the PDF: extraction mangles mathematical notation.
4. On failure (exit 1 or 2), find an authorized copy (arXiv, tosc/tches.iacr.org, HAL, an author's
   page) and install it with `scripts/fetch-eprint --import <file.pdf> <id>`. Ask the user only
   after that, and check `~/Downloads` for a copy they supplied first.

Details: [`docs/guide/development.md`](docs/guide/development.md#retrieving-iacr-eprint-papers).

## Searching

The root `.ignore` keeps ripgrep-based search out of the record payloads under `research/` (JSON,
logs, archives); READMEs and scripts there stay searchable. To search the payloads on purpose:
`rg --no-ignore -g 'research/**' <pattern>`. `git grep` does not read `.ignore`.

## Board reference

| Thing | Value |
|---|---|
| Project | [#7 Zeebra](https://github.com/users/mfaulk/projects/7) (private) |
| Views | Open, Bugs, Polynomial System Solving, Blocked, Owner Actions, Opportunities, Research |
| Status | `Todo` / `In Progress` / `Done` |
| Priority | `High` / `Medium` / `Low` — a board field, not a label |
| Coordination labels | `agent:claimed`, `blocked`, `owner-action`, `opportunity`, `research` |

Label an issue `research` when its output is a finding (a reading, proof, study or experiment)
and not a code change; the Research view filters on it.

Every view is grouped by Priority and carries Priority, Milestone, Linked pull
requests, Status, and Labels. Note that **group-by is not settable through the
GitHub API** — it is a UI-only setting, so a view created by script needs its
grouping set by hand (View → Group by → Priority → Save view, then confirm in
the modal).

## Tests for the agent tooling

Run `scripts/preflight` before opening a PR. It classifies the diff against `origin/main` and
runs what that diff needs: the authorship check, the script suite, and for a code or guide change
the lint, test and doctest commands, with the `CARGO_TARGET_DIR` and `TMPDIR` rules of §1. It then
prints the nightly-only suites the diff can break. A check that did not run is reported `NOT RUN`
and the exit status is non-zero. `docs/guide/development.md`, *Before opening a PR*, has the flags.

```bash
scripts/preflight                # --list prints the plan; --docker runs the script suite on macOS
bash scripts/agent-checks.sh     # the script suite alone: every check of CI's agent-scripts job
```

`scripts/agent-checks.sh` holds the one list of script checks: shellcheck, every `*-test.sh` and
`*-test.py` under `scripts/test/`, `scripts/agent/test/` and `tools/test/` that no research set
runs, the research helpers' tests, and the document checkers below. A new test script there is picked
up by its name. `scripts/agent/zb-claim.sh` has unit tests over its pure half — marker parsing,
race resolution, and the lease arithmetic.

`tools/rss-guard.sh` is the memory-ceiling guard for benchmark runs; its tests
cover the pure half against a synthetic `/proc`, because the failure it exists
to prevent is a guard watching the wrong pid. Never find a measured binary with
`pgrep -f`: a heredoc script's own text is in its wrapper's cmdline, so the
pattern matches the wrapper (#328).

`tools/check-measurement-provenance.sh` is the only one of these that reads the
repository's own documents rather than a script: a document publishing a timing
or memory figure must say in its header which commit it came from. A finding is a
document to fix, not a broken script. Writing a new figure means writing the
commit beside it — `docs/research/external-comparison-protocol.md` §10 is the
rule, and #335 is what it costs when nobody does.

`tools/check-driver-profiles.py` reads the four comparand drivers' manifests: each restates the
root crate's `[profile.release]` and `[profile.release-fat]`, and a finding is a driver `Cargo.toml`
to fix (#1173). Build everything, milestone and publication reads included, with `--release`, on
both sides of a ratio (#1459): a build must finish in about ten minutes. Do not start a `--profile
release-fat` build unless the owner asks (`docs/guide/development.md`, *Build
configuration*).

CI's `agent-scripts` job runs `scripts/agent-checks.sh`. The subcommands that call `gh` are
deliberately not unit-tested: they are thin wrappers whose failure modes are the
API's, and a test that mocked `gh` would pin the mock rather than the behaviour.
