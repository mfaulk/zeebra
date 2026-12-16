# Moving measurement records to a separate repository: inventory and design (#1301)

**Verdict:** pending — migration awaits an owner decision

**Measured at:** `1938a0a6`, 2026-12-02: file counts, sizes and readers. Apple M4 Pro laptop, macOS.
**Checkout comparison:** `27bc19ab`, 2026-12-14, §7.
**Script:** [`tools/records-inventory.py`](../../tools/records-inventory.py). Re-run it at migration time.

Nothing has moved. No repository exists yet, and every step in §6 waits for the owner (§8).

## 1. Result

Measured. Sizes are blob sizes at HEAD (`git ls-tree -l`), in MB of 10^6 bytes. Most blobs are
already gzipped.

| | Files | MB |
|---|--:|--:|
| Tree at HEAD | 10,645 | 1,459.8 |
| `research/` | 9,521 | 1,438.5 |
| Raw output that would move | 8,068 | 1,396.1 |
| Raw output that would stay as a fixture | 205 | 26.7 |
| Scripts, notes, tables and summaries that stay | 1,248 | 15.8 |

- **#1301 understates the size.** It says about 630 MB of content. The blobs are 1,438 MB, close to
  its 1.4 GB on-disk figure.
- **Nineteen directories are enough.** The 14 largest hold 2,234 of the files that would move and
  1,373.8 MB. Five journal directories (`m33-final`, `m33-wide-experiments`, `m33-baseline`,
  `m33-grobx-attribution`, `m34-qualification`) hold another 5,423 files in 5.0 MB. Moving only these
  takes 7,657 files and 1,378.8 MB. The other 109 directories hold 411 files and 17.3 MB.
- **The largest directory has almost no readers.** CI opens one raw file of `wide-corpus`
  (576 MB), and that is the input catalog `cases.json`.

### Before and after, for one worktree checkout

| | Files | MB | |
|---|--:|--:|---|
| Today | 10,645 | 1,459.8 | measured |
| After moving the 19 directories | 2,988 + 19 manifests | about 82 | estimated |
| After moving all 128 | 2,577 + 128 manifests | about 65 | estimated |

The estimates subtract blob sizes and add a manifest of 1.3 MB in total. **The pack does not
shrink**, because old records stay in history. Local packs here are 1.29 GiB; #1301 saw 4.1 GiB on
the bench host. Only shallow or blobless clones get smaller. Run `git ls-tree` and `du` on a fresh
worktree after the move for the acceptance figure. Section 7 measures the
interim sparse option without relocating any data.

## 2. How readers were found

Two methods, because each misses what the other finds:

1. **Scan** (`table`, `readers`). Every tracked `research/<dir>` in text, including paths split over
   strings (`ROOT / "research" / "x"`). Comment lines are separated out. A help string still counts.
2. **Trace** (`trace LOG -- CMD`). A Python audit hook logs each file opened, directory listed and
   subprocess argument under `research/`. It was run on every Python step of `tools/ci-research.sh`,
   `rust.yml` and `grobx-driver.yml`, so globs, joins and cross-module loads are seen.

The current hook guards against tracing its own log writes separately in each thread.
It counts a nontruncating read/write open as both a possible input and an output.
A truncating update such as `w+` counts only as an output. These are open events,
so a read entry does not prove that the program consumed bytes. Regenerate old logs
before using them to choose fixtures, especially for threaded readers.

For Rust, the scan was checked by reading every `include_str!`, `include_bytes!`,
`CARGO_MANIFEST_DIR`, `fs::read*`, `File::open` and `env::var` in `src`, `tests`, `examples`,
`benches`, `bindings` and `build.rs`. No environment variable names a record path.

Not covered:

- Rust and shell processes were not traced. Repeat under `strace -f -e openat` on the bench host.
- `bench-job-test.sh` fails on macOS with and without the trace. Its trace holds no read.
- `comparand-scaling-test.py` has six errors on macOS (`os.sched_getaffinity`), so its trace is partial.
- `seed-agreement`'s `agreement.py run` needs a release binary and was not run. Its unit test was.
- Campaign scripts outside CI were scanned, not run.

## 3. Readers that were easy to miss

| Reader | What it opens | Consequence |
|---|---|---|
| `tools/test/bench-contamination-test.py:242` | globs `research/*/journals/*/journal.jsonl.gz`: 5.1 MB in four directories | names no directory. It runs on PRs and fails below 100 attempts. Keep these as fixtures |
| `rust.yml:506`, `research/giac/summary.py` | `giac/cohort.json.gz`, 39.6 MB | the one large record a PR check needs (decision 5) |
| `tests/hilbert_count_acceptance.rs:1233` and 10 examples | `include_str!` of `wide-corpus/cases.json` | compile-time input inside the directory that most needs to move. Must stay |
| `examples/batch_policy_census.rs:48`, `examples/midrun_interreduction_census.rs:45`, `bindings/julia/test/oscar_checks.jl:14` | `m34-public-corpus/catalog.json` | must stay |
| `examples/reuse_census.rs:768` | `m34-structural-corpus/catalog.json`, 2.4 MB | must stay |
| `tests/committed_records.rs:21`, `examples/competitive.rs:29`, `examples/competitive_sweep.rs:534` | `competitive/results/history.json`, 7.9 MB | `bench-job scoreboard --append` writes it, so it is live data. Stays |
| `competitive/results/grobx-683.json.gz`, 14.9 MB | opened by 12 nightly steps, none of them for the competitive board | a directory is not a unit of use. A step must name every directory it needs |
| `m28-current-baseline/summarize.py --check` | 358 MB of its own, plus `comparand-scaling`, `competitive`, `concurrent-pivots` | the largest nightly download |
| `git diff --exit-code -- research/…/summary.json` (`ci-research.sh`) | nothing is opened by name | **passes silently on an untracked file**. No regenerated output may move |

`tests/boolean_readiness.rs` reads nothing under `research/`. #1301 lists it, but its only mentions
are of `docs/research/boolean-solving.md`. No test inside `src/` reads `research/` either.

The published package excludes `/research`, so the `include_str!` readers above cannot compile from
the crates.io source. That is true today and the move does not change it. (Read from `Cargo.toml`,
not built.)

## 4. Design

### Layout

- The records repository mirrors the tree: `research/<dir>/<path>`. Its `main` is append-only, with
  no force-push, deletion or rewrite.
- A record keeps its path. `fetch` writes it back where it was, so **no reader changes**.
- This repository keeps scripts, `.md` files, summaries, patches, small JSON and fixtures.

Disposition is per file, and the script applies it:

| File | Disposition |
|---|---|
| `.gz .jsonl .log .stdout .stderr .time .usage .line`, or a `.json .csv .tsv .txt` over 256 KiB not named `summary*` | raw |
| Raw, and Rust or Julia code names it | fixture: stays tracked |
| Raw, opened by a CI step, and the directory's opened raw files total at most 4 MiB | fixture: stays tracked |
| Any other raw file | move |
| Everything else | stay |

### Manifest

One file per directory, `research/<dir>/records.tsv`, so two agents never edit the same one:

```text
# zeebra-records v1
# commit <40-hex commit of the records repository>
<sha256>	<bytes>	<path relative to this directory>
```

- Sorted by path. LF line endings, tab separators, no spaces in paths.
- One commit per file is enough: the repository is append-only, so a newer commit contains the older
  files. A changed digest for an existing path is an error, since a record is never edited.
- Digest and size describe the stored bytes, still gzipped.
- Estimated total: 1.3 MB for all 128 directories, from path lengths.

### Offline manifest preview

The inventory's `preview` command checks a local Git snapshot against the proposed move list.
The inventory reads both reader text and record identities from the same source `HEAD`.
Sparse checkout is fine if the Git objects are available locally. Staged and unstaged edits
are ignored. Missing blobs stop the scan before it prints a manifest. The separate `trace`
command runs against working files, so collect any `--trace LOG` inputs in a complete,
clean checkout of the same commit. For a rehearsal, use this repository as the mirror and
pin its current commit.

```sh
pin=$(git rev-parse HEAD)
python3 tools/records-inventory.py preview . "$pin"
python3 tools/records-inventory.py preview . "$pin" --directory wide-corpus
```

For a separate mirror, replace `.` with its local repository root and supply its full commit
ID. The first form prints totals. The second verifies just one directory and prints the proposed
TSV to stdout. Both require the same Git blob ID at each selected path in the mirror. The
preview streams the stored bytes through SHA-256 once per distinct blob. Missing, changed or
nonregular mirror entries, whitespace in paths and empty selections fail before any output.
Extra mirror records are allowed because the proposed repository is append-only.

**Rehearsal at `fabb5e90`.** Without CI traces, the inventory selected 8,558 records
(8,413 distinct blobs) across 280 directories. Their manifests total 1,372,542 bytes.
The pilot in a temporary bare mirror containing only the `research/wide-corpus` subtree
produced a 46,781-byte manifest. All 273 paths, sizes and SHA-256 digests matched
independent reads of the 575,144,019 checked-out bytes.

These counts describe the format's size. Re-run with the CI traces from §2 before choosing
fixtures. A preview neither proves the commit is on a published branch nor checks append-only
history. Keep rehearsal manifests out of the tree.

### Commands (`tools/records`, to be written)

| Command | Does | Exit |
|---|---|---|
| `add <dir>` | hash raw files, commit and push them to the records repository, then write the manifest | 0, 2 |
| `fetch <dir>…` | place missing files and verify digests. Offline if all are present | 0, 2 |
| `check` | no network: manifests parse, no path is both tracked and listed, no new raw file is tracked outside the fixtures | 0, 1, 2 |
| `verify [<dir>…]` | the commit is on the records `main` and every digest matches | 0, 1, 2 |

- `fetch` uses one blobless clone per machine: `ZB_RECORDS_DIR`, defaulting to
  `/buildcache/zeebra-records` if `/buildcache` exists, else `~/.cache/zeebra-records`.
- A failed fetch is 2 and never an empty directory. A missing record must not look like no records.
- `.gitignore` gets the raw extensions under `research/`. The few large `.json` and `.csv` records
  get a line each. A new fixture needs `git add -f`, which makes it a deliberate act.

### Each reader afterwards

| Reader | Afterwards |
|---|---|
| Rust tests, examples and Julia checks | unchanged: their inputs are fixtures |
| PR checks (`agent-scripts`) | unchanged and offline: 140 fixtures. The `giac` table needs 39.6 MB (decision 5) |
| Nightly `default` | `tools/records fetch` first: 85 files, 459 MB if fetched per file, from 8 directories |
| Nightly `comparand-replay` | `fetch comparand-scaling`: 1,725 files, 160 MB |
| Other nightly sets | unchanged: fixtures only |
| `git diff --exit-code` steps | unchanged: every compared output stays tracked |
| `tools/ci-scope.sh` | unchanged: `research/comparand-scaling/records.tsv` matches its existing pattern |
| Campaign and analysis scripts run by hand | `fetch <dir>` first. The error on a missing file should say so |
| Markdown links | 95 links in 47 documents point at files that would move. Rewrite each as a permalink at the records commit, in the PR that moves the file |
| `git show` and `git archive` of an old commit | unchanged while history is kept |

The nightly sizes are measured with the trace. Transfer time was not measured.
A [later replay with per-job traces](1301-traced-records.md) compares fixture limits
and shows why the default job only needs one archive from `comparand-scaling`.

## 5. The provenance rule with two repositories

`external-comparison-protocol.md` §10 gains one subsection. The existing declarations do not change:

> A figure names the commit of **this** repository its binary was built from (**Measured at:**). Its
> record is named by path, and the path resolves at the document's own commit: either the file is
> tracked, or `research/<dir>/records.tsv` gives its digest, size and records commit. A records
> commit is never a measurement commit, and does not satisfy **Measured at:**.

- `tools/check-measurement-provenance.sh` keeps both current rules. It gains a third: a relative link
  into `research/` must be tracked or listed in a manifest.
- `tools/records check` runs on every PR. `tools/records verify` runs nightly.
- **Order for a new record:** push the record, then open the PR with its manifest. An abandoned PR
  leaves an unused record, which is harmless. The reverse order leaves a digest nobody can resolve.
- The agent-authorship rule applies in the records repository too.

## 6. Migration order

Each step is its own PR and leaves the tree working. Nothing is lost at any step, since every moved
blob stays in this repository's history and under the tag from step 1.

| # | Step | Check before going on | Rollback |
|--:|---|---|---|
| 0 | Owner answers §8 | | |
| 1 | Re-run the inventory. Tag `records/pre-move`. Create the records repository and copy the files in | every digest equals the tagged blob's | delete the new repository and the tag |
| 2 | Land `tools/records`, its tests and the manifests. Delete nothing | `verify` is clean, and manifests match the tracked files | revert the PR |
| 3 | Add `fetch` before the nightly readers. It does nothing while files are tracked | manual `workflow_dispatch` run is green | revert the PR |
| 4 | Pilot: untrack the raw files of `wide-corpus` (273 files, 575 MB). Add its `.gitignore` lines and turn on `check` | PR CI and a dispatched nightly are green, and a fresh worktree is measured | revert the PR |
| 5 | Update `CLAUDE.md`, `benchmarking.md`, `development.md`, §10 and the provenance check. New records go to the new repository from here | one real campaign uses `add` | revert the PR. Records already added stay there and are copied back |
| 6 | Move the other 13 large directories, one or two per PR. `m28-current-baseline` and `comparand-scaling` each get a dispatched nightly | as step 4 | revert that PR |
| 7 | Move the five journal directories, keeping their fixtures | `bench-contamination-test.py` still replays over 100 attempts | revert the PR |
| 8 | Optional: the remaining 109 directories | as step 4 | revert the PR |

`check` in step 4 must accept directories that have not moved yet, through a list that shrinks to
nothing by the last step. Do steps 4, 6 and 7 in a quiet window: a branch that edits a moved file conflicts.
Worktrees get the benefit when they next check out `main`.

## 7. Cheaper alternative

**Measured at:** `27bc19ab923df8ad7280b267f18a8dfaf556ef88`, 2026-12-14 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, Git 2.50.1, Python 3.14.2. This later
checkout experiment leaves the original inventory and estimates in §1 intact.

Omitting gzip archives in five directories saved **81.1% of allocated
checkout space**. That layout breaks two record replays. A narrower
exclusion saved **40.9%** while keeping their inputs. Neither experiment
changed a default, moved records or changed the source repository's Git
configuration.

| Fresh worktree | Tracked files present | File bytes | Allocated KiB | Archives omitted |
|---|---:|---:|---:|---:|
| Full | 12,450 | 1,478,258,381 | 1,478,444 | 0 |
| Two directories | 12,168 | 859,003,983 | 873,072 | 282 |
| Five directories | 10,393 | 256,973,076 | 279,896 | 2,057 |

The two-directory experiment excludes only `*.gz` below `research/wide-corpus`
and `research/m30-signature`. The five-directory experiment also excludes
them below `research/m28-current-baseline`, `research/comparand-scaling` and
`research/competitive`. Both retain scripts, logs, `wide-corpus/cases.json`
and `competitive/results/history.json`. The five-directory layout saves 1,221 MB of file bytes. The original
1,225 MB estimate included other raw output as well.

File bytes sum the sizes of present tracked paths. Allocated space comes
from `du -sk` before building, including directory overhead and the worktree's
`.git` pointer. The common object database, indexes outside the checkout
and build outputs are excluded. These savings apply per working directory.
Sparse checkout alone does not reduce fetch traffic or pack size.

### Reader checks

In the five-directory checkout the following command passed 20 tests with
two ignored. The batch policy example compiled with its embedded catalog.

```sh
cargo test --locked --test committed_records --test hilbert_count_acceptance \
  --example batch_policy_census --example wide_corpus
```

The two commands below failed there on missing `references-v1.json.gz` and
`provenance/frozen-source.json.gz`, respectively. Both passed in the two-directory
checkout. The comparand replay verified 1,416 attempts and board equality,
and M28 matched its retained summary.
Running `git sparse-checkout disable` in the clean five-directory worktree restored
the full allocated size with a clean diff. Replays that read other omitted
files need those files restored too. These checks cover only the named
readers.

```sh
python3 -B tools/external/comparand-scaling.py --replay research/comparand-scaling
python3 -B research/m28-current-baseline/summarize.py --check
```

### Reproduce the size comparison

Run from a checkout containing the measured commit. The temporary clone
borrows local objects. Only its new worktrees get sparse patterns. The
script checks each expected omission and reads the size of every retained
file. It prints the layout, file count, file bytes and allocated KiB.

```sh
python3 - <<'PY'
from pathlib import Path
import os
import subprocess
import tempfile

def git(root, *args, patterns=None):
    return subprocess.check_output(['git', '-C', root, *args], input=patterns)

base = git('.', 'rev-parse', '27bc19ab^{commit}').decode().strip()
two = ['wide-corpus', 'm30-signature']
five = two + ['m28-current-baseline', 'comparand-scaling', 'competitive']
with tempfile.TemporaryDirectory() as tmp:
    repo = Path(tmp) / 'repo'
    git('.', 'clone', '-q', '--shared', '--no-checkout', '.', repo)
    for name, groups in [('full', []), ('middle', two), ('lean', five)]:
        root = repo / name
        git(repo, 'worktree', 'add', '-q', '--detach', '--no-checkout', root, base)
        if groups:
            rules = '/*\n' + ''.join(f'!/research/{d}/**/*.gz\n' for d in groups)
            git(root, 'sparse-checkout', 'set', '--no-cone', '--stdin',
                patterns=rules.encode())
        git(root, 'checkout', '-q', '--detach', base)
        assert not git(root, 'status', '--porcelain')
        sizes = {}
        for raw in git(root, 'ls-files', '-z').split(b'\0')[:-1]:
            path = os.fsdecode(raw)
            omitted = any(path.startswith(f'research/{d}/') for d in groups)
            if omitted and path.endswith('.gz'):
                assert not os.path.lexists(root / path), path
            else:
                sizes[path] = (root / path).lstat().st_size
        kib = subprocess.check_output(['du', '-sk', root]).split()[0]
        print(name, len(sizes), sum(sizes.values()), int(kib))
PY
```

## 8. Decisions for the owner

1. **Go ahead at all**, or use §7 only?
2. **Scope:** the 19 directories (recommended) or all 128?
3. **Name, visibility and licence** of the records repository. This repository is public, so public
   keeps every cited record readable and lets CI fetch without a token.
4. **Storage:** plain git (recommended) or LFS or release assets. Four files are 69 to 96 MB, under
   GitHub's 100 MiB limit and over its 50 MiB warning. Distinct blobs to move total 1,345 MB.
5. **`giac` PR check:** move its table rebuild to nightly (recommended), fetch 39.6 MB on every PR,
   or keep the file tracked.
6. **Nightly replays of closed studies:** keep fetching 459 MB and 160 MB, or retire some, such as
   the M28 check (358 MB)?
7. **History:** leave it (recommended, and the default in #1301) or rewrite it? A rewrite breaks
   cited hashes and the `measured/*` tags, and the rollbacks in §6 depend on the history.
8. **Who pushes to the records `main`:** agents directly with force-push blocked (recommended), or
   through PRs?
9. **Fixture limit:** 4 MiB per directory keeps every PR check except `giac` offline. A lower limit
   moves more and makes PR checks need the network.
10. **Worktree pruning and a sparse-checkout default:** separate go-ahead. §7 measures isolated checkouts only.

## Appendix: every directory

Generated by `tools/records-inventory.py table`, with the traces of §2.

- **Raw:** raw files by extension. **Disposition:** what the directory's files do, with the MB that move.
- **CI opens:** raw files that a traced CI step opened.
- **Rust, CI, Scripts:** the first reference from outside the directory, and how many more. `Rust`
  includes the Julia and Python bindings. `tools/records-inventory.py readers` prints all of them.
- **Docs:** Markdown lines that name the directory, from outside it.
- A directory's own scripts read its own records and are not listed.

| Directory | Files | MB | Raw | Disposition (MB moved) | CI opens | Rust | CI | Scripts | Docs |
|---|--:|--:|---|---|--:|---|---|---|--:|
| wide-corpus | 281 | 576.09 | 271 gz 2 log 1 json | move+fixture+stay (575.14) | 1 | `examples/batch_policy_census.rs:49` +11 |  | `tools/corpus_lineage.py:308` +25 | 31 |
| m28-current-baseline | 25 | 358.26 | 9 gz 4 log 1 stderr 1 stdout 1 usage | move+stay (357.90) | 14 |  | `tools/ci-research.sh:42` | `tools/external/whole-route-study.py:363` +4 | 16 |
| comparand-scaling | 1743 | 164.41 | 1725 gz 2 log | move+stay (164.27) | 1725 |  | `tools/ci-research.sh:115` | `tools/ci-scope.sh:14` +4 | 9 |
| competitive | 58 | 92.77 | 41 gz 3 json 2 log | move+fixture+stay (83.78) | 9 | `examples/competitive.rs:24` +2 |  | `tools/bench-job:1368` +26 | 63 |
| m30-signature | 19 | 44.23 | 11 gz 1 log | move+stay (44.12) |  |  |  | `tools/external/grobx-signature-study.py:19` +1 | 7 |
| giac | 12 | 39.65 | 1 log 1 gz | move+stay (39.56) | 1 |  | `.github/workflows/rust.yml:505` +2 |  | 5 |
| row-merge | 16 | 38.14 | 15 gz | move+stay (38.13) |  |  |  |  | 11 |
| concurrent-calibration | 184 | 28.83 | 86 gz 14 log | move+fixture+stay (25.80) | 36 |  | `.github/workflows/rust.yml:438` | `research/1180-aa-width/analyze.py:243` +1 | 19 |
| grobx-randomization | 10 | 11.17 | 3 gz 1 log | move+stay (11.09) | 1 |  | `tools/ci-research.sh:71` +2 |  | 8 |
| elimination-kernels | 16 | 10.63 | 8 gz 1 log | move+stay (10.59) | 9 |  | `tools/ci-research.sh:108` +4 | `.gitattributes:1` +2 | 8 |
| worker-pool | 10 | 8.11 | 3 gz 2 log | move+stay (7.72) | 4 |  | `tools/ci-research.sh:77` +2 | `research/residual-backward/model.py:120` +1 | 11 |
| concurrent-pivots | 29 | 5.97 | 17 gz 1 log | move+stay (5.76) | 14 |  | `tools/ci-research.sh:49` +6 | `tools/external/selective-backward-study.py:148` +4 | 12 |
| selective-backward | 41 | 5.70 | 31 gz 2 log | move+stay (5.53) | 33 |  | `tools/ci-research.sh:90` +5 | `tools/test/selective-backward-combined-summary-test.py:18` +14 | 6 |
| multirow-reuse | 15 | 4.46 | 11 gz | move+stay (4.42) |  |  |  |  | 5 |
| m33-final | 2155 | 4.40 | 2119 gz 2 jsonl | move+fixture+stay (1.16) | 16 |  | `.github/workflows/rust.yml:451` +1 | `tools/corpus_lineage.py:312` | 11 |
| m33-wide-experiments | 1611 | 3.37 | 1575 gz | move+fixture+stay (1.25) | 14 |  | `.github/workflows/rust.yml:495` +1 |  | 3 |
| m33-baseline | 1471 | 3.29 | 1436 gz 4 jsonl | move+fixture+stay (1.20) | 4 |  | `.github/workflows/rust.yml:446` | `tools/corpus_lineage.py:309` +38 | 31 |
| m34-gate-h | 18 | 3.14 | 2 jsonl | move+stay (2.98) |  |  |  | `research/1134-refusal-fallback/candidates.py:36` +7 | 19 |
| candidate-adoption | 24 | 2.63 | 13 gz 5 log | fixture+stay | 18 |  | `tools/ci-research.sh:86` | `tools/test/candidate-adoption-summary-test.py:9` +3 | 6 |
| m34-structural-corpus | 3 | 2.43 | 1 json | fixture+stay | 1 | `examples/reuse_census.rs:768` |  | `tools/m34_structural_corpus.py:26` +8 | 8 |
| symbolic-live | 19 | 2.17 | 11 gz 4 log | move+fixture+stay (0.05) | 10 |  | `tools/ci-research.sh:44` |  | 8 |
| 1141-worker-crossover | 11 | 1.33 | 3 gz | move+stay (1.28) |  |  |  |  | 4 |
| m34-qualification | 144 | 1.23 | 128 gz 3 jsonl | move+stay (1.19) |  |  | `.github/workflows/rust.yml:460` |  | 9 |
| m32-final | 17 | 1.08 | 6 gz 2 log 1 jsonl | move+stay (0.89) |  |  |  | `research/m32-962-ab/run.sh:11` +3 | 11 |
| m30-symbolic | 21 | 1.05 | 12 gz 1 jsonl | move+stay (0.97) |  |  | `.github/workflows/rust.yml:500` | `scripts/test/pre-push-test.sh:24` | 11 |
| m34-public-corpus | 6 | 1.03 | 1 json | fixture+stay | 1 | `bindings/julia/test/oscar_checks.jl:14` +2 |  | `tools/campaign_manifest.py:64` +21 | 15 |
| m32-baseline | 18 | 1.01 | 6 gz 2 log | move+fixture+stay (0.17) | 6 |  | `tools/ci-research.sh:102` +3 | `research/m32-final/summarize.py:390` +5 | 14 |
| 1165-m5gb-paper-reference | 8 | 0.80 | 5 jsonl | move+stay (0.69) |  |  |  | `tools/external/m5gb-paper/cohort.py:5` +1 | 5 |
| 1171-release-profile | 22 | 0.73 | 7 jsonl 2 gz | move+stay (0.47) |  |  |  |  | 5 |
| m31-final | 16 | 0.72 | 4 gz 2 log 1 jsonl | move+fixture+stay (0.11) | 4 |  | `tools/ci-research.sh:100` +3 | `tools/test/bench-stats-test.py:57` +6 | 22 |
| 1136-hairer2-attribution | 10 | 0.66 | 2 gz 1 json | move+stay (0.52) |  |  |  |  | 8 |
| m32-qualification | 14 | 0.59 | 6 gz 2 log | move+fixture+stay (0.43) | 1 |  |  | `tools/test/bench-stats-test.py:37` +1 | 6 |
| 1407-column-scan | 13 | 0.57 | 5 gz | move+stay (0.47) |  |  |  |  | 4 |
| public-corpus | 4 | 0.57 | 1 gz | fixture+stay | 1 |  |  | `tools/corpus_lineage.py:308` +3 | 6 |
| 978-worker-crossover | 7 | 0.56 | 2 gz | move+stay (0.55) |  |  |  |  | 2 |
| m30-final | 20 | 0.56 | 4 gz 1 log 1 jsonl | move+fixture+stay (0.02) | 4 |  | `tools/ci-research.sh:96` +3 | `research/gpu-kernels/analyze.py:4` +3 | 16 |
| m31-cascade | 10 | 0.55 | 1 json | move+stay (0.41) |  |  |  |  | 4 |
| 1249-degree-spread | 15 | 0.49 | 5 gz 1 jsonl | move+stay (0.38) |  |  |  |  | 5 |
| m32-adaptive-dispatch | 15 | 0.48 | 9 gz 2 log | move+stay (0.47) |  |  |  |  | 3 |
| 1134-refusal-fallback | 7 | 0.48 | 1 json 1 jsonl | move+stay (0.46) |  |  |  |  | 4 |
| m29-baseline | 28 | 0.46 | 9 gz 2 log 2 jsonl | move+stay (0.28) |  |  | `.github/workflows/rust.yml:434` | `tools/bench_campaign.py:3` +5 | 27 |
| gcd-size | 13 | 0.43 | 4 log 2 gz | move+fixture+stay (0.06) | 1 |  | `tools/ci-research.sh:80` +3 | `tools/test/gcd-size-study-test.py:41` | 8 |
| m33-grobx-attribution | 205 | 0.42 | 192 gz | move+fixture+stay (0.18) | 2 |  | `.github/workflows/rust.yml:477` +1 | `research/m33-clock-rule/reverdict.py:27` +3 | 4 |
| 1309-false-zero | 3 | 0.40 | 1 jsonl | move+stay (0.40) |  |  |  |  | 1 |
| m32-gate-s | 19 | 0.39 | 6 gz 2 log | move+stay (0.34) |  |  |  | `tools/bench_stats.py:70` | 11 |
| bench-isolation-audit | 36 | 0.37 | 4 log | move+stay (0.00) |  |  |  |  | 5 |
| sparse-matvec | 2 | 0.36 | 1 csv | move+stay (0.29) |  |  |  |  | 2 |
| grobx-trajectory | 11 | 0.32 | 2 log 1 gz | move+stay (0.04) |  |  | `tools/ci-research.sh:73` +3 |  | 5 |
| gf2-residual | 21 | 0.32 |  | stay |  |  |  |  | 7 |
| 1075-adjacent-reuse | 6 | 0.32 | 1 gz | fixture+stay | 1 |  | `tools/ci-research.sh:165` +2 |  | 2 |
| m33-calibration | 6 | 0.32 | 1 jsonl | move+stay (0.30) |  |  |  |  | 8 |
| 1415-reducer-row-coefficients | 23 | 0.31 | 9 gz | move+stay (0.13) |  |  |  |  | 5 |
| 1334-seed-agreement | 6 | 0.31 | 2 gz 1 json | move+fixture+stay (0.00) | 2 |  | `tools/ci-research.sh:189` +1 |  |  |
| m31-baseline | 14 | 0.29 | 3 gz 1 log | move+fixture+stay (0.01) | 2 |  | `tools/ci-research.sh:97` +4 | `tools/bench_campaign.py:3` +23 | 19 |
| r1cs-725 | 18 | 0.28 | 1 log | move+stay (0.00) |  |  |  |  | 5 |
| 1184-row-zero-test | 14 | 0.28 | 4 jsonl 1 gz | move+fixture+stay (0.24) | 1 |  | `tools/ci-research.sh:172` +1 |  | 10 |
| 1031-reuse-census | 7 | 0.28 | 1 gz | fixture+stay | 1 |  | `tools/ci-research.sh:157` +2 |  | 7 |
| m33-msolve-attribution | 18 | 0.28 | 4 gz | fixture+stay | 4 |  | `.github/workflows/rust.yml:483` +1 | `research/m33-clock-rule/reverdict.py:28` +1 | 3 |
| corpus-lineage | 5 | 0.26 |  | stay |  |  |  | `tools/test/corpus-lineage-test.py:278` +2 | 8 |
| residual-split | 5 | 0.25 |  | stay |  |  |  |  | 8 |
| 1189-ao-field-panel | 7 | 0.25 | 1 jsonl | move+stay (0.22) |  |  |  |  | 4 |
| 1039-wiedemann-lex | 18 | 0.24 | 5 gz 2 jsonl | move+stay (0.19) |  |  |  | `research/1127-grobx-f4lex/mac_probe.py:7` | 11 |
| m32-katsura9-gap | 12 | 0.24 | 3 gz 2 log | move+stay (0.17) |  |  |  | `research/m32-final/campaign.py:7` | 11 |
| m30-baseline | 16 | 0.23 | 1 log 1 jsonl 1 gz | move+stay (0.10) |  |  |  | `research/m31-baseline/identities.py:28` +5 | 16 |
| 1417-m37-handover-64-bit | 7 | 0.21 | 1 jsonl | move+stay (0.17) |  |  |  |  | 3 |
| m29-final | 10 | 0.19 | 1 log 1 jsonl 1 gz | move+stay (0.08) |  |  |  | `tools/bench_stats.py:3` +7 | 12 |
| 1162-m35-baseline | 7 | 0.19 | 1 jsonl | move+stay (0.15) |  |  |  | `tools/external/m5gb-paper/cohort.py:35` +9 | 14 |
| m31-sigf4-serial | 12 | 0.18 | 3 gz 1 log | move+stay (0.14) |  |  |  |  | 6 |
| m32-outgrowth | 5 | 0.16 |  | stay |  |  |  |  | 2 |
| 1421-linear-generators | 7 | 0.16 | 2 jsonl | move+stay (0.13) |  |  |  | `research/1431-linear-inputs/routes.py:7` | 6 |
| m32-962-ab | 13 | 0.14 | 4 gz | move+stay (0.12) |  |  |  |  |  |
| 1135-size-gated-workers | 9 | 0.13 | 1 gz | fixture+stay | 1 |  | `.github/workflows/rust.yml:471` +1 |  | 6 |
| m33-qualification | 21 | 0.13 |  | stay |  |  | `.github/workflows/rust.yml:456` | `tools/corpus_lineage.py:314` +7 | 7 |
| 945-lane-kernel | 8 | 0.13 | 4 jsonl | move+stay (0.11) |  |  |  |  | 7 |
| m32-symbolic-replay | 8 | 0.13 | 2 gz 1 log | move+stay (0.13) |  |  |  |  | 7 |
| monomial-eval | 14 | 0.13 | 8 log | move+stay (0.03) |  |  |  |  | 8 |
| m31-sigf4-dispatch | 9 | 0.13 | 3 gz 1 log | move+stay (0.12) |  |  |  |  | 4 |
| 1075-flat-buffer | 6 | 0.12 | 1 gz | move+stay (0.11) |  |  |  |  | 4 |
| 1033-dense-rebaseline | 28 | 0.12 | 8 gz | move+stay (0.02) |  |  |  |  | 12 |
| 1415-row-coefficient-count | 6 | 0.12 | 2 gz | move+stay (0.08) |  |  |  |  | 2 |
| ntt-caller-gate | 64 | 0.12 | 18 stderr 18 stdout 18 time 1 log | move+fixture+stay (0.00) | 54 |  | `.github/workflows/rust.yml:512` +2 |  | 5 |
| 1272-m35-gap-profile | 10 | 0.11 | 3 gz 2 jsonl | move+stay (0.08) |  |  |  | `research/1415-reducer-row-coefficients/recount.py:10` +1 | 4 |
| 1273-lane31-default | 8 | 0.11 | 4 gz | move+stay (0.08) |  |  |  |  | 8 |
| 1041-point-solving | 7 | 0.11 | 1 jsonl | move+stay (0.08) |  |  |  |  | 8 |
| 1034-bilinear-census | 8 | 0.11 |  | stay |  |  |  |  | 3 |
| 1200-m35-publication | 5 | 0.10 | 1 jsonl 1 gz | move+stay (0.07) |  |  |  | `research/1076-m35-carry/heldout.py:18` +12 | 4 |
| 1324-m36-handover | 5 | 0.10 | 2 jsonl | move+stay (0.10) |  |  |  |  | 2 |
| gpu-kernels | 9 | 0.10 | 2 jsonl 1 log | move+stay (0.08) |  |  |  |  | 8 |
| 1321-m36-a | 13 | 0.10 | 5 gz | move+stay (0.06) |  |  |  | `research/1328-m36-i/ranges.py:8` | 9 |
| 1240-id-terms-default | 10 | 0.09 | 4 gz | move+stay (0.02) |  |  |  |  | 3 |
| 1163-m35-confirmation | 11 | 0.09 | 5 gz | move+stay (0.05) |  |  |  | `research/1272-m35-gap-profile/manifest.py:11` +2 | 7 |
| 1168-zdd | 5 | 0.09 |  | stay |  |  |  |  | 7 |
| 1035-sparse-toric | 11 | 0.09 | 2 jsonl | move+stay (0.05) |  |  |  |  | 5 |
| cpu-performance-review | 19 | 0.09 | 6 gz | move+stay (0.02) |  |  |  |  | 6 |
| parallel-forward | 23 | 0.08 | 8 jsonl 4 gz 3 log | move+stay (0.07) |  |  |  |  | 5 |
| 1030-m4gb-reference | 14 | 0.08 | 6 gz | move+stay (0.05) |  |  |  |  | 4 |
| 1424-m37-z0 | 14 | 0.08 | 5 gz 1 jsonl | move+fixture+stay (0.02) | 1 |  | `tools/ci-research.sh:180` | `research/1438-sparse-arm-runs/table_z0.py:4` | 7 |
| 1419-reducer-row-reuse | 2 | 0.08 | 1 jsonl | move+stay (0.08) |  |  |  |  | 2 |
| classify-before-lex | 1 | 0.08 |  | stay |  |  |  |  | 1 |
| m36-scoreboard | 3 | 0.07 |  | stay |  |  | `tools/ci-research.sh:51` | `research/1321-m36-a/session.sh:26` +6 | 7 |
| m31-sigf4-parallel | 9 | 0.07 | 3 gz 1 log | move+stay (0.05) |  |  |  |  | 4 |
| 1009-feature-costs | 7 | 0.07 | 2 gz | fixture+stay | 2 |  | `.github/workflows/rust.yml:465` +1 |  | 8 |
| 1410-monomial-table-probes | 18 | 0.07 | 6 line 4 gz | move+stay (0.01) |  |  |  |  | 6 |
| 1434-reducer-index | 20 | 0.06 | 8 gz | move+stay (0.04) |  |  |  |  | 4 |
| 1333-m36-panel | 9 | 0.06 | 3 gz | fixture+stay | 3 |  | `tools/ci-research.sh:52` +5 | `research/1321-m36-a/session.sh:27` +4 | 27 |
| m30-one-worker-drift | 8 | 0.06 | 4 gz | move+stay (0.05) |  |  |  |  | 7 |
| 1192-weight-detector | 5 | 0.06 | 2 jsonl | move+stay (0.04) |  |  |  |  | 8 |
| 1431-linear-inputs | 7 | 0.06 | 4 jsonl | move+stay (0.05) |  |  |  |  | 2 |
| 1274-wiedemann-early-stop | 4 | 0.06 | 2 gz | move+stay (0.05) |  |  |  |  | 1 |
| 1416-noon-9 | 8 | 0.06 | 5 gz | move+stay (0.04) |  |  |  |  | 2 |
| 1127-grobx-f4lex | 3 | 0.05 | 1 jsonl | move+stay (0.05) |  |  |  |  |  |
| 1078-m35-layout | 7 | 0.05 | 4 gz | move+stay (0.03) |  |  |  |  | 1 |
| 1193-blocked-dense | 9 | 0.05 | 5 jsonl | move+stay (0.04) |  |  |  |  | 6 |
| 1198-irreducible-tail-store | 6 | 0.05 | 1 gz | fixture+stay | 1 |  | `tools/ci-research.sh:160` +1 |  | 9 |
| 1180-aa-width | 5 | 0.05 |  | stay |  |  | `.github/workflows/rust.yml:442` |  | 2 |
| m37-scoreboard | 3 | 0.05 |  | stay |  |  | `tools/ci-research.sh:57` |  | 10 |
| waiting-row | 4 | 0.05 |  | stay |  |  | `tools/ci-research.sh:50` +2 |  | 2 |
| 1328-m36-i | 14 | 0.05 | 6 gz | move+stay (0.02) |  |  |  |  | 6 |
| gf2-dispatch | 7 | 0.04 |  | stay |  |  |  |  | 3 |
| batch-splitting | 29 | 0.04 | 9 stderr 9 stdout 2 gz 2 log | move+stay (0.04) |  |  |  |  | 5 |
| monomial-degree | 6 | 0.04 | 1 log | move+stay (0.00) |  |  |  |  | 8 |
| 1017-adaptive-conversion | 5 | 0.04 | 2 gz | move+stay (0.03) |  |  |  |  | 2 |
| 1248-newest-rewrite | 5 | 0.04 | 1 gz | move+stay (0.02) |  |  |  |  | 4 |
| msolve-gap | 6 | 0.04 | 2 log | move+stay (0.01) |  |  |  | `research/symbolic-attribution/summarize.py:25` | 3 |
| m29-845 | 6 | 0.04 | 2 gz 1 log | move+stay (0.04) |  |  |  |  | 2 |
| 1296-run-test-census | 5 | 0.04 | 1 gz | fixture+stay | 1 |  | `tools/ci-research.sh:171` +1 |  | 9 |
| live-entry-budget | 4 | 0.04 |  | stay |  |  |  |  | 5 |
| 1076-m35-carry | 6 | 0.04 | 2 gz | move+stay (0.01) |  |  |  |  | 1 |
| m30-sigf4 | 13 | 0.03 | 5 gz 1 log | move+fixture+stay (0.00) | 4 |  | `tools/ci-research.sh:94` +3 | `research/m30-final/summarize.py:279` +1 | 12 |
| 1442-campaign | 2 | 0.03 |  | stay |  |  |  | `tools/campaign_manifest.py:2` +1 | 2 |
| 1123-m35-lane-dispatch | 5 | 0.03 | 2 gz | move+stay (0.01) |  |  |  |  | 1 |
| bench-reserve | 12 | 0.03 | 2 gz 2 log | move+stay (0.02) |  |  |  |  | 3 |
| residual-backward | 3 | 0.03 |  | stay |  |  | `tools/ci-research.sh:85` | `tools/test/residual-backward-model-test.py:7` | 2 |
| 1197-lazy-store | 5 | 0.03 | 1 gz | move+stay (0.01) |  |  |  |  | 2 |
| 1194-signature-variants | 6 | 0.03 | 2 gz | move+stay (0.01) |  |  |  |  | 5 |
| 1496-lane-sketch | 6 | 0.03 | 2 gz | fixture+stay | 2 |  | `tools/ci-research.sh:173` +1 |  | 2 |
| 1206-univariate-primitives | 3 | 0.03 |  | stay |  |  |  |  | 2 |
| 1240-sigf4-id-terms | 7 | 0.03 | 3 gz | move+stay (0.02) |  |  |  |  | 2 |
| 1438-sparse-arm-runs | 9 | 0.03 | 2 gz | fixture+stay | 2 |  | `tools/ci-research.sh:179` +5 |  | 2 |
| 1183-m35-lane31 | 5 | 0.03 | 2 gz | move+stay (0.01) |  |  |  |  | 5 |
| m29-c1 | 13 | 0.03 | 7 gz 1 log | move+stay (0.02) |  |  |  |  | 7 |
| 1080-m35-hilbert | 7 | 0.03 | 3 gz | move+stay (0.01) |  |  |  |  | 1 |
| 1424-m37-panel | 4 | 0.03 |  | stay |  |  | `tools/ci-research.sh:55` +1 | `research/1333-m36-panel/catalog.py:13` | 12 |
| 1414-lane-conversion-count | 5 | 0.03 | 1 gz | fixture+stay | 1 |  | `tools/ci-research.sh:178` +3 | `research/1438-sparse-arm-runs/table.py:4` | 5 |
| 1264-certified-noncyclic | 3 | 0.03 | 1 gz | move+stay (0.02) |  |  |  |  | 1 |
| bench-telemetry-overhead | 8 | 0.03 | 2 log 1 jsonl | move+stay (0.02) |  |  |  | `research/concurrent-calibration/pilot/pilot.py:111` | 2 |
| 1188-lex-route | 4 | 0.03 | 1 gz | move+stay (0.01) |  |  |  |  | 2 |
| 1209-linalg-comparands | 3 | 0.02 |  | stay |  |  |  |  | 2 |
| m30-symbolic-remainder | 5 | 0.02 | 2 gz | move+stay (0.02) |  |  |  |  | 6 |
| m33-small-prime-experiments | 8 | 0.02 | 1 gz | fixture+stay | 1 |  | `.github/workflows/rust.yml:489` +1 |  | 6 |
| 1292-dropped-census | 4 | 0.02 | 1 gz | move+stay (0.01) |  |  |  |  | 2 |
| 1191-polymatrix-change-of-order | 5 | 0.02 | 1 jsonl | move+stay (0.01) |  |  |  |  | 9 |
| 1451-minrank | 4 | 0.02 | 2 jsonl | move+stay (0.02) |  |  |  |  | 6 |
| m34-grobx-capability | 3 | 0.02 | 1 jsonl | move+stay (0.01) |  |  |  |  | 2 |
| block-krylov | 5 | 0.02 | 1 log | move+stay (0.00) |  |  |  |  | 4 |
| 1319-cross-reducer | 4 | 0.02 | 1 gz | move+stay (0.01) |  |  |  |  | 4 |
| symbolic-attribution | 7 | 0.02 | 1 log | move+stay (0.00) |  |  | `tools/ci-research.sh:75` +1 |  | 2 |
| 1185-m35-pair-read | 3 | 0.02 | 1 gz | move+stay (0.00) |  |  |  |  |  |
| forward-kernel-one-cpu | 3 | 0.02 | 3 jsonl | move (0.02) |  |  |  |  | 2 |
| 1342-output-type | 4 | 0.01 | 1 gz | move+stay (0.00) |  |  |  |  | 3 |
| quotient-spectra | 11 | 0.01 |  | stay |  |  |  |  | 1 |
| transform-tree-gate | 4 | 0.01 |  | stay |  |  | `.github/workflows/rust.yml:519` +2 |  | 2 |
| gpu-f4 | 3 | 0.01 |  | stay |  |  |  |  | 6 |
| 1327-m36-point | 3 | 0.01 | 1 jsonl | move+stay (0.01) |  |  |  |  | 2 |
| 1409-accumulator-profile | 5 | 0.01 | 2 gz | move+stay (0.00) |  |  |  |  | 2 |
| 1302-workspace-split | 5 | 0.01 |  | stay |  |  |  |  | 2 |
| m33-clock-rule | 3 | 0.01 |  | stay |  |  |  |  | 4 |
| fglm | 1 | 0.01 |  | stay |  |  |  |  | 1 |
| 1308-lane-rule | 5 | 0.01 | 2 gz | move+stay (0.00) |  |  |  |  | 2 |
| sat-and-algebra | 4 | 0.01 |  | stay |  |  |  |  | 3 |
| m34-selection-findings | 3 | 0.01 |  | stay |  |  |  |  | 6 |
| gcd-solver | 2 | 0.00 |  | stay |  |  |  |  | 2 |
| 1228-f4-checkpoint | 4 | 0.00 |  | stay |  |  |  |  | 3 |
| anchors | 2 | 0.00 |  | stay |  |  |  |  | 2 |
