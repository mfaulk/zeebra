# #1953: pinned read of the live stage accounting

Staged, not yet run. The development reads and the note are
[`research/1953-stage-accounting/`](../1953-stage-accounting/) and
[`docs/research/live-team-accounting.md`](../../docs/research/live-team-accounting.md); they left
two questions that unreserved CPUs could not answer, and this directory holds the two
publication-mode `tools/bench-job` jobs that answer them.

**Build:** Zeebra `e053ca4a` (tag `measured/1953-stage-accounting`), `m34_matrix`, built from
`git archive` into an empty directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build
--release --locked -j16 --example m34_matrix`, once with `--features research-team-idle` and once
with default features. SHA-256: `research-team-idle` `7ea0ec61bee41cf8…`, default `6f4cb23a53b7a954…`
(full hashes in each arm of the manifests).

**Machine and mode:** the bench host, publication mode, CPUs 8–39 (CCDs 1–4, physical cores; the
SMT siblings 64–127 stay idle), interleave `rotate`. Submitted attended: the owner starts them in a
quiet window.

| Job | Arms | Rows × workers × reps | Expected wall | Question |
|---|---|---|---|---|
| `share` (`a118ae55fdd6`, 36 attempts) | `on-m42cfg` (`--no-pairs-team --no-lane16 --team-idle`) | M42's six × 8, 16, 32 × 2 | ~37 min | busy, waiting and empty shares within 2 pp of M42's on every cell |
| `cost` (`169ab7b55895`, 120 attempts) | `off`, `on` (`--team-idle`), same binary; `plain`, default build | `mq-dense-20-s20@gf31`, `mq-full-13-s0@goldilocks` × 8, 32 × 10 | ~34 min | on ÷ off and plain ÷ off within 0.5% (10 pairs per cell) |

The expected walls sum each cell's fastest attempt in `research/1953-stage-accounting/dev-records.jsonl.gz`,
which ran under load; a quiet box should not be slower. Inputs are M42's pinned records
(`/buildcache/bench-jobs/19d1c3b42b95/inputs`), so digests compare with M42's directly.

| File | What |
|---|---|
| `plan.py` | writes both manifests (`plan.py --list`) |
| `jobs/<job-id>.json` | the manifests as submitted |

## Reading the results

```sh
tools/bench-job report a118ae55fdd6
python3 -B research/1806-team-idle/extract.py /buildcache/bench-jobs/a118ae55fdd6 --arm on-m42cfg > share.jsonl
python3 -B tools/bench_team_compare.py research/1806-team-idle/records.jsonl share.jsonl   # rc 0: every cell within 2 pp

tools/bench-job report 169ab7b55895 --baseline off --bound 1.005
```
