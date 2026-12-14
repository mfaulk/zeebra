# #1795: M43 package X, qualifying the 56-worker arm

The finding is [`docs/research/m43-x-qualification.md`](../../docs/research/m43-x-qualification.md),
which declares the row, arms, attempts and what counts as flagged before any attempt (its §1).

**Measured at:** Zeebra `147781572645acb2bae3fbae5f5ed82fff2b5e41` (`main`), `--release` (thin
LTO, 16 codegen units), `CARGO_INCREMENTAL=0`, features `research-sigf4`; `m34_matrix` SHA-256
`09d8782a15781e672dd7a5d0d9c8f94d5b9cf3e00a1e212f65fc675833668887`, built from `git archive` into
an empty target directory.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
`tools/bench-job` in publication mode, 2026-12-14. The session reserved CCDs 0-6 and parked every
other process on CCD 7 (`run.park` `56-63,120-127`), inside a declared window announced on #1912.
Row `mq-full-14-s0@m31` on the dispatcher at 32 workers (CPUs 0-31) and 56 workers (CPUs 0-55),
three repetitions, SMT siblings idle.

| File | What |
|---|---|
| `jobs/cf92af6a3f4e.json.gz` | the manifest as submitted |
| `runs.jsonl.gz` | one line per attempt: walls, peaks, the contamination verdict and its metrics, the mode wait, the session record |
| `report-cf92af6a3f4e.json.gz` | `bench-job report cf92af6a3f4e --json` |
| `tables.md` | `summarize.py tables` |
| `jobs/f6b8ae0d2ccb.json.gz`, `runs-f6b8ae0d2ccb.jsonl.gz`, `report-f6b8ae0d2ccb.json.gz`, `tables-f6b8ae0d2ccb.md` | the same four for the corrective iteration (note §6): nine repetitions, `main` `262e9bc2e25bbcdb3e86cc86ff20569ff36a8a1b`, a rebuilt `m34_matrix` with the same SHA-256 |
| `summarize.py` | `extract JOB_DIR...` writes the records from a job's journal; `tables` prints the tables |

The commands are in the note's §5; the corrective iteration differs in `run.repetitions = 9` and the commit.
