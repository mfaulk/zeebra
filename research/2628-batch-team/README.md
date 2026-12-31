# #2628: select and setup on the team, development A/B

Note: [`docs/research/m48-s-batch-team.md`](../../docs/research/m48-s-batch-team.md).

- `plan.py` declares the A/B jobs (`ab`, `b8`) before any attempt; `jobs/` holds the manifests
  submitted.
- `build-cand.json` is the candidate binary, built by
  `tools/guard_protocol.py build <commit> --tree cand --layouts 1` (archive of the commit, empty
  directory, `--release --locked -j24`, `CARGO_INCREMENTAL=0`, under `bench-job build-lock`, pinned).
  Z0 is `v0.12.0`, binary `a4b53f90…e387`, and its three layouts are
  `research/2590-guard-protocol/build-z0.json`.
- `records-*.jsonl.gz` are one record an attempt, cut from each job's journal with
  `research/2460-integration/tables.py extract`.
- `tables.py` prints the note's tables from the records.

Jobs, all `tools/bench-job` dev mode on CCDs 1–4 (CPUs 8–39), 2026-12-30, candidate `c019245b`
(`b09dc106…8393`) against Z0 `8c8b6836` (`a4b53f90…e387`):

| Job | Manifest | What | Child wall |
|---|---|---|--:|
| `488178f9bb8c` | `jobs/ab.json` | held-out 4×12 at 8 and 32, `s1` at 32, held-out staged at 32; 5 repetitions | 0.14 h |
| `804def8170f7` | `jobs/screen.json` | guard screen, 24 rows at 8 and 32, 3 repetitions (`guard_protocol.py manifest screen --mode dev`) | 0.28 h |
| `9bcf9033df84` | `jobs/b8.json` | bilinear 8×8 at BabyBear at 32, 2 repetitions | 0.55 h |
| `6300f5985910` | `jobs/reread.json` (`reread.py`) | the screen's short cells and due row again, and the due row staged; 9 repetitions | 0.02 h |

`tables.md` is `tables.py tables records-ab.jsonl.gz records-b8.jsonl.gz`; `gate-screen.md` is
`tools/guard_protocol.py gate records-screen.jsonl.gz --num cand --den z0 --floor
research/2590-guard-protocol/floor.json` (exit 2: a cell due, five short). The guard records were cut
with `research/2460-integration/tables.py extract`, which `guard_protocol.py` reads.

`gate.md` is the same gate over `records-screen.jsonl.gz records-reread.jsonl.gz` pooled (exit 2:
`babybear/mq-full-11-s0` due at 8 and 32 workers, every other cell passes).
