# #1452: M41 package F, the conversion ladder and the point rows

The finding is
[`docs/research/m41-f-conversion-ladder.md`](../../docs/research/m41-f-conversion-ladder.md).

**Measured at:** Zeebra `8548a407`, `examples/m34_matrix` built from a `git archive` of that
commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4 --example m34_matrix`
(rustc 1.99.1; SHA-256 `695e14a2…`). The first job ran the same build of `254a8dc5` (SHA-256
`755b118f…`), before the runner bounded the border batch by `--conversion-mb`. Bench host:
Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB, Linux 7.3.3, 2026-12-09. Every job ran
through `tools/bench-job` in publication mode on reserved CPUs 8–23, one attempt a cell.

| File | What |
|---|---|
| `manifest.py` | writes each job's manifest: rows from the campaign manifest, `m34_matrix --engine adaptive --stages` with `--task lex` or `point` under a tier's explicit limits |
| `tables.py` | `extract` (one line per attempt: the cell, the runner's verdict, the whole reply) and `table`, which also checks each returned point with `tools/permutation_models.py` |
| `records.jsonl.gz` | the 25 attempts |
| `tables.md` | `tables.py table records.jsonl.gz` |

## Jobs

| Job | Manifest job | Commit | Tier | Cells | Attempts |
|---|---|---|---|---|--:|
| `f27066f5ef12` | `ladder` | `254a8dc5` | discovery | Katsura-13 and 14, 16 workers: both stop on the border batch's fixed entry count | 2 |
| `2d91185d2caf` | `ladder` | `8548a407` | discovery | the same cells with the count lifted | 2 |
| `a40276d0f957` | `workers` | `8548a407` | discovery, ceiling stated | Katsura-13 and 14 at 1 and 4 workers | 4 |
| `f0f5c5d13229` | `selected-14` | `8548a407` | selected, ceiling stated | Katsura-14, 16 workers | 1 |
| `a28a7af7f6e8` | `selected-14-8` | `8548a407` | selected, ceiling stated | Katsura-14, 8 workers | 1 |
| `70af4df09acf` | `points` | `8548a407` | discovery | four point rows at 1, 8 and 16 workers; Poseidon2 R_P = 3 at 16; Feistel-MiMC 8 and 9 rounds at 16 | 15 |

One attempt is flagged (`bench foreign busy`): Katsura-14 at 16 workers in `2d91185d2caf`, which
the runner's RSS guard killed; it has no reply. The `ladder-15` job was not run.

## Reproduce

```bash
D=/buildcache/cargo-target/zeebra-1452
tools/bench-reserve.sh reserve
python3 research/1452-conversion-ladder/manifest.py ladder --commit 8548a407 --bin GENERATORS \
  --matrix $D/bin/release/examples/m34_matrix --inputs $D/inputs \
  --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 5700 > $D/job.json
tools/bench-job submit $D/job.json      # prints the job id
tools/bench-job run JOB
tools/bench-reserve.sh release
python3 research/1452-conversion-ladder/tables.py extract /buildcache/bench-jobs/JOB --out $D/records.jsonl.gz
python3 research/1452-conversion-ladder/tables.py table $D/records.jsonl.gz
```

`GENERATORS` holds the `sig_f4_study` and `m33_qualify` examples.
