# #2161: M44 integration, Z0 beside the frozen final tree

The note is [`docs/research/m44-i-integration.md`](../../docs/research/m44-i-integration.md); the
milestone report is `docs/MILESTONE-FOUR-HOUR-BARRIER.md` §6.

- **Final tree:** `7c194615` (`main` after #2166), `m34_matrix` SHA-256 `15273c65…`, built by
  `build.sh` (an archive of the commit into an empty target directory, `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`; `sig_f4_study`
  with `--features research-sigf4` generates the held-out records). `build-final.json` records the
  binary.
- **Z0:** `9b61b171`'s pinned `m34_matrix` (`61f7bcd6…`), not rebuilt.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), CCDs 1–4 reserved (CPUs 8–39),
  `tools/bench-job` publication mode, attended, 2026-12-23.

| Job | `plan.py` job | What | Attempts |
|---|---|---|--:|
| `95a5a066c982` | `guards` | M40's 24 guards at 1 and 8 workers; MQ-20 and Poseidon2 R_P = 3 s0 at 8; three repetitions | 306 |
| `fcdf5c2e0b8d` | `heldout` | the s8014 rows and `mq-dense-20-s1020@gf31`; stopped at its aggregate cap | 75 |
| `24eec3326b00` | `heldout-rest` | the three repetitions `heldout` did not reach | 36 |

`job-<id>.json` is each job's manifest as submitted. `records.jsonl.gz` has one line per attempt,
and `tables.md` is generated from it.

## Reproduce

```sh
research/2161-integration/build.sh 7c194615 > research/2161-integration/build-final.json
python3 research/2161-integration/plan.py guards --agent ID > guards.json
python3 research/2161-integration/plan.py heldout --agent ID \
    --bin /buildcache/cargo-target/zeebra-2161/final/bin --work DIR > heldout.json
python3 research/2161-integration/tables.py extract \
    /buildcache/bench-jobs/{95a5a066c982,fcdf5c2e0b8d,24eec3326b00} \
    --out research/2161-integration/records.jsonl.gz
python3 research/2161-integration/tables.py tables research/2161-integration/records.jsonl.gz \
    > research/2161-integration/tables.md
```
