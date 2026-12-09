# #1733: M41 package C, the stage table at 32 and 64 workers

The finding is [`docs/research/m41-c-stage-table.md`](../../docs/research/m41-c-stage-table.md).

**Measured at:** Zeebra `8acc419b` (Z0, tag `measured/1732-z0`), `examples/m34_matrix` built from
a `git archive` of that commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4 --example m34_matrix`
(rustc 1.99.1; SHA-256 `c675f93f…`). The feature adds the stage clocks to the signature route's
reply; package A's Z0 binary was built without it. Bench host: Threadripper PRO 5995WX, 64 cores
in 8 CCDs, 502 GB, Linux 7.3.3, 2026-12-08 and 09. Every job ran through `tools/bench-job`, with
each attempt under `perf stat` (`perfstat.sh`; user-mode counts, seven events multiplexed).

| File | What |
|---|---|
| `manifest.py` | writes the three job manifests: rows from the campaign manifest, `m34_matrix --stages` under the discovery tier's explicit limits (30 min, 64 GiB live) |
| `perfstat.sh` | runs one attempt under `perf stat` and prints the counters after a `ZB-PERF` line; `spread` pins to an equal share of every CCD |
| `tables.py` | `extract` (one line per attempt: verdict, the whole reply, counters) and `tables` |
| `records.jsonl.gz` | the 76 attempts |
| `tables.md` | `tables.py tables records.jsonl.gz` |

## Jobs

| Job | Session | Mode | Cells | Attempts |
|---|---|---|--:|--:|
| `1b9f7759339b` | CPUs 8–15 | publication | 1 and 8 workers: three signature rows, the point row, and Poseidon2 R_P = 3 with the signature route forced | 18 of 18 |
| `a4533c9fba1c` | CPUs 8–15 | publication | 1 and 8 workers: dense MQ-13 over Goldilocks; Poseidon2 R_P = 3 under the dispatcher at 8 | 3 of 6 (aggregate cap) |
| `60c806e9f4a4` | whole box, window 22:55Z–00:40Z announced on #1738 | dev | 8, 32 and 64 workers and 128 threads packed; 8 and 32 spread; the two dispatcher rows at 32 and 64 | 55 of 56 (window) |

The whole-box job ran in dev mode because a publication job in that session is flagged and
stalled by the session's own park thread (#1762). Eight of its attempts carry the flag
`sibling cpu 127 busy`; the tables mark a cell ¹ where no attempt is clean.

Two attempts did not complete: both repetitions of Poseidon2 R_P = 3 with the signature route
forced stopped on the live-byte limit after 556 and 559 s. They are in the records with
`complete: false` and enter no table.

## Reproduce

```bash
D=/buildcache/cargo-target/zeebra-1733
python3 research/1733-stage-table/manifest.py whole-box --bin <generator examples> \
    --gamba <gamba examples> --sig $D/sig/release/examples/m34_matrix \
    --wrapper $D/bin/perfstat.sh --inputs $D/inputs --agent <id> --budget-s 6600 > job.json
tools/bench-job submit job.json
python3 research/1733-stage-table/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1733-stage-table/tables.py tables records.jsonl.gz
```

`--wrapper` is a copy of `perfstat.sh` outside the checkout: `bench-job` refuses an arm binary
that sits in a checkout at another commit than the arm's.

Bench-session time: 2.9 hours of the 5 budgeted, 1.2 of them whole-box (of 2).
