# #1895: the sparse-cubic rule as the default route, from one worker

The finding is
[`docs/research/1878-poseidon2-koalabear-dispatch.md`](../../docs/research/1878-poseidon2-koalabear-dispatch.md),
section 8.

**Measured at:** Zeebra `a666f95b54b20e087d1f0e4525eacc27a0198fd9`. `examples/m34_matrix`,
`--release --features research-sigf4`, `CARGO_INCREMENTAL=0`, rustc 1.99.1. AMD Threadripper PRO
5995WX, Linux 7.3.3. 2026-12-12. One binary for every arm.
**Mode:** `reads.tsv` is dev mode on reserved CCDs 1-2 (`tools/bench-reserve.sh run`, CPUs from 8),
other sessions building on the other CCDs. `routes.tsv` and `pipeline.tsv` are development reads
pinned with `taskset`, no reservation.

## Files

| File | What |
|---|---|
| `routes.tsv` | id, route, status, exit code: the default route of each of the 484 catalog rows cached under `/buildcache/bench-jobs/*/inputs/`, `--engine adaptive --workers 1 --wall-s 1` on CPU 60. A route of `None` is a row stopped or refused before it reported one |
| `reads.tsv` | row, workers, arm, repetition, route, status, `gb` call seconds, basis digest prefix. `new` is `--engine adaptive`; `cleared` adds `--variable-count-rules`. Wall 600 s (`cleared` on the AIR chain rows: 120 s). Arms alternate by repetition |
| `pipeline.tsv` | arm, workers, repetition, outcome, basis, conversion, solve and total seconds, accepted: `tools/external/point_pipeline.py run` on `pt-poseidon2-rf2-rp3-s3@koalabear`, CPUs 40-47, grobx driver SHA-256 `1a46a6a1bb0604d1be0ba43c08a698e2ea8c9247085b75f07b8a23ed16440112` |
| `summarize.py` | `python3 summarize.py reads.tsv`: medians per cell and new / cleared |
