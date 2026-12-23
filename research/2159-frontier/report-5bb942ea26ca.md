# bench-job 5bb942ea26ca (publication)

## Provenance

- issue #2138, agent `witty-seeking-sutherland@ci/2065-harness-memory`; stop: complete
- manifest `5bb942ea26ca951c21758103f02b4cfa4701051e42e57962bf062e7f8122f2d5`, journal `0fbab72ebe586668abc55aa2526c488905248da91edb57eb500fc82307a1ee16`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) babybear/poseidon2-air-chain-3@16w/grobx-air-gb-selected-w16/perf-cycles 2273242

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-air-gb-selected-w16 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

1 attempts: ok 1; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| babybear/poseidon2-air-chain-3 | 16 | grobx-air-gb-selected-w16 | 1 | 22,781.00 | 24527.5 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- babybear/poseidon2-air-chain-3 grobx-air-gb-selected-w16: 16w 22,781.00 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- babybear/poseidon2-air-chain-3: consistent (3c98edf312ab8dcd)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `5bb942ea26ca:0:0` | grobx-air-gb-selected-w16 | babybear/poseidon2-air-chain-3 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 524 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
