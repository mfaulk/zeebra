# bench-job a16c94bf827f (publication)

## Provenance

- issue #2159, agent `agent-ab6f23465b6f9a2e5@m44-f-2159-queue`; stop: complete
- manifest `a16c94bf827f437892240cdecb9b43cfe46a451b2af124fa8a8b0a45fdb932ad`, journal `8a26992a7e2c4cb9e713b81738f750ba68e7d3e33454b64195caf88c2076bac3`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 2), median clock (kHz) babybear/bilinear-9x9-s1@32w/zeebra-ranked8-gb-selected/perf-cycles 1029308, goldilocks/poseidon2-rf2-rp4-s0@32w/zeebra-gb-selected/perf-cycles 4306708

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| zeebra-ranked8-gb-selected | `2d4da7d0847b` | `1feea6cc5212d00a` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| zeebra-gb-selected | `2d4da7d0847b` | `1feea6cc5212d00a` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

2 attempts: ok 2; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

timeout 2. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): timeout 2.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)


## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

No child reported a basis digest.

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `a16c94bf827f:0:0` | zeebra-ranked8-gb-selected | babybear/bilinear-9x9-s1 | 32 | 0 | 0/0 | 0.5% | 0.0% | 0.0% | 38788432 | 7.86 | 92499120 | 0 | — |
| `a16c94bf827f:1:0` | zeebra-gb-selected | goldilocks/poseidon2-rf2-rp4-s0 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.09 | 216135 | 2 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
