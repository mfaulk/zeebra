# bench-job 172f07382a14 (publication)

## Provenance

- issue #2136, agent `agent-a38cbdfd273d9af05@research/2136-stage`; stop: complete
- manifest `172f07382a1474b10872f59ce3b2b4d2e33d3f70b0ed678228085d678d8213fd`, journal `2fbd700a4a24813d853450e72ddba9e8164baebf6627b2453e22eb311d821a35`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 2), median clock (kHz) goldilocks/poseidon2-rf2-rp4-s0@32w/main-fit/perf-cycles 3975757, goldilocks/poseidon2-rf2-rp4-s0@32w/main-shipped/perf-cycles 4266923

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| main-shipped | `7e10f19d521d` | `426c708edf586d59` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C link-arg=-fuse-ld=mold -C target-cpu=x86-64-v3 -C target-cpu=x86-64-v3` |
| main-fit | `7e10f19d521d` | `426c708edf586d59` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C link-arg=-fuse-ld=mold -C target-cpu=x86-64-v3 -C target-cpu=x86-64-v3` |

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
| `172f07382a14:0:0` | main-shipped | goldilocks/poseidon2-rf2-rp4-s0 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.15 | 129850 | 0 | kworker/32:1-events |
| `172f07382a14:1:0` | main-fit | goldilocks/poseidon2-rf2-rp4-s0 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 15092528 | 4.86 | 180750 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
