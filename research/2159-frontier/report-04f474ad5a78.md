# bench-job 04f474ad5a78 (publication)

## Provenance

- issue #2159, agent `agent-ab6f23465b6f9a2e5@m44-f-2159-queue`; stop: complete
- manifest `04f474ad5a78e69728d612e98a7bc437a68a72825f222ff9e6b17589be4168b7`, journal `2e0f63588e0f39b3a1e71a17a01405d90c7160899e39900960475489931b5b31`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1, sampled 1), median clock (kHz) goldilocks/poseidon2-rf2-rp4-s0@32w/grobx-gb-selected-w32/perf-cycles 369138, goldilocks/poseidon2-rf2-rp4-s0@32w/msolve-gb-selected-w32 1471757

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| msolve-gb-selected-w32 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| grobx-gb-selected-w32 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

2 attempts: ok 2; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

timeout 1, unsupported 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): timeout 1, unsupported-capability 1.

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
| `04f474ad5a78:0:0` | msolve-gb-selected-w32 | goldilocks/poseidon2-rf2-rp4-s0 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.01 | 1 | 0 | — |
| `04f474ad5a78:1:0` | grobx-gb-selected-w32 | goldilocks/poseidon2-rf2-rp4-s0 | 32 | 0 | 0/0 | 1.9% | 0.0% | 0.0% | 0 | 7.51 | 247098271 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
