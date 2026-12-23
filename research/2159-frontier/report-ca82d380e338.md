# bench-job ca82d380e338 (publication)

## Provenance

- issue #2159, agent `agent-ab6f23465b6f9a2e5@m44-f-2159-queue`; stop: complete
- manifest `ca82d380e3380316e6638aefca74ca1f5a4d26699690a989f3b3c164b8f512aa`, journal `4172185d4f5e281d26c9d487d5e6e873989ad0aa3f7db00682ab8c9c549126dc`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) babybear/bilinear-9x9-s1@32w/grobx-gb-selected-w32/perf-cycles 378613

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-gb-selected-w32 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

1 attempts: ok 1; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

timeout 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): timeout 1.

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
| `ca82d380e338:0:0` | grobx-gb-selected-w32 | babybear/bilinear-9x9-s1 | 32 | 0 | 0/0 | 1.8% | 0.0% | 0.0% | 0 | 7.64 | 372082572 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
