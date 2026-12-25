# bench-job 64f3f752d8ce (publication)

## Provenance

- issue #2278, agent `agent-a134e39b23a365247@worktree-agent-a134e39b23a365247`; stop: complete
- manifest `64f3f752d8ceb876e23c8f13a6c01b13afc0737f1923f4befb67eefa3d28dc6f`, journal `dd8a4c3ec5f76650190ec4c7826b1b645cb993ede24144ef9d9998c1ef0e0bab`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) w59/feistel-mimc-r10@32w/grobx-lex-selected/perf-cycles 2045174

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-lex-selected | `e1933dcf2c1d` | `63bfe971bd0c44ca` | release | thin LTO, codegen-units 16, -C target-cpu=x86-64-v3 (the driver) | no stamp |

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
| `64f3f752d8ce:0:0` | grobx-lex-selected | w59/feistel-mimc-r10 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.05 | 218960 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
