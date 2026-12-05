# bench-job b2b3c5c65cc3 (dev)

## Provenance

- issue #1652, agent `agent-ac6ddded52e95242a@research/1652-table-screen`; stop: complete
- manifest `b2b3c5c65cc37efd32b0f9268c5a36948f31ca653d4941496dc44e737dc59313`, journal `48f2e55722eacd3392a61bee542a6d64f6dbb14169610213d268aa437b1c2c37`
- cpus 8-15, reservation ccd-scoped, clock boost, clock rule grouped per arm (clock from perf-cycles 5), median clock (kHz) m31-table-traces@8w/screen/perf-cycles 4085453

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| screen | `af100566c866` | `a01c81e4d81927b1` | release | .cargo/config.toml (x86-64-v3) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

5 attempts: ok 5; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 5. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 5.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| m31-table-traces | 8 | screen | 5 | 93,994.72 | 609.8 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- m31-table-traces screen: 8w 93,994.72 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

No child reported a basis digest.

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `b2b3c5c65cc3:0:0` | screen | m31-table-traces | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.47 | 1677 | 0 | — |
| `b2b3c5c65cc3:1:0` | screen | m31-table-traces | 8 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.48 | 1636 | 0 | — |
| `b2b3c5c65cc3:2:0` | screen | m31-table-traces | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.46 | 1737 | 0 | — |
| `b2b3c5c65cc3:3:0` | screen | m31-table-traces | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.45 | 1734 | 0 | — |
| `b2b3c5c65cc3:4:0` | screen | m31-table-traces | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.46 | 1960 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
