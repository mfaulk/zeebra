# bench-job d796206fcdd4 (dev)

## Provenance

- issue #1652, agent `agent-ac6ddded52e95242a@perf/1652-round-table-dispatch`; stop: complete
- manifest `d796206fcdd42ea52443105d136edf36a4449a5682fd17eae1871c93700e16af`, journal `bb64310a2626df885539bceac268120d805d8c8728ca92b11dde73c0f422d0e5`
- cpus 8-15, reservation ccd-scoped, clock boost, clock rule grouped per arm (clock from perf-cycles 5), median clock (kHz) m31-table-traces@8w/screen/perf-cycles 3824586

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| screen | `3fed41c7b044` | `63f81a0a748af8f6` | release | .cargo/config.toml (x86-64-v3) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

5 attempts: ok 5; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 5. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 5.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| m31-table-traces | 8 | screen | 5 | 86,913.51 | 596.9 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- m31-table-traces screen: 8w 86,913.51 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

No child reported a basis digest.

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `d796206fcdd4:0:0` | screen | m31-table-traces | 8 | 0 | 0/3 | 0.1% | 0.0% | 0.1% | 0 | 3.58 | 1401 | 0 | — |
| `d796206fcdd4:1:0` | screen | m31-table-traces | 8 | 1 | 0/4 | 0.1% | 0.0% | 0.0% | 0 | 5.22 | 1442 | 0 | — |
| `d796206fcdd4:2:0` | screen | m31-table-traces | 8 | 2 | 0/4 | 0.1% | 0.0% | 0.0% | 0 | 5.76 | 1375 | 0 | — |
| `d796206fcdd4:3:0` | screen | m31-table-traces | 8 | 3 | 0/4 | 0.1% | 0.0% | 0.0% | 591572 | 6.82 | 1321 | 0 | — |
| `d796206fcdd4:4:0` | screen | m31-table-traces | 8 | 4 | 0/5 | 0.1% | 0.0% | 0.0% | 0 | 4.99 | 1301 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
