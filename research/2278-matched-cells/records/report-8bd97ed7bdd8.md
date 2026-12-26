# bench-job 8bd97ed7bdd8 (publication)

## Provenance

- issue #2278, agent `agent-a3c1eaa8368dcd564@worktree-agent-a3c1eaa8368dcd564`; stop: complete
- manifest `8bd97ed7bdd8c94ce9f69e0c38bf853573eb57547d45ae148f5f86a58614da54`, journal `3a50e3c15d57d499b68b4c3944cc62614af04c2d8be33f32117d7843cbf071da`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) goldilocks/mq-full-16-s0@32w/zeebra-gb-selected/perf-cycles 3563353

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| zeebra-gb-selected | `1d0cf1e03a39` | `3ae82ea448738f91` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

1 attempts: ok 1; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/mq-full-16-s0 | 32 | zeebra-gb-selected | 1 | 2,418,520.96 | 153916.8 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/mq-full-16-s0 zeebra-gb-selected: 32w 2,418,520.96 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- goldilocks/mq-full-16-s0: consistent (a49161108f7bc62c)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `8bd97ed7bdd8:0:0` | zeebra-gb-selected | goldilocks/mq-full-16-s0 | 32 | 0 | 0/0 | 1.0% | 0.0% | 0.0% | 7189304 | 7.34 | 1149206 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
