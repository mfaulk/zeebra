# bench-job e8b2d4dbd9d5 (publication)

## Provenance

- issue #2278, agent `agent-a3c1eaa8368dcd564@worktree-agent-a3c1eaa8368dcd564`; stop: complete
- manifest `e8b2d4dbd9d55f2cf62c56bdea2df95ad4e839ae146c8009c83fa3b40a65b85f`, journal `c280fd4ff4ee19e927c9969233451993b4f8fbb5cd50b8b9fa3f1de87b9fe26a`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) goldilocks/bilinear-8x8-s1@32w/zeebra-gb-selected/perf-cycles 1446791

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
| goldilocks/bilinear-8x8-s1 | 32 | zeebra-gb-selected | 1 | 2,722,870.79 | 34285.8 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/bilinear-8x8-s1 zeebra-gb-selected: 32w 2,722,870.79 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- goldilocks/bilinear-8x8-s1: consistent (91fbdf8d176d751e)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `e8b2d4dbd9d5:0:0` | zeebra-gb-selected | goldilocks/bilinear-8x8-s1 | 32 | 0 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 7.76 | 15951162 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
