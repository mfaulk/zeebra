# bench-job 6e6aea9518de (publication)

## Provenance

- issue #2278, agent `agent-a134e39b23a365247@worktree-agent-a134e39b23a365247`; stop: aggregate-wall
- manifest `6e6aea9518deca56ae01d3fe1bf53f84a0992cceb50869b06e0fde829fb301cd`, journal `bfa4bb35117cfebf94190e16031d6c2abdc5ab2aaa68235cd76e412ae645b494`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per —, median clock (kHz) —

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-gb-selected | `559a2b7f` | `7256d4c490605582` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| msolve-gb-selected | `559a2b7f` | `7256d4c490605582` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| msolve-f4-gb-selected | `559a2b7f` | `7256d4c490605582` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

1 attempts: ok 1; contaminated 0 (excluded from timing); stopped before complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/bilinear-8x8-s1 | 32 | grobx-gb-selected | 1 | 9,743,727.39 | 17178.1 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/bilinear-8x8-s1 grobx-gb-selected: 32w 9,743,727.39 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- goldilocks/bilinear-8x8-s1: consistent (91fbdf8d176d751e)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `6e6aea9518de:0:0` | grobx-gb-selected | goldilocks/bilinear-8x8-s1 | 32 | 0 | 0/0 | 1.5% | 0.0% | 0.0% | 0 | 6.59 | 159171606 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
