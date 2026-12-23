# bench-job 723e15cc1b54 (publication)

## Provenance

- issue #2138, agent `agent-ab6f23465b6f9a2e5@m44-f-2159-queue`; stop: aggregate-wall
- resumed after cancelled (stopped 2026-12-22T17:58:50+00:00, resumed 2026-12-22T18:01:30+00:00)
- manifest `723e15cc1b54f37e01333ac2a2181fb9042f39db3083d7818a69462639b8ff56`, journal `80f60d3fb6cf5bc442f1961ca3c1c0f469df4d71dfec6e050a5020b6c36d539d`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per —, median clock (kHz) —

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-air-gb-selected-w16 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| grobx-lex-selected-w8 | `0ac297af76c5` | `9d23bd7193018b87` | release | thin LTO, codegen-units 16, -C target-cpu=x86-64-v3 | no stamp |
| grobx-gb-selected-w16 | `9b61b17146f9` | `58ac8f0976b1b8ec` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

5 attempts: cancelled 1, failed 1, ok 3; contaminated 0 (excluded from timing); stopped before complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 2, timeout 1, process-failure 1, not-run 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 2, infrastructure-failure 2, timeout 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| babybear/poseidon2-air-chain-4 | 16 | grobx-air-gb-selected-w16 | 1 | 39,475.19 | 43024.2 |
| goldilocks/mq-full-16-s0 | 16 | grobx-gb-selected-w16 | 1 | 10,970,919.83 | 132040.4 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- babybear/poseidon2-air-chain-4 grobx-air-gb-selected-w16: 16w 39,475.19 (1.00x)
- goldilocks/mq-full-16-s0 grobx-gb-selected-w16: 16w 10,970,919.83 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- babybear/poseidon2-air-chain-4: consistent (c6e78a0f94139b9d)
- goldilocks/mq-full-16-s0: consistent (a49161108f7bc62c)
- `723e15cc1b54:0:0` grobx-air-gb-selected-w16 babybear/poseidon2-air-chain-3 @16 rep 0: failed
- `723e15cc1b54:1:0` grobx-air-gb-selected-w16 babybear/poseidon2-air-chain-4 @16 rep 0: cancelled

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `723e15cc1b54:0:0` | grobx-air-gb-selected-w16 | babybear/poseidon2-air-chain-3 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 309 | 0 | — |
| `723e15cc1b54:1:0` | grobx-air-gb-selected-w16 | babybear/poseidon2-air-chain-4 | 16 | 0 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 0.87 | 54 | 0 | — |
| `723e15cc1b54:1:1` | grobx-air-gb-selected-w16 | babybear/poseidon2-air-chain-4 | 16 | 0 | 0/0 | 0.2% | 0.0% | 0.0% | 0 | 1.07 | 737 | 0 | — |
| `723e15cc1b54:2:0` | grobx-lex-selected-w8 | w59/feistel-mimc-r10 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 209535 | 0 | — |
| `723e15cc1b54:3:0` | grobx-gb-selected-w16 | goldilocks/mq-full-16-s0 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.52 | 764194 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
