# bench-job 0a5174d0cd38 (publication)

## Provenance

- issue #2278, agent `agent-a134e39b23a365247@worktree-agent-a134e39b23a365247`; stop: complete
- manifest `0a5174d0cd384f7da1943a07d9adfe46d200f3fe6fcdb3c9a353c9ade30610f4`, journal `c8d21a8b6378c8595e3ad56ff50472868e2bc7caa342b0f32bc7d434b9e7d1b3`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 1), median clock (kHz) goldilocks/pt-poseidon2-rf2-rp3-s0@32w/grobx-lex-selected/perf-cycles 3815713

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| grobx-lex-selected | `e1933dcf2c1d` | `63bfe971bd0c44ca` | release | thin LTO, codegen-units 16, -C target-cpu=x86-64-v3 (the driver) | no stamp |

## Attempts

1 attempts: ok 1; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 1. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | grobx-lex-selected | 1 | 8,539,284.78 | 12439.3 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/pt-poseidon2-rf2-rp3-s0 grobx-lex-selected: 32w 8,539,284.78 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

No child reported a basis digest.

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `0a5174d0cd38:0:0` | grobx-lex-selected | goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | 0 | 0/0 | 0.3% | 0.0% | 0.1% | 0 | 1.46 | 4451634 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
