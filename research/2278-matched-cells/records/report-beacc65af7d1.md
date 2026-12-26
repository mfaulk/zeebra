# bench-job beacc65af7d1 (publication)

## Provenance

- issue #2278, agent `agent-a3c1eaa8368dcd564@worktree-agent-a3c1eaa8368dcd564`; stop: complete
- manifest `beacc65af7d1e5e366cef06201bfeb047ddb4f3ef2ff8214b12a5e316c905500`, journal `49fb8aafc45f3234e67751764ba49e5457177e6ce22f9d9eaaa07ccb75927cfe`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 2), median clock (kHz) goldilocks/pt-poseidon2-rf2-rp3-s0@32w/zeebra-point-selected/perf-cycles 3878402

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| zeebra-point-selected | `1d0cf1e03a39` | `3ae82ea448738f91` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

2 attempts: ok 2; contaminated 1 (excluded from timing), session VOID; complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 2. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 1, infrastructure-failure 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | zeebra-point-selected | 1 | 243,492.39 | 7766.5 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/pt-poseidon2-rf2-rp3-s0 zeebra-point-selected: 32w 243,492.39 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

No child reported a basis digest.
- `beacc65af7d1:0:0` zeebra-point-selected goldilocks/pt-poseidon2-rf2-rp3-s0 @32 rep 0: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `beacc65af7d1:0:0` | zeebra-point-selected | goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | 0 | 1/0 | 0.5% | 0.0% | 0.0% | 0 | 5.52 | 19875 | 0 | — |
| `beacc65af7d1:1:0` | zeebra-point-selected | goldilocks/pt-poseidon2-rf2-rp3-s0 | 32 | 1 | 0/0 | 3.4% | 0.0% | 0.0% | 0 | 6.68 | 95412 | 0 | python3 |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
