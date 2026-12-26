# bench-job c462ba7f33ff (publication)

## Provenance

- issue #2278, agent `agent-a3c1eaa8368dcd564@worktree-agent-a3c1eaa8368dcd564`; stop: complete
- manifest `c462ba7f33ff504c7e3439d6bb7eec74613072a4665926d089ef5c28cfd17e57`, journal `920d8415b13aa785b85fe70403c89ce8aff57775a2ec8d114b76287e920a6cd8`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 3), median clock (kHz) w59/feistel-mimc-r10@32w/zeebra-lex-selected/perf-cycles 3836749

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| zeebra-lex-selected | `1d0cf1e03a39` | `3ae82ea448738f91` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

3 attempts: ok 3; contaminated 1 (excluded from timing), session VOID; complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 3. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 2, infrastructure-failure 1.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| w59/feistel-mimc-r10 | 32 | zeebra-lex-selected | 2 | 17,877.82 | 97.4 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- w59/feistel-mimc-r10 zeebra-lex-selected: 32w 17,877.82 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- w59/feistel-mimc-r10: consistent (0cf2f7eac5f1c379)
- `c462ba7f33ff:2:0` zeebra-lex-selected w59/feistel-mimc-r10 @32 rep 2: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `c462ba7f33ff:0:0` | zeebra-lex-selected | w59/feistel-mimc-r10 | 32 | 0 | 0/0 | 0.4% | 0.0% | 0.0% | 0 | 1.91 | 192 | 0 | — |
| `c462ba7f33ff:1:0` | zeebra-lex-selected | w59/feistel-mimc-r10 | 32 | 1 | 0/0 | 1.7% | 0.0% | 0.0% | 0 | 2.36 | 3729 | 0 | — |
| `c462ba7f33ff:2:0` | zeebra-lex-selected | w59/feistel-mimc-r10 | 32 | 2 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 2.34 | 3375 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
