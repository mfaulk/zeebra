# bench-job dc361ade35b5 (publication)

## Provenance

- issue #2136, agent `agent-a38cbdfd273d9af05@research/2136-stage`; stop: complete
- manifest `dc361ade35b54892838f14bd680c021f1b7183cc85601a18b8e6e82abfb066d7`, journal `dad26379892642ae6fbad4af0d96e38cf596845a1838c1b0620a680122c29eef`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 12), median clock (kHz) goldilocks/poseidon2-rf2-rp3-s0@32w/main-fit-fl/perf-cycles 3886603, goldilocks/poseidon2-rf2-rp3-s0@32w/main-fit/perf-cycles 3820475, goldilocks/poseidon2-rf2-rp3-s0@32w/main-shipped/perf-cycles 3825980, goldilocks/poseidon2-rf2-rp3-s0@32w/z0-shipped/perf-cycles 3836859

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| z0-shipped | `9b61b17146f9` | `61f7bcd6325621e3` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| main-shipped | `7e10f19d521d` | `426c708edf586d59` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C link-arg=-fuse-ld=mold -C target-cpu=x86-64-v3 -C target-cpu=x86-64-v3` |
| main-fit | `7e10f19d521d` | `426c708edf586d59` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C link-arg=-fuse-ld=mold -C target-cpu=x86-64-v3 -C target-cpu=x86-64-v3` |
| main-fit-fl | `7e10f19d521d` | `426c708edf586d59` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C link-arg=-fuse-ld=mold -C target-cpu=x86-64-v3 -C target-cpu=x86-64-v3` |

## Attempts

12 attempts: ok 12; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 12. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 12.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | z0-shipped | 3 | 127,458.05 | 7787.0 |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-shipped | 3 | 117,449.50 | 7804.6 |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-fit | 3 | 117,160.34 | 7813.1 |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-fit-fl | 3 | 131,282.64 | 8183.9 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/poseidon2-rf2-rp3-s0 main-fit: 32w 117,160.34 (1.00x)
- goldilocks/poseidon2-rf2-rp3-s0 main-fit-fl: 32w 131,282.64 (1.00x)
- goldilocks/poseidon2-rf2-rp3-s0 main-shipped: 32w 117,449.50 (1.00x)
- goldilocks/poseidon2-rf2-rp3-s0 z0-shipped: 32w 127,458.05 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-shipped ÷ z0-shipped | 3 | 0.924 [0.910, 0.932] | 1.05 | stopped (n = 3 < 9) |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-fit ÷ z0-shipped | 3 | 0.919 [0.919, 0.929] | 1.05 | stopped (n = 3 < 9) |
| goldilocks/poseidon2-rf2-rp3-s0 | 32 | main-fit-fl ÷ z0-shipped | 3 | 1.030 [1.027, 1.050] | 1.05 | stopped (n = 3 < 9) |

## Verification

- goldilocks/poseidon2-rf2-rp3-s0: consistent (063b306bfd18288f)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `dc361ade35b5:0:0` | z0-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 0 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 5.41 | 16867 | 0 | — |
| `dc361ade35b5:1:0` | main-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 0 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 5.80 | 17281 | 0 | — |
| `dc361ade35b5:2:0` | main-fit | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 0 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.86 | 17941 | 0 | btrfs-transaction |
| `dc361ade35b5:3:0` | main-fit-fl | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 0 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 6.00 | 21750 | 0 | — |
| `dc361ade35b5:4:0` | main-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 1 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.88 | 17893 | 0 | — |
| `dc361ade35b5:5:0` | main-fit | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 1 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.81 | 17785 | 0 | — |
| `dc361ade35b5:6:0` | main-fit-fl | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 1 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 6.00 | 21066 | 0 | — |
| `dc361ade35b5:7:0` | z0-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 1 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 5.45 | 17103 | 0 | — |
| `dc361ade35b5:8:0` | main-fit | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 2 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 5.86 | 16835 | 0 | — |
| `dc361ade35b5:9:0` | main-fit-fl | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 2 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.97 | 20363 | 0 | — |
| `dc361ade35b5:10:0` | z0-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 2 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.48 | 17619 | 0 | — |
| `dc361ade35b5:11:0` | main-shipped | goldilocks/poseidon2-rf2-rp3-s0 | 32 | 2 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 5.85 | 17166 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
