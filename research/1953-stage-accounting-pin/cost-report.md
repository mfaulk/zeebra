# bench-job 169ab7b55895 (publication)

## Provenance

- issue #1953, agent `agent-aa606513e76e7f598@research/1953-stage-accounting-pin`; stop: complete
- manifest `169ab7b558951eeb28d584d56a1711744276c8b65ab5571425e2837a475c918e`, journal `f11c76c81ef1c23949d90265a518e1eb8bb539a90def8f1a3ba7d2eacd9a3aa6`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 80, sampled 40), median clock (kHz) gf31/mq-dense-20-s20@32w/off/perf-cycles 3503220, gf31/mq-dense-20-s20@32w/on/perf-cycles 3495456, gf31/mq-dense-20-s20@32w/plain 1506168, gf31/mq-dense-20-s20@8w/off/perf-cycles 3921932, gf31/mq-dense-20-s20@8w/on/perf-cycles 3922987, gf31/mq-dense-20-s20@8w/plain 1433184, goldilocks/mq-full-13-s0@32w/off/perf-cycles 3736649, goldilocks/mq-full-13-s0@32w/on/perf-cycles 3725602, goldilocks/mq-full-13-s0@32w/plain 1471829, goldilocks/mq-full-13-s0@8w/off/perf-cycles 3936638, goldilocks/mq-full-13-s0@8w/on/perf-cycles 3934887, goldilocks/mq-full-13-s0@8w/plain 1433184

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| off | `e053ca4a521c` | `7ea0ec61bee41cf8` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| on | `e053ca4a521c` | `7ea0ec61bee41cf8` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |
| plain | `e053ca4a521c` | `6f4cb23a53b7a954` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

120 attempts: ok 120; contaminated 22 (excluded from timing); complete; inconclusive ratios 2.

## Selection outcomes (selection-outcome-v1)

completed-unverified 80, unsupported 40. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 71, infrastructure-failure 9, unsupported-capability 40.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| gf31/mq-dense-20-s20 | 8 | off | 10 | 12,814.55 | 747.8 |
| gf31/mq-dense-20-s20 | 8 | on | 10 | 12,792.13 | 720.4 |
| gf31/mq-dense-20-s20 | 32 | off | 8 | 5,371.65 | 890.3 |
| gf31/mq-dense-20-s20 | 32 | on | 9 | 5,371.21 | 888.4 |
| goldilocks/mq-full-13-s0 | 8 | off | 10 | 28,506.93 | 2858.7 |
| goldilocks/mq-full-13-s0 | 8 | on | 10 | 28,551.72 | 2859.4 |
| goldilocks/mq-full-13-s0 | 32 | off | 8 | 16,351.58 | 2850.4 |
| goldilocks/mq-full-13-s0 | 32 | on | 6 | 16,392.94 | 2850.6 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- gf31/mq-dense-20-s20 off: 8w 12,814.55 (1.00x), 32w 5,371.65 (2.39x)
- gf31/mq-dense-20-s20 on: 8w 12,792.13 (1.00x), 32w 5,371.21 (2.38x)
- goldilocks/mq-full-13-s0 off: 8w 28,506.93 (1.00x), 32w 16,351.58 (1.74x)
- goldilocks/mq-full-13-s0 on: 8w 28,551.72 (1.00x), 32w 16,392.94 (1.74x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
| gf31/mq-dense-20-s20 | 8 | on ÷ off | 10 | 1.000 [0.995, 1.001] | 1.005 | inconclusive (imprecise; extend once) |
| gf31/mq-dense-20-s20 | 32 | on ÷ off | 7 | 1.003 [0.983, 1.012] | 1.005 | stopped (n = 7 < 9) |
| goldilocks/mq-full-13-s0 | 8 | on ÷ off | 10 | 1.000 [0.997, 1.005] | 1.005 | inconclusive (imprecise; extend once) |
| goldilocks/mq-full-13-s0 | 32 | on ÷ off | 5 | 1.008 [0.997, 1.016] | 1.005 | stopped (n = 5 < 9) |

## Verification

- gf31/mq-dense-20-s20: consistent (ad533735dd05288c)
- goldilocks/mq-full-13-s0: consistent (2dc00d9b829a6360)
- `169ab7b55895:2:0` plain goldilocks/mq-full-13-s0 @8 rep 0: ok, contaminated
- `169ab7b55895:4:0` on goldilocks/mq-full-13-s0 @32 rep 0: ok, contaminated
- `169ab7b55895:11:0` plain gf31/mq-dense-20-s20 @32 rep 0: ok, contaminated
- `169ab7b55895:15:0` on goldilocks/mq-full-13-s0 @32 rep 1: ok, contaminated
- `169ab7b55895:16:0` plain goldilocks/mq-full-13-s0 @32 rep 1: ok, contaminated
- `169ab7b55895:19:0` plain gf31/mq-dense-20-s20 @8 rep 1: ok, contaminated
- `169ab7b55895:21:0` on gf31/mq-dense-20-s20 @32 rep 1: ok, contaminated
- `169ab7b55895:27:0` plain goldilocks/mq-full-13-s0 @32 rep 2: ok, contaminated
- `169ab7b55895:33:0` plain gf31/mq-dense-20-s20 @32 rep 2: ok, contaminated
- `169ab7b55895:39:0` off goldilocks/mq-full-13-s0 @32 rep 3: ok, contaminated
- `169ab7b55895:40:0` on goldilocks/mq-full-13-s0 @32 rep 3: ok, contaminated
- `169ab7b55895:45:0` off gf31/mq-dense-20-s20 @32 rep 3: ok, contaminated
- `169ab7b55895:51:0` on goldilocks/mq-full-13-s0 @32 rep 4: ok, contaminated
- `169ab7b55895:55:0` plain gf31/mq-dense-20-s20 @8 rep 4: ok, contaminated
- `169ab7b55895:58:0` plain gf31/mq-dense-20-s20 @32 rep 4: ok, contaminated
- `169ab7b55895:69:0` plain gf31/mq-dense-20-s20 @32 rep 5: ok, contaminated
- `169ab7b55895:77:0` plain goldilocks/mq-full-13-s0 @32 rep 6: ok, contaminated
- `169ab7b55895:89:0` off goldilocks/mq-full-13-s0 @32 rep 7: ok, contaminated
- `169ab7b55895:94:0` plain gf31/mq-dense-20-s20 @32 rep 7: ok, contaminated
- `169ab7b55895:95:0` off gf31/mq-dense-20-s20 @32 rep 7: ok, contaminated
- `169ab7b55895:99:0` plain goldilocks/mq-full-13-s0 @32 rep 8: ok, contaminated
- `169ab7b55895:105:0` plain gf31/mq-dense-20-s20 @32 rep 8: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `169ab7b55895:0:0` | off | goldilocks/mq-full-13-s0 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 649 | 0 | — |
| `169ab7b55895:1:0` | on | goldilocks/mq-full-13-s0 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 670 | 0 | — |
| `169ab7b55895:2:0` | plain | goldilocks/mq-full-13-s0 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.01 | 1 | 0 | — |
| `169ab7b55895:3:0` | off | goldilocks/mq-full-13-s0 | 32 | 0 | 0/0 | 0.4% | 0.0% | 0.0% | 0 | 2.94 | 17742 | 0 | — |
| `169ab7b55895:4:0` | on | goldilocks/mq-full-13-s0 | 32 | 0 | 0/0 | 1.5% | 0.0% | 0.0% | 0 | 2.90 | 70629 | 0 | python3 |
| `169ab7b55895:5:0` | plain | goldilocks/mq-full-13-s0 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.02 | 1 | 0 | python3 |
| `169ab7b55895:6:0` | off | gf31/mq-dense-20-s20 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.66 | 397 | 0 | — |
| `169ab7b55895:7:0` | on | gf31/mq-dense-20-s20 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.65 | 405 | 0 | — |
| `169ab7b55895:8:0` | plain | gf31/mq-dense-20-s20 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.95 | 1 | 0 | — |
| `169ab7b55895:9:0` | off | gf31/mq-dense-20-s20 | 32 | 0 | 0/0 | 0.7% | 0.0% | 0.0% | 0 | 4.56 | 13720 | 0 | — |
| `169ab7b55895:10:0` | on | gf31/mq-dense-20-s20 | 32 | 0 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 4.53 | 15967 | 0 | — |
| `169ab7b55895:11:0` | plain | gf31/mq-dense-20-s20 | 32 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.84 | 0 | 0 | python3 |
| `169ab7b55895:12:0` | on | goldilocks/mq-full-13-s0 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.94 | 661 | 0 | — |
| `169ab7b55895:13:0` | plain | goldilocks/mq-full-13-s0 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.05 | 4 | 0 | — |
| `169ab7b55895:14:0` | off | goldilocks/mq-full-13-s0 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 688 | 0 | — |
| `169ab7b55895:15:0` | on | goldilocks/mq-full-13-s0 | 32 | 1 | 0/0 | 0.4% | 0.0% | 0.0% | 0 | 2.83 | 30771 | 0 | python3 |
| `169ab7b55895:16:0` | plain | goldilocks/mq-full-13-s0 | 32 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.52 | 1 | 0 | python3 |
| `169ab7b55895:17:0` | off | goldilocks/mq-full-13-s0 | 32 | 1 | 0/0 | 0.9% | 0.0% | 0.0% | 0 | 2.87 | 53191 | 0 | python3 |
| `169ab7b55895:18:0` | on | gf31/mq-dense-20-s20 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.65 | 352 | 0 | — |
| `169ab7b55895:19:0` | plain | gf31/mq-dense-20-s20 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.97 | 2 | 0 | — |
| `169ab7b55895:20:0` | off | gf31/mq-dense-20-s20 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.63 | 409 | 0 | — |
| `169ab7b55895:21:0` | on | gf31/mq-dense-20-s20 | 32 | 1 | 0/0 | 2.5% | 0.0% | 0.0% | 0 | 4.89 | 72884 | 0 | python3 |
| `169ab7b55895:22:0` | plain | gf31/mq-dense-20-s20 | 32 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.02 | 1 | 0 | — |
| `169ab7b55895:23:0` | off | gf31/mq-dense-20-s20 | 32 | 1 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 4.52 | 5196 | 0 | — |
| `169ab7b55895:24:0` | plain | goldilocks/mq-full-13-s0 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.13 | 2 | 0 | — |
| `169ab7b55895:25:0` | off | goldilocks/mq-full-13-s0 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.13 | 678 | 0 | — |
| `169ab7b55895:26:0` | on | goldilocks/mq-full-13-s0 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 694 | 0 | — |
| `169ab7b55895:27:0` | plain | goldilocks/mq-full-13-s0 | 32 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.38 | 1 | 0 | python3 |
| `169ab7b55895:28:0` | off | goldilocks/mq-full-13-s0 | 32 | 2 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 2.93 | 42874 | 0 | python3 |
| `169ab7b55895:29:0` | on | goldilocks/mq-full-13-s0 | 32 | 2 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 2.96 | 53488 | 0 | — |
| `169ab7b55895:30:0` | plain | gf31/mq-dense-20-s20 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 4 | 0 | — |
| `169ab7b55895:31:0` | off | gf31/mq-dense-20-s20 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.68 | 380 | 0 | — |
| `169ab7b55895:32:0` | on | gf31/mq-dense-20-s20 | 8 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.63 | 409 | 0 | — |
| `169ab7b55895:33:0` | plain | gf31/mq-dense-20-s20 | 32 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.12 | 0 | 0 | python3 |
| `169ab7b55895:34:0` | off | gf31/mq-dense-20-s20 | 32 | 2 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 4.43 | 2464 | 0 | — |
| `169ab7b55895:35:0` | on | gf31/mq-dense-20-s20 | 32 | 2 | 0/0 | 2.3% | 0.0% | 0.0% | 0 | 4.66 | 62664 | 0 | python3 |
| `169ab7b55895:36:0` | off | goldilocks/mq-full-13-s0 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 642 | 0 | — |
| `169ab7b55895:37:0` | on | goldilocks/mq-full-13-s0 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.17 | 599 | 0 | — |
| `169ab7b55895:38:0` | plain | goldilocks/mq-full-13-s0 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.22 | 2 | 0 | — |
| `169ab7b55895:39:0` | off | goldilocks/mq-full-13-s0 | 32 | 3 | 0/0 | 0.4% | 0.0% | 0.0% | 0 | 2.84 | 21676 | 0 | python3 |
| `169ab7b55895:40:0` | on | goldilocks/mq-full-13-s0 | 32 | 3 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 3.28 | 26931 | 0 | python3 |
| `169ab7b55895:41:0` | plain | goldilocks/mq-full-13-s0 | 32 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.00 | 0 | 0 | — |
| `169ab7b55895:42:0` | off | gf31/mq-dense-20-s20 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.68 | 406 | 0 | — |
| `169ab7b55895:43:0` | on | gf31/mq-dense-20-s20 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.68 | 412 | 0 | — |
| `169ab7b55895:44:0` | plain | gf31/mq-dense-20-s20 | 8 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.02 | 2 | 0 | — |
| `169ab7b55895:45:0` | off | gf31/mq-dense-20-s20 | 32 | 3 | 0/0 | 1.0% | 0.0% | 0.0% | 0 | 4.94 | 34362 | 0 | python3 |
| `169ab7b55895:46:0` | on | gf31/mq-dense-20-s20 | 32 | 3 | 0/0 | 1.0% | 0.0% | 0.0% | 0 | 4.50 | 18219 | 0 | — |
| `169ab7b55895:47:0` | plain | gf31/mq-dense-20-s20 | 32 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.08 | 2 | 0 | — |
| `169ab7b55895:48:0` | on | goldilocks/mq-full-13-s0 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 633 | 0 | — |
| `169ab7b55895:49:0` | plain | goldilocks/mq-full-13-s0 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.00 | 1 | 0 | — |
| `169ab7b55895:50:0` | off | goldilocks/mq-full-13-s0 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.94 | 641 | 0 | — |
| `169ab7b55895:51:0` | on | goldilocks/mq-full-13-s0 | 32 | 4 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 2.83 | 18876 | 0 | — |
| `169ab7b55895:52:0` | plain | goldilocks/mq-full-13-s0 | 32 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.00 | 0 | 0 | — |
| `169ab7b55895:53:0` | off | goldilocks/mq-full-13-s0 | 32 | 4 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 2.84 | 19034 | 0 | — |
| `169ab7b55895:54:0` | on | gf31/mq-dense-20-s20 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.69 | 388 | 0 | — |
| `169ab7b55895:55:0` | plain | gf31/mq-dense-20-s20 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.01 | 3 | 0 | — |
| `169ab7b55895:56:0` | off | gf31/mq-dense-20-s20 | 8 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.66 | 409 | 0 | — |
| `169ab7b55895:57:0` | on | gf31/mq-dense-20-s20 | 32 | 4 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 4.62 | 16579 | 0 | python3 |
| `169ab7b55895:58:0` | plain | gf31/mq-dense-20-s20 | 32 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.02 | 0 | 0 | python3 |
| `169ab7b55895:59:0` | off | gf31/mq-dense-20-s20 | 32 | 4 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 4.67 | 13096 | 0 | python3 |
| `169ab7b55895:60:0` | plain | goldilocks/mq-full-13-s0 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.14 | 4 | 0 | — |
| `169ab7b55895:61:0` | off | goldilocks/mq-full-13-s0 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 654 | 0 | — |
| `169ab7b55895:62:0` | on | goldilocks/mq-full-13-s0 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.94 | 710 | 0 | — |
| `169ab7b55895:63:0` | plain | goldilocks/mq-full-13-s0 | 32 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.01 | 0 | 0 | — |
| `169ab7b55895:64:0` | off | goldilocks/mq-full-13-s0 | 32 | 5 | 0/0 | 0.4% | 0.0% | 0.0% | 0 | 2.86 | 35215 | 0 | — |
| `169ab7b55895:65:0` | on | goldilocks/mq-full-13-s0 | 32 | 5 | 0/0 | 0.9% | 0.0% | 0.0% | 0 | 2.88 | 33099 | 0 | — |
| `169ab7b55895:66:0` | plain | gf31/mq-dense-20-s20 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.01 | 3 | 0 | — |
| `169ab7b55895:67:0` | off | gf31/mq-dense-20-s20 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.65 | 429 | 0 | — |
| `169ab7b55895:68:0` | on | gf31/mq-dense-20-s20 | 8 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.67 | 377 | 0 | — |
| `169ab7b55895:69:0` | plain | gf31/mq-dense-20-s20 | 32 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.00 | 0 | 0 | python3 |
| `169ab7b55895:70:0` | off | gf31/mq-dense-20-s20 | 32 | 5 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 4.41 | 4682 | 0 | — |
| `169ab7b55895:71:0` | on | gf31/mq-dense-20-s20 | 32 | 5 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 4.57 | 5264 | 0 | — |
| `169ab7b55895:72:0` | off | goldilocks/mq-full-13-s0 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 619 | 0 | — |
| `169ab7b55895:73:0` | on | goldilocks/mq-full-13-s0 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 679 | 0 | — |
| `169ab7b55895:74:0` | plain | goldilocks/mq-full-13-s0 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 2.01 | 3 | 0 | — |
| `169ab7b55895:75:0` | off | goldilocks/mq-full-13-s0 | 32 | 6 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 3.04 | 16823 | 0 | — |
| `169ab7b55895:76:0` | on | goldilocks/mq-full-13-s0 | 32 | 6 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 2.56 | 42454 | 0 | python3 |
| `169ab7b55895:77:0` | plain | goldilocks/mq-full-13-s0 | 32 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.02 | 1 | 0 | python3 |
| `169ab7b55895:78:0` | off | gf31/mq-dense-20-s20 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.69 | 434 | 0 | — |
| `169ab7b55895:79:0` | on | gf31/mq-dense-20-s20 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.66 | 402 | 0 | — |
| `169ab7b55895:80:0` | plain | gf31/mq-dense-20-s20 | 8 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.65 | 3 | 0 | — |
| `169ab7b55895:81:0` | off | gf31/mq-dense-20-s20 | 32 | 6 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 4.47 | 9089 | 0 | — |
| `169ab7b55895:82:0` | on | gf31/mq-dense-20-s20 | 32 | 6 | 0/0 | 1.3% | 0.0% | 0.0% | 0 | 4.67 | 3029 | 0 | python3 |
| `169ab7b55895:83:0` | plain | gf31/mq-dense-20-s20 | 32 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 1.89 | 1 | 0 | python3 |
| `169ab7b55895:84:0` | on | goldilocks/mq-full-13-s0 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.11 | 660 | 0 | — |
| `169ab7b55895:85:0` | plain | goldilocks/mq-full-13-s0 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 1 | 0 | — |
| `169ab7b55895:86:0` | off | goldilocks/mq-full-13-s0 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.13 | 633 | 0 | — |
| `169ab7b55895:87:0` | on | goldilocks/mq-full-13-s0 | 32 | 7 | 0/0 | 0.5% | 0.0% | 0.0% | 0 | 2.92 | 33934 | 0 | — |
| `169ab7b55895:88:0` | plain | goldilocks/mq-full-13-s0 | 32 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 0 | 0 | — |
| `169ab7b55895:89:0` | off | goldilocks/mq-full-13-s0 | 32 | 7 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 3.15 | 27341 | 0 | python3 |
| `169ab7b55895:90:0` | on | gf31/mq-dense-20-s20 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.65 | 363 | 0 | — |
| `169ab7b55895:91:0` | plain | gf31/mq-dense-20-s20 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 2 | 0 | — |
| `169ab7b55895:92:0` | off | gf31/mq-dense-20-s20 | 8 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.66 | 368 | 0 | — |
| `169ab7b55895:93:0` | on | gf31/mq-dense-20-s20 | 32 | 7 | 0/0 | 1.3% | 0.0% | 0.0% | 0 | 4.62 | 30032 | 0 | python3 |
| `169ab7b55895:94:0` | plain | gf31/mq-dense-20-s20 | 32 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 1 | 0 | python3 |
| `169ab7b55895:95:0` | off | gf31/mq-dense-20-s20 | 32 | 7 | 0/0 | 1.6% | 0.0% | 0.0% | 0 | 4.67 | 8037 | 0 | python3 |
| `169ab7b55895:96:0` | plain | goldilocks/mq-full-13-s0 | 8 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 3 | 0 | — |
| `169ab7b55895:97:0` | off | goldilocks/mq-full-13-s0 | 8 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.94 | 642 | 0 | — |
| `169ab7b55895:98:0` | on | goldilocks/mq-full-13-s0 | 8 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 572 | 0 | — |
| `169ab7b55895:99:0` | plain | goldilocks/mq-full-13-s0 | 32 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.13 | 1 | 0 | python3 |
| `169ab7b55895:100:0` | off | goldilocks/mq-full-13-s0 | 32 | 8 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 2.85 | 33333 | 0 | — |
| `169ab7b55895:101:0` | on | goldilocks/mq-full-13-s0 | 32 | 8 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 3.06 | 40978 | 0 | — |
| `169ab7b55895:102:0` | plain | gf31/mq-dense-20-s20 | 8 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 1 | 0 | — |
| `169ab7b55895:103:0` | off | gf31/mq-dense-20-s20 | 8 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.64 | 342 | 0 | — |
| `169ab7b55895:104:0` | on | gf31/mq-dense-20-s20 | 8 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.66 | 394 | 0 | — |
| `169ab7b55895:105:0` | plain | gf31/mq-dense-20-s20 | 32 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.11 | 0 | 0 | python3 |
| `169ab7b55895:106:0` | off | gf31/mq-dense-20-s20 | 32 | 8 | 0/0 | 1.4% | 0.0% | 0.0% | 0 | 4.72 | 29541 | 0 | python3 |
| `169ab7b55895:107:0` | on | gf31/mq-dense-20-s20 | 32 | 8 | 0/0 | 0.9% | 0.0% | 0.0% | 0 | 4.48 | 9398 | 0 | python3 |
| `169ab7b55895:108:0` | off | goldilocks/mq-full-13-s0 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 603 | 0 | — |
| `169ab7b55895:109:0` | on | goldilocks/mq-full-13-s0 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 598 | 0 | xfsaild/nvme0n1p1 |
| `169ab7b55895:110:0` | plain | goldilocks/mq-full-13-s0 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.03 | 2 | 0 | — |
| `169ab7b55895:111:0` | off | goldilocks/mq-full-13-s0 | 32 | 9 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 2.66 | 16514 | 0 | — |
| `169ab7b55895:112:0` | on | goldilocks/mq-full-13-s0 | 32 | 9 | 0/0 | 1.8% | 0.0% | 0.0% | 0 | 2.94 | 99615 | 0 | python3 |
| `169ab7b55895:113:0` | plain | goldilocks/mq-full-13-s0 | 32 | 9 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.01 | 1 | 0 | — |
| `169ab7b55895:114:0` | off | gf31/mq-dense-20-s20 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.65 | 401 | 0 | — |
| `169ab7b55895:115:0` | on | gf31/mq-dense-20-s20 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.62 | 349 | 0 | — |
| `169ab7b55895:116:0` | plain | gf31/mq-dense-20-s20 | 8 | 9 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.49 | 3 | 0 | — |
| `169ab7b55895:117:0` | off | gf31/mq-dense-20-s20 | 32 | 9 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 4.50 | 19571 | 0 | — |
| `169ab7b55895:118:0` | on | gf31/mq-dense-20-s20 | 32 | 9 | 0/0 | 0.6% | 0.0% | 0.0% | 0 | 4.49 | 16566 | 0 | — |
| `169ab7b55895:119:0` | plain | gf31/mq-dense-20-s20 | 32 | 9 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.02 | 0 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
