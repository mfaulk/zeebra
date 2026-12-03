# bench-job d5e55f705997 (publication)

## Provenance

- issue #1425, agent `typed-meandering-wave@m37`; stop: complete
- manifest `d5e55f7059977551a552fc3ad31b757accc8348354e2527356a95605e200dba4`, journal `480f450dc1b669d62dd9f4bac4a11df60f08b59f20df88f7523942a78a7a2d19`
- cpus 8-23, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 120), median clock (kHz) m31/eco-13@1w/z0/perf-cycles 4338393, m31/eco-13@1w/zf-columns/perf-cycles 4391990, m31/eco-13@1w/zf/perf-cycles 4357997, m31/gen-chandrasekhar-h-12@1w/z0/perf-cycles 4267003, m31/gen-chandrasekhar-h-12@1w/zf-columns/perf-cycles 4335364, m31/gen-chandrasekhar-h-12@1w/zf/perf-cycles 4238786, m31/gen-chandrasekhar-h-13@1w/z0/perf-cycles 4265457, m31/gen-chandrasekhar-h-13@1w/zf-columns/perf-cycles 4368296, m31/gen-chandrasekhar-h-13@1w/zf/perf-cycles 4274632, m31/katsura-12@1w/z0/perf-cycles 4260651, m31/katsura-12@1w/zf-columns/perf-cycles 4354657, m31/katsura-12@1w/zf/perf-cycles 4252403, w59/eco-13@1w/z0/perf-cycles 4361514, w59/eco-13@1w/zf-columns/perf-cycles 4411653, w59/eco-13@1w/zf/perf-cycles 4381235, w59/gen-chandrasekhar-h-12@1w/z0/perf-cycles 4292557, w59/gen-chandrasekhar-h-12@1w/zf-columns/perf-cycles 4364572, w59/gen-chandrasekhar-h-12@1w/zf/perf-cycles 4234046, w59/gen-chandrasekhar-h-13@1w/z0/perf-cycles 4319905, w59/gen-chandrasekhar-h-13@1w/zf-columns/perf-cycles 4377069, w59/gen-chandrasekhar-h-13@1w/zf/perf-cycles 4314246, w59/katsura-12@1w/z0/perf-cycles 4311802, w59/katsura-12@1w/zf-columns/perf-cycles 4369708, w59/katsura-12@1w/zf/perf-cycles 4303669

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| z0 | `3778ffd49baa` | `aeb06a50524bc36a` | release | thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| zf | `66549b2662f1` | `d7e914c53463e02e` | release | thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| zf-columns | `66549b2662f1` | `d7e914c53463e02e` | release | thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

120 attempts: ok 120; contaminated 0 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 120. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 120.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| m31/eco-13 | 1 | z0 | 5 | 7,313.97 | 393.0 |
| m31/eco-13 | 1 | zf | 5 | 7,039.78 | 268.3 |
| m31/eco-13 | 1 | zf-columns | 5 | 6,888.26 | 159.0 |
| m31/gen-chandrasekhar-h-12 | 1 | z0 | 5 | 4,823.07 | 419.2 |
| m31/gen-chandrasekhar-h-12 | 1 | zf | 5 | 4,681.81 | 421.4 |
| m31/gen-chandrasekhar-h-12 | 1 | zf-columns | 5 | 4,510.41 | 185.9 |
| m31/gen-chandrasekhar-h-13 | 1 | z0 | 5 | 22,586.31 | 1570.3 |
| m31/gen-chandrasekhar-h-13 | 1 | zf | 5 | 21,995.10 | 1573.8 |
| m31/gen-chandrasekhar-h-13 | 1 | zf-columns | 5 | 20,737.09 | 641.0 |
| m31/katsura-12 | 1 | z0 | 5 | 2,333.94 | 214.7 |
| m31/katsura-12 | 1 | zf | 5 | 2,231.83 | 218.2 |
| m31/katsura-12 | 1 | zf-columns | 5 | 2,132.27 | 106.3 |
| w59/eco-13 | 1 | z0 | 5 | 10,300.79 | 413.0 |
| w59/eco-13 | 1 | zf | 5 | 9,559.07 | 277.5 |
| w59/eco-13 | 1 | zf-columns | 5 | 9,441.34 | 126.4 |
| w59/gen-chandrasekhar-h-12 | 1 | z0 | 5 | 5,864.72 | 447.0 |
| w59/gen-chandrasekhar-h-12 | 1 | zf | 5 | 5,670.27 | 448.1 |
| w59/gen-chandrasekhar-h-12 | 1 | zf-columns | 5 | 5,401.28 | 214.7 |
| w59/gen-chandrasekhar-h-13 | 1 | z0 | 5 | 27,274.85 | 1669.4 |
| w59/gen-chandrasekhar-h-13 | 1 | zf | 5 | 26,784.07 | 1671.7 |
| w59/gen-chandrasekhar-h-13 | 1 | zf-columns | 5 | 25,900.26 | 735.5 |
| w59/katsura-12 | 1 | z0 | 5 | 3,555.21 | 225.4 |
| w59/katsura-12 | 1 | zf | 5 | 3,261.39 | 227.1 |
| w59/katsura-12 | 1 | zf-columns | 5 | 3,144.43 | 114.8 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- m31/eco-13 z0: 1w 7,313.97 (1.00x)
- m31/eco-13 zf: 1w 7,039.78 (1.00x)
- m31/eco-13 zf-columns: 1w 6,888.26 (1.00x)
- m31/gen-chandrasekhar-h-12 z0: 1w 4,823.07 (1.00x)
- m31/gen-chandrasekhar-h-12 zf: 1w 4,681.81 (1.00x)
- m31/gen-chandrasekhar-h-12 zf-columns: 1w 4,510.41 (1.00x)
- m31/gen-chandrasekhar-h-13 z0: 1w 22,586.31 (1.00x)
- m31/gen-chandrasekhar-h-13 zf: 1w 21,995.10 (1.00x)
- m31/gen-chandrasekhar-h-13 zf-columns: 1w 20,737.09 (1.00x)
- m31/katsura-12 z0: 1w 2,333.94 (1.00x)
- m31/katsura-12 zf: 1w 2,231.83 (1.00x)
- m31/katsura-12 zf-columns: 1w 2,132.27 (1.00x)
- w59/eco-13 z0: 1w 10,300.79 (1.00x)
- w59/eco-13 zf: 1w 9,559.07 (1.00x)
- w59/eco-13 zf-columns: 1w 9,441.34 (1.00x)
- w59/gen-chandrasekhar-h-12 z0: 1w 5,864.72 (1.00x)
- w59/gen-chandrasekhar-h-12 zf: 1w 5,670.27 (1.00x)
- w59/gen-chandrasekhar-h-12 zf-columns: 1w 5,401.28 (1.00x)
- w59/gen-chandrasekhar-h-13 z0: 1w 27,274.85 (1.00x)
- w59/gen-chandrasekhar-h-13 zf: 1w 26,784.07 (1.00x)
- w59/gen-chandrasekhar-h-13 zf-columns: 1w 25,900.26 (1.00x)
- w59/katsura-12 z0: 1w 3,555.21 (1.00x)
- w59/katsura-12 zf: 1w 3,261.39 (1.00x)
- w59/katsura-12 zf-columns: 1w 3,144.43 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
| m31/eco-13 | 1 | zf ÷ z0 | 5 | 0.959 [0.948, 0.967] | 1.02 | stopped (n = 5 < 9) |
| m31/eco-13 | 1 | zf-columns ÷ z0 | 5 | 0.936 [0.934, 0.949] | 1.02 | stopped (n = 5 < 9) |
| m31/gen-chandrasekhar-h-12 | 1 | zf ÷ z0 | 5 | 0.969 [0.961, 0.977] | 1.02 | stopped (n = 5 < 9) |
| m31/gen-chandrasekhar-h-12 | 1 | zf-columns ÷ z0 | 5 | 0.930 [0.920, 0.935] | 1.02 | stopped (n = 5 < 9) |
| m31/gen-chandrasekhar-h-13 | 1 | zf ÷ z0 | 5 | 0.974 [0.938, 1.012] | 1.02 | stopped (n = 5 < 9) |
| m31/gen-chandrasekhar-h-13 | 1 | zf-columns ÷ z0 | 5 | 0.916 [0.896, 0.928] | 1.02 | stopped (n = 5 < 9) |
| m31/katsura-12 | 1 | zf ÷ z0 | 5 | 0.954 [0.945, 0.962] | 1.02 | stopped (n = 5 < 9) |
| m31/katsura-12 | 1 | zf-columns ÷ z0 | 5 | 0.916 [0.911, 1.012] | 1.02 | stopped (n = 5 < 9) |
| w59/eco-13 | 1 | zf ÷ z0 | 5 | 0.928 [0.914, 0.931] | 1.02 | stopped (n = 5 < 9) |
| w59/eco-13 | 1 | zf-columns ÷ z0 | 5 | 0.920 [0.912, 0.966] | 1.02 | stopped (n = 5 < 9) |
| w59/gen-chandrasekhar-h-12 | 1 | zf ÷ z0 | 5 | 0.965 [0.952, 1.020] | 1.02 | stopped (n = 5 < 9) |
| w59/gen-chandrasekhar-h-12 | 1 | zf-columns ÷ z0 | 5 | 0.925 [0.920, 0.930] | 1.02 | stopped (n = 5 < 9) |
| w59/gen-chandrasekhar-h-13 | 1 | zf ÷ z0 | 5 | 0.979 [0.972, 0.991] | 1.02 | stopped (n = 5 < 9) |
| w59/gen-chandrasekhar-h-13 | 1 | zf-columns ÷ z0 | 5 | 0.946 [0.942, 0.997] | 1.02 | stopped (n = 5 < 9) |
| w59/katsura-12 | 1 | zf ÷ z0 | 5 | 0.911 [0.908, 0.924] | 1.02 | stopped (n = 5 < 9) |
| w59/katsura-12 | 1 | zf-columns ÷ z0 | 5 | 0.885 [0.874, 0.889] | 1.02 | stopped (n = 5 < 9) |

## Verification

- m31/eco-13: consistent (6f68124ace9d656a)
- m31/gen-chandrasekhar-h-12: consistent (4f575cf525bb10de)
- m31/gen-chandrasekhar-h-13: consistent (b75e71a8f9ef8629)
- m31/katsura-12: consistent (1e081f09a60c05fa)
- w59/eco-13: consistent (b839d54a4e409e94)
- w59/gen-chandrasekhar-h-12: consistent (e44d016a54ebf196)
- w59/gen-chandrasekhar-h-13: consistent (abf806358947389a)
- w59/katsura-12: consistent (bdc6785816a0de29)

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `d5e55f705997:0:0` | z0 | m31/eco-13 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.92 | 109 | 0 | — |
| `d5e55f705997:1:0` | zf | m31/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 100 | 0 | — |
| `d5e55f705997:2:0` | zf-columns | m31/eco-13 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.86 | 109 | 0 | — |
| `d5e55f705997:3:0` | z0 | m31/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 62 | 0 | — |
| `d5e55f705997:4:0` | zf | m31/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 64 | 0 | — |
| `d5e55f705997:5:0` | zf-columns | m31/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.79 | 71 | 0 | — |
| `d5e55f705997:6:0` | z0 | m31/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 326 | 0 | — |
| `d5e55f705997:7:0` | zf | m31/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 323 | 0 | — |
| `d5e55f705997:8:0` | zf-columns | m31/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 292 | 0 | — |
| `d5e55f705997:9:0` | z0 | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 34 | 0 | — |
| `d5e55f705997:10:0` | zf | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.90 | 28 | 0 | — |
| `d5e55f705997:11:0` | zf-columns | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.86 | 27 | 0 | — |
| `d5e55f705997:12:0` | z0 | w59/eco-13 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.0% | 0 | 0.93 | 141 | 0 | — |
| `d5e55f705997:13:0` | zf | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 127 | 0 | — |
| `d5e55f705997:14:0` | zf-columns | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 132 | 0 | — |
| `d5e55f705997:15:0` | z0 | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 77 | 0 | — |
| `d5e55f705997:16:0` | zf | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.83 | 84 | 0 | — |
| `d5e55f705997:17:0` | zf-columns | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 72 | 0 | — |
| `d5e55f705997:18:0` | z0 | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 396 | 0 | — |
| `d5e55f705997:19:0` | zf | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 361 | 0 | — |
| `d5e55f705997:20:0` | zf-columns | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 375 | 0 | — |
| `d5e55f705997:21:0` | z0 | w59/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 52 | 0 | — |
| `d5e55f705997:22:0` | zf | w59/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.2% | 0 | 0.93 | 45 | 0 | — |
| `d5e55f705997:23:0` | zf-columns | w59/katsura-12 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.89 | 43 | 0 | — |
| `d5e55f705997:24:0` | zf | m31/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 95 | 0 | — |
| `d5e55f705997:25:0` | zf-columns | m31/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 89 | 0 | — |
| `d5e55f705997:26:0` | z0 | m31/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 98 | 0 | — |
| `d5e55f705997:27:0` | zf | m31/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.82 | 68 | 0 | — |
| `d5e55f705997:28:0` | zf-columns | m31/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 63 | 0 | — |
| `d5e55f705997:29:0` | z0 | m31/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.84 | 58 | 0 | — |
| `d5e55f705997:30:0` | zf | m31/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 289 | 0 | — |
| `d5e55f705997:31:0` | zf-columns | m31/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 291 | 0 | — |
| `d5e55f705997:32:0` | z0 | m31/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 323 | 0 | — |
| `d5e55f705997:33:0` | zf | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 33 | 0 | — |
| `d5e55f705997:34:0` | zf-columns | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 32 | 0 | — |
| `d5e55f705997:35:0` | z0 | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 34 | 0 | — |
| `d5e55f705997:36:0` | zf | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 127 | 0 | — |
| `d5e55f705997:37:0` | zf-columns | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 135 | 0 | — |
| `d5e55f705997:38:0` | z0 | w59/eco-13 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.93 | 144 | 0 | — |
| `d5e55f705997:39:0` | zf | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 78 | 0 | — |
| `d5e55f705997:40:0` | zf-columns | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 77 | 0 | — |
| `d5e55f705997:41:0` | z0 | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 78 | 0 | — |
| `d5e55f705997:42:0` | zf | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 363 | 0 | — |
| `d5e55f705997:43:0` | zf-columns | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 359 | 0 | — |
| `d5e55f705997:44:0` | z0 | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 361 | 0 | — |
| `d5e55f705997:45:0` | zf | w59/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 39 | 0 | — |
| `d5e55f705997:46:0` | zf-columns | w59/katsura-12 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.88 | 46 | 0 | — |
| `d5e55f705997:47:0` | z0 | w59/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 48 | 0 | — |
| `d5e55f705997:48:0` | zf-columns | m31/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 84 | 0 | — |
| `d5e55f705997:49:0` | z0 | m31/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 94 | 0 | — |
| `d5e55f705997:50:0` | zf | m31/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 93 | 0 | — |
| `d5e55f705997:51:0` | zf-columns | m31/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 58 | 0 | — |
| `d5e55f705997:52:0` | z0 | m31/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 63 | 0 | — |
| `d5e55f705997:53:0` | zf | m31/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 63 | 0 | — |
| `d5e55f705997:54:0` | zf-columns | m31/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 273 | 0 | — |
| `d5e55f705997:55:0` | z0 | m31/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 296 | 0 | — |
| `d5e55f705997:56:0` | zf | m31/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 300 | 0 | — |
| `d5e55f705997:57:0` | zf-columns | m31/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 31 | 0 | — |
| `d5e55f705997:58:0` | z0 | m31/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.70 | 32 | 0 | — |
| `d5e55f705997:59:0` | zf | m31/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 35 | 0 | — |
| `d5e55f705997:60:0` | zf-columns | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 129 | 0 | — |
| `d5e55f705997:61:0` | z0 | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 143 | 0 | — |
| `d5e55f705997:62:0` | zf | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 125 | 0 | — |
| `d5e55f705997:63:0` | zf-columns | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 75 | 0 | — |
| `d5e55f705997:64:0` | z0 | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.85 | 80 | 0 | — |
| `d5e55f705997:65:0` | zf | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 69 | 0 | — |
| `d5e55f705997:66:0` | zf-columns | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 365 | 0 | — |
| `d5e55f705997:67:0` | z0 | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.97 | 380 | 0 | — |
| `d5e55f705997:68:0` | zf | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 364 | 0 | — |
| `d5e55f705997:69:0` | zf-columns | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 39 | 0 | — |
| `d5e55f705997:70:0` | z0 | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 52 | 0 | — |
| `d5e55f705997:71:0` | zf | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 41 | 0 | — |
| `d5e55f705997:72:0` | z0 | m31/eco-13 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.93 | 116 | 0 | — |
| `d5e55f705997:73:0` | zf | m31/eco-13 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.90 | 101 | 0 | — |
| `d5e55f705997:74:0` | zf-columns | m31/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 97 | 0 | — |
| `d5e55f705997:75:0` | z0 | m31/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 72 | 0 | — |
| `d5e55f705997:76:0` | zf | m31/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 71 | 0 | — |
| `d5e55f705997:77:0` | zf-columns | m31/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 68 | 0 | — |
| `d5e55f705997:78:0` | z0 | m31/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 326 | 0 | — |
| `d5e55f705997:79:0` | zf | m31/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 310 | 0 | — |
| `d5e55f705997:80:0` | zf-columns | m31/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 294 | 0 | — |
| `d5e55f705997:81:0` | z0 | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 31 | 0 | — |
| `d5e55f705997:82:0` | zf | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 31 | 0 | — |
| `d5e55f705997:83:0` | zf-columns | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 33 | 0 | — |
| `d5e55f705997:84:0` | z0 | w59/eco-13 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.94 | 150 | 0 | — |
| `d5e55f705997:85:0` | zf | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 137 | 0 | — |
| `d5e55f705997:86:0` | zf-columns | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 139 | 0 | — |
| `d5e55f705997:87:0` | z0 | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 80 | 0 | — |
| `d5e55f705997:88:0` | zf | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 87 | 0 | — |
| `d5e55f705997:89:0` | zf-columns | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 87 | 0 | — |
| `d5e55f705997:90:0` | z0 | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 385 | 0 | — |
| `d5e55f705997:91:0` | zf | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 376 | 0 | — |
| `d5e55f705997:92:0` | zf-columns | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 359 | 0 | — |
| `d5e55f705997:93:0` | z0 | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 46 | 0 | — |
| `d5e55f705997:94:0` | zf | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 45 | 0 | — |
| `d5e55f705997:95:0` | zf-columns | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 38 | 0 | — |
| `d5e55f705997:96:0` | zf | m31/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 103 | 0 | — |
| `d5e55f705997:97:0` | zf-columns | m31/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 97 | 0 | — |
| `d5e55f705997:98:0` | z0 | m31/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 104 | 0 | — |
| `d5e55f705997:99:0` | zf | m31/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.81 | 64 | 0 | — |
| `d5e55f705997:100:0` | zf-columns | m31/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 56 | 0 | — |
| `d5e55f705997:101:0` | z0 | m31/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 75 | 0 | — |
| `d5e55f705997:102:0` | zf | m31/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 302 | 0 | — |
| `d5e55f705997:103:0` | zf-columns | m31/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 287 | 0 | — |
| `d5e55f705997:104:0` | z0 | m31/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 302 | 0 | — |
| `d5e55f705997:105:0` | zf | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 29 | 0 | — |
| `d5e55f705997:106:0` | zf-columns | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 35 | 0 | — |
| `d5e55f705997:107:0` | z0 | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 33 | 0 | — |
| `d5e55f705997:108:0` | zf | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 139 | 0 | — |
| `d5e55f705997:109:0` | zf-columns | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 134 | 0 | — |
| `d5e55f705997:110:0` | z0 | w59/eco-13 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.93 | 140 | 0 | — |
| `d5e55f705997:111:0` | zf | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 77 | 0 | — |
| `d5e55f705997:112:0` | zf-columns | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 75 | 0 | — |
| `d5e55f705997:113:0` | z0 | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 82 | 0 | — |
| `d5e55f705997:114:0` | zf | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 373 | 0 | — |
| `d5e55f705997:115:0` | zf-columns | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 372 | 0 | — |
| `d5e55f705997:116:0` | z0 | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 389 | 0 | — |
| `d5e55f705997:117:0` | zf | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 50 | 0 | — |
| `d5e55f705997:118:0` | zf-columns | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 40 | 0 | — |
| `d5e55f705997:119:0` | z0 | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 47 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
