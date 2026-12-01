# bench-job 8e08e9a15569 (publication)

## Provenance

- issue #1407, agent `typed-meandering-wave@build/1459-publication-release-profile`; stop: complete
- manifest `8e08e9a15569be8d6977167d5eed4e7323d7311a262fec261644a3e975e77649`, journal `9bc7a6c048e23827a53227002b619b5d4560c4a8e3646ed3e68194d91917ff86`
- cpus 8-23, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 513), median clock (kHz) goldilocks/eco-13@1w/scan-lane64/perf-cycles 4360983, goldilocks/eco-13@1w/scan/perf-cycles 4353517, goldilocks/eco-13@1w/touched/perf-cycles 4352455, goldilocks/gen-chandrasekhar-h-12@1w/scan-lane64/perf-cycles 4277350, goldilocks/gen-chandrasekhar-h-12@1w/scan/perf-cycles 4247620, goldilocks/gen-chandrasekhar-h-12@1w/touched/perf-cycles 4279733, goldilocks/katsura-12@1w/scan-lane64/perf-cycles 4292063, goldilocks/katsura-12@1w/scan/perf-cycles 4255185, goldilocks/katsura-12@1w/touched/perf-cycles 4321552, goldilocks/katsura-13@1w/scan-lane64/perf-cycles 4342645, goldilocks/katsura-13@1w/scan/perf-cycles 4348128, goldilocks/katsura-13@1w/touched/perf-cycles 4356425, goldilocks/mq-full-11-s0@1w/scan-lane64/perf-cycles 4350484, goldilocks/mq-full-11-s0@1w/scan/perf-cycles 4296945, goldilocks/mq-full-11-s0@1w/touched/perf-cycles 4331188, goldilocks/noon-9@1w/scan-lane64/perf-cycles 4170580, goldilocks/noon-9@1w/scan/perf-cycles 4173250, goldilocks/noon-9@1w/touched/perf-cycles 4169958, m31/eco-12@1w/scan-lane64/perf-cycles 4257547, m31/eco-12@1w/scan/perf-cycles 4274623, m31/eco-12@1w/touched/perf-cycles 4253369, m31/katsura-12@1w/scan-lane64/perf-cycles 4242794, m31/katsura-12@1w/scan/perf-cycles 4236977, m31/katsura-12@1w/touched/perf-cycles 4240465, m31/noon-9@1w/scan-lane64/perf-cycles 4178074, m31/noon-9@1w/scan/perf-cycles 4167002, m31/noon-9@1w/touched/perf-cycles 4187013, w59/eco-12@1w/scan-lane64/perf-cycles 4335654, w59/eco-12@1w/scan/perf-cycles 4332328, w59/eco-12@1w/touched/perf-cycles 4344242, w59/eco-13@1w/scan-lane64/perf-cycles 4357791, w59/eco-13@1w/scan/perf-cycles 4349478, w59/eco-13@1w/touched/perf-cycles 4356126, w59/gen-chandrasekhar-h-11@1w/scan-lane64/perf-cycles 4178800, w59/gen-chandrasekhar-h-11@1w/scan/perf-cycles 4232035, w59/gen-chandrasekhar-h-11@1w/touched/perf-cycles 4255884, w59/gen-chandrasekhar-h-12@1w/scan-lane64/perf-cycles 4291149, w59/gen-chandrasekhar-h-12@1w/scan/perf-cycles 4273573, w59/gen-chandrasekhar-h-12@1w/touched/perf-cycles 4281770, w59/gen-chandrasekhar-h-13@1w/scan-lane64/perf-cycles 4302267, w59/gen-chandrasekhar-h-13@1w/scan/perf-cycles 4309633, w59/gen-chandrasekhar-h-13@1w/touched/perf-cycles 4313302, w59/katsura-12@1w/scan-lane64/perf-cycles 4310159, w59/katsura-12@1w/scan/perf-cycles 4287608, w59/katsura-12@1w/touched/perf-cycles 4329452, w59/mq-full-11-s0@1w/scan-lane64/perf-cycles 4367761, w59/mq-full-11-s0@1w/scan/perf-cycles 4306590, w59/mq-full-11-s0@1w/touched/perf-cycles 4329721, w59/mq-full-12-s0@1w/scan-lane64/perf-cycles 4372580, w59/mq-full-12-s0@1w/scan/perf-cycles 4338231, w59/mq-full-12-s0@1w/touched/perf-cycles 4353509, w59/noon-10@1w/scan-lane64/perf-cycles 4178634, w59/noon-10@1w/scan/perf-cycles 4176280, w59/noon-10@1w/touched/perf-cycles 4176274, w59/noon-9@1w/scan-lane64/perf-cycles 4178679, w59/noon-9@1w/scan/perf-cycles 4175702, w59/noon-9@1w/touched/perf-cycles 4158850

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| touched | `f9ebb826ed3c` | `6723c00fa20d90d7` | release | --features research-sigf4 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| scan | `f9ebb826ed3c` | `6723c00fa20d90d7` | release | --features research-sigf4 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| scan-lane64 | `f9ebb826ed3c` | `6723c00fa20d90d7` | release | --features research-sigf4 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

513 attempts: ok 513; contaminated 61 (excluded from timing); complete; inconclusive ratios 4.

## Selection outcomes (selection-outcome-v1)

completed-unverified 513. Only completed attempts are timed; a timeout is censored at the cap.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| goldilocks/eco-13 | 1 | touched | 8 | 13,025.27 | 417.2 |
| goldilocks/eco-13 | 1 | scan-lane64 | 6 | 11,843.43 | 395.2 |
| goldilocks/eco-13 | 1 | scan | 6 | 10,737.30 | 418.2 |
| goldilocks/gen-chandrasekhar-h-12 | 1 | scan | 7 | 6,018.76 | 449.3 |
| goldilocks/gen-chandrasekhar-h-12 | 1 | touched | 8 | 6,843.61 | 448.9 |
| goldilocks/gen-chandrasekhar-h-12 | 1 | scan-lane64 | 7 | 6,526.20 | 450.8 |
| goldilocks/katsura-12 | 1 | touched | 7 | 4,426.59 | 227.8 |
| goldilocks/katsura-12 | 1 | scan | 8 | 3,561.51 | 227.8 |
| goldilocks/katsura-12 | 1 | scan-lane64 | 7 | 4,082.45 | 231.8 |
| goldilocks/katsura-13 | 1 | touched | 8 | 30,450.38 | 947.0 |
| goldilocks/katsura-13 | 1 | scan-lane64 | 9 | 27,501.18 | 953.5 |
| goldilocks/katsura-13 | 1 | scan | 7 | 24,151.62 | 947.0 |
| goldilocks/mq-full-11-s0 | 1 | scan-lane64 | 7 | 6,217.99 | 204.1 |
| goldilocks/mq-full-11-s0 | 1 | touched | 7 | 4,678.74 | 204.7 |
| goldilocks/mq-full-11-s0 | 1 | scan | 7 | 3,675.57 | 204.4 |
| goldilocks/noon-9 | 1 | scan-lane64 | 7 | 2,386.07 | 303.9 |
| goldilocks/noon-9 | 1 | touched | 8 | 2,395.89 | 304.1 |
| goldilocks/noon-9 | 1 | scan | 6 | 2,381.72 | 304.0 |
| m31/eco-12 | 1 | touched | 9 | 1,294.54 | 99.9 |
| m31/eco-12 | 1 | scan-lane64 | 9 | 1,296.28 | 100.0 |
| m31/eco-12 | 1 | scan | 7 | 1,295.56 | 100.0 |
| m31/katsura-12 | 1 | touched | 8 | 2,366.86 | 216.5 |
| m31/katsura-12 | 1 | scan-lane64 | 8 | 2,389.66 | 216.3 |
| m31/katsura-12 | 1 | scan | 6 | 2,365.88 | 216.5 |
| m31/noon-9 | 1 | scan-lane64 | 9 | 2,288.36 | 282.4 |
| m31/noon-9 | 1 | touched | 8 | 2,275.33 | 282.7 |
| m31/noon-9 | 1 | scan | 7 | 2,294.16 | 282.5 |
| w59/eco-12 | 1 | touched | 9 | 1,927.68 | 105.1 |
| w59/eco-12 | 1 | scan-lane64 | 8 | 1,874.12 | 98.9 |
| w59/eco-12 | 1 | scan | 7 | 1,637.61 | 105.1 |
| w59/eco-13 | 1 | scan | 8 | 10,792.57 | 417.2 |
| w59/eco-13 | 1 | scan-lane64 | 8 | 11,891.31 | 394.8 |
| w59/eco-13 | 1 | touched | 8 | 12,576.53 | 417.1 |
| w59/gen-chandrasekhar-h-11 | 1 | touched | 9 | 1,522.03 | 137.1 |
| w59/gen-chandrasekhar-h-11 | 1 | scan | 9 | 1,391.07 | 137.1 |
| w59/gen-chandrasekhar-h-11 | 1 | scan-lane64 | 9 | 1,548.44 | 138.6 |
| w59/gen-chandrasekhar-h-12 | 1 | touched | 9 | 6,657.79 | 449.2 |
| w59/gen-chandrasekhar-h-12 | 1 | scan | 9 | 5,924.00 | 449.3 |
| w59/gen-chandrasekhar-h-12 | 1 | scan-lane64 | 7 | 6,537.76 | 450.4 |
| w59/gen-chandrasekhar-h-13 | 1 | touched | 9 | 31,803.05 | 1670.5 |
| w59/gen-chandrasekhar-h-13 | 1 | scan | 8 | 28,642.02 | 1670.8 |
| w59/gen-chandrasekhar-h-13 | 1 | scan-lane64 | 7 | 31,218.31 | 1673.0 |
| w59/katsura-12 | 1 | touched | 9 | 4,265.12 | 227.8 |
| w59/katsura-12 | 1 | scan | 8 | 3,490.44 | 226.9 |
| w59/katsura-12 | 1 | scan-lane64 | 8 | 4,053.74 | 232.5 |
| w59/mq-full-11-s0 | 1 | scan | 8 | 3,630.65 | 204.1 |
| w59/mq-full-11-s0 | 1 | scan-lane64 | 8 | 6,209.23 | 204.1 |
| w59/mq-full-11-s0 | 1 | touched | 8 | 4,517.14 | 204.0 |
| w59/mq-full-12-s0 | 1 | scan | 9 | 22,637.22 | 724.4 |
| w59/mq-full-12-s0 | 1 | scan-lane64 | 8 | 41,208.00 | 725.1 |
| w59/mq-full-12-s0 | 1 | touched | 8 | 28,713.92 | 723.9 |
| w59/noon-10 | 1 | touched | 9 | 17,014.72 | 1752.7 |
| w59/noon-10 | 1 | scan | 9 | 17,010.47 | 1752.2 |
| w59/noon-10 | 1 | scan-lane64 | 8 | 17,009.88 | 1752.1 |
| w59/noon-9 | 1 | touched | 9 | 2,395.24 | 303.9 |
| w59/noon-9 | 1 | scan | 9 | 2,374.62 | 304.5 |
| w59/noon-9 | 1 | scan-lane64 | 9 | 2,353.92 | 304.1 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- goldilocks/eco-13 scan: 1w 10,737.30 (1.00x)
- goldilocks/eco-13 scan-lane64: 1w 11,843.43 (1.00x)
- goldilocks/eco-13 touched: 1w 13,025.27 (1.00x)
- goldilocks/gen-chandrasekhar-h-12 scan: 1w 6,018.76 (1.00x)
- goldilocks/gen-chandrasekhar-h-12 scan-lane64: 1w 6,526.20 (1.00x)
- goldilocks/gen-chandrasekhar-h-12 touched: 1w 6,843.61 (1.00x)
- goldilocks/katsura-12 scan: 1w 3,561.51 (1.00x)
- goldilocks/katsura-12 scan-lane64: 1w 4,082.45 (1.00x)
- goldilocks/katsura-12 touched: 1w 4,426.59 (1.00x)
- goldilocks/katsura-13 scan: 1w 24,151.62 (1.00x)
- goldilocks/katsura-13 scan-lane64: 1w 27,501.18 (1.00x)
- goldilocks/katsura-13 touched: 1w 30,450.38 (1.00x)
- goldilocks/mq-full-11-s0 scan: 1w 3,675.57 (1.00x)
- goldilocks/mq-full-11-s0 scan-lane64: 1w 6,217.99 (1.00x)
- goldilocks/mq-full-11-s0 touched: 1w 4,678.74 (1.00x)
- goldilocks/noon-9 scan: 1w 2,381.72 (1.00x)
- goldilocks/noon-9 scan-lane64: 1w 2,386.07 (1.00x)
- goldilocks/noon-9 touched: 1w 2,395.89 (1.00x)
- m31/eco-12 scan: 1w 1,295.56 (1.00x)
- m31/eco-12 scan-lane64: 1w 1,296.28 (1.00x)
- m31/eco-12 touched: 1w 1,294.54 (1.00x)
- m31/katsura-12 scan: 1w 2,365.88 (1.00x)
- m31/katsura-12 scan-lane64: 1w 2,389.66 (1.00x)
- m31/katsura-12 touched: 1w 2,366.86 (1.00x)
- m31/noon-9 scan: 1w 2,294.16 (1.00x)
- m31/noon-9 scan-lane64: 1w 2,288.36 (1.00x)
- m31/noon-9 touched: 1w 2,275.33 (1.00x)
- w59/eco-12 scan: 1w 1,637.61 (1.00x)
- w59/eco-12 scan-lane64: 1w 1,874.12 (1.00x)
- w59/eco-12 touched: 1w 1,927.68 (1.00x)
- w59/eco-13 scan: 1w 10,792.57 (1.00x)
- w59/eco-13 scan-lane64: 1w 11,891.31 (1.00x)
- w59/eco-13 touched: 1w 12,576.53 (1.00x)
- w59/gen-chandrasekhar-h-11 scan: 1w 1,391.07 (1.00x)
- w59/gen-chandrasekhar-h-11 scan-lane64: 1w 1,548.44 (1.00x)
- w59/gen-chandrasekhar-h-11 touched: 1w 1,522.03 (1.00x)
- w59/gen-chandrasekhar-h-12 scan: 1w 5,924.00 (1.00x)
- w59/gen-chandrasekhar-h-12 scan-lane64: 1w 6,537.76 (1.00x)
- w59/gen-chandrasekhar-h-12 touched: 1w 6,657.79 (1.00x)
- w59/gen-chandrasekhar-h-13 scan: 1w 28,642.02 (1.00x)
- w59/gen-chandrasekhar-h-13 scan-lane64: 1w 31,218.31 (1.00x)
- w59/gen-chandrasekhar-h-13 touched: 1w 31,803.05 (1.00x)
- w59/katsura-12 scan: 1w 3,490.44 (1.00x)
- w59/katsura-12 scan-lane64: 1w 4,053.74 (1.00x)
- w59/katsura-12 touched: 1w 4,265.12 (1.00x)
- w59/mq-full-11-s0 scan: 1w 3,630.65 (1.00x)
- w59/mq-full-11-s0 scan-lane64: 1w 6,209.23 (1.00x)
- w59/mq-full-11-s0 touched: 1w 4,517.14 (1.00x)
- w59/mq-full-12-s0 scan: 1w 22,637.22 (1.00x)
- w59/mq-full-12-s0 scan-lane64: 1w 41,208.00 (1.00x)
- w59/mq-full-12-s0 touched: 1w 28,713.92 (1.00x)
- w59/noon-10 scan: 1w 17,010.47 (1.00x)
- w59/noon-10 scan-lane64: 1w 17,009.88 (1.00x)
- w59/noon-10 touched: 1w 17,014.72 (1.00x)
- w59/noon-9 scan: 1w 2,374.62 (1.00x)
- w59/noon-9 scan-lane64: 1w 2,353.92 (1.00x)
- w59/noon-9 touched: 1w 2,395.24 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
| goldilocks/eco-13 | 1 | scan-lane64 ÷ touched | 6 | 0.910 [0.908, 0.911] | 1.02 | stopped (n = 6 < 9) |
| goldilocks/eco-13 | 1 | scan ÷ touched | 6 | 0.825 [0.822, 0.829] | 1.02 | stopped (n = 6 < 9) |
| goldilocks/gen-chandrasekhar-h-12 | 1 | scan ÷ touched | 7 | 0.881 [0.880, 0.883] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/gen-chandrasekhar-h-12 | 1 | scan-lane64 ÷ touched | 7 | 0.960 [0.954, 0.962] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/katsura-12 | 1 | scan ÷ touched | 7 | 0.798 [0.793, 0.803] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/katsura-12 | 1 | scan-lane64 ÷ touched | 6 | 0.918 [0.912, 0.944] | 1.02 | stopped (n = 6 < 9) |
| goldilocks/katsura-13 | 1 | scan-lane64 ÷ touched | 8 | 0.892 [0.892, 0.916] | 1.02 | stopped (n = 8 < 9) |
| goldilocks/katsura-13 | 1 | scan ÷ touched | 6 | 0.793 [0.792, 0.813] | 1.02 | stopped (n = 6 < 9) |
| goldilocks/mq-full-11-s0 | 1 | scan-lane64 ÷ touched | 7 | 1.331 [1.321, 1.336] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/mq-full-11-s0 | 1 | scan ÷ touched | 7 | 0.788 [0.784, 0.789] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/noon-9 | 1 | scan-lane64 ÷ touched | 7 | 0.997 [0.994, 0.999] | 1.02 | stopped (n = 7 < 9) |
| goldilocks/noon-9 | 1 | scan ÷ touched | 6 | 0.999 [0.983, 1.004] | 1.02 | stopped (n = 6 < 9) |
| m31/eco-12 | 1 | scan-lane64 ÷ touched | 9 | 1.001 [0.997, 1.010] | 1.02 | no-regression (upper 1.010 ≤ 1.02) |
| m31/eco-12 | 1 | scan ÷ touched | 7 | 1.001 [0.995, 1.008] | 1.02 | stopped (n = 7 < 9) |
| m31/katsura-12 | 1 | scan-lane64 ÷ touched | 7 | 1.007 [1.001, 1.012] | 1.02 | stopped (n = 7 < 9) |
| m31/katsura-12 | 1 | scan ÷ touched | 6 | 1.001 [0.997, 1.009] | 1.02 | stopped (n = 6 < 9) |
| m31/noon-9 | 1 | scan-lane64 ÷ touched | 8 | 1.002 [0.995, 1.008] | 1.02 | stopped (n = 8 < 9) |
| m31/noon-9 | 1 | scan ÷ touched | 7 | 1.004 [1.000, 1.015] | 1.02 | stopped (n = 7 < 9) |
| w59/eco-12 | 1 | scan-lane64 ÷ touched | 8 | 0.972 [0.962, 0.977] | 1.02 | stopped (n = 8 < 9) |
| w59/eco-12 | 1 | scan ÷ touched | 7 | 0.853 [0.849, 0.855] | 1.02 | stopped (n = 7 < 9) |
| w59/eco-13 | 1 | scan ÷ touched | 8 | 0.860 [0.858, 0.863] | 1.02 | stopped (n = 8 < 9) |
| w59/eco-13 | 1 | scan-lane64 ÷ touched | 8 | 0.945 [0.944, 0.954] | 1.02 | stopped (n = 8 < 9) |
| w59/gen-chandrasekhar-h-11 | 1 | scan ÷ touched | 9 | 0.914 [0.905, 0.922] | 1.02 | no-regression (upper 0.922 ≤ 1.02) |
| w59/gen-chandrasekhar-h-11 | 1 | scan-lane64 ÷ touched | 9 | 1.005 [0.992, 1.022] | 1.02 | inconclusive (imprecise; extend once) |
| w59/gen-chandrasekhar-h-12 | 1 | scan ÷ touched | 9 | 0.887 [0.877, 0.903] | 1.02 | inconclusive (imprecise; extend once) |
| w59/gen-chandrasekhar-h-12 | 1 | scan-lane64 ÷ touched | 7 | 0.985 [0.979, 0.991] | 1.02 | stopped (n = 7 < 9) |
| w59/gen-chandrasekhar-h-13 | 1 | scan ÷ touched | 8 | 0.899 [0.893, 0.907] | 1.02 | stopped (n = 8 < 9) |
| w59/gen-chandrasekhar-h-13 | 1 | scan-lane64 ÷ touched | 7 | 0.984 [0.974, 0.989] | 1.02 | stopped (n = 7 < 9) |
| w59/katsura-12 | 1 | scan ÷ touched | 8 | 0.821 [0.816, 0.823] | 1.02 | stopped (n = 8 < 9) |
| w59/katsura-12 | 1 | scan-lane64 ÷ touched | 8 | 0.951 [0.948, 0.955] | 1.02 | stopped (n = 8 < 9) |
| w59/mq-full-11-s0 | 1 | scan ÷ touched | 8 | 0.802 [0.797, 0.808] | 1.02 | stopped (n = 8 < 9) |
| w59/mq-full-11-s0 | 1 | scan-lane64 ÷ touched | 8 | 1.374 [1.363, 1.385] | 1.02 | stopped (n = 8 < 9) |
| w59/mq-full-12-s0 | 1 | scan ÷ touched | 8 | 0.788 [0.786, 0.790] | 1.02 | stopped (n = 8 < 9) |
| w59/mq-full-12-s0 | 1 | scan-lane64 ÷ touched | 8 | 1.436 [1.428, 1.440] | 1.02 | stopped (n = 8 < 9) |
| w59/noon-10 | 1 | scan ÷ touched | 9 | 1.001 [0.993, 1.007] | 1.02 | no-regression (upper 1.007 ≤ 1.02) |
| w59/noon-10 | 1 | scan-lane64 ÷ touched | 8 | 1.001 [0.993, 1.004] | 1.02 | stopped (n = 8 < 9) |
| w59/noon-9 | 1 | scan ÷ touched | 9 | 1.002 [0.977, 1.016] | 1.02 | inconclusive (imprecise; extend once) |
| w59/noon-9 | 1 | scan-lane64 ÷ touched | 9 | 0.994 [0.967, 1.000] | 1.02 | inconclusive (imprecise; extend once) |

## Verification

- goldilocks/eco-13: consistent (ffe0b88c0e62f928)
- goldilocks/gen-chandrasekhar-h-12: consistent (73a70018fec4fe2d)
- goldilocks/katsura-12: consistent (d02dcfae187f0b5f)
- goldilocks/katsura-13: consistent (a3f39baaf237363b)
- goldilocks/mq-full-11-s0: consistent (e1eab9b84c0e45b2)
- goldilocks/noon-9: consistent (03aec208ca2e356f)
- m31/eco-12: consistent (2170d65c80a3b554)
- m31/katsura-12: consistent (1e081f09a60c05fa)
- m31/noon-9: consistent (f4d0af9c4958baa7)
- w59/eco-12: consistent (b4b9df3bc7b5b581)
- w59/eco-13: consistent (b839d54a4e409e94)
- w59/gen-chandrasekhar-h-11: consistent (493feda84e9beb52)
- w59/gen-chandrasekhar-h-12: consistent (e44d016a54ebf196)
- w59/gen-chandrasekhar-h-13: consistent (abf806358947389a)
- w59/katsura-12: consistent (bdc6785816a0de29)
- w59/mq-full-11-s0: consistent (d22d79fdeb356f50)
- w59/mq-full-12-s0: consistent (03d84913cbc83604)
- w59/noon-10: consistent (0106560c304eaf5d)
- w59/noon-9: consistent (3acc1f01a8c29200)
- `8e08e9a15569:7:0` scan w59/gen-chandrasekhar-h-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:8:0` scan-lane64 w59/gen-chandrasekhar-h-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:10:0` scan w59/katsura-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:11:0` scan-lane64 w59/katsura-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:13:0` scan w59/eco-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:14:0` scan-lane64 w59/eco-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:15:0` touched w59/eco-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:16:0` scan w59/eco-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:17:0` scan-lane64 w59/eco-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:18:0` touched w59/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:19:0` scan w59/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:20:0` scan-lane64 w59/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:21:0` touched w59/mq-full-12-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:23:0` scan-lane64 w59/mq-full-12-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:29:0` scan-lane64 w59/noon-10 @1 rep 0: ok, contaminated
- `8e08e9a15569:30:0` touched goldilocks/gen-chandrasekhar-h-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:31:0` scan goldilocks/gen-chandrasekhar-h-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:32:0` scan-lane64 goldilocks/gen-chandrasekhar-h-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:37:0` scan goldilocks/katsura-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:40:0` scan goldilocks/eco-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:41:0` scan-lane64 goldilocks/eco-13 @1 rep 0: ok, contaminated
- `8e08e9a15569:42:0` touched goldilocks/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:43:0` scan goldilocks/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:44:0` scan-lane64 goldilocks/mq-full-11-s0 @1 rep 0: ok, contaminated
- `8e08e9a15569:45:0` touched goldilocks/noon-9 @1 rep 0: ok, contaminated
- `8e08e9a15569:46:0` scan goldilocks/noon-9 @1 rep 0: ok, contaminated
- `8e08e9a15569:47:0` scan-lane64 goldilocks/noon-9 @1 rep 0: ok, contaminated
- `8e08e9a15569:49:0` scan m31/katsura-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:52:0` scan m31/eco-12 @1 rep 0: ok, contaminated
- `8e08e9a15569:54:0` touched m31/noon-9 @1 rep 0: ok, contaminated
- `8e08e9a15569:55:0` scan m31/noon-9 @1 rep 0: ok, contaminated
- `8e08e9a15569:61:0` scan-lane64 w59/gen-chandrasekhar-h-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:64:0` scan-lane64 w59/gen-chandrasekhar-h-13 @1 rep 1: ok, contaminated
- `8e08e9a15569:69:0` scan w59/eco-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:88:0` scan-lane64 goldilocks/gen-chandrasekhar-h-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:91:0` scan-lane64 goldilocks/katsura-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:92:0` touched goldilocks/katsura-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:95:0` touched goldilocks/katsura-13 @1 rep 1: ok, contaminated
- `8e08e9a15569:96:0` scan goldilocks/eco-13 @1 rep 1: ok, contaminated
- `8e08e9a15569:97:0` scan-lane64 goldilocks/eco-13 @1 rep 1: ok, contaminated
- `8e08e9a15569:98:0` touched goldilocks/eco-13 @1 rep 1: ok, contaminated
- `8e08e9a15569:99:0` scan goldilocks/mq-full-11-s0 @1 rep 1: ok, contaminated
- `8e08e9a15569:100:0` scan-lane64 goldilocks/mq-full-11-s0 @1 rep 1: ok, contaminated
- `8e08e9a15569:101:0` touched goldilocks/mq-full-11-s0 @1 rep 1: ok, contaminated
- `8e08e9a15569:102:0` scan goldilocks/noon-9 @1 rep 1: ok, contaminated
- `8e08e9a15569:105:0` scan m31/katsura-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:106:0` scan-lane64 m31/katsura-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:108:0` scan m31/eco-12 @1 rep 1: ok, contaminated
- `8e08e9a15569:111:0` scan m31/noon-9 @1 rep 1: ok, contaminated
- `8e08e9a15569:117:0` scan-lane64 w59/gen-chandrasekhar-h-12 @1 rep 2: ok, contaminated
- `8e08e9a15569:208:0` scan goldilocks/katsura-13 @1 rep 3: ok, contaminated
- `8e08e9a15569:211:0` scan goldilocks/eco-13 @1 rep 3: ok, contaminated
- `8e08e9a15569:212:0` scan-lane64 goldilocks/eco-13 @1 rep 3: ok, contaminated
- `8e08e9a15569:217:0` scan goldilocks/noon-9 @1 rep 3: ok, contaminated
- `8e08e9a15569:218:0` scan-lane64 goldilocks/noon-9 @1 rep 3: ok, contaminated
- `8e08e9a15569:219:0` touched m31/katsura-12 @1 rep 3: ok, contaminated
- `8e08e9a15569:220:0` scan m31/katsura-12 @1 rep 3: ok, contaminated
- `8e08e9a15569:373:0` scan goldilocks/gen-chandrasekhar-h-12 @1 rep 6: ok, contaminated
- `8e08e9a15569:375:0` touched goldilocks/katsura-12 @1 rep 6: ok, contaminated
- `8e08e9a15569:376:0` scan goldilocks/katsura-12 @1 rep 6: ok, contaminated
- `8e08e9a15569:489:0` scan-lane64 goldilocks/katsura-12 @1 rep 8: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `8e08e9a15569:0:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.61 | 22 | 0 | — |
| `8e08e9a15569:1:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.56 | 18 | 0 | — |
| `8e08e9a15569:2:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.63 | 23 | 0 | — |
| `8e08e9a15569:3:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 84 | 0 | — |
| `8e08e9a15569:4:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 77 | 0 | — |
| `8e08e9a15569:5:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 93 | 0 | — |
| `8e08e9a15569:6:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 433 | 0 | — |
| `8e08e9a15569:7:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 400 | 0 | — |
| `8e08e9a15569:8:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 461 | 0 | — |
| `8e08e9a15569:9:0` | touched | w59/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 64 | 0 | — |
| `8e08e9a15569:10:0` | scan | w59/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 51 | 0 | — |
| `8e08e9a15569:11:0` | scan-lane64 | w59/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 50 | 0 | — |
| `8e08e9a15569:12:0` | touched | w59/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 37 | 0 | — |
| `8e08e9a15569:13:0` | scan | w59/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 19 | 0 | — |
| `8e08e9a15569:14:0` | scan-lane64 | w59/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.3% | 0 | 1.45 | 28 | 0 | — |
| `8e08e9a15569:15:0` | touched | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 190 | 0 | — |
| `8e08e9a15569:16:0` | scan | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 158 | 0 | — |
| `8e08e9a15569:17:0` | scan-lane64 | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 179 | 0 | — |
| `8e08e9a15569:18:0` | touched | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 54 | 0 | — |
| `8e08e9a15569:19:0` | scan | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.84 | 59 | 0 | — |
| `8e08e9a15569:20:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 92 | 0 | — |
| `8e08e9a15569:21:0` | touched | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 398 | 0 | — |
| `8e08e9a15569:22:0` | scan | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 342 | 0 | — |
| `8e08e9a15569:23:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 604 | 0 | — |
| `8e08e9a15569:24:0` | touched | w59/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 31 | 0 | — |
| `8e08e9a15569:25:0` | scan | w59/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 31 | 0 | — |
| `8e08e9a15569:26:0` | scan-lane64 | w59/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 28 | 0 | — |
| `8e08e9a15569:27:0` | touched | w59/noon-10 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 244 | 0 | — |
| `8e08e9a15569:28:0` | scan | w59/noon-10 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 231 | 0 | — |
| `8e08e9a15569:29:0` | scan-lane64 | w59/noon-10 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 255 | 0 | — |
| `8e08e9a15569:30:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 97 | 0 | — |
| `8e08e9a15569:31:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 94 | 0 | — |
| `8e08e9a15569:32:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 105 | 0 | — |
| `8e08e9a15569:33:0` | touched | goldilocks/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 55 | 0 | — |
| `8e08e9a15569:34:0` | scan | goldilocks/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.78 | 45 | 0 | — |
| `8e08e9a15569:35:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.88 | 52 | 0 | — |
| `8e08e9a15569:36:0` | touched | goldilocks/katsura-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 425 | 0 | — |
| `8e08e9a15569:37:0` | scan | goldilocks/katsura-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 350 | 0 | — |
| `8e08e9a15569:38:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 416 | 0 | — |
| `8e08e9a15569:39:0` | touched | goldilocks/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 190 | 0 | — |
| `8e08e9a15569:40:0` | scan | goldilocks/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 160 | 0 | — |
| `8e08e9a15569:41:0` | scan-lane64 | goldilocks/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.97 | 165 | 0 | — |
| `8e08e9a15569:42:0` | touched | goldilocks/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.87 | 59 | 0 | — |
| `8e08e9a15569:43:0` | scan | goldilocks/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 45 | 0 | — |
| `8e08e9a15569:44:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 78 | 0 | — |
| `8e08e9a15569:45:0` | touched | goldilocks/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.69 | 31 | 0 | — |
| `8e08e9a15569:46:0` | scan | goldilocks/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.69 | 31 | 0 | — |
| `8e08e9a15569:47:0` | scan-lane64 | goldilocks/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.71 | 31 | 0 | — |
| `8e08e9a15569:48:0` | touched | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 36 | 0 | — |
| `8e08e9a15569:49:0` | scan | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.69 | 34 | 0 | — |
| `8e08e9a15569:50:0` | scan-lane64 | m31/katsura-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.70 | 31 | 0 | — |
| `8e08e9a15569:51:0` | touched | m31/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.54 | 17 | 0 | — |
| `8e08e9a15569:52:0` | scan | m31/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.53 | 13 | 0 | — |
| `8e08e9a15569:53:0` | scan-lane64 | m31/eco-12 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.54 | 18 | 0 | — |
| `8e08e9a15569:54:0` | touched | m31/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 30 | 0 | — |
| `8e08e9a15569:55:0` | scan | m31/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 33 | 0 | — |
| `8e08e9a15569:56:0` | scan-lane64 | m31/noon-9 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 32 | 0 | — |
| `8e08e9a15569:57:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.57 | 21 | 0 | — |
| `8e08e9a15569:58:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.61 | 21 | 0 | — |
| `8e08e9a15569:59:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.62 | 19 | 0 | — |
| `8e08e9a15569:60:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 87 | 0 | — |
| `8e08e9a15569:61:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 102 | 0 | — |
| `8e08e9a15569:62:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 93 | 0 | — |
| `8e08e9a15569:63:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 424 | 0 | — |
| `8e08e9a15569:64:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 460 | 0 | — |
| `8e08e9a15569:65:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 451 | 0 | — |
| `8e08e9a15569:66:0` | scan | w59/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.77 | 48 | 0 | — |
| `8e08e9a15569:67:0` | scan-lane64 | w59/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 63 | 0 | — |
| `8e08e9a15569:68:0` | touched | w59/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 57 | 0 | — |
| `8e08e9a15569:69:0` | scan | w59/eco-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 22 | 0 | — |
| `8e08e9a15569:70:0` | scan-lane64 | w59/eco-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.74 | 27 | 0 | — |
| `8e08e9a15569:71:0` | touched | w59/eco-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.78 | 24 | 0 | — |
| `8e08e9a15569:72:0` | scan | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 148 | 0 | — |
| `8e08e9a15569:73:0` | scan-lane64 | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 148 | 0 | — |
| `8e08e9a15569:74:0` | touched | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 171 | 0 | — |
| `8e08e9a15569:75:0` | scan | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 55 | 0 | — |
| `8e08e9a15569:76:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 79 | 0 | — |
| `8e08e9a15569:77:0` | touched | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 59 | 0 | — |
| `8e08e9a15569:78:0` | scan | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 309 | 0 | — |
| `8e08e9a15569:79:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 549 | 0 | — |
| `8e08e9a15569:80:0` | touched | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 377 | 0 | — |
| `8e08e9a15569:81:0` | scan | w59/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 35 | 0 | — |
| `8e08e9a15569:82:0` | scan-lane64 | w59/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 28 | 0 | — |
| `8e08e9a15569:83:0` | touched | w59/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 33 | 0 | — |
| `8e08e9a15569:84:0` | scan | w59/noon-10 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 233 | 0 | — |
| `8e08e9a15569:85:0` | scan-lane64 | w59/noon-10 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 240 | 0 | — |
| `8e08e9a15569:86:0` | touched | w59/noon-10 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 248 | 0 | — |
| `8e08e9a15569:87:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 91 | 0 | — |
| `8e08e9a15569:88:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 94 | 0 | — |
| `8e08e9a15569:89:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 100 | 0 | — |
| `8e08e9a15569:90:0` | scan | goldilocks/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 48 | 0 | — |
| `8e08e9a15569:91:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 55 | 0 | — |
| `8e08e9a15569:92:0` | touched | goldilocks/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 63 | 0 | — |
| `8e08e9a15569:93:0` | scan | goldilocks/katsura-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 331 | 0 | — |
| `8e08e9a15569:94:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 367 | 0 | — |
| `8e08e9a15569:95:0` | touched | goldilocks/katsura-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 427 | 0 | — |
| `8e08e9a15569:96:0` | scan | goldilocks/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 147 | 0 | — |
| `8e08e9a15569:97:0` | scan-lane64 | goldilocks/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 189 | 0 | — |
| `8e08e9a15569:98:0` | touched | goldilocks/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 193 | 0 | — |
| `8e08e9a15569:99:0` | scan | goldilocks/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 50 | 0 | — |
| `8e08e9a15569:100:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 95 | 0 | — |
| `8e08e9a15569:101:0` | touched | goldilocks/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 64 | 0 | — |
| `8e08e9a15569:102:0` | scan | goldilocks/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.72 | 44 | 0 | — |
| `8e08e9a15569:103:0` | scan-lane64 | goldilocks/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.69 | 28 | 0 | — |
| `8e08e9a15569:104:0` | touched | goldilocks/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.68 | 27 | 0 | — |
| `8e08e9a15569:105:0` | scan | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.71 | 29 | 0 | — |
| `8e08e9a15569:106:0` | scan-lane64 | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 28 | 0 | — |
| `8e08e9a15569:107:0` | touched | m31/katsura-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 25 | 0 | — |
| `8e08e9a15569:108:0` | scan | m31/eco-12 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.53 | 21 | 0 | — |
| `8e08e9a15569:109:0` | scan-lane64 | m31/eco-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.54 | 15 | 0 | — |
| `8e08e9a15569:110:0` | touched | m31/eco-12 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.54 | 11 | 0 | — |
| `8e08e9a15569:111:0` | scan | m31/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 28 | 0 | — |
| `8e08e9a15569:112:0` | scan-lane64 | m31/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 29 | 0 | — |
| `8e08e9a15569:113:0` | touched | m31/noon-9 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 31 | 0 | — |
| `8e08e9a15569:114:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.63 | 17 | 0 | — |
| `8e08e9a15569:115:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.60 | 23 | 0 | — |
| `8e08e9a15569:116:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.57 | 23 | 0 | — |
| `8e08e9a15569:117:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 84 | 0 | — |
| `8e08e9a15569:118:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 89 | 0 | — |
| `8e08e9a15569:119:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 79 | 0 | — |
| `8e08e9a15569:120:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 416 | 0 | — |
| `8e08e9a15569:121:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 424 | 0 | — |
| `8e08e9a15569:122:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 389 | 0 | — |
| `8e08e9a15569:123:0` | scan-lane64 | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 55 | 0 | — |
| `8e08e9a15569:124:0` | touched | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 54 | 0 | — |
| `8e08e9a15569:125:0` | scan | w59/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 47 | 0 | — |
| `8e08e9a15569:126:0` | scan-lane64 | w59/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 24 | 0 | — |
| `8e08e9a15569:127:0` | touched | w59/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 30 | 0 | — |
| `8e08e9a15569:128:0` | scan | w59/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 24 | 0 | — |
| `8e08e9a15569:129:0` | scan-lane64 | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 157 | 0 | — |
| `8e08e9a15569:130:0` | touched | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 175 | 0 | — |
| `8e08e9a15569:131:0` | scan | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 151 | 0 | — |
| `8e08e9a15569:132:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 80 | 0 | — |
| `8e08e9a15569:133:0` | touched | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 62 | 0 | — |
| `8e08e9a15569:134:0` | scan | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 47 | 0 | — |
| `8e08e9a15569:135:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 553 | 0 | — |
| `8e08e9a15569:136:0` | touched | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 415 | 0 | — |
| `8e08e9a15569:137:0` | scan | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 305 | 0 | — |
| `8e08e9a15569:138:0` | scan-lane64 | w59/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.65 | 33 | 0 | — |
| `8e08e9a15569:139:0` | touched | w59/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.69 | 32 | 0 | — |
| `8e08e9a15569:140:0` | scan | w59/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 34 | 0 | — |
| `8e08e9a15569:141:0` | scan-lane64 | w59/noon-10 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 239 | 0 | — |
| `8e08e9a15569:142:0` | touched | w59/noon-10 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 230 | 0 | — |
| `8e08e9a15569:143:0` | scan | w59/noon-10 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 227 | 0 | — |
| `8e08e9a15569:144:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 84 | 0 | — |
| `8e08e9a15569:145:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 97 | 0 | — |
| `8e08e9a15569:146:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.88 | 74 | 0 | — |
| `8e08e9a15569:147:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 54 | 0 | — |
| `8e08e9a15569:148:0` | touched | goldilocks/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 62 | 0 | — |
| `8e08e9a15569:149:0` | scan | goldilocks/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 51 | 0 | — |
| `8e08e9a15569:150:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 365 | 0 | — |
| `8e08e9a15569:151:0` | touched | goldilocks/katsura-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 417 | 0 | — |
| `8e08e9a15569:152:0` | scan | goldilocks/katsura-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 315 | 0 | — |
| `8e08e9a15569:153:0` | scan-lane64 | goldilocks/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 159 | 0 | — |
| `8e08e9a15569:154:0` | touched | goldilocks/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 172 | 0 | — |
| `8e08e9a15569:155:0` | scan | goldilocks/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 146 | 0 | — |
| `8e08e9a15569:156:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 82 | 0 | — |
| `8e08e9a15569:157:0` | touched | goldilocks/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 69 | 0 | — |
| `8e08e9a15569:158:0` | scan | goldilocks/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.79 | 49 | 0 | — |
| `8e08e9a15569:159:0` | scan-lane64 | goldilocks/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 36 | 0 | — |
| `8e08e9a15569:160:0` | touched | goldilocks/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 36 | 0 | — |
| `8e08e9a15569:161:0` | scan | goldilocks/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 32 | 0 | — |
| `8e08e9a15569:162:0` | scan-lane64 | m31/katsura-12 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.0% | 0 | 0.67 | 29 | 0 | — |
| `8e08e9a15569:163:0` | touched | m31/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 32 | 0 | — |
| `8e08e9a15569:164:0` | scan | m31/katsura-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 28 | 0 | — |
| `8e08e9a15569:165:0` | scan-lane64 | m31/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 19 | 0 | — |
| `8e08e9a15569:166:0` | touched | m31/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.53 | 19 | 0 | — |
| `8e08e9a15569:167:0` | scan | m31/eco-12 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.53 | 15 | 0 | — |
| `8e08e9a15569:168:0` | scan-lane64 | m31/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 32 | 0 | — |
| `8e08e9a15569:169:0` | touched | m31/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 32 | 0 | — |
| `8e08e9a15569:170:0` | scan | m31/noon-9 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 30 | 0 | — |
| `8e08e9a15569:171:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.61 | 21 | 0 | — |
| `8e08e9a15569:172:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.59 | 18 | 0 | — |
| `8e08e9a15569:173:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.60 | 20 | 0 | — |
| `8e08e9a15569:174:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 91 | 0 | — |
| `8e08e9a15569:175:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 75 | 0 | — |
| `8e08e9a15569:176:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 96 | 0 | — |
| `8e08e9a15569:177:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 456 | 0 | — |
| `8e08e9a15569:178:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 427 | 0 | — |
| `8e08e9a15569:179:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 439 | 0 | — |
| `8e08e9a15569:180:0` | touched | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 69 | 0 | — |
| `8e08e9a15569:181:0` | scan | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 48 | 0 | — |
| `8e08e9a15569:182:0` | scan-lane64 | w59/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 56 | 0 | — |
| `8e08e9a15569:183:0` | touched | w59/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 31 | 0 | — |
| `8e08e9a15569:184:0` | scan | w59/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.71 | 27 | 0 | — |
| `8e08e9a15569:185:0` | scan-lane64 | w59/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 26 | 0 | — |
| `8e08e9a15569:186:0` | touched | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 191 | 0 | — |
| `8e08e9a15569:187:0` | scan | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 163 | 0 | — |
| `8e08e9a15569:188:0` | scan-lane64 | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 180 | 0 | — |
| `8e08e9a15569:189:0` | touched | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 58 | 0 | — |
| `8e08e9a15569:190:0` | scan | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.77 | 48 | 0 | — |
| `8e08e9a15569:191:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.90 | 82 | 0 | — |
| `8e08e9a15569:192:0` | touched | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 412 | 0 | — |
| `8e08e9a15569:193:0` | scan | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 339 | 0 | — |
| `8e08e9a15569:194:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 597 | 0 | — |
| `8e08e9a15569:195:0` | touched | w59/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 33 | 0 | — |
| `8e08e9a15569:196:0` | scan | w59/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.68 | 36 | 0 | — |
| `8e08e9a15569:197:0` | scan-lane64 | w59/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.65 | 31 | 0 | — |
| `8e08e9a15569:198:0` | touched | w59/noon-10 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 236 | 0 | — |
| `8e08e9a15569:199:0` | scan | w59/noon-10 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 247 | 0 | — |
| `8e08e9a15569:200:0` | scan-lane64 | w59/noon-10 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 249 | 0 | — |
| `8e08e9a15569:201:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 98 | 0 | — |
| `8e08e9a15569:202:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.87 | 85 | 0 | — |
| `8e08e9a15569:203:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 91 | 0 | — |
| `8e08e9a15569:204:0` | touched | goldilocks/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 61 | 0 | — |
| `8e08e9a15569:205:0` | scan | goldilocks/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 47 | 0 | — |
| `8e08e9a15569:206:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 54 | 0 | — |
| `8e08e9a15569:207:0` | touched | goldilocks/katsura-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 433 | 0 | — |
| `8e08e9a15569:208:0` | scan | goldilocks/katsura-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 371 | 0 | — |
| `8e08e9a15569:209:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 395 | 0 | — |
| `8e08e9a15569:210:0` | touched | goldilocks/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 186 | 0 | — |
| `8e08e9a15569:211:0` | scan | goldilocks/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 151 | 0 | — |
| `8e08e9a15569:212:0` | scan-lane64 | goldilocks/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 176 | 0 | — |
| `8e08e9a15569:213:0` | touched | goldilocks/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 59 | 0 | — |
| `8e08e9a15569:214:0` | scan | goldilocks/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 53 | 0 | — |
| `8e08e9a15569:215:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 76 | 0 | — |
| `8e08e9a15569:216:0` | touched | goldilocks/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 28 | 0 | — |
| `8e08e9a15569:217:0` | scan | goldilocks/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 34 | 0 | — |
| `8e08e9a15569:218:0` | scan-lane64 | goldilocks/noon-9 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.0% | 0 | 0.68 | 34 | 0 | — |
| `8e08e9a15569:219:0` | touched | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 29 | 0 | — |
| `8e08e9a15569:220:0` | scan | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 33 | 0 | — |
| `8e08e9a15569:221:0` | scan-lane64 | m31/katsura-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 31 | 0 | — |
| `8e08e9a15569:222:0` | touched | m31/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.53 | 18 | 0 | — |
| `8e08e9a15569:223:0` | scan | m31/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.54 | 14 | 0 | — |
| `8e08e9a15569:224:0` | scan-lane64 | m31/eco-12 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.54 | 17 | 0 | — |
| `8e08e9a15569:225:0` | touched | m31/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.65 | 27 | 0 | — |
| `8e08e9a15569:226:0` | scan | m31/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 28 | 0 | — |
| `8e08e9a15569:227:0` | scan-lane64 | m31/noon-9 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 30 | 0 | — |
| `8e08e9a15569:228:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.56 | 16 | 0 | — |
| `8e08e9a15569:229:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.62 | 15 | 0 | — |
| `8e08e9a15569:230:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.62 | 19 | 0 | — |
| `8e08e9a15569:231:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 64 | 0 | — |
| `8e08e9a15569:232:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 91 | 0 | — |
| `8e08e9a15569:233:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 95 | 0 | — |
| `8e08e9a15569:234:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 403 | 0 | — |
| `8e08e9a15569:235:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 433 | 0 | — |
| `8e08e9a15569:236:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 431 | 0 | — |
| `8e08e9a15569:237:0` | scan | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 52 | 0 | — |
| `8e08e9a15569:238:0` | scan-lane64 | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 56 | 0 | — |
| `8e08e9a15569:239:0` | touched | w59/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 68 | 0 | — |
| `8e08e9a15569:240:0` | scan | w59/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 21 | 0 | — |
| `8e08e9a15569:241:0` | scan-lane64 | w59/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.75 | 27 | 0 | — |
| `8e08e9a15569:242:0` | touched | w59/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 29 | 0 | — |
| `8e08e9a15569:243:0` | scan | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 152 | 0 | — |
| `8e08e9a15569:244:0` | scan-lane64 | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 159 | 0 | — |
| `8e08e9a15569:245:0` | touched | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 183 | 0 | — |
| `8e08e9a15569:246:0` | scan | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.77 | 42 | 0 | — |
| `8e08e9a15569:247:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 82 | 0 | — |
| `8e08e9a15569:248:0` | touched | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.80 | 65 | 0 | — |
| `8e08e9a15569:249:0` | scan | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 300 | 0 | — |
| `8e08e9a15569:250:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 571 | 0 | — |
| `8e08e9a15569:251:0` | touched | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 388 | 0 | — |
| `8e08e9a15569:252:0` | scan | w59/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 30 | 0 | — |
| `8e08e9a15569:253:0` | scan-lane64 | w59/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 34 | 0 | — |
| `8e08e9a15569:254:0` | touched | w59/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 27 | 0 | — |
| `8e08e9a15569:255:0` | scan | w59/noon-10 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 228 | 0 | — |
| `8e08e9a15569:256:0` | scan-lane64 | w59/noon-10 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 228 | 0 | — |
| `8e08e9a15569:257:0` | touched | w59/noon-10 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 224 | 0 | — |
| `8e08e9a15569:258:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 74 | 0 | — |
| `8e08e9a15569:259:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 91 | 0 | — |
| `8e08e9a15569:260:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 84 | 0 | — |
| `8e08e9a15569:261:0` | scan | goldilocks/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.77 | 51 | 0 | — |
| `8e08e9a15569:262:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 51 | 0 | — |
| `8e08e9a15569:263:0` | touched | goldilocks/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 54 | 0 | — |
| `8e08e9a15569:264:0` | scan | goldilocks/katsura-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 327 | 0 | — |
| `8e08e9a15569:265:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 353 | 0 | — |
| `8e08e9a15569:266:0` | touched | goldilocks/katsura-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 408 | 0 | — |
| `8e08e9a15569:267:0` | scan | goldilocks/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 144 | 0 | — |
| `8e08e9a15569:268:0` | scan-lane64 | goldilocks/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 151 | 0 | — |
| `8e08e9a15569:269:0` | touched | goldilocks/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 174 | 0 | — |
| `8e08e9a15569:270:0` | scan | goldilocks/mq-full-11-s0 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.78 | 44 | 0 | — |
| `8e08e9a15569:271:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 80 | 0 | — |
| `8e08e9a15569:272:0` | touched | goldilocks/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 59 | 0 | — |
| `8e08e9a15569:273:0` | scan | goldilocks/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 36 | 0 | — |
| `8e08e9a15569:274:0` | scan-lane64 | goldilocks/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 29 | 0 | — |
| `8e08e9a15569:275:0` | touched | goldilocks/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 27 | 0 | — |
| `8e08e9a15569:276:0` | scan | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 36 | 0 | — |
| `8e08e9a15569:277:0` | scan-lane64 | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 28 | 0 | — |
| `8e08e9a15569:278:0` | touched | m31/katsura-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.68 | 29 | 0 | — |
| `8e08e9a15569:279:0` | scan | m31/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.56 | 12 | 0 | — |
| `8e08e9a15569:280:0` | scan-lane64 | m31/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.51 | 18 | 0 | — |
| `8e08e9a15569:281:0` | touched | m31/eco-12 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 18 | 0 | — |
| `8e08e9a15569:282:0` | scan | m31/noon-9 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 26 | 0 | — |
| `8e08e9a15569:283:0` | scan-lane64 | m31/noon-9 | 1 | 4 | 0/0 | 0.3% | 0.0% | 0.1% | 0 | 0.91 | 28 | 0 | — |
| `8e08e9a15569:284:0` | touched | m31/noon-9 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.2% | 0 | 0.93 | 37 | 0 | — |
| `8e08e9a15569:285:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.62 | 20 | 0 | — |
| `8e08e9a15569:286:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.61 | 22 | 0 | — |
| `8e08e9a15569:287:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.55 | 12 | 0 | — |
| `8e08e9a15569:288:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 86 | 0 | — |
| `8e08e9a15569:289:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 82 | 0 | — |
| `8e08e9a15569:290:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 81 | 0 | — |
| `8e08e9a15569:291:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 406 | 0 | — |
| `8e08e9a15569:292:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 404 | 0 | — |
| `8e08e9a15569:293:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 387 | 0 | — |
| `8e08e9a15569:294:0` | scan-lane64 | w59/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 55 | 0 | — |
| `8e08e9a15569:295:0` | touched | w59/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 57 | 0 | — |
| `8e08e9a15569:296:0` | scan | w59/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.74 | 43 | 0 | — |
| `8e08e9a15569:297:0` | scan-lane64 | w59/eco-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 29 | 0 | — |
| `8e08e9a15569:298:0` | touched | w59/eco-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 25 | 0 | — |
| `8e08e9a15569:299:0` | scan | w59/eco-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 20 | 0 | — |
| `8e08e9a15569:300:0` | scan-lane64 | w59/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 162 | 0 | — |
| `8e08e9a15569:301:0` | touched | w59/eco-13 | 1 | 5 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 181 | 0 | — |
| `8e08e9a15569:302:0` | scan | w59/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 142 | 0 | — |
| `8e08e9a15569:303:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 88 | 0 | — |
| `8e08e9a15569:304:0` | touched | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 69 | 0 | — |
| `8e08e9a15569:305:0` | scan | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 43 | 0 | — |
| `8e08e9a15569:306:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 562 | 0 | — |
| `8e08e9a15569:307:0` | touched | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 407 | 0 | — |
| `8e08e9a15569:308:0` | scan | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 313 | 0 | — |
| `8e08e9a15569:309:0` | scan-lane64 | w59/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 29 | 0 | — |
| `8e08e9a15569:310:0` | touched | w59/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 29 | 0 | — |
| `8e08e9a15569:311:0` | scan | w59/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 41 | 0 | — |
| `8e08e9a15569:312:0` | scan-lane64 | w59/noon-10 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 227 | 0 | — |
| `8e08e9a15569:313:0` | touched | w59/noon-10 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 227 | 0 | — |
| `8e08e9a15569:314:0` | scan | w59/noon-10 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 232 | 0 | — |
| `8e08e9a15569:315:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 99 | 0 | — |
| `8e08e9a15569:316:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 99 | 0 | — |
| `8e08e9a15569:317:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.89 | 81 | 0 | — |
| `8e08e9a15569:318:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 56 | 0 | — |
| `8e08e9a15569:319:0` | touched | goldilocks/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 57 | 0 | — |
| `8e08e9a15569:320:0` | scan | goldilocks/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 49 | 0 | — |
| `8e08e9a15569:321:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 354 | 0 | — |
| `8e08e9a15569:322:0` | touched | goldilocks/katsura-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 407 | 0 | — |
| `8e08e9a15569:323:0` | scan | goldilocks/katsura-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 328 | 0 | — |
| `8e08e9a15569:324:0` | scan-lane64 | goldilocks/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 159 | 0 | — |
| `8e08e9a15569:325:0` | touched | goldilocks/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 180 | 0 | — |
| `8e08e9a15569:326:0` | scan | goldilocks/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 135 | 0 | — |
| `8e08e9a15569:327:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 80 | 0 | — |
| `8e08e9a15569:328:0` | touched | goldilocks/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 71 | 0 | — |
| `8e08e9a15569:329:0` | scan | goldilocks/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 45 | 0 | — |
| `8e08e9a15569:330:0` | scan-lane64 | goldilocks/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 30 | 0 | — |
| `8e08e9a15569:331:0` | touched | goldilocks/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.69 | 26 | 0 | — |
| `8e08e9a15569:332:0` | scan | goldilocks/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 29 | 0 | — |
| `8e08e9a15569:333:0` | scan-lane64 | m31/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 29 | 0 | — |
| `8e08e9a15569:334:0` | touched | m31/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 39 | 0 | — |
| `8e08e9a15569:335:0` | scan | m31/katsura-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 30 | 0 | — |
| `8e08e9a15569:336:0` | scan-lane64 | m31/eco-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 15 | 0 | — |
| `8e08e9a15569:337:0` | touched | m31/eco-12 | 1 | 5 | 0/0 | 0.3% | 0.0% | 0.1% | 0 | 0.52 | 17 | 0 | — |
| `8e08e9a15569:338:0` | scan | m31/eco-12 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 16 | 0 | — |
| `8e08e9a15569:339:0` | scan-lane64 | m31/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 34 | 0 | — |
| `8e08e9a15569:340:0` | touched | m31/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 30 | 0 | — |
| `8e08e9a15569:341:0` | scan | m31/noon-9 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.65 | 33 | 0 | — |
| `8e08e9a15569:342:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.61 | 24 | 0 | — |
| `8e08e9a15569:343:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.57 | 23 | 0 | — |
| `8e08e9a15569:344:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.62 | 17 | 0 | — |
| `8e08e9a15569:345:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 88 | 0 | — |
| `8e08e9a15569:346:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 81 | 0 | — |
| `8e08e9a15569:347:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 93 | 0 | — |
| `8e08e9a15569:348:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 438 | 0 | — |
| `8e08e9a15569:349:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 386 | 0 | — |
| `8e08e9a15569:350:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 430 | 0 | — |
| `8e08e9a15569:351:0` | touched | w59/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 63 | 0 | — |
| `8e08e9a15569:352:0` | scan | w59/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 54 | 0 | — |
| `8e08e9a15569:353:0` | scan-lane64 | w59/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 51 | 0 | — |
| `8e08e9a15569:354:0` | touched | w59/eco-12 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.77 | 35 | 0 | — |
| `8e08e9a15569:355:0` | scan | w59/eco-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 26 | 0 | — |
| `8e08e9a15569:356:0` | scan-lane64 | w59/eco-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 29 | 0 | — |
| `8e08e9a15569:357:0` | touched | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 174 | 0 | — |
| `8e08e9a15569:358:0` | scan | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 163 | 0 | — |
| `8e08e9a15569:359:0` | scan-lane64 | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 172 | 0 | — |
| `8e08e9a15569:360:0` | touched | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 65 | 0 | — |
| `8e08e9a15569:361:0` | scan | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 51 | 0 | — |
| `8e08e9a15569:362:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 79 | 0 | — |
| `8e08e9a15569:363:0` | touched | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 391 | 0 | — |
| `8e08e9a15569:364:0` | scan | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 308 | 0 | — |
| `8e08e9a15569:365:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 576 | 0 | — |
| `8e08e9a15569:366:0` | touched | w59/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 37 | 0 | — |
| `8e08e9a15569:367:0` | scan | w59/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 30 | 0 | — |
| `8e08e9a15569:368:0` | scan-lane64 | w59/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 27 | 0 | — |
| `8e08e9a15569:369:0` | touched | w59/noon-10 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 233 | 0 | — |
| `8e08e9a15569:370:0` | scan | w59/noon-10 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 254 | 0 | — |
| `8e08e9a15569:371:0` | scan-lane64 | w59/noon-10 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 244 | 0 | — |
| `8e08e9a15569:372:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 112 | 0 | — |
| `8e08e9a15569:373:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 83 | 0 | — |
| `8e08e9a15569:374:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 95 | 0 | — |
| `8e08e9a15569:375:0` | touched | goldilocks/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 66 | 0 | — |
| `8e08e9a15569:376:0` | scan | goldilocks/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.79 | 48 | 0 | — |
| `8e08e9a15569:377:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.88 | 55 | 0 | — |
| `8e08e9a15569:378:0` | touched | goldilocks/katsura-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 427 | 0 | — |
| `8e08e9a15569:379:0` | scan | goldilocks/katsura-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 335 | 0 | — |
| `8e08e9a15569:380:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 374 | 0 | — |
| `8e08e9a15569:381:0` | touched | goldilocks/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 190 | 0 | — |
| `8e08e9a15569:382:0` | scan | goldilocks/eco-13 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 162 | 0 | — |
| `8e08e9a15569:383:0` | scan-lane64 | goldilocks/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 171 | 0 | — |
| `8e08e9a15569:384:0` | touched | goldilocks/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 64 | 0 | — |
| `8e08e9a15569:385:0` | scan | goldilocks/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 51 | 0 | — |
| `8e08e9a15569:386:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 85 | 0 | — |
| `8e08e9a15569:387:0` | touched | goldilocks/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.68 | 33 | 0 | — |
| `8e08e9a15569:388:0` | scan | goldilocks/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.68 | 34 | 0 | — |
| `8e08e9a15569:389:0` | scan-lane64 | goldilocks/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 33 | 0 | — |
| `8e08e9a15569:390:0` | touched | m31/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 31 | 0 | — |
| `8e08e9a15569:391:0` | scan | m31/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 26 | 0 | — |
| `8e08e9a15569:392:0` | scan-lane64 | m31/katsura-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.69 | 34 | 0 | — |
| `8e08e9a15569:393:0` | touched | m31/eco-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.51 | 15 | 0 | — |
| `8e08e9a15569:394:0` | scan | m31/eco-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 17 | 0 | — |
| `8e08e9a15569:395:0` | scan-lane64 | m31/eco-12 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.52 | 18 | 0 | — |
| `8e08e9a15569:396:0` | touched | m31/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 31 | 0 | — |
| `8e08e9a15569:397:0` | scan | m31/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 31 | 0 | — |
| `8e08e9a15569:398:0` | scan-lane64 | m31/noon-9 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 29 | 0 | — |
| `8e08e9a15569:399:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.56 | 18 | 0 | — |
| `8e08e9a15569:400:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.60 | 19 | 0 | — |
| `8e08e9a15569:401:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.60 | 18 | 0 | — |
| `8e08e9a15569:402:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 81 | 0 | — |
| `8e08e9a15569:403:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.2% | 0 | 0.96 | 84 | 0 | — |
| `8e08e9a15569:404:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 93 | 0 | — |
| `8e08e9a15569:405:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 380 | 0 | — |
| `8e08e9a15569:406:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 428 | 0 | — |
| `8e08e9a15569:407:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 427 | 0 | — |
| `8e08e9a15569:408:0` | scan | w59/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.76 | 49 | 0 | — |
| `8e08e9a15569:409:0` | scan-lane64 | w59/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 51 | 0 | — |
| `8e08e9a15569:410:0` | touched | w59/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.2% | 0 | 0.92 | 53 | 0 | — |
| `8e08e9a15569:411:0` | scan | w59/eco-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.70 | 22 | 0 | — |
| `8e08e9a15569:412:0` | scan-lane64 | w59/eco-12 | 1 | 7 | 0/0 | 0.3% | 0.0% | 0.1% | 0 | 0.74 | 33 | 0 | — |
| `8e08e9a15569:413:0` | touched | w59/eco-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.76 | 28 | 0 | — |
| `8e08e9a15569:414:0` | scan | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 156 | 0 | — |
| `8e08e9a15569:415:0` | scan-lane64 | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 165 | 0 | — |
| `8e08e9a15569:416:0` | touched | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 178 | 0 | — |
| `8e08e9a15569:417:0` | scan | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.80 | 43 | 0 | — |
| `8e08e9a15569:418:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 78 | 0 | — |
| `8e08e9a15569:419:0` | touched | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.79 | 65 | 0 | — |
| `8e08e9a15569:420:0` | scan | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 308 | 0 | — |
| `8e08e9a15569:421:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 563 | 0 | — |
| `8e08e9a15569:422:0` | touched | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 383 | 0 | — |
| `8e08e9a15569:423:0` | scan | w59/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 35 | 0 | — |
| `8e08e9a15569:424:0` | scan-lane64 | w59/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.64 | 31 | 0 | — |
| `8e08e9a15569:425:0` | touched | w59/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 27 | 0 | — |
| `8e08e9a15569:426:0` | scan | w59/noon-10 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 233 | 0 | — |
| `8e08e9a15569:427:0` | scan-lane64 | w59/noon-10 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 228 | 0 | — |
| `8e08e9a15569:428:0` | touched | w59/noon-10 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 227 | 0 | — |
| `8e08e9a15569:429:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 74 | 0 | — |
| `8e08e9a15569:430:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 86 | 0 | — |
| `8e08e9a15569:431:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.85 | 97 | 0 | — |
| `8e08e9a15569:432:0` | scan | goldilocks/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.75 | 45 | 0 | — |
| `8e08e9a15569:433:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.87 | 50 | 0 | — |
| `8e08e9a15569:434:0` | touched | goldilocks/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 67 | 0 | — |
| `8e08e9a15569:435:0` | scan | goldilocks/katsura-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 327 | 0 | — |
| `8e08e9a15569:436:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 375 | 0 | — |
| `8e08e9a15569:437:0` | touched | goldilocks/katsura-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 421 | 0 | — |
| `8e08e9a15569:438:0` | scan | goldilocks/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 160 | 0 | — |
| `8e08e9a15569:439:0` | scan-lane64 | goldilocks/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 161 | 0 | — |
| `8e08e9a15569:440:0` | touched | goldilocks/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 177 | 0 | — |
| `8e08e9a15569:441:0` | scan | goldilocks/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 57 | 0 | — |
| `8e08e9a15569:442:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 78 | 0 | — |
| `8e08e9a15569:443:0` | touched | goldilocks/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 61 | 0 | — |
| `8e08e9a15569:444:0` | scan | goldilocks/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 33 | 0 | — |
| `8e08e9a15569:445:0` | scan-lane64 | goldilocks/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.65 | 31 | 0 | — |
| `8e08e9a15569:446:0` | touched | goldilocks/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 29 | 0 | — |
| `8e08e9a15569:447:0` | scan | m31/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 29 | 0 | — |
| `8e08e9a15569:448:0` | scan-lane64 | m31/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 33 | 0 | — |
| `8e08e9a15569:449:0` | touched | m31/katsura-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 30 | 0 | — |
| `8e08e9a15569:450:0` | scan | m31/eco-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.50 | 15 | 0 | — |
| `8e08e9a15569:451:0` | scan-lane64 | m31/eco-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.55 | 17 | 0 | — |
| `8e08e9a15569:452:0` | touched | m31/eco-12 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.54 | 18 | 0 | — |
| `8e08e9a15569:453:0` | scan | m31/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 31 | 0 | — |
| `8e08e9a15569:454:0` | scan-lane64 | m31/noon-9 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.90 | 41 | 0 | — |
| `8e08e9a15569:455:0` | touched | m31/noon-9 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 29 | 0 | — |
| `8e08e9a15569:456:0` | scan-lane64 | w59/gen-chandrasekhar-h-11 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.61 | 18 | 0 | — |
| `8e08e9a15569:457:0` | touched | w59/gen-chandrasekhar-h-11 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.64 | 16 | 0 | — |
| `8e08e9a15569:458:0` | scan | w59/gen-chandrasekhar-h-11 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.59 | 18 | 0 | — |
| `8e08e9a15569:459:0` | scan-lane64 | w59/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 80 | 0 | — |
| `8e08e9a15569:460:0` | touched | w59/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.85 | 97 | 0 | — |
| `8e08e9a15569:461:0` | scan | w59/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 69 | 0 | — |
| `8e08e9a15569:462:0` | scan-lane64 | w59/gen-chandrasekhar-h-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 419 | 0 | — |
| `8e08e9a15569:463:0` | touched | w59/gen-chandrasekhar-h-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 426 | 0 | — |
| `8e08e9a15569:464:0` | scan | w59/gen-chandrasekhar-h-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 368 | 0 | — |
| `8e08e9a15569:465:0` | scan-lane64 | w59/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 51 | 0 | — |
| `8e08e9a15569:466:0` | touched | w59/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 57 | 0 | — |
| `8e08e9a15569:467:0` | scan | w59/katsura-12 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.75 | 49 | 0 | — |
| `8e08e9a15569:468:0` | scan-lane64 | w59/eco-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.73 | 26 | 0 | — |
| `8e08e9a15569:469:0` | touched | w59/eco-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 25 | 0 | — |
| `8e08e9a15569:470:0` | scan | w59/eco-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.2% | 0 | 0.64 | 26 | 0 | — |
| `8e08e9a15569:471:0` | scan-lane64 | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 156 | 0 | — |
| `8e08e9a15569:472:0` | touched | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 164 | 0 | — |
| `8e08e9a15569:473:0` | scan | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 141 | 0 | — |
| `8e08e9a15569:474:0` | scan-lane64 | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 94 | 0 | — |
| `8e08e9a15569:475:0` | touched | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.78 | 59 | 0 | — |
| `8e08e9a15569:476:0` | scan | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 46 | 0 | — |
| `8e08e9a15569:477:0` | scan-lane64 | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 557 | 0 | — |
| `8e08e9a15569:478:0` | touched | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 400 | 0 | — |
| `8e08e9a15569:479:0` | scan | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 314 | 0 | — |
| `8e08e9a15569:480:0` | scan-lane64 | w59/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 29 | 0 | — |
| `8e08e9a15569:481:0` | touched | w59/noon-9 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.65 | 41 | 0 | — |
| `8e08e9a15569:482:0` | scan | w59/noon-9 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.69 | 34 | 0 | — |
| `8e08e9a15569:483:0` | scan-lane64 | w59/noon-10 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 250 | 0 | — |
| `8e08e9a15569:484:0` | touched | w59/noon-10 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 252 | 0 | — |
| `8e08e9a15569:485:0` | scan | w59/noon-10 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 237 | 0 | — |
| `8e08e9a15569:486:0` | scan-lane64 | goldilocks/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 92 | 0 | — |
| `8e08e9a15569:487:0` | touched | goldilocks/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.86 | 93 | 0 | — |
| `8e08e9a15569:488:0` | scan | goldilocks/gen-chandrasekhar-h-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 88 | 0 | — |
| `8e08e9a15569:489:0` | scan-lane64 | goldilocks/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 72 | 0 | — |
| `8e08e9a15569:490:0` | touched | goldilocks/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.77 | 61 | 0 | — |
| `8e08e9a15569:491:0` | scan | goldilocks/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.77 | 52 | 0 | — |
| `8e08e9a15569:492:0` | scan-lane64 | goldilocks/katsura-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 391 | 0 | — |
| `8e08e9a15569:493:0` | touched | goldilocks/katsura-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 419 | 0 | — |
| `8e08e9a15569:494:0` | scan | goldilocks/katsura-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 341 | 0 | — |
| `8e08e9a15569:495:0` | scan-lane64 | goldilocks/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 165 | 0 | — |
| `8e08e9a15569:496:0` | touched | goldilocks/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 177 | 0 | — |
| `8e08e9a15569:497:0` | scan | goldilocks/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 138 | 0 | — |
| `8e08e9a15569:498:0` | scan-lane64 | goldilocks/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.91 | 90 | 0 | — |
| `8e08e9a15569:499:0` | touched | goldilocks/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 62 | 0 | — |
| `8e08e9a15569:500:0` | scan | goldilocks/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 63 | 0 | — |
| `8e08e9a15569:501:0` | scan-lane64 | goldilocks/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.66 | 31 | 0 | — |
| `8e08e9a15569:502:0` | touched | goldilocks/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.69 | 31 | 0 | — |
| `8e08e9a15569:503:0` | scan | goldilocks/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.70 | 33 | 0 | — |
| `8e08e9a15569:504:0` | scan-lane64 | m31/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.66 | 42 | 0 | — |
| `8e08e9a15569:505:0` | touched | m31/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.67 | 31 | 0 | — |
| `8e08e9a15569:506:0` | scan | m31/katsura-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.67 | 29 | 0 | — |
| `8e08e9a15569:507:0` | scan-lane64 | m31/eco-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.53 | 13 | 0 | — |
| `8e08e9a15569:508:0` | touched | m31/eco-12 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.0% | 0 | 0.53 | 20 | 0 | — |
| `8e08e9a15569:509:0` | scan | m31/eco-12 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.51 | 17 | 0 | — |
| `8e08e9a15569:510:0` | scan-lane64 | m31/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 31 | 0 | — |
| `8e08e9a15569:511:0` | touched | m31/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.90 | 31 | 0 | — |
| `8e08e9a15569:512:0` | scan | m31/noon-9 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 38 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
