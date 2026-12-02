# bench-job 8d7bfa9be058 (publication)

## Provenance

- issue #1417, agent `typed-meandering-wave@research/1417-handover-pinned`; stop: complete
- manifest `8d7bfa9be058a12853e032770c5fa04ba91316e7b346586fb1af880f513683f9`, journal `3b5c67068cb3a10ed46b49ebc6c32b8127e3b1e9333d6e05695e3172392c225e`
- cpus 8-23, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 135), median clock (kHz) w59/eco-13@1w/grobx/perf-cycles 4352920, w59/eco-13@1w/handover-7/perf-cycles 4293133, w59/eco-13@1w/handover-8/perf-cycles 4298524, w59/eco-13@1w/mc/perf-cycles 4289729, w59/eco-13@1w/sig/perf-cycles 4353288, w59/mq-full-11-s0@1w/grobx/perf-cycles 4287421, w59/mq-full-11-s0@1w/handover-7/perf-cycles 4108372, w59/mq-full-11-s0@1w/handover-8/perf-cycles 4053295, w59/mq-full-11-s0@1w/mc/perf-cycles 4148928, w59/mq-full-11-s0@1w/sig/perf-cycles 4320025, w59/mq-full-12-s0@1w/grobx/perf-cycles 4342777, w59/mq-full-12-s0@1w/handover-7/perf-cycles 4239891, w59/mq-full-12-s0@1w/handover-8/perf-cycles 4198217, w59/mq-full-12-s0@1w/mc/perf-cycles 4254004, w59/mq-full-12-s0@1w/sig/perf-cycles 4365548

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| sig | `3778ffd49baa` | `aeb06a50524bc36a` | release | --features research-sigf4; thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| mc | `3778ffd49baa` | `aeb06a50524bc36a` | release | --features research-sigf4; thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| handover-7 | `3778ffd49baa` | `aeb06a50524bc36a` | release | --features research-sigf4; thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| handover-8 | `3778ffd49baa` | `aeb06a50524bc36a` | release | --features research-sigf4; thin LTO, codegen-units 16 | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; rustflags=-C target-cpu=x86-64-v3` |
| grobx | `8005a2a1670a` | `782ba5a17ebf2db4` | release | thin LTO, codegen-units 16, -C target-cpu=x86-64-v3 | no stamp |

## Attempts

135 attempts: ok 135; contaminated 3 (excluded from timing); complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 135. Only completed attempts are timed; a timeout is censored at the cap.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| w59/eco-13 | 1 | sig | 9 | 10,340.17 | 411.4 |
| w59/eco-13 | 1 | mc | 9 | 15,088.33 | 691.4 |
| w59/eco-13 | 1 | handover-7 | 9 | 12,551.74 | 630.9 |
| w59/eco-13 | 1 | handover-8 | 9 | 12,573.60 | 637.8 |
| w59/eco-13 | 1 | grobx | 8 | 8,482.43 | 115.4 |
| w59/mq-full-11-s0 | 1 | sig | 9 | 3,690.07 | 200.6 |
| w59/mq-full-11-s0 | 1 | mc | 9 | 5,033.70 | 365.6 |
| w59/mq-full-11-s0 | 1 | handover-7 | 9 | 5,493.08 | 427.2 |
| w59/mq-full-11-s0 | 1 | handover-8 | 9 | 5,634.04 | 464.8 |
| w59/mq-full-11-s0 | 1 | grobx | 9 | 2,892.11 | 91.3 |
| w59/mq-full-12-s0 | 1 | sig | 9 | 23,557.78 | 717.8 |
| w59/mq-full-12-s0 | 1 | handover-8 | 9 | 32,692.84 | 1571.2 |
| w59/mq-full-12-s0 | 1 | grobx | 9 | 19,927.09 | 342.9 |
| w59/mq-full-12-s0 | 1 | mc | 8 | 30,057.84 | 1313.0 |
| w59/mq-full-12-s0 | 1 | handover-7 | 8 | 32,619.26 | 1436.2 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- w59/eco-13 grobx: 1w 8,482.43 (1.00x)
- w59/eco-13 handover-7: 1w 12,551.74 (1.00x)
- w59/eco-13 handover-8: 1w 12,573.60 (1.00x)
- w59/eco-13 mc: 1w 15,088.33 (1.00x)
- w59/eco-13 sig: 1w 10,340.17 (1.00x)
- w59/mq-full-11-s0 grobx: 1w 2,892.11 (1.00x)
- w59/mq-full-11-s0 handover-7: 1w 5,493.08 (1.00x)
- w59/mq-full-11-s0 handover-8: 1w 5,634.04 (1.00x)
- w59/mq-full-11-s0 mc: 1w 5,033.70 (1.00x)
- w59/mq-full-11-s0 sig: 1w 3,690.07 (1.00x)
- w59/mq-full-12-s0 grobx: 1w 19,927.09 (1.00x)
- w59/mq-full-12-s0 handover-7: 1w 32,619.26 (1.00x)
- w59/mq-full-12-s0 handover-8: 1w 32,692.84 (1.00x)
- w59/mq-full-12-s0 mc: 1w 30,057.84 (1.00x)
- w59/mq-full-12-s0 sig: 1w 23,557.78 (1.00x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
| w59/eco-13 | 1 | mc ÷ sig | 9 | 1.456 [1.440, 1.468] | 1.05 | regression (upper 1.468 > 1.05) |
| w59/eco-13 | 1 | handover-7 ÷ sig | 9 | 1.213 [1.210, 1.221] | 1.05 | regression (upper 1.221 > 1.05) |
| w59/eco-13 | 1 | handover-8 ÷ sig | 9 | 1.216 [1.211, 1.223] | 1.05 | regression (upper 1.223 > 1.05) |
| w59/eco-13 | 1 | grobx ÷ sig | 8 | 0.821 [0.815, 0.823] | 1.05 | stopped (n = 8 < 9) |
| w59/mq-full-11-s0 | 1 | mc ÷ sig | 9 | 1.365 [1.360, 1.370] | 1.05 | regression (upper 1.370 > 1.05) |
| w59/mq-full-11-s0 | 1 | handover-7 ÷ sig | 9 | 1.492 [1.484, 1.494] | 1.05 | regression (upper 1.494 > 1.05) |
| w59/mq-full-11-s0 | 1 | handover-8 ÷ sig | 9 | 1.525 [1.523, 1.536] | 1.05 | regression (upper 1.536 > 1.05) |
| w59/mq-full-11-s0 | 1 | grobx ÷ sig | 9 | 0.783 [0.781, 0.789] | 1.05 | no-regression (upper 0.789 ≤ 1.05) |
| w59/mq-full-12-s0 | 1 | handover-8 ÷ sig | 9 | 1.388 [1.381, 1.391] | 1.05 | regression (upper 1.391 > 1.05) |
| w59/mq-full-12-s0 | 1 | grobx ÷ sig | 9 | 0.845 [0.843, 0.847] | 1.05 | no-regression (upper 0.847 ≤ 1.05) |
| w59/mq-full-12-s0 | 1 | mc ÷ sig | 8 | 1.276 [1.270, 1.278] | 1.05 | stopped (n = 8 < 9) |
| w59/mq-full-12-s0 | 1 | handover-7 ÷ sig | 8 | 1.385 [1.381, 1.387] | 1.05 | stopped (n = 8 < 9) |

## Verification

- w59/eco-13: consistent (b839d54a4e409e94)
- w59/mq-full-11-s0: consistent (d22d79fdeb356f50)
- w59/mq-full-12-s0: consistent (03d84913cbc83604)
- `8d7bfa9be058:11:0` mc w59/mq-full-12-s0 @1 rep 0: ok, contaminated
- `8d7bfa9be058:12:0` handover-7 w59/mq-full-12-s0 @1 rep 0: ok, contaminated
- `8d7bfa9be058:18:0` grobx w59/eco-13 @1 rep 1: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `8d7bfa9be058:0:0` | sig | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 137 | 0 | — |
| `8d7bfa9be058:1:0` | mc | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 208 | 0 | — |
| `8d7bfa9be058:2:0` | handover-7 | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 188 | 0 | — |
| `8d7bfa9be058:3:0` | handover-8 | w59/eco-13 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 188 | 0 | — |
| `8d7bfa9be058:4:0` | grobx | w59/eco-13 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 120 | 0 | — |
| `8d7bfa9be058:5:0` | sig | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 54 | 0 | — |
| `8d7bfa9be058:6:0` | mc | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 65 | 0 | — |
| `8d7bfa9be058:7:0` | handover-7 | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.2% | 0 | 0.83 | 76 | 0 | — |
| `8d7bfa9be058:8:0` | handover-8 | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.84 | 77 | 0 | — |
| `8d7bfa9be058:9:0` | grobx | w59/mq-full-11-s0 | 1 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.80 | 40 | 0 | — |
| `8d7bfa9be058:10:0` | sig | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 338 | 0 | — |
| `8d7bfa9be058:11:0` | mc | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.7% | 0.0% | 0.1% | 0 | 1.00 | 465 | 0 | — |
| `8d7bfa9be058:12:0` | handover-7 | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.5% | 0.0% | 0.1% | 0 | 1.00 | 451 | 0 | — |
| `8d7bfa9be058:13:0` | handover-8 | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 432 | 0 | — |
| `8d7bfa9be058:14:0` | grobx | w59/mq-full-12-s0 | 1 | 0 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 265 | 0 | — |
| `8d7bfa9be058:15:0` | mc | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 187 | 0 | — |
| `8d7bfa9be058:16:0` | handover-7 | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 174 | 0 | — |
| `8d7bfa9be058:17:0` | handover-8 | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 169 | 0 | — |
| `8d7bfa9be058:18:0` | grobx | w59/eco-13 | 1 | 1 | 0/1 | 0.1% | 0.0% | 0.0% | 0 | 1.12 | 137 | 0 | — |
| `8d7bfa9be058:19:0` | sig | w59/eco-13 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 149 | 0 | — |
| `8d7bfa9be058:20:0` | mc | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 63 | 0 | — |
| `8d7bfa9be058:21:0` | handover-7 | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.96 | 75 | 0 | — |
| `8d7bfa9be058:22:0` | handover-8 | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.83 | 83 | 0 | — |
| `8d7bfa9be058:23:0` | grobx | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.3% | 0.0% | 0.1% | 0 | 0.81 | 42 | 0 | — |
| `8d7bfa9be058:24:0` | sig | w59/mq-full-11-s0 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.81 | 61 | 0 | — |
| `8d7bfa9be058:25:0` | mc | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 420 | 0 | — |
| `8d7bfa9be058:26:0` | handover-7 | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 450 | 0 | — |
| `8d7bfa9be058:27:0` | handover-8 | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 455 | 0 | — |
| `8d7bfa9be058:28:0` | grobx | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 273 | 0 | — |
| `8d7bfa9be058:29:0` | sig | w59/mq-full-12-s0 | 1 | 1 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 336 | 0 | — |
| `8d7bfa9be058:30:0` | handover-7 | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 166 | 0 | — |
| `8d7bfa9be058:31:0` | handover-8 | w59/eco-13 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 168 | 0 | — |
| `8d7bfa9be058:32:0` | grobx | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 110 | 0 | — |
| `8d7bfa9be058:33:0` | sig | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 143 | 0 | — |
| `8d7bfa9be058:34:0` | mc | w59/eco-13 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 210 | 0 | — |
| `8d7bfa9be058:35:0` | handover-7 | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 77 | 0 | — |
| `8d7bfa9be058:36:0` | handover-8 | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 71 | 0 | — |
| `8d7bfa9be058:37:0` | grobx | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 33 | 0 | — |
| `8d7bfa9be058:38:0` | sig | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.79 | 52 | 0 | — |
| `8d7bfa9be058:39:0` | mc | w59/mq-full-11-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 65 | 0 | — |
| `8d7bfa9be058:40:0` | handover-7 | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 434 | 0 | — |
| `8d7bfa9be058:41:0` | handover-8 | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 1.00 | 434 | 0 | — |
| `8d7bfa9be058:42:0` | grobx | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 274 | 0 | — |
| `8d7bfa9be058:43:0` | sig | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.98 | 320 | 0 | — |
| `8d7bfa9be058:44:0` | mc | w59/mq-full-12-s0 | 1 | 2 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 400 | 0 | — |
| `8d7bfa9be058:45:0` | handover-8 | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 166 | 0 | — |
| `8d7bfa9be058:46:0` | grobx | w59/eco-13 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.94 | 110 | 0 | — |
| `8d7bfa9be058:47:0` | sig | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.92 | 124 | 0 | — |
| `8d7bfa9be058:48:0` | mc | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 202 | 0 | — |
| `8d7bfa9be058:49:0` | handover-7 | w59/eco-13 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 173 | 0 | — |
| `8d7bfa9be058:50:0` | handover-8 | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.82 | 79 | 0 | — |
| `8d7bfa9be058:51:0` | grobx | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 32 | 0 | — |
| `8d7bfa9be058:52:0` | sig | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 0.79 | 49 | 0 | — |
| `8d7bfa9be058:53:0` | mc | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 73 | 0 | — |
| `8d7bfa9be058:54:0` | handover-7 | w59/mq-full-11-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 76 | 0 | — |
| `8d7bfa9be058:55:0` | handover-8 | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 451 | 0 | — |
| `8d7bfa9be058:56:0` | grobx | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 281 | 0 | — |
| `8d7bfa9be058:57:0` | sig | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 347 | 0 | — |
| `8d7bfa9be058:58:0` | mc | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 409 | 0 | — |
| `8d7bfa9be058:59:0` | handover-7 | w59/mq-full-12-s0 | 1 | 3 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 442 | 0 | — |
| `8d7bfa9be058:60:0` | grobx | w59/eco-13 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 118 | 0 | — |
| `8d7bfa9be058:61:0` | sig | w59/eco-13 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.92 | 146 | 0 | — |
| `8d7bfa9be058:62:0` | mc | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 210 | 0 | — |
| `8d7bfa9be058:63:0` | handover-7 | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 171 | 0 | — |
| `8d7bfa9be058:64:0` | handover-8 | w59/eco-13 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 180 | 0 | — |
| `8d7bfa9be058:65:0` | grobx | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 38 | 0 | — |
| `8d7bfa9be058:66:0` | sig | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.79 | 51 | 0 | — |
| `8d7bfa9be058:67:0` | mc | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 63 | 0 | — |
| `8d7bfa9be058:68:0` | handover-7 | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 79 | 0 | — |
| `8d7bfa9be058:69:0` | handover-8 | w59/mq-full-11-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 83 | 0 | — |
| `8d7bfa9be058:70:0` | grobx | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 276 | 0 | — |
| `8d7bfa9be058:71:0` | sig | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 321 | 0 | — |
| `8d7bfa9be058:72:0` | mc | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 417 | 0 | — |
| `8d7bfa9be058:73:0` | handover-7 | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 451 | 0 | — |
| `8d7bfa9be058:74:0` | handover-8 | w59/mq-full-12-s0 | 1 | 4 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 446 | 0 | — |
| `8d7bfa9be058:75:0` | sig | w59/eco-13 | 1 | 5 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.93 | 140 | 0 | — |
| `8d7bfa9be058:76:0` | mc | w59/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 217 | 0 | — |
| `8d7bfa9be058:77:0` | handover-7 | w59/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 180 | 0 | — |
| `8d7bfa9be058:78:0` | handover-8 | w59/eco-13 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 176 | 0 | — |
| `8d7bfa9be058:79:0` | grobx | w59/eco-13 | 1 | 5 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.95 | 111 | 0 | — |
| `8d7bfa9be058:80:0` | sig | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.79 | 52 | 0 | — |
| `8d7bfa9be058:81:0` | mc | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 71 | 0 | — |
| `8d7bfa9be058:82:0` | handover-7 | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 80 | 0 | — |
| `8d7bfa9be058:83:0` | handover-8 | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 75 | 0 | — |
| `8d7bfa9be058:84:0` | grobx | w59/mq-full-11-s0 | 1 | 5 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.82 | 45 | 0 | — |
| `8d7bfa9be058:85:0` | sig | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 317 | 0 | — |
| `8d7bfa9be058:86:0` | mc | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 421 | 0 | — |
| `8d7bfa9be058:87:0` | handover-7 | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 454 | 0 | — |
| `8d7bfa9be058:88:0` | handover-8 | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 447 | 0 | — |
| `8d7bfa9be058:89:0` | grobx | w59/mq-full-12-s0 | 1 | 5 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 273 | 0 | — |
| `8d7bfa9be058:90:0` | mc | w59/eco-13 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.99 | 211 | 0 | — |
| `8d7bfa9be058:91:0` | handover-7 | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 166 | 0 | — |
| `8d7bfa9be058:92:0` | handover-8 | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 173 | 0 | — |
| `8d7bfa9be058:93:0` | grobx | w59/eco-13 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 109 | 0 | — |
| `8d7bfa9be058:94:0` | sig | w59/eco-13 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.93 | 138 | 0 | — |
| `8d7bfa9be058:95:0` | mc | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.89 | 72 | 0 | — |
| `8d7bfa9be058:96:0` | handover-7 | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 67 | 0 | — |
| `8d7bfa9be058:97:0` | handover-8 | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 76 | 0 | — |
| `8d7bfa9be058:98:0` | grobx | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.81 | 40 | 0 | — |
| `8d7bfa9be058:99:0` | sig | w59/mq-full-11-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 51 | 0 | — |
| `8d7bfa9be058:100:0` | mc | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 395 | 0 | — |
| `8d7bfa9be058:101:0` | handover-7 | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 425 | 0 | — |
| `8d7bfa9be058:102:0` | handover-8 | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 439 | 0 | — |
| `8d7bfa9be058:103:0` | grobx | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 274 | 0 | — |
| `8d7bfa9be058:104:0` | sig | w59/mq-full-12-s0 | 1 | 6 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 317 | 0 | — |
| `8d7bfa9be058:105:0` | handover-7 | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 168 | 0 | — |
| `8d7bfa9be058:106:0` | handover-8 | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 172 | 0 | — |
| `8d7bfa9be058:107:0` | grobx | w59/eco-13 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.94 | 117 | 0 | — |
| `8d7bfa9be058:108:0` | sig | w59/eco-13 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 138 | 0 | — |
| `8d7bfa9be058:109:0` | mc | w59/eco-13 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.97 | 208 | 0 | — |
| `8d7bfa9be058:110:0` | handover-7 | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 74 | 0 | — |
| `8d7bfa9be058:111:0` | handover-8 | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 72 | 0 | — |
| `8d7bfa9be058:112:0` | grobx | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.81 | 42 | 0 | — |
| `8d7bfa9be058:113:0` | sig | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.79 | 50 | 0 | — |
| `8d7bfa9be058:114:0` | mc | w59/mq-full-11-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.88 | 68 | 0 | — |
| `8d7bfa9be058:115:0` | handover-7 | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 452 | 0 | — |
| `8d7bfa9be058:116:0` | handover-8 | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 452 | 0 | — |
| `8d7bfa9be058:117:0` | grobx | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 274 | 0 | — |
| `8d7bfa9be058:118:0` | sig | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 304 | 0 | — |
| `8d7bfa9be058:119:0` | mc | w59/mq-full-12-s0 | 1 | 7 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 410 | 0 | — |
| `8d7bfa9be058:120:0` | handover-8 | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 165 | 0 | — |
| `8d7bfa9be058:121:0` | grobx | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.94 | 107 | 0 | — |
| `8d7bfa9be058:122:0` | sig | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.93 | 140 | 0 | — |
| `8d7bfa9be058:123:0` | mc | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.97 | 199 | 0 | — |
| `8d7bfa9be058:124:0` | handover-7 | w59/eco-13 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.95 | 168 | 0 | — |
| `8d7bfa9be058:125:0` | handover-8 | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.83 | 74 | 0 | — |
| `8d7bfa9be058:126:0` | grobx | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.81 | 41 | 0 | — |
| `8d7bfa9be058:127:0` | sig | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.80 | 45 | 0 | — |
| `8d7bfa9be058:128:0` | mc | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.87 | 71 | 0 | — |
| `8d7bfa9be058:129:0` | handover-7 | w59/mq-full-11-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.96 | 76 | 0 | — |
| `8d7bfa9be058:130:0` | handover-8 | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 428 | 0 | — |
| `8d7bfa9be058:131:0` | grobx | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.2% | 0.0% | 0.1% | 0 | 0.96 | 267 | 0 | — |
| `8d7bfa9be058:132:0` | sig | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.98 | 319 | 0 | — |
| `8d7bfa9be058:133:0` | mc | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 0.99 | 397 | 0 | — |
| `8d7bfa9be058:134:0` | handover-7 | w59/mq-full-12-s0 | 1 | 8 | 0/0 | 0.1% | 0.0% | 0.1% | 0 | 1.00 | 439 | 0 | — |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
