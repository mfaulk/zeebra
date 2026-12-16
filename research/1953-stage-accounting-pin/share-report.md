# bench-job a118ae55fdd6 (publication)

## Provenance

- issue #1953, agent `agent-aa606513e76e7f598@research/1953-stage-accounting-pin`; stop: complete
- manifest `a118ae55fdd6023d63ae17242ab5781a1c3367174322f3d6e3cb01b3fe4a45ad`, journal `d8c4c181f2ce58ed802abe593f570c38c4acd279fe9f2366a643032992577104`
- cpus 8-39, reservation exclusive, clock boost, clock rule grouped per arm (clock from perf-cycles 36), median clock (kHz) babybear/bilinear-4x12-s1@16w/on-m42cfg/perf-cycles 3566712, babybear/bilinear-4x12-s1@32w/on-m42cfg/perf-cycles 3101068, babybear/bilinear-4x12-s1@8w/on-m42cfg/perf-cycles 3799974, babybear/mq-full-14-s0@16w/on-m42cfg/perf-cycles 3880377, babybear/mq-full-14-s0@32w/on-m42cfg/perf-cycles 3632286, babybear/mq-full-14-s0@8w/on-m42cfg/perf-cycles 3919602, gamba/gamba-minrank_d_3_p_2_q_8_r_2-15@16w/on-m42cfg/perf-cycles 3944086, gamba/gamba-minrank_d_3_p_2_q_8_r_2-15@32w/on-m42cfg/perf-cycles 3738482, gamba/gamba-minrank_d_3_p_2_q_8_r_2-15@8w/on-m42cfg/perf-cycles 3955051, gf31/mq-dense-20-s20@16w/on-m42cfg/perf-cycles 3962830, gf31/mq-dense-20-s20@32w/on-m42cfg/perf-cycles 3871406, gf31/mq-dense-20-s20@8w/on-m42cfg/perf-cycles 3964422, goldilocks/mq-full-13-s0@16w/on-m42cfg/perf-cycles 3910801, goldilocks/mq-full-13-s0@32w/on-m42cfg/perf-cycles 3702076, goldilocks/mq-full-13-s0@8w/on-m42cfg/perf-cycles 3935601, m31/mq-dense-20-s20@16w/on-m42cfg/perf-cycles 3924802, m31/mq-dense-20-s20@32w/on-m42cfg/perf-cycles 3537322, m31/mq-dense-20-s20@8w/on-m42cfg/perf-cycles 3953546

| arm | commit | sha256 | profile | flags | built as (stamp in the binary) |
|---|---|---|---|---|---|
| on-m42cfg | `e053ca4a521c` | `7ea0ec61bee41cf8` | release | thin LTO, codegen-units 16 (Cargo.toml) | `profile=release; opt-level=3; lto=thin; codegen-units=16; debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3` |

## Attempts

36 attempts: ok 36; contaminated 10 (excluded from timing), session VOID; complete; inconclusive ratios 0.

## Selection outcomes (selection-outcome-v1)

completed-unverified 36. Only completed attempts are timed; a timeout is censored at the cap.

Campaign classes (#1441): completion 26, infrastructure-failure 10.

## Wall and RSS (medians of clean completed attempts)

| instance | w | arm | n | wall ms | RSS MiB |
|---|---:|---|---:|---:|---:|
| babybear/bilinear-4x12-s1 | 8 | on-m42cfg | 2 | 39,460.57 | 1231.7 |
| babybear/bilinear-4x12-s1 | 16 | on-m42cfg | 2 | 33,913.62 | 1269.1 |
| babybear/mq-full-14-s0 | 8 | on-m42cfg | 2 | 88,030.23 | 10317.0 |
| babybear/mq-full-14-s0 | 16 | on-m42cfg | 2 | 67,763.82 | 10314.6 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | on-m42cfg | 2 | 83,496.13 | 4792.8 |
| gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | on-m42cfg | 2 | 53,417.28 | 4787.9 |
| gf31/mq-dense-20-s20 | 8 | on-m42cfg | 2 | 56,493.66 | 736.5 |
| gf31/mq-dense-20-s20 | 16 | on-m42cfg | 2 | 31,516.75 | 861.9 |
| gf31/mq-dense-20-s20 | 32 | on-m42cfg | 1 | 19,671.24 | 882.2 |
| goldilocks/mq-full-13-s0 | 8 | on-m42cfg | 2 | 28,581.05 | 2858.3 |
| goldilocks/mq-full-13-s0 | 16 | on-m42cfg | 2 | 20,212.15 | 2854.0 |
| goldilocks/mq-full-13-s0 | 32 | on-m42cfg | 1 | 16,632.77 | 2847.5 |
| m31/mq-dense-20-s20 | 8 | on-m42cfg | 2 | 24,657.37 | 1199.4 |
| m31/mq-dense-20-s20 | 16 | on-m42cfg | 2 | 16,395.70 | 1195.4 |

## Stages (median ms, where the child reports them)

None reported.

## Scaling (median wall ms by workers; speedup over the fewest)

- babybear/bilinear-4x12-s1 on-m42cfg: 8w 39,460.57 (1.00x), 16w 33,913.62 (1.16x)
- babybear/mq-full-14-s0 on-m42cfg: 8w 88,030.23 (1.00x), 16w 67,763.82 (1.30x)
- gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 on-m42cfg: 8w 83,496.13 (1.00x), 16w 53,417.28 (1.56x)
- gf31/mq-dense-20-s20 on-m42cfg: 8w 56,493.66 (1.00x), 16w 31,516.75 (1.79x), 32w 19,671.24 (2.87x)
- goldilocks/mq-full-13-s0 on-m42cfg: 8w 28,581.05 (1.00x), 16w 20,212.15 (1.41x), 32w 16,632.77 (1.72x)
- m31/mq-dense-20-s20 on-m42cfg: 8w 24,657.37 (1.00x), 16w 16,395.70 (1.50x)

## Ratios (paired per repetition, 95% bootstrap; tools/bench_stats.py)

| instance | w | arm ÷ baseline | n | ratio [95%] | bound | verdict |
|---|---:|---|---:|---:|---:|---|
No paired arms.

## Verification

- babybear/bilinear-4x12-s1: consistent (4067d57a284ee676)
- babybear/mq-full-14-s0: consistent (4df039215847c63d)
- gamba/gamba-minrank_d_3_p_2_q_8_r_2-15: consistent (5920f1052b47a0d9)
- gf31/mq-dense-20-s20: consistent (ad533735dd05288c)
- goldilocks/mq-full-13-s0: consistent (2dc00d9b829a6360)
- m31/mq-dense-20-s20: consistent (0446f60142894f71)
- `a118ae55fdd6:2:0` on-m42cfg babybear/bilinear-4x12-s1 @32 rep 0: ok, contaminated
- `a118ae55fdd6:5:0` on-m42cfg babybear/mq-full-14-s0 @32 rep 0: ok, contaminated
- `a118ae55fdd6:8:0` on-m42cfg m31/mq-dense-20-s20 @32 rep 0: ok, contaminated
- `a118ae55fdd6:17:0` on-m42cfg gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 @32 rep 0: ok, contaminated
- `a118ae55fdd6:20:0` on-m42cfg babybear/bilinear-4x12-s1 @32 rep 1: ok, contaminated
- `a118ae55fdd6:23:0` on-m42cfg babybear/mq-full-14-s0 @32 rep 1: ok, contaminated
- `a118ae55fdd6:26:0` on-m42cfg m31/mq-dense-20-s20 @32 rep 1: ok, contaminated
- `a118ae55fdd6:29:0` on-m42cfg goldilocks/mq-full-13-s0 @32 rep 1: ok, contaminated
- `a118ae55fdd6:32:0` on-m42cfg gf31/mq-dense-20-s20 @32 rep 1: ok, contaminated
- `a118ae55fdd6:35:0` on-m42cfg gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 @32 rep 1: ok, contaminated

## Interference (#1105; recorded, not judged)

| attempt | arm | instance | w | rep | compilers on bench/elsewhere | PSI cpu | PSI mem | PSI io | pgscan | max CCD load | nivcsw | majflt | on bench CPUs |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `a118ae55fdd6:0:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.33 | 945 | 0 | — |
| `a118ae55fdd6:1:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.28 | 972 | 0 | — |
| `a118ae55fdd6:2:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 32 | 0 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 3.22 | 545681 | 0 | python3 |
| `a118ae55fdd6:3:0` | on-m42cfg | babybear/mq-full-14-s0 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.28 | 6209 | 0 | — |
| `a118ae55fdd6:4:0` | on-m42cfg | babybear/mq-full-14-s0 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.24 | 1816 | 0 | — |
| `a118ae55fdd6:5:0` | on-m42cfg | babybear/mq-full-14-s0 | 32 | 0 | 0/0 | 1.4% | 0.0% | 0.0% | 0 | 4.14 | 387939 | 0 | bash, python3 |
| `a118ae55fdd6:6:0` | on-m42cfg | m31/mq-dense-20-s20 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.80 | 464 | 0 | — |
| `a118ae55fdd6:7:0` | on-m42cfg | m31/mq-dense-20-s20 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.88 | 456 | 0 | — |
| `a118ae55fdd6:8:0` | on-m42cfg | m31/mq-dense-20-s20 | 32 | 0 | 0/0 | 0.8% | 0.0% | 0.0% | 0 | 4.99 | 83036 | 0 | python3 |
| `a118ae55fdd6:9:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.12 | 949 | 0 | — |
| `a118ae55fdd6:10:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.79 | 1002 | 0 | — |
| `a118ae55fdd6:11:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 32 | 0 | 0/0 | 1.7% | 0.0% | 0.0% | 0 | 3.59 | 181077 | 0 | — |
| `a118ae55fdd6:12:0` | on-m42cfg | gf31/mq-dense-20-s20 | 8 | 0 | 0/0 | 0.0% | 0.0% | 0.0% | 0 | 7.07 | 1316 | 0 | — |
| `a118ae55fdd6:13:0` | on-m42cfg | gf31/mq-dense-20-s20 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.40 | 962 | 0 | — |
| `a118ae55fdd6:14:0` | on-m42cfg | gf31/mq-dense-20-s20 | 32 | 0 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 5.56 | 54389 | 0 | python3 |
| `a118ae55fdd6:15:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.02 | 2405 | 0 | — |
| `a118ae55fdd6:16:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | 0 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.94 | 1870 | 0 | — |
| `a118ae55fdd6:17:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 0 | 0/0 | 2.3% | 0.0% | 0.0% | 0 | 5.28 | 454861 | 0 | — |
| `a118ae55fdd6:18:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.34 | 887 | 0 | — |
| `a118ae55fdd6:19:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 16 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 2.34 | 952 | 0 | — |
| `a118ae55fdd6:20:0` | on-m42cfg | babybear/bilinear-4x12-s1 | 32 | 1 | 0/0 | 0.9% | 0.0% | 0.0% | 0 | 4.18 | 785173 | 0 | python3 |
| `a118ae55fdd6:21:0` | on-m42cfg | babybear/mq-full-14-s0 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.31 | 1952 | 0 | — |
| `a118ae55fdd6:22:0` | on-m42cfg | babybear/mq-full-14-s0 | 16 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.21 | 1772 | 0 | — |
| `a118ae55fdd6:23:0` | on-m42cfg | babybear/mq-full-14-s0 | 32 | 1 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 4.05 | 299054 | 0 | python3 |
| `a118ae55fdd6:24:0` | on-m42cfg | m31/mq-dense-20-s20 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 5.81 | 539 | 0 | — |
| `a118ae55fdd6:25:0` | on-m42cfg | m31/mq-dense-20-s20 | 16 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.88 | 909 | 0 | — |
| `a118ae55fdd6:26:0` | on-m42cfg | m31/mq-dense-20-s20 | 32 | 1 | 0/0 | 1.6% | 0.0% | 0.0% | 0 | 6.53 | 120373 | 0 | python3 |
| `a118ae55fdd6:27:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 4.92 | 821 | 0 | — |
| `a118ae55fdd6:28:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 16 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 3.79 | 3163 | 0 | — |
| `a118ae55fdd6:29:0` | on-m42cfg | goldilocks/mq-full-13-s0 | 32 | 1 | 0/0 | 1.7% | 0.0% | 0.0% | 0 | 3.94 | 177536 | 0 | python3 |
| `a118ae55fdd6:30:0` | on-m42cfg | gf31/mq-dense-20-s20 | 8 | 1 | 0/0 | 0.0% | 0.0% | 0.0% | 0 | 7.06 | 1085 | 0 | — |
| `a118ae55fdd6:31:0` | on-m42cfg | gf31/mq-dense-20-s20 | 16 | 1 | 0/0 | 0.0% | 0.0% | 0.0% | 0 | 6.41 | 965 | 0 | — |
| `a118ae55fdd6:32:0` | on-m42cfg | gf31/mq-dense-20-s20 | 32 | 1 | 0/0 | 1.1% | 0.0% | 0.0% | 0 | 6.45 | 72902 | 0 | python3 |
| `a118ae55fdd6:33:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 8 | 1 | 0/0 | 0.1% | 0.0% | 0.0% | 0 | 6.09 | 2351 | 0 | — |
| `a118ae55fdd6:34:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 16 | 1 | 0/0 | 0.3% | 0.0% | 0.0% | 0 | 4.96 | 2950 | 0 | — |
| `a118ae55fdd6:35:0` | on-m42cfg | gamba/gamba-minrank_d_3_p_2_q_8_r_2-15 | 32 | 1 | 0/0 | 2.9% | 0.0% | 0.0% | 0 | 5.32 | 318416 | 0 | python3 |

PSI is the `some` stall fraction of the attempt's wall; `n/a` marks a source the machine does not expose, `—` one the snapshots predate.
