# Live F4 stage accounting, pinned read (#1953)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). (partial; #1953 stays open) At 8 and 16 workers the counters reproduce M42's busy,
waiting and empty shares within 1.15 points on all 12 cells, and switching them on costs nothing
measurable (on ÷ off 1.000 at 8 workers on both cost rows, 95% upper bounds 1.001 and 1.005). At 32
workers neither check resolves: 10 of 12 share attempts and 9 of the 40 on/off cost attempts are
contaminated by work on the SMT siblings of CPUs 32–39, and the share job's session is void. The
"compiled in but off" arm read nothing: the default build refuses `--engine sig`.

**Measured at:** `e053ca4a` (tags `measured/1953-stage-accounting`, `measured/1953-stage-accounting-pin`),
`m34_matrix` built `--release --locked` (thin LTO, `CARGO_INCREMENTAL=0`) once with
`--features research-team-idle` (SHA-256 `7ea0ec61bee41cf8…`) and once with default features
(`6f4cb23a53b7a954…`). Bench host (Threadripper PRO 5995WX), publication-mode `tools/bench-job`
jobs `a118ae55fdd6` and `169ab7b55895`, CPUs 8–39 under an exclusive reservation of CCDs 1–4,
2026-12-16 01:53–03:30Z. Records: [`research/1953-stage-accounting-pin/`](../../research/1953-stage-accounting-pin/README.md).
It follows [the development reads](live-team-accounting.md), and [M42's study](m42-t-team-idle-count.md)
is the reference.

## Shares against M42 (`on-m42cfg`, `--no-pairs-team --no-lane16`)

Six rows, two repetitions, the lower-median attempt per cell, as `tools/bench_team_compare.py`
reads them. Every basis digest equals M42's.

| workers | cells within 2 pp | largest gap | CPU cross-check (busy + spinning ÷ process CPU) |
|---:|---:|---:|---|
| 8 | 6 / 6 | 1.15 pp (`mq-dense-20-s20@m31`, empty) | 1.003–1.005, all pass |
| 16 | 6 / 6 | 0.70 pp (`mq-full-13-s0@goldilocks`, waiting) | 1.000–1.007, all pass |
| 32 | 3 / 6, diagnostic only | 5.04 pp (`mq-full-13-s0@goldilocks`, busy) | 1.018–1.066, 10 of 12 fail the 2% check |

At 32 workers the attempts were flagged for SMT-sibling activity, chiefly on CPUs 96, 97 and 103 (siblings of
32, 33 and 39) at 6–47% busy, so the comparison tool refuses them. The 32-worker row above forces
them through (`share-compare-w32-diagnostic.jsonl`). The failing cells move share from busy to
waiting (−3.7/+3.5, −5.0/+4.4 pp), and the CPU ratio rises above 1.02. A team member that shares a
core with foreign work runs slower, and the others wait for it at the next barrier, which produces
this pattern. The two clean attempts split: `mq-dense-20-s20@gf31` passes and
`mq-full-13-s0@goldilocks` misses by 5 pp, so contamination alone may not explain the 32-worker gaps.

## Cost (`off` and `on` from one binary, `--team-idle` on `on`)

`tools/bench-job report 169ab7b55895 --baseline off --bound 1.005`, paired per repetition:

| row | workers | n | on ÷ off [95%] | verdict |
|---|---:|---:|---|---|
| `mq-dense-20-s20@gf31` | 8 | 10 | 1.000 [0.995, 1.001] | inconclusive (imprecise) |
| `mq-full-13-s0@goldilocks` | 8 | 10 | 1.000 [0.997, 1.005] | inconclusive (imprecise) |
| `mq-dense-20-s20@gf31` | 32 | 7 | 1.003 [0.983, 1.012] | stopped, n < 9 |
| `mq-full-13-s0@goldilocks` | 32 | 5 | 1.008 [0.997, 1.016] | stopped, n < 9 |

At 8 workers both upper bounds are at or under 1.005; the harness calls them imprecise because
the interval is wider than its precision rule allows, not because the cost is large. The `plain`
arm (default features) returned `refused: Unsupported: built without research-sigf4` on all 40
attempts: `m34_matrix --engine sig` needs `research-sigf4`, which `research-team-idle` turns on.
To time "compiled in but off" against "not compiled", the plain arm has to be built with
`--features research-sigf4`.

## What remains

1. The 32-worker cells, share and cost, on a box with the SMT siblings of CPUs 8–39 idle.
   Before re-running, find what ran on CPUs 96, 97 and 103: both jobs saw it, at every 32-worker cell.
2. A `plain` arm built with `--features research-sigf4`, paired with `off` at 8 and 32 workers.
