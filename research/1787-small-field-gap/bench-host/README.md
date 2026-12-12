# #1787, bench-host stage: paired ratios and elimination throughput at 1, 8 and 32 workers

The finding is [`docs/research/1787-small-field-gap.md`](../../../docs/research/1787-small-field-gap.md),
§8. The laptop stage's records are one directory up and are unchanged.

**Measured at:** Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025` (`main`, 0.8.0), grobx 0.202.1
`0ac297af` through `tools/external/grobx-driver`. AMD Threadripper PRO 5995WX (64 cores, 8 CCDs),
Linux 7.3.3, rustc 1.99.1, `--release` (thin LTO) on both sides, `CARGO_INCREMENTAL=0`, each build
in an empty private target directory. 2026-12-12.
**Mode:** pinned inside a CCD reservation, every session started with
`tools/bench-reserve.sh run` (which holds the per-CCD bench lock): cpu 16 for one worker, cpus
24–31 for eight, cpus 8–39 for 32. Other sessions were using the rest of the machine (load
average 3–29, in `sessions.log`). Not a `tools/bench-job` publication job. The 32-worker ratios
have a wide range across repetitions; read their medians with the ranges beside them.

The rows, arms and scripts are the laptop stage's (`../README.md`). `timing.py` now reads peak
RSS from GNU `time -v` on Linux.

## Files

| File | What |
|---|---|
| `census.jsonl.gz` | `run.py --lane-check` on this machine: five rows, one reduced-basis digest per row across the three arms, the lane arm with the default arm's counters |
| `w{1,8,32}.jsonl.gz` | `timing.py --workers N --repetitions 5`: the scored command line, the same with `--lane16`, and grobx, arm order rotated by repetition |
| `s{1,8,32}.jsonl.gz` | `timing.py --stages --arm zeebra-lane16 --arm zeebra`, one repetition: Zeebra's stage clocks |
| `g{1,8,32}.jsonl.gz` | `timing.py --stages --arm grobx`, one repetition: grobx's report with its stage clocks |
| `sessions.log` | each session's cpu list, start, end and load average |
| `tables.py` | `tables.md` from the files above |
| `tables.md` | generated: `python3 tables.py > tables.md` in this directory |

Packed with `../pack.py`, so no input, generator or basis text is here.

## Reproduction

Build as in `../README.md` (census, plain and grobx-driver builds, with `CARGO_INCREMENTAL=0` and
without the laptop's profile overrides), run `run.py` into `$B/out`, then for N in 1, 8, 32 with
a cpu list of N reserved cores:

```sh
P=$B/plain/release/examples/m34_matrix G=$B/grobx/release/grobx-driver
T=research/1787-small-field-gap/timing.py
tools/bench-reserve.sh run zb-1787 $CPUS python3 $T $P $G $B/out $B/t/w$N.jsonl \
  --workers $N --repetitions 5 --revision $(git rev-parse HEAD)
tools/bench-reserve.sh run zb-1787 $CPUS python3 $T $P $G $B/out $B/t/s$N.jsonl \
  --workers $N --repetitions 1 --stages --arm zeebra-lane16 --arm zeebra
tools/bench-reserve.sh run zb-1787 $CPUS python3 $T $P $G $B/out $B/t/g$N.jsonl \
  --workers $N --repetitions 1 --stages --arm grobx
```

One worker at five repetitions takes about three hours; 8 and 32 workers take about 25 minutes each.
