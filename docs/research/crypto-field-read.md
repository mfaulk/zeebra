# The cryptographic-field read against grobx 0.202.1 (#1705)

**Status:** done, 2026-12-07. On the in-process call at eight threads, Zeebra is 1.10–1.71× slower
than grobx's `exact_reduction` route on all 21 rows at BabyBear, KoalaBear and Mersenne31. At
Goldilocks it takes 0.42–0.77 of grobx's time on 6 of 7 rows, and Noon-9 is 1.48× slower. Against
msolve's exact route at the 31-bit fields, Zeebra takes 0.21–0.82 of its time on 15 of 21 rows at
one thread and at eight; Katsura-9 is about even and Cyclic-7 is 1.7–6.0× slower. Singular is
1.7–210× slower where it finishes, and does not finish 6 rows in 300 s.
**Verdict:** reference
**Measured at:** Zeebra `420b39ee` (tag `measured/1657-f`), M40's F `m34_matrix` binary
(sha256 `8450f544…`, `--release`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `--engine adaptive`);
grobx 0.202.1 `0ac297af` through `tools/external/grobx-driver`, M40 package A's binary
(sha256 `9d23bd71…`, `-C target-cpu=x86-64-v3`). Job `c9816dcd1a71`, publication mode, CPUs 8–23
of the reserved Threadripper PRO 5995WX, 3 repetitions. The comparand job `97afbc9f8db2` (below) ran
the same commit's `zeebra` command line (sha256 `cdccb0f0…`, `--features external-runners`, M40 I's
msolve-read binary) against msolve 0.11.0 `b364edcb` (sha256 `557470de…`, as provisioned by
`tools/external/provision.sh`) and Singular 4.4.1 (`/usr/bin/Singular`), same host and CPUs.

## What was read

#1189's structured rows (Cyclic-7, Eco-12, Chandrasekhar-H 11 and 12, Katsura-9 and -12, Noon-9)
at four fields, from #1189's catalog (`fe3a480f…`). Zeebra ran at 1, 8 and 16 workers; grobx's
default and exact routes at 1 and 8 threads. The binaries are the ones M40's integration read
measured, checked by hash in `research/1705-crypto-field-read/manifest.py`, so these ratios sit
beside the 2³¹-prime and 2⁶⁴ − 59 figures in `docs/MILESTONE-SERIAL-STAGES.md` §13.

All 588 attempts completed, and every row returned one basis digest across both engines. 58
attempts were flagged by the clock rule, 51 of them at one worker, where single-core boost sits
off the session median; flagged attempts are dropped, so several one-worker cells are blank.
The tables are `research/1705-crypto-field-read/tables.md`.

## Result

Zeebra ÷ grobx exact, in-process call, eight threads each:

| Row | BabyBear | KoalaBear | Mersenne31 | Goldilocks |
|---|--:|--:|--:|--:|
| Cyclic-7 | 1.65 | 1.64 | 1.59 | 0.52 |
| Eco-12 | 1.12 | 1.11 | 1.10 | 0.55 |
| Chandrasekhar-H 11 | 1.41 | 1.40 | 1.34 | 0.77 |
| Chandrasekhar-H 12 | 1.57 | 1.55 | 1.52 | 0.74 |
| Katsura-9 | 1.19 | 1.17 | 1.16 | 0.42 |
| Katsura-12 | 1.18 | 1.19 | 1.21 | 0.45 |
| Noon-9 | 1.66 | 1.65 | 1.71 | 1.48 |

- **The three 31-bit fields behave as one.** KoalaBear and Mersenne31 track BabyBear to within
  0.07 on every row, so M40's BabyBear standing carries to them.
- **Goldilocks follows the 64-bit guard.** The lead M40 measured at 2⁶⁴ − 59 holds at the
  Goldilocks prime, except on Noon-9.
- **Process wall misleads here.** The bench report's process-wall medians put Zeebra ahead on
  most 31-bit rows; they include each process's start and input parse, which the call excludes,
  and which part of that gap is grobx's was not read. Use the call.

## msolve and Singular at the 31-bit fields

The three 31-bit fields are below msolve's and Singular's 2³¹ bound, so they could be read there.
Job `97afbc9f8db2` ran #1351's task T1 (exact reduced basis) on the same 21 rows: Zeebra's
`zeebra` command line with `--engine adaptive` and `msolve -l 2` at 1 and 8 threads, Singular's
`std` at one, 3 repetitions, 300 s cap. The statistic is process wall, as in M40's GF(65521)
msolve read: msolve's own clock moves in 40 ms steps. 297 of 315 attempts completed; the 18
timeouts are all Singular's, none were flagged, and every answer agrees on one digest per row.
Tables: `research/1705-crypto-field-read/comparand-tables.md`.

Zeebra ÷ comparand, process wall; a range spans the three fields:

| Row | ÷ msolve, 1 thread | ÷ msolve, 8 threads | ÷ Singular, 1 thread |
|---|--:|--:|--:|
| Cyclic-7 | 2.58–6.02 | 1.74–2.51 | 0.25–0.58 |
| Eco-12 | 0.39 | 0.57 | 0.005 |
| Chandrasekhar-H 11 | 0.52–0.53 | 0.69–0.82 | 0.022 |
| Chandrasekhar-H 12 | 0.35–0.36 | 0.43–0.44 | Singular > 300 s |
| Katsura-9 | 0.78–0.80 | 0.94–1.01 | 0.05–0.06 |
| Katsura-12 | 0.21–0.22 | 0.26–0.27 | Singular > 300 s |
| Noon-9 | 0.53 | 0.51 | 0.16 |

- **Ahead of msolve except on Cyclic-7.** Katsura-9 is a tie at eight threads, which is an
  0.05 s row.
- **Cyclic-7 at BabyBear is an anomaly of the command line.** Its in-process call is 0.55 s at one
  thread against 0.25 s at KoalaBear, steady over all three repetitions, while `m34_matrix` at the
  same commit takes 0.25 s at BabyBear. The range in the Cyclic-7 row is that spread; the
  KoalaBear and Mersenne31 figures (2.58–2.96 and 1.74–1.84) are the representative ones.

## Next

The README chart can take KoalaBear, Mersenne31 and Goldilocks panels from the grobx records
(`tools/readme-charts.py`).
