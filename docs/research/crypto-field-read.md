# The cryptographic-field read against grobx 0.202.1 (#1705)

**Status:** done, 2026-12-07. On the in-process call at eight threads, Zeebra is 1.10–1.71× slower
than grobx's `exact_reduction` route on all 21 rows at BabyBear, KoalaBear and Mersenne31. At
Goldilocks it takes 0.42–0.77 of grobx's time on 6 of 7 rows, and Noon-9 is 1.48× slower.
**Verdict:** reference
**Measured at:** Zeebra `420b39ee` (tag `measured/1657-f`), M40's F `m34_matrix` binary
(sha256 `8450f544…`, `--release`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `--engine adaptive`);
grobx 0.202.1 `0ac297af` through `tools/external/grobx-driver`, M40 package A's binary
(sha256 `9d23bd71…`, `-C target-cpu=x86-64-v3`). Job `c9816dcd1a71`, publication mode, CPUs 8–23
of the reserved Threadripper PRO 5995WX, 3 repetitions.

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

## Next

msolve and Singular at the three 31-bit fields are a second job. The README chart can take
KoalaBear, Mersenne31 and Goldilocks panels from these records (`tools/readme-charts.py`).
