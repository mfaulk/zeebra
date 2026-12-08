# M37 at Z0: the scores, the memory baseline and the row targets (#1424)

**Verdict:** reference. Records the M37 score and memory baselines.

**Status:** M37 package A. E64 is missed on one row, Noon-9. E31 is missed on every row but
Noon-10. M is missed on every memory row. The memory gate is fixed in §4.
**Measured at:** Zeebra `3778ffd4` (tag `measured/1424-z0`), `m34_matrix` built from `git archive`
of that commit with `--release` (thin LTO, 16 codegen units); grobx `8005a2a1` through
`tools/external/grobx-driver`, stock and with the #1332 gates patch (identity `e565321f…`, arm
`grobx-gated`, a *modified* build), both built with `--release`. Threadripper PRO 5995WX, CPUs
8–23, `tools/bench-job` in **publication mode** under the exclusive reservation, 2026-12-01. Jobs
`9fcdd455bb84` (probe), `7943c96c3486` (timed, 5 repetitions), `08fddb23ac65` (two long rows, 3
repetitions), `a307d52866f3` (certified), `53765b982034` (msolve, cancelled at 64 of 468
attempts). 87 of the 680 attempts in the timed job were flagged contaminated and are excluded; no
other job has a flagged attempt. 3.99 bench hours of the package's 4. §4's grobx column is a
separate read with the #1476 driver at `6ac498a6`, not under the reservation: peak memory does not
depend on a neighbour's CPU use.
**Data:** [`research/1424-m37-z0/`](../../research/1424-m37-z0/README.md).
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §4–§6.

**Across profiles.** M36's figures (`m36-z0-scores.md`, `m36-final-scores.md`) were built with
`--profile release-fat`; these are built with `--release` on both sides (#1459). grobx's medians
did not move with the profile: `grobx-gated` on MQ-12 at 2⁶⁴ − 59 is 36.01 s in both reads, and on
Katsura-12 there 4.99 s in both. A Zeebra figure here is not comparable with an M36 figure as a
measure of what changed in the code.

## 1. The panel

Declared in [`research/1424-m37-panel/`](../../research/1424-m37-panel/README.md) (#1464) before
any read: 65 rows, of which 52 are scored.

| Field | Split | Scored |
|---|---|---|
| 2³¹ − 1 | development | yes (E31) |
| BabyBear | untouched | yes (E31) |
| KoalaBear | development | no, reported |
| 2⁶⁴ − 59 | development, with M36's three untouched rows | yes (E64) |
| `wide64` | untouched | yes (E64) |

Z0 reads the 36 development rows only. The 29 untouched rows are first read by package I (#1425).

## 2. Scores

Arms: Zeebra exact is the dispatcher (`--engine adaptive`). grobx runs at one thread in every arm.
Every completed attempt on a row returns the same `reduced-basis-v1` digest, on all 36 rows.
The full table with per-row paired-bootstrap intervals is
[`score.md`](../../research/1424-m37-z0/score.md).

| Score | Arms | R1 Chandrasekhar-H | R2 Katsura, Eco | R3 dense MQ | R4 Noon | Verdict |
|---|---|--:|--:|--:|--:|---|
| E31 | exact@1 ÷ `grobx-gated` | 1.650 | 2.060 | 1.670 | 0.970 | Missed: 12 of 13 rows above 1.10 |
| E64 | exact@1 ÷ `grobx-gated` | 0.794 | 0.716 | 0.587 | 0.794 | Missed on one row: Noon-9 at 1.862 |
| D31 (reported) | exact@1 ÷ grobx default | 1.677 | 2.867 | 2.685 | 1.099 | 12 of 13 rows above 1.10 |
| D64 (reported) | exact@1 ÷ grobx default | 0.850 | 0.896 | 1.090 | 0.958 | Eco-13 1.160, Noon-9 1.844 |
| Q4b31 (reported) | exact@16 ÷ `grobx-gated` | 1.100 | 1.139 | 0.915 | 0.980 | 7 of 13 rows above 1.10 |
| Q4b64 (reported) | exact@16 ÷ `grobx-gated` | 0.462 | 0.346 | 0.130 | 0.796 | Noon-9 at 1.932 |
| C31, C64 (reported) | exact@1 ÷ `grobx-certified` | < 0.5 | < 0.5 | < 0.5 | < 0.5 | `grobx-certified` is still running at twice Zeebra's median on all 36 rows |

Regime figures are geometric means of row medians. What they say about the plan's tiers (§7):

1. **64-bit exact rests on Noon-9 alone.** Off Noon-9 every 64-bit row is 0.339–0.928 against
   `grobx-gated`. Noon-9 is 1.186 s against 0.637 s, at every field. Package C's #1434 is the only
   planned work on it, and its count predicted about 1.58, not 1.00.
2. **64-bit kernel needs Eco-13 and dense MQ against grobx's default.** D64 is 0.939 on Eco-12,
   1.160 on Eco-13, 1.098 on MQ-11 and 1.081 on MQ-12. The tier needs all four at or under 1.00.
3. **31-bit exact is a factor of 1.35–2.22 away** on every row but Noon-10 (0.459). KoalaBear reads
   the same as 2³¹ − 1 to within 0.09 on every row.

## 3. Row targets

A package gates on Zeebra ÷ Z0 in a paired development read. The Zeebra one-worker time at which
the ratio against `grobx-gated` is 1.00 is that arm's median on the row; `score.md` lists all 36.
The rows with the furthest to go, and the two already furthest ahead:

| Row | Zeebra exact@1 (s) | Time at R = 1.00 (s) | Factor |
|---|--:|--:|--:|
| `katsura-13@m31` | 12.545 | 5.649 | 2.221 |
| `eco-13@m31` | 6.623 | 3.176 | 2.086 |
| `eco-14@m31` | 54.081 | 26.040 | 2.077 |
| `noon-9@m31` | 1.157 | 0.564 | 2.051 |
| `noon-9@w59` | 1.186 | 0.637 | 1.862 |
| `mq-full-12-s0@m31` | 6.675 | 3.950 | 1.690 |
| `gen-chandrasekhar-h-13@m31` | 16.952 | 10.126 | 1.674 |
| `mq-full-12-s0@w59` | 20.972 | 36.014 | 0.582 |
| `noon-10@w59` | 9.491 | 28.025 | 0.339 |

## 4. Memory, and the gate

Zeebra's figure is `m34_matrix`'s `call_peak_rss_bytes`: the process high-water mark when the
library call returns. Medians over five attempts, MiB.

| Row | Zeebra library | grobx at return | M | grobx process (journal) | Library ÷ process | Library peak at M = 1.5 |
|---|--:|--:|--:|--:|--:|--:|
| `eco-13@m31` | 393 | 60 | 6.50 | 96 | 4.08 | 91 |
| `eco-13@w59` | 411 | 80 | 5.15 | 117 | 3.53 | 120 |
| `gen-chandrasekhar-h-12@m31` | 349 | 107 | 3.27 | 178 | 1.97 | 160 |
| `gen-chandrasekhar-h-12@w59` | 354 | 147 | 2.41 | 221 | 1.60 | 221 |
| `gen-chandrasekhar-h-13@m31` | 1303 | 366 | 3.56 | 550 | 2.37 | 549 |
| `gen-chandrasekhar-h-13@w59` | 1303 | 507 | 2.57 | 775 | 1.68 | 760 |
| `katsura-12@m31` | 181 | 55 | 3.30 | 89 | 2.03 | 82 |
| `katsura-12@w59` | 185 | 72 | 2.56 | 118 | 1.57 | 109 |

**The denominator.** The plan's §1 names grobx's whole process. That figure depends on what the
driver does with the basis after grobx returns. In the Z0 journals the driver encoded and printed
the basis text, and the process peak is about 1.5× grobx's peak at return. Since #1476 the driver
digests the basis instead, and the process peak is about 2.6× the peak at return. Neither is
grobx's memory. *grobx at return* is the driver's `call_peak_rss_bytes` (#1476), the same reading
`m34_matrix` takes on Zeebra's side: three runs per row, which agree to within 3.3 MiB on
every row.

**The gate, fixed here before any package D read:**

- M is the library's peak ÷ grobx's peak at the call's return, both `call_peak_rss_bytes`.
- M is met at 1.5× on every memory row, with the call no slower than 1.02× of Z0. The baseline is
  not under 1.5× on any row, so the gate is not tightened.
- The last column is the library peak that meets it. Meeting M needs a cut of 38% on
  Chandrasekhar-H 12 at 2⁶⁴ − 59 and of 77% on Eco-13 at 2³¹ − 1.
- Package D's own rule is unchanged: a cut of at least 20% in the library's peak on two of three
  rows, against the *Zeebra library* column.

Zeebra's library peak barely depends on the field (181 against 185 MiB on Katsura-12), where
grobx's is 24–28% smaller at 2³¹ − 1. Eco-13 is the worst row at both fields.

## 5. msolve, and Singular

Unscored. The msolve job was cancelled at the package's budget after 64 of its 468 attempts, so
each cell below is one attempt, and only Eco and Chandrasekhar-H at the 31-bit fields were
reached. Every one returned the row's digest. `R` is Zeebra exact at the same worker count ÷
msolve, by process wall for msolve. The table is
[`tables.md`](../../research/1424-m37-z0/tables.md); at one worker on 2³¹ − 1:

| Row | Zeebra exact (s) | msolve exact (s) | msolve 2⁻⁴² (s) | msolve 2⁻⁴⁴ (s) | R, exact | R, 2⁻⁴⁴ |
|---|--:|--:|--:|--:|--:|--:|
| `eco-12@m31` | 1.04 | 3.01 | 1.45 | 1.18 | 0.35 | 0.88 |
| `eco-13@m31` | 6.62 | 23.91 | 7.87 | 6.56 | 0.28 | 1.01 |
| `eco-14@m31` | 54.08 | 241.61 | 57.51 | 44.25 | 0.22 | 1.22 |
| `gen-chandrasekhar-h-11@m31` | 0.71 | 2.84 | 2.50 | 1.74 | 0.25 | 0.41 |
| `gen-chandrasekhar-h-12@m31` | 3.30 | 16.07 | 12.89 | 8.42 | 0.21 | 0.39 |

Singular was not read: the harness has no Singular arm. Katsura, dense MQ, Noon and both 64-bit
primes are unread for msolve. Package I's read owes both, and should run the msolve job first.

## 6. What was not done

- The untouched rows are unread, by design.
- The journals of the two timed jobs hold every grobx basis as text (14.6 GB). The scoreboard's
  Python reader ran for 2 h 17 min on the larger one without finishing, so the records here were
  extracted with the driver's Rust digest (`fast_extract.py`, which checks itself against the
  Python digest first). #1476 removes the text from later jobs.
- Rows with fewer than five clean attempts on a side are marked in `score.md`'s `n` column; the
  thinnest is `eco-13@w59` at 2 clean Zeebra attempts.
