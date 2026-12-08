# grobx 0.202.1 against 0.155.1, and against Zeebra with threads on both sides (#1549)

**Verdict:** adopted. Pin 0.202.1 and use its native exact-reduction arm for exact comparisons.

**Measured at:** Zeebra `c2f02439` (tag `measured/1549-grobx-0202`), grobx 0.155.1 `8005a2a1` and
grobx 0.202.1 `0ac297af`, all built with `--release`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`); `tools/bench-job` job `db6b4aaaf6a0`
in publication mode on CPUs 8–23 of a reserved bench host (Threadripper PRO 5995WX), 2026-12-03.
3 repetitions a cell, arm order rotated; 528 attempts, none flagged contaminated; about 2.1 bench
hours.
**Scripts, records and every table:** [`research/1549-grobx-0202/`](../../research/1549-grobx-0202/README.md).

grobx 0.202.1 is multi-threaded and has an `exact_reduction` option. M37 scored Zeebra against
0.155.1, which ran on one thread, and against a build of it that we modified to take its
random-test gates out (the "gated" arm, #1332). This read asks what of M37's standing survives.

Rows: 11 of M37's development systems at 2³¹ − 1 (`m31`) and at 2⁶⁴ − 59 (`w59`). Times are
medians of the in-process solve; a ratio is a ratio of medians. Every arm returned the same reduced
basis on every row.

## 1. At one thread, nothing changed

| | `m31` | `w59` |
|---|---|---|
| 0.202.1 ÷ 0.155.1, default | 0.94 to 1.02 | 0.98 to 1.01 |
| 0.202.1 `exact_reduction` ÷ 0.155.1 gated | 0.91 to 1.03 | 0.96 to 1.00 |
| Peak resident memory at return | within 2 MiB on every row | within 2 MiB on every row |

M37's one-thread figures (its exact, default and memory scores) therefore carry over to 0.202.1
without a re-read, and `exact_reduction` replaces the modified build as the exact comparand: no
patch of ours is in the denominator any more.

## 2. What 16 threads buy each engine

Time at 16 threads ÷ the same arm's time at 1.

| | `m31` | `w59` |
|---|---|---|
| grobx default | slower on 10 rows (1.47 to 4.72); Noon-10 0.69 | 0.34 to 0.86 on six rows; Noon-10 0.97; slower on four (1.17 to 4.15) |
| grobx `exact_reduction` | slower on 9 rows (1.04 to 4.43); Katsura-13 0.74, Noon-10 0.95 | 0.27 to 0.51 on five rows; Noon-10 0.96, Eco-13 1.03; slower on four (1.11 to 4.24) |
| Zeebra exact | 0.29 to 0.98 on 10 rows; Noon-9 1.07 | 0.18 to 0.96 on 10 rows; Noon-9 1.07 |

grobx's threads pay on the larger 64-bit rows (MQ-12 19.3 s to 8.3 s default, Katsura-13 26.2 s to
8.8 s) and cost on small rows and at the 31-bit field. Its peak memory at 16 threads rises on
Eco-12, Eco-13 and Noon-10 at `m31` (573 to 1,048 MiB on Noon-10) and is flat elsewhere. Only 1 and
16 threads were read; a mid-sized row's optimum may sit between them.

## 3. Zeebra ÷ grobx 0.202.1

"Best" is each engine at whichever of 1 and 16 threads is faster for it on that row. It replaces
M37's multicore score, which divided Zeebra at 16 workers by a one-thread grobx.

| Zeebra ÷ grobx | `m31` | `w59` |
|---|---|---|
| 1 worker ÷ exact at 1 thread | 0.33 to 2.17; over 1 on 10 rows | 0.24 to 0.82 on 10 rows; Noon-9 1.47 |
| 16 workers ÷ exact at 16 threads | 0.34 to 0.93 | 0.24 to 0.75 |
| Best ÷ best, exact | behind on 5 rows (1.12 to 1.65); ahead on 6 (0.34 to 0.97) | ahead on 10 rows (0.24 to 0.75); Noon-9 1.47 |
| Best ÷ best, default | behind on 7 rows (1.09 to 2.75); ahead on 4 (0.58 to 0.99) | ahead on 10 rows (0.28 to 0.85); Noon-9 1.43 |

The thread-matched row flatters Zeebra at `m31`, because 16 threads make grobx slower there.

## 4. What this means

- The 64-bit lead holds with threads on both sides, narrower than M37 reported against a one-thread
  grobx (0.09 to 0.67 then, 0.24 to 0.75 best against best now).
- The 31-bit field is behind at one worker and at best against best: Eco-12 and 13,
  Chandrasekhar-H 11 and 12 against the exact arm, and the MQ rows as well against the default.
- Noon-9 is behind in every configuration and neither engine gains from threads on it.

## 5. Not read

grobx at 4 or 8 threads; the bounded checker (`checker_error`); the two longest development rows
(Eco-14, Chandrasekhar-H 14); BabyBear and KoalaBear, the 31-bit fields M37 scored, for which `m31`
stands in here.
