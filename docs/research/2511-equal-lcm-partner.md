# The middle-degree column excess on homogeneous MQ is Gebauer–Möller's equal-lcm choice, not the reducer choice (#2511)

**Verdict:** adopted. The excess #2425 found (Zeebra's conventional F4 reaching 1–14 % more columns than msolve's at the two middle degrees of homogeneous MQ, for the same pair and zero-reduction counts) does not come from symbolic preprocessing's reducer choice: none of ten reducer rules, msolve 0.12.0's included, moves those columns by more than 0.2 %. It comes from criterion M of the Gebauer–Möller update. Of a new element's pairs that share one lcm, M keeps one; the published order keeps the one with the newest partner, and msolve keeps the oldest. Keeping the oldest, the change this note lands, gives msolve's column count at every degree `d ≤ 8` of every `n = 8..12` cell over 2^31 − 1, and msolve's row count where #2425 compared them (`n = 10, d = 7`: 1,900 × 1,396 → 1,726 × 1,222, msolve 1,726 × 1,222). Pairs, zero reductions and every basis are unchanged. Development wall ratios against `c36ccce7`, one worker, conventional F4: homogeneous MQ 0.99–1.00, MQ10 0.97, Katsura-9..11 0.92–0.97, Cyclic-7, 8 0.92–0.97; under the default dispatcher 0.93–1.01. Nothing slowed down.

**Measured at:** `3d37cafa` for the counts and `f70eb8ef` (the same `pairs.rs`) against base `c36ccce7` for the timings, 2026-12-28, on a macOS arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds, rustc 1.95.0, `--release`. **Development figures**: no bench host, no pinning; each timing row is a median of interleaved runs. Tag `measured/2511-equal-lcm-partner`.

**Records:** [`research/2511-equal-lcm-partner/`](../../research/2511-equal-lcm-partner/README.md),
beside #2425's [`research/2425-f4-matrix-growth/`](../../research/2425-f4-matrix-growth/README.md),
whose msolve columns are the comparator.

**Issue:** #2511, filed from [`2425-f4-matrix-growth.md`](2425-f4-matrix-growth.md) §6.

## 1. The question

#2425 ran Zeebra's conventional F4 and msolve 0.12.0 with `--signature-f4 0` on #2479's homogeneous
MQ corpus. The two select the same number of pairs and find the same number of zero reductions at
every degree, and their matrices agree in rows and columns at every degree but the two middle
ones, where Zeebra's are wider (the issue's table: `n = 10, d = 7`, 1,893–1,900 × 1,389–1,396
against 1,726 × 1,222). The issue put the cause in symbolic preprocessing's reducer choice and
asked whether a different rule brings the middle columns to msolve's, with pairs and zero
reductions unchanged.

The acceptance test is #2425's records: `columns.py` runs `homogeneous_mq_counts --engine f4` on
each cell and compares its per-degree columns with the recorded Zeebra and msolve columns, and
refuses a cell whose pair count, zero-reduction count or basis digest moved. Every run below
passed that check (`bad=0` in `columns.txt`).

## 2. The reducer choice does not reach the excess

The instrument gained `--reducer` (any `ReducerSelection`). A throwaway patch
(`prototype.diff`) added six more rules to the serial closure: newest applicable; fewest new
columns over every divisor, ties to the newest and to the oldest; msolve 0.12.0's rule (fewest
terms, up to eight of that length, fewest new columns among their 32 highest terms, newest on
ties; [`msolve-implementation.md`](msolve-implementation.md) §7.3); fewest terms with ties to the
newest; and lowest degree. Mean columns over the 20 GF(31) cells at `c36ccce7`:

| n | d | first applicable (shipping) | the other three `ReducerSelection`s | the six prototype rules | msolve |
|---:|---:|---:|---:|---:|---:|
| 8 | 6 | 331.8 | 331.8 | 331.8 | 316.8 |
| 9 | 5 | 627.0 | 626.5–627.0 | 626.5–627.0 | 611.9 |
| 10 | 6 | 1,331.7 | 1,331.6–1,331.7 | 1,331.6–1,331.7 | 1,291.1 |
| 10 | 7 | 1,396.5 | 1,395.0–1,396.5 | 1,394.7–1,396.8 | 1,223.0 |

Even the greedy rule, which picks whichever divisor adds the fewest new columns, moves 0.1 %. The
columns of these matrices are fixed before the closure picks a single reducer: by the pair rows.

## 3. The cause: which pair criterion M keeps

The pair rows are the multiples `lcm / LM(g) · g` of each selected pair's two elements. When a new
element `h` has several pairs `(g, h)` with the same lcm, criterion M keeps exactly one, and which
one is a free choice: the S-polynomial of any of them reduces the others' to zero, so the pair
count, the zero reductions and the basis are the same. But the kept pair's rows are multiples of a
different `g`, whose tail reaches different monomials. The published algorithm (Becker–Weispfenning
5.5, which `push_pairs_from_leads` follows) examines the pairs in index order and lets a
not-yet-examined pair with an equal lcm block the one in hand, so the **newest** `g` survives.
msolve's bulk update keeps the **oldest**.

Keeping the oldest, with nothing else changed, matches msolve. Over 2^31 − 1 every cell of an `n`
has the same profile, so these are exact, not means:

| n | d | before (rows × columns) | after | msolve `--signature-f4 0` |
|---:|---:|---|---|---|
| 8 | 5 | 383 × 343 | 379 × 339 | 379 × 339 |
| 8 | 6 | 457 × 331 | 442 × 316 | 442 × 316 |
| 9 | 5 | 636 × 626 | 618 × 608 | 618 × 608 |
| 9 | 6 | 830 × 662 | 824 × 656 | 824 × 656 |
| 10 | 6 | 1,512 × 1,317 | 1,484 × 1,289 | 1,484 × 1,289 |
| 10 | 7 | 1,893–1,900 × 1,389–1,396 | 1,726 × 1,222 | 1,726 × 1,222 |
| 11 | 6 | 2,531 × 2,388 | 2,505 × 2,362 | 2,505 × 2,362 |
| 11 | 7 | 3,415 × 2,689 | 3,312 × 2,586 | 3,312 × 2,586 |
| 12 | 6 | 4,382 × 4,434 | 4,106 × 4,158 | 4,106 × 4,158 |
| 12 | 7 | 6,355 × 5,563 | 5,957 × 5,165 | 5,957 × 5,165 |
| 12 | 8 | 7,229 × 5,249 | 6,873 × 4,893 | 10,166–10,196 × 4,863–4,893 |

("Before" and msolve are #2425's records; at every other degree the two engines already agreed and
still do.) At `n = 12, d ≥ 9` Zeebra's columns stay 1 % above msolve's (3,637 against 3,607 at
`d = 9`), where msolve builds 30–40 % more rows; #2425 attributed that to 0.12.0's row cache and it
is outside this change. Over GF(31), whose cells are not all generic, the means agree with msolve's
to 0.5 % at every `d ≤ 8`.

With the oldest partner the reducer rule matters a little more than before but still not much:
`FewestTerms`, msolve's own axis, matches msolve exactly at `n = 9, d = 5` (611.9), where the
shipping first-applicable rule is 0.5 % *below* it (608.6); every other cell is within 0.2 % under
all four rules (`columns.txt`).

**The coprime case.** Criterion M admits a pair whose leads are coprime to the intermediate set so
that it blocks every other pair with the same lcm, and criterion F then discards it: such a class
needs no pair at all. The change keeps that: a not-yet-examined pair with an equal lcm blocks only
if its lead is coprime to `LM h`. Both the full-width update and the sparse one (#1939) carry the
rule; `test_a_coprime_partner_discards_its_equal_lcm_class` holds it on both,
`test_the_pair_update_matches_the_published_one` holds the full-width update to a reference that
carries the same rule, and `test_sparse_leads_keep_the_pair_sets_and_selection` holds the sparse
update to the full-width one.

## 4. What it costs and saves

Development wall, `zeebra -f <input> --engine <e> -t <threads>`, median of interleaved runs
(`timings.txt`); every row's two printed bases are byte-identical.

| instance | engine | threads | runs | base s | new s | new / base |
|---|---|---:|---:|---:|---:|---:|
| homogeneous MQ n = 10, s0, m31 | f4 | 1 | 7 | 0.113 | 0.113 | 0.998 |
| homogeneous MQ n = 11, s0, m31 | f4 | 1 | 7 | 0.641 | 0.640 | 0.999 |
| homogeneous MQ n = 12, s0, m31 | f4 | 1 | 7 | 4.525 | 4.459 | 0.986 |
| MQ10 (`mq-random-10`) | f4 | 1 | 5 | 0.322 | 0.312 | 0.966 |
| Katsura-9 | f4 | 1 | 7 | 0.286 | 0.278 | 0.971 |
| Katsura-10 | f4 | 1 | 7 | 2.169 | 2.055 | 0.948 |
| Katsura-11 | f4 | 1 | 3 | 17.664 | 16.271 | 0.921 |
| Cyclic-7 | f4 | 1 | 7 | 0.082 | 0.079 | 0.974 |
| Cyclic-8 | f4 | 1 | 7 | 1.416 | 1.307 | 0.923 |
| homogeneous MQ n = 12 | f4 | 8 | 5 | 1.600 | 1.581 | 0.988 |
| Katsura-10 | f4 | 8 | 5 | 0.638 | 0.603 | 0.946 |
| Cyclic-8 | f4 | 8 | 5 | 0.626 | 0.599 | 0.957 |
| MQ10 | adaptive | 1 | 5 | 0.089 | 0.088 | 0.990 |
| homogeneous MQ n = 11 | adaptive | 1 | 5 | 0.110 | 0.110 | 1.006 |
| homogeneous MQ n = 12 | adaptive | 1 | 5 | 0.559 | 0.556 | 0.996 |
| Katsura-10 | adaptive | 1 | 5 | 0.188 | 0.187 | 0.994 |
| Cyclic-8 | adaptive | 1 | 5 | 1.405 | 1.301 | 0.926 |

Run-to-run spread was 0–6 % of the median. Homogeneous MQ, the family the issue is about, is
neutral: the rounds that shrank are two to four of nine to thirteen, and #2425 found the rows, not
the columns, carry the elimination. The gain is elsewhere: Katsura and Cyclic are 3–8 % faster at
one worker and 4–5 % at eight. MQ10's largest matrix in the pinned corpus fell from
12,391 × 12,020 to 11,615 × 11,245 ([`f4-matrix-corpus.md`](f4-matrix-corpus.md) §2.4). Under the
default dispatcher every row but Cyclic-8 is at 0.99–1.01, consistent with those rows taking the
signature engine, which does not use this pair update; Cyclic-8 runs conventional F4 there and gains
as it does under `--engine f4`.

The update itself does one extra lcm per blocked pair, to see whether the block is strict, and a
coprimality test on a tie; `test_the_pair_update_counts_its_work` counts both.

## 5. Changed

- `PairQueue::push_pairs_from_leads` and its sparse update keep the oldest partner of an
  equal-lcm class (`src/grobner/pairs.rs`). Shared by conventional F4 and Buchberger.
- The matrix corpus's fourteen `default` entries were re-pinned
  ([`f4-matrix-corpus.md`](f4-matrix-corpus.md) §2.4).
- `homogeneous_mq_counts --reducer <ReducerSelection>`.

This is a laptop read. A pinned bench-host A/B of the same rows would turn the development ratios
into publishable ones; nothing here depends on it, since the counts are machine-independent and no
row slowed down.
