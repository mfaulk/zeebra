# Symbolic preprocessing's rounds on the team (#1652, M40 package S, steps 2 and 3)

**Verdict:** adopted. Team symbolic preprocessing passed after moving row allocation to the calling thread.

**Status:** adopted 2026-12-06. `SigF4Options::parallel_symbolic` and its `Adaptive` mirror
`F4Reduction::signature_parallel_symbolic` are on by default. The off-arm read passed. The first
pinned read met every clause of S's adoption rule but peak RSS: one cell read 1.106× Z0 against
1.10. The one corrective iteration allocates the team's rows on the calling thread, and on its
pinned read every clause holds. Three families take 1.20–1.27× on the 8-worker call at 2³¹ − 1 and
at KoalaBear, against a bar of 1.15 on two. No kernel row is slower than 1.019× Z0. Peak RSS is at
most 1.084× Z0, and every digest is equal.

**Measured at:** Z0 `ddee8418` (tag `measured/1651-z0`), binary SHA-256 `e8119a5108db94c1…`.
First arm `6d8b9e0e` (tag `measured/1652-parallel-symbolic`: `main` at `56bb99e4` plus this
work), SHA-256 `e7d216e468c0b7c4…`. Corrective arm `f2ebe42c` (tag
`measured/1652-parallel-symbolic-rows`: `6d8b9e0e` plus one commit), SHA-256 `393c77c60d2a3050…`.
Each arm is `m34_matrix` built from a `git archive` of its commit in an empty target directory
with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`.
Z0's binary is package A's. The reads used `tools/bench-job` in publication mode on CPUs 8–23 of
the reserved bench host (Threadripper PRO 5995WX) on 2026-12-06. Every arm is `--engine adaptive`.
Bench time was 12.1 + 69.1 + 53.7 = 135 minutes.

## 1. What runs

A batch's symbolic stage is the serial first-in first-out closure: a column found, its reducer
searched for, the reducer's row multiplied out, and the new columns it meets queued behind the
rest. Taken a generation at a time, that order is a sequence of rounds. Round 0 holds the
targets' rows. Round k first searches, in order, the columns that round k − 1 was the first to
hold, then builds the rows of the reducers it found. The rounds therefore do the same searches
and build the same rows in the same order as the serial closure. With the switch on, above one
worker, `Engine::symbolic_rounds` runs those rounds:

- **The searches stay on the calling thread** (#1669). `Engine::reducer` picks its route (lead
  index, cache, scan) from running totals of the searches before it, and those totals are
  counters the tests hold equal. Moving the searches would change the counters; keeping them
  serial keeps them, and it leaves the reducer cache as the serial stage writes it. The census
  put the searches at 1.0–3.7% of the stage (`docs/research/1653-round-table.md` §8).
- **A round's rows are read by the team.** This is #1653's design. Readers multiply each row's
  ids by its multiplier and look the products up in the monomial table, which nobody writes while
  they read. A product the table cannot answer is listed, and its place in the row is held by a
  placeholder. After each piece, the calling thread looks the listed products up chunk by chunk in
  row order, with the shipped lookups, so every new id is the one the serial stage gives it. The
  placeholders are then filled, on the team when there are many. A round of fewer than 16,384
  terms, or one with a row that is not id-backed (an input), is built on the calling thread with
  the shipped lookups.
- **Pieces.** A wide round is read in pieces: the first holds 16,384 terms, each later piece four
  times the one before, up to 2²⁰. This bounds the scratch a piece holds.
- **Rows are allocated on the calling thread** (§4). The renumbering of the batch's handles to
  column places is split across the team.
- **One worker keeps the shipped stage**, as do packed keys, `row_reuse`, a table without
  `id_terms`, and the research instruments that hook the serial stage (split timing, the symbolic
  census, the replay, adjacency).

The team is spawned once a batch, lazily, with `util::team::spawn` (#1002), and the table is lent
to it for each scan. No `F` value crosses a thread.

**Not touched:** the parallel cascade, `claim/`, `lane.rs`, final interreduction and bookkeeping.

## 2. Tests

`src/grobner/sigf4/symbolic_team.rs` was written first and failed against the engine before the
change (`a30c9aa0`). With the switch on and off, at 1, 2, 4 and 8 workers, the tests hold equal
the basis, the pair and batch traces, and every one of `SigF4Statistics`'s 22 work counters. They
cover small siblings of the kernel rows (Eco-8, Katsura-7, Chandrasekhar-H 6, two dense-MQ seeds
in 6 variables, Noon-5) at 2³¹ − 1, BabyBear, KoalaBear and 2⁶⁴ − 59. They run with every round
read by the team, and again beside the parallel cascade at the shipped shape. A contention test
runs 16 workers on pieces of at most 48 terms. `m34_matrix`'s flag test holds the digest on and
off at 1 and 4 workers.

## 3. The off-arm read

Job `05b081d2ba8c`, the six BabyBear rows of `research/1602-main-vs-z0/chain.py`, at one worker,
11 repetitions. 7 of 132 attempts were flagged and excluded, and the session is not void. The
arm is `6d8b9e0e` with the switch off (the default then).

| Row | Z0 (s) | arm ÷ Z0 | 95% |
|---|--:|--:|---|
| noon-10 | 5.967 | 0.998 | 0.994–1.000 |
| noon-9 | 0.834 | 0.997 | 0.990–1.014 |
| gen-chandrasekhar-h-12 | 2.230 | 1.003 | 0.994–1.008 |
| katsura-12 | 0.944 | 0.995 | 0.989–1.001 |
| eco-12 | 0.632 | 0.998 | 0.988–1.011 |
| mq-full-11-s0 | 0.924 | 0.989 | 0.986–1.002 |

**Pass:** no row's interval lies wholly above 1.01. The digests are equal.

## 4. The pinned reads

Each read had three arms: Z0, the arm with the switch off (`s-off`) and the same binary with
`--parallel-symbolic` (`s-on`). They ran at 1, 8 and 16 workers on the five kernel rows at 2³¹ − 1
(`m31`) and at KoalaBear. All five rows run the signature engine at every count, and Noon-9 on a
team of 8 at 16. A ratio is the median of paired per-repetition ratios with a bootstrap 95%
interval. Every ratio is in `research/1652-parallel-symbolic/tables.md`.

**First read**, job `cf5833b60b72`, 5 repetitions, 2 of 450 attempts flagged, at `6d8b9e0e`:

- Three families passed at both fields. Katsura/Eco reached 1.248 at `m31` and 1.248 at
  KoalaBear, Chandrasekhar-H 1.229 and 1.214, and dense MQ 1.257 and 1.234. Noon reached 1.121
  and 1.131.
- The slowest row was 1.011× Z0, and the digests were equal.
- **Peak RSS failed.** KoalaBear Noon-9 at 16 workers read 1.106× Z0. The ratios ran 1.01–1.10 on
  every cell at 8 and 16 workers, while `s-off` read 0.99–1.00, so the switch caused it.

**The corrective iteration** (`f2ebe42c`). Every row the team read had been allocated by a helper
thread. A row outlives the stage and is freed later on the calling thread, so its memory stayed
in the helper's malloc arena and the next batch's allocations could not reuse it. The calling
thread now allocates every row a piece reads, as the serial stage does, and the helpers fill
them. A local check before the read put KoalaBear Noon-9 at 16 workers at 1.00× Z0 (1.10 before),
Chandrasekhar-H 13 at 0.99× (1.08) and Katsura-13 at 1.00× (1.09). Times were unchanged.

**Second read**, job `bd11eddd482e`, 4 repetitions, 0 of 360 attempts flagged, at `f2ebe42c`:

| Field | Family | 8-worker speedup vs Z0, by row | Geomean vs Z0 | vs `s-off` | Passes |
|---|---|---|--:|--:|---|
| m31 | Katsura/Eco | eco-13 1.121, katsura-13 1.432 | 1.267 | 1.268 | yes |
| m31 | Chandrasekhar-H | 1.211 | 1.211 | 1.223 | yes |
| m31 | dense MQ | 1.259 | 1.259 | 1.257 | yes |
| m31 | Noon | 1.134 | 1.134 | 1.143 | no |
| KoalaBear | Katsura/Eco | eco-13 1.124, katsura-13 1.405 | 1.257 | 1.259 | yes |
| KoalaBear | Chandrasekhar-H | 1.197 | 1.197 | 1.224 | yes |
| KoalaBear | dense MQ | 1.249 | 1.249 | 1.238 | yes |
| KoalaBear | Noon | 1.124 | 1.124 | 1.117 | no |

- **Speed:** three families pass at both fields, against the bar of two.
- **No kernel row slower than 1.02× Z0:** the slowest `s-on` ÷ Z0 is 1.019, KoalaBear Noon-9 at
  one worker. That is the shipped path; `s-off` reads 1.017 there. Every 8- and 16-worker cell is
  faster than Z0, by 0.62–0.91.
- **Peak RSS:** at most 1.084× Z0, on dense MQ-12 at `m31` and 16 workers. Every other cell is at
  most 1.043×, and one worker is unchanged.
- **Digests:** equal across arms and worker counts on every row.

**All four clauses hold: adopted.**

Peak RSS, median MiB, second read:

| Field | Row | Workers | Z0 | `s-off` | `s-on` | `s-on` ÷ Z0 |
|---|---|--:|--:|--:|--:|--:|
| m31 | mq-full-12-s0 | 8 | 497 | 497 | 537 | 1.082 |
| m31 | mq-full-12-s0 | 16 | 500 | 500 | 542 | 1.084 |
| KoalaBear | mq-full-12-s0 | 8 | 460 | 460 | 480 | 1.043 |
| m31 | katsura-13 | 8 | 691 | 694 | 709 | 1.027 |
| m31 | eco-13 | 8 | 266 | 267 | 272 | 1.024 |

The other 15 multi-worker cells are within 1.023×.

## 5. Limits

- Dense MQ-12 keeps about 40 MiB of the rise at `m31`. The likely cause, not measured, is the
  readers' deferred-lookup lists in its wide round 0, where nearly every product is new. It is
  within the bar. It was not reduced further, because the one iteration was spent.
- Noon does not reach 1.15 (1.12–1.14). Its rounds are narrow, and many fall under the 16,384-term
  floor.
- The pieces' shape (16,384 terms first, ×4, capped at 2²⁰) was set from #1653's replay and not
  tuned on these rows.
- 2⁶⁴ − 59 was not read: S's rule names 2³¹ − 1 and KoalaBear. The 64-bit prime is covered by the
  equality tests only.
- The second read has 4 repetitions, one fewer than the first, to fit the bench budget.
- The arms predate package E's `keep_cascade` (#1685, on by default), which merged while these
  reads ran. Both switches are on by default after this merge, and no read has measured them
  together. The equality tests and the full suite pass on the combination.

## Files

`research/1652-parallel-symbolic/` holds `manifest.py` (both reads' manifests), `tables.py`
(`extract` and `tables`), `records.jsonl.gz` (one line per attempt of the three jobs) and
`tables.md`.
