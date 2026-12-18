# #2242 / #2244: package D's four F4 options go on by default; the ranked cascade stays off

**Verdict:** adopted for #2244, rejected for #2242. **#2244:** `F4Pairs::sparse_leads`, `F4Reduction::ordered_row_insert`,
`indexed_term_sort` and `sparse_symbolic` read within 1.008× of the flags-off build on every guard.
That covers M40's 24 guard rows at 1 and 8 workers, planted MQ-20 at 8 (1.001×) and Poseidon2
R_P = 3 at Goldilocks on `Shipping(SparseHighDegree)` (0.996×). They are on at `recommended` and
`conventional`. **#2242:** `SignatureTuning::ranked_cascade` stays off. On ÷ Z0 passes
(worst 1.007×), but on ÷ off on the same tree fails on **BabyBear Eco-14 at 8 workers, 1.184×
[1.180, 1.185]** (11.23 s against 9.49 s), and on BabyBear Eco-13 at 8, 1.060×. Every row has one
basis digest across all arms.

**Measured at:** Zeebra `59b549c5` (`measured/2244-main-off`, `main` before the flips) and
`0e1c5db9` (`measured/2244-flipped`, this branch with all five defaults on), against the pinned Z0
`m34_matrix` (`9b61b171`, `measured/1908-z0`, SHA-256 `61f7bcd6…da36`). Each Zeebra arm was built
from a `git archive` of its commit into an empty target directory, `--release --locked -j24`,
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, no feature, thin LTO, 16 codegen units
(`research/2242-default-flips/build.sh`).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). One
`tools/bench-job` job, `30505cd9c6ed`, ran in publication mode on CPUs 8–39 under a reservation of
CCDs 1–4 on 2026-12-18 between 05:32 and 07:59Z. Each attempt ran on the first *w* cores with their
SMT siblings idle.

**Records:** [`research/2242-default-flips/`](../../research/2242-default-flips/README.md). The full
tables are in [`tables.md`](../../research/2242-default-flips/tables.md).

**Issues:** #2242 (from #2137, [`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md)) and
#2244 (from #2157, [`2157-air-options.md`](2157-air-options.md)). Plan:
`MILESTONE-FOUR-HOUR-BARRIER.md` §3 C and D, §4.

## 1. Design

There were three repetitions and 600 cells, with the arms rotated one place per repetition. The
ratio is the median of per-repetition ratios, with a 95% bootstrap interval from
`tools/bench_stats.py`. The gate is a median at most 1.02× on the engine's `call_ns` and, for the
peak, a median paired ratio of the process peak at most 1.10× with every attempt at most 1.25×
(plan §4).

| Arm | Binary | Rows |
|---|---|---|
| `guard-z0` | pinned Z0 | M40's 24 guards at 1 and 8 workers (M43 A jobs `8a34bb917fcf`, `9a9191db763f`, same command line) |
| `guard-off` | `main-off` | the same |
| `guard-on` | `flipped` | the same |
| `guard-on-noranked` | `flipped --no-ranked-cascade` | the same |
| `wide-off` / `wide-on` | `main-off` / `flipped` | planted MQ-20 at 2³¹ − 1 and GF(31), and Poseidon2 R_P = 3 at Goldilocks, at 8 workers (`b67448f651aa`, `1804c4a25f61` command line) |
| `wide-on-noranked` | `flipped --no-ranked-cascade` | planted MQ-20 only, since the ranked cascade does not reach Poseidon2's conventional route |

`main-off` and `flipped` differ only in the five defaults and in `m34_matrix`'s new `--no-` flags.
`guard-on-noranked ÷ guard-off` therefore isolates package D, and `guard-on ÷ guard-on-noranked`
isolates the ranked cascade.

## 2. Results

| Gate | Rows | Worst call median | Worst peak median / attempt | Result |
|---|---|---|---|---|
| #2244: package D on ÷ off (guards) | 48 | 1.008, `w59/gen-chandrasekhar-h-11` at 1 | 1.024 / 1.030 | pass |
| #2244: package D on ÷ off (MQ-20) | 2 | 1.001, GF(31) | 1.003 / 1.113 | pass |
| #2244: all on ÷ off (MQ-20, Poseidon2) | 3 | 1.006, MQ-20 GF(31); Poseidon2 0.996 | 1.041 / 1.078 | pass |
| #2242: ranked on, all on ÷ Z0 (guards) | 48 | 1.007, BabyBear Noon-9 at 1 | 1.061 / 1.074 | pass |
| #2242: ranked on ÷ off, same tree (guards) | 48 | **1.184, BabyBear Eco-14 at 8**; 1.060, Eco-13 at 8 | 1.057 / 1.066 | **fail** |

Package D's options are level on the signature-route guards, as #2244 expected: package D alone
ranges from 0.983× to 1.008× of the flags-off build. On Poseidon2 R_P = 3, the only conventional-F4
row here, the options read 0.996× [0.986, 1.002]. Its 909 variables already take the dispatcher's
existing paths, so the AIR chain's 2.5–5.9× (#2157) does not carry over.

The ranked cascade helps where #2137 found it does. On the guards that includes Katsura-12 at 8
workers (0.885× at 2⁶⁴ − 59, 0.932× at BabyBear) and Noon (0.94–0.96×). It loses to the kept
cascade (#1649) on BabyBear Eco at 8 workers, with three tight repetitions each:

| Row | Kept cascade, `--no-ranked-cascade` (s) | Ranked (s) | Ratio [95%] | Z0 (s) |
|---|--:|--:|--:|--:|
| BabyBear Eco-13, 8 workers | 1.599 | 1.695 | 1.060 [1.059, 1.064] | 2.000 |
| BabyBear Eco-14, 8 workers | 9.486 | 11.227 | 1.184 [1.180, 1.185] | 11.938 |
| 2⁶⁴ − 59 Eco-13, 8 workers | 2.594 | 2.599 | 1.002 [1.002, 1.003] | 2.995 |

`main` already beats Z0 on these rows through the kept cascade and the other changes made since
Z0. The ranked cascade gives back most of that gain, so on ÷ Z0 still passes (Eco-14 0.940×) while
on ÷ off does not. Issue #2242 requires both, so the default stays off. The probable cause is the
cascade's serialization on promoted rows in a 31-bit lane with many promotions per batch. That is
for #2156's follow-up and is not measured here.

#2018's four conventional-F4 guards (Katsura-7, Katsura-11, Cyclic-5, Cyclic-7 at 2³¹ − 1) run
forced conventional F4 (`--engine f4`, job `59f4a9dd4a55`). Neither the ranked cascade nor, below
32 variables, package D's width-gated options reach them, so they were not re-read.

## 3. Verification

All 27 rows have one basis digest across every arm and clean attempt. The guards and MQ-20 route to
`Signature` and Poseidon2 to `Shipping(SparseHighDegree)` in every attempt. 599 of 600 attempts are
clean. The one flagged attempt is BabyBear Eco-12, `guard-on-noranked`, 1 worker, rep 0: the bench
clock was 4.4% off the session median. Its cell pairs on the two remaining repetitions.

## 4. What changed

- `F4Pairs::recommended` and `F4Reduction::recommended` (and so `conventional` and the default) set
  the four options on. `baseline` keeps them off.
- `m34_matrix` takes `--no-sparse-pair-leads`, `--no-ordered-row-insert`, `--no-indexed-term-sort`
  and `--no-sparse-symbolic`. With neither form of a flag, the library default stands.
- Tests that read `BatchOutcome::candidates` pin `ordered_row_insert` off, since the option leaves
  that field empty on the generic path.
  `reduce_batch` callers at the default now read those candidates from
  `BatchOutcome::ordered_candidates`. `batch_splitting_study` turns the option off for its driver.
- `SignatureTuning::ranked_cascade` is unchanged, off.
