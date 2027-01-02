# M49 C: `G_min` for the pair update and the reducer search, against Z0 and the guards (#2754)

**Verdict:** adopted. #2750 rank 1, the Becker–Weispfenning `G_min` list for the pair update and the reducer search, speeds the Poseidon2 AIR chain's basis up by 1.15, 1.22, 1.29 and 1.31× over Z0 at heights 1–4 with 8 workers (`cand` ÷ Z0 0.866, 0.820, 0.777, 0.764), and by 1.16, 1.24, 1.29 and 1.32× with 32 workers. That clears plan §3 C's gate: at least 1.15× at 8 workers at some height from 2 to 4, with no height slower. Every interval at heights 2–4 is wholly under 1/1.15 = 0.870. The count projected 1.00, 1.28, 1.44 and 1.55×. Height 1 gains more than the count expected, and heights 3 and 4 gain less. One basis digest holds at every height and on every guard row. The guard screen passes all 72 cells, with geometric means 0.992, 0.989 and 0.994 at 1, 8 and 32 workers against the limit of 1.01. No cell went to a layout read.
**Status:** M49 package C, #2754, 2027-01-02.
**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`, `research/2752-baseline/build-z0.json`, `m34_matrix` `59cf4c56…e2f4`); `cand` `8dcdc5b7214b2515e789ca3018f40c36ba6e5f23` (tag `measured/2754-gmin`, this PR's code change before its rebase onto #2778, which touches only `src/grobner/sigf4/`), `research/2754-gmin/build-cand.json`, `l0` `d65c7bea…06e9`. Both are `--release --locked` builds from a `git archive` of the commit into an empty target directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, built by `tools/guard_protocol.py build`. Bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), `tools/bench-job` through the unattended drain on CPUs 8–39, 2027-01-02.
**Issue:** #2754; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 C; the count [`m49-c-air-count.md`](m49-c-air-count.md) (#2753); candidates [`2750-grobx-structures.md`](2750-grobx-structures.md); baseline [`m49-a-baseline.md`](m49-a-baseline.md). Records, manifests and tables: [`research/2754-gmin/`](../../research/2754-gmin/README.md).

## 0. The change

- **Pair update** (`F4Options::pairs.minimal_pairs`, on in `recommended()`). The sparse Gebauer–Möller update pairs the new element only with the members of `G_min`, the elements whose lead no other lead divides. A member whose lead is coprime to the new lead is criterion F's alone. Its lcm can never block another member's, so the update skips it. The pair set differs from the old update only in the representative of an equal-lcm class: before, the oldest of all elements; now, the oldest member of `G_min`. An element leaves `G_min` when a newer lead divides its lead. Its pending pairs stay, and criterion B still reads them.
- **Criterion B's walk.** Each queued pair now carries its lcm's folded support mask, so the walk rejects most entries without the removed-set probe or a dereference.
- **Reducer search** (`F4Options::reduction.minimal_reducers`, on in `recommended()`, graded orders only). `find_divisor` scans `G_min`'s members and not every element. It covers the same monomials, but it can choose a different reducer. Under lex, chain-40 then passed 20,000 rows where the full scan stays small, so the option has no effect there. `test_minimal_reducers_are_inert_under_lex` pins that.

## 1. The A/B

This is development mode: a paired ratio of the engine's `call_ns` with its bootstrap interval, the arms rotated within each repetition. The declared job had three pairs a cell. Busy SMT siblings of CPUs 8–39 and off-median bench clocks flagged 17 of its 72 attempts. A re-read of the 8- and 32-worker cells, two pairs each and committed before it ran, brought every cell at those worker counts to three to five clean pairs.

| Height | Workers | Pairs | Z0 (s) | `cand` (s) | `cand` ÷ Z0 [95%] | Speed-up | Projected |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 3 | 0.227 | 0.201 | 0.881 [0.881, 0.891] | 1.14× | |
| 1 | 8 | 4 | 0.177 | 0.153 | 0.866 [0.863, 0.874] | 1.15× | 1.00× |
| 1 | 32 | 3 | 0.176 | 0.152 | 0.863 [0.860, 0.864] | 1.16× | |
| 2 | 1 | 2 | 0.711 | 0.600 | 0.844 [0.841, 0.847] | 1.18× | |
| 2 | 8 | 3 | 0.624 | 0.511 | 0.820 [0.815, 0.827] | 1.22× | 1.28× |
| 2 | 32 | 3 | 0.621 | 0.506 | 0.808 [0.802, 0.817] | 1.24× | |
| 3 | 1 | 3 | 1.542 | 1.242 | 0.808 [0.802, 0.854] | 1.24× | |
| 3 | 8 | 5 | 1.373 | 1.072 | 0.777 [0.768, 0.787] | 1.29× | 1.44× |
| 3 | 32 | 3 | 1.349 | 1.046 | 0.775 [0.774, 0.778] | 1.29× | |
| 4 | 1 | 3 | 2.766 | 2.188 | 0.791 [0.785, 0.802] | 1.26× | |
| 4 | 8 | 4 | 2.512 | 1.918 | 0.764 [0.758, 0.768] | 1.31× | 1.55× |
| 4 | 32 | 4 | 2.482 | 1.882 | 0.760 [0.732, 0.766] | 1.32× | |

- **Answers:** one basis digest across both arms and all clean attempts at every height: `4e12d9b7…`, `fb8d35ab…`, `3c98edf3…` and `c6e78a0f…`, the count's digests.
- **Against grobx:** this is derived, not read in one session. Multiplying the count's Z0 ÷ grobx (1.63, 2.10, 2.31 and 2.43 at 8 workers; 1.47, 1.92, 2.14 and 2.29 at 32) by the ratios above puts `cand` at about 1.41, 1.72, 1.79 and 1.86× grobx at 8 workers, and 1.27, 1.55, 1.66 and 1.74× at 32. Every height is inside the 2× line. The count projected 1.63, 1.63, 1.61 and 1.57 at 8 workers, so heights 3 and 4 fall short of that projection.
- **Peak:** the process's peak RSS is the same within 0.1% on both arms (2.4, 8.3, 15.8 and 30.4 GB at heights 1–4). As the count found (§1 there), the catalog parse sets that peak before the call. This read cannot separate the engine's own peak, so it says nothing about the engine's memory. The `G_min` list is one `usize` per member, at most 1,179 members at height 4.

## 2. The guards

The guard screen is `tools/guard_protocol.py manifest screen`: Z0 against `cand`, default links, M40's 24 rows at 1, 8 and 32 workers, three pairs a cell, in publication mode (job `e55e124139d6`, 432 attempts, 8 flagged). Four 32-worker cells were short of clean pairs. They were re-read two pairs each (`screen-reread`, `34fb62652bef`). That left `babybear/eco-13` at 32 workers still short, and it was re-read again (`screen-reread2`, `481bae09c39d`). Each re-read was committed before it ran. The gate then reads all 72 cells against Z0's floor (`research/2752-baseline/floor.json`):

| Workers | Cells | Pass | Short | Geometric mean of `cand` ÷ Z0 | Limit |
|--:|--:|--:|--:|--:|--:|
| 1 | 24 | 24 | 0 | 0.9917 | 1.01 |
| 8 | 24 | 24 | 0 | 0.9886 | 1.01 |
| 32 | 24 | 24 | 0 | 0.9935 | 1.01 |

- **The re-read cells at 32 workers:** `babybear/eco-12` 1.003 [0.981, 1.012] (4 pairs), `babybear/eco-13` 0.947 [0.870, 1.004] (4), `babybear/katsura-12` 0.997 [0.992, 1.018] (3) and `w59/katsura-12` 1.001 [0.994, 1.011] (4). The widest cell is `babybear/eco-13`. It is the busiest CCD's row, and its pairs spread from 0.87 to 1.00.
- **Answers:** every guard row returned one basis digest across both arms and all complete attempts.
- **Narrow rings:** no cell went to a layout read. The guard rows are narrow rings. On narrow systems the pair change covers exactly the same pairs as the old update (`test_minimal_basis_keeps_the_basis_and_shortens_the_scans` asserts identical stats on katsura-5 and cyclic-5). The screen reads no cost.

## 3. Where the time went: the work counters

These are counter-only runs of the candidate at one worker, with `--stages`. They are not timings. The comparison column is the count's `main` (§2 there), which is Z0's engine plus the count's instrument.

| | h1 | h2 | h3 | h4 |
|---|--:|--:|--:|--:|
| Batches; pairs inserted | 49; 9,230 | 97; 18,786 | 145; 28,342 | 193; 37,898 (all unchanged) |
| Pairs reduced: `cand` / before | 1,207 / 1,225 | 2,428 / 2,464 | 3,649 / 3,703 | 4,870 / 4,942 |
| Columns over all batches: `cand` / before | 24,970 / 25,027 | 51,180 / 51,294 | 77,390 / 77,561 | 103,600 / 103,828 |
| Initial nonzeros: `cand` / before | 435,599 / 548,807 | 883,873 / 1,110,289 | 1,332,147 / 1,671,771 | 1,780,421 / 2,233,253 |
| Pair candidates visited: `cand` / before | 331,385 / 996,166 | 1,341,792 / 3,980,431 | 3,029,235 / 8,952,796 | 5,393,714 / 15,913,261 |
| Divisor scan steps a query: `cand` / before | 237 / 733 | 493 / 1,504 | 749 / 2,273 | 1,004 / 3,042 |

- **The pair update visits a third of the candidates.** The count is still quadratic in h, about 337,000 h² against 996,000 h². At height 4 criterion B's divisibility tests fall from 11.8M to 0.24M, because the folded mask rejects most queued pairs first.
- **The reducer search scans a third of the elements a query.** It also picks sparser reducers: initial nonzeros fall to 0.79–0.80×, closer to grobx's plain F4 (387,658 at height 1). #2750's rank 3 was costed on the old entry count (1.41× grobx plain). It is now about 1.12×.
- **Why heights 3 and 4 fall short of the projection.** The count priced both scans as if they went to zero cost in proportion to the work removed. What remains is still quadratic (candidates) or linear a query (scan steps), and the pair queue's heap and criterion B's walk over pending pairs are unchanged. The sparser rows are the reason height 1 beats its projection of 1.00×. The count's model did not include them.

## 4. Limits

- Three pairs a cell were declared, as the orchestrator set, where #2754's body says five. The interval at every height from 2 to 4 at 8 workers is wholly under the gate's 0.870, so more pairs would not change the outcome. Height 2 at 1 worker has two clean pairs and was not re-read.
- The A/B ran in development mode, one layout (`l0`). The guard screen ran in publication mode.
- Package C's P620 time: the count used 0.64 h of the package's 9 h. This build used 1.16 h of attempts: 0.44 h for the A/B and its re-read, and 0.71 h for the guard screen and its two re-reads. Package C stands at 1.80 h of its 9 h (`tools/bench-job hours C=2753,2754`). Builds are counted beside that budget, not in it.
