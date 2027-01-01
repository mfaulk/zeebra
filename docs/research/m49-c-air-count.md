# M49 C: the AIR chain's gap to grobx per monomial by stage, pinned, heights 1–4 (#2753)

**Verdict:** reference; nothing is built here. On the bench host Z0 is 1.63, 2.10, 2.31 and 2.43× grobx at heights 1–4 with 8 workers and 1.47, 1.92, 2.14 and 2.29× with 32, the route is `Shipping(SparseCubic)` at every height, and the work is at #1909's parity at heights 3 and 4 (the same 145 and 193 batches as grobx's plain F4, 1.03× its pairs, 1.09× its columns, 1.41× its entries). The gap is four stage groups, each several times grobx's clock for the same work: at height 4 with 8 workers the pair update, criteria and selection are 787 ms against grobx's 131, the input side (setup and the dispatcher's scan) 533 against 133, matrix construction, elimination and extraction 431 against 23, and symbolic preprocessing 455 against 62. Ranked as builds, with the projected call speed-up at heights 1–4 with 8 workers: **(1) #2750 rank 1**, a `G_min` list for the pair update and the reducer search: 1.00, 1.28, 1.44 and 1.55× (41% and 19% of the height-4 gap); **(2) the dispatcher's scan on the import's sparse form**: 1.17, 1.17, 1.19 and 1.18×; **(3) #2750 rank 2**, columns on sparse keys: 1.02–1.08×; **(4) #2769**, minimization: 1.02–1.05×. #2750 rank 3 projects 1.04–1.06× and changes the rows; #1936 and #1938 are parts of rank 1 (1.11× and 1.01× alone at height 4); #1939 is covered by ranks 1 and 2; #1431 projects no saving. **The top build clears plan §3 C's gate** (1.15× at 8 workers at heights 2–4, no height slower) and alone takes every height inside the 2× line at 8 and 32 workers (1.63, 1.63, 1.61, 1.57 and 1.47, 1.48, 1.47, 1.45). **Minimum is the highest tier the ranked set reaches.** All four builds project 1.33, 1.15, 1.02 and 0.91 at 8 workers and 1.21, 1.03, 0.92 and 0.83 at 32, so heights 1 and 2 stay behind and Successful is out of reach on these projections; height 1's gap is a cost a unit at N = 314 that none of the models claims.

**Status:** M49 package C's count, #2753, 2027-01-01. One publication job, 144 attempts, none flagged; 0.64 P620 hours of C's 9.

**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`), `m34_matrix` SHA-256 `59cf4c56f4f019332539923a232a00023bf90320bca80916dc01a953cee3e2f4` (package A's `l0`, `research/2752-baseline/build-z0.json` on PR #2764), the timing arm. `main` `e710e287e49b260973203b5578aa497b297745a9`, which is `main` at `923d31af` (carrying #2749's counters) plus this study's instrument commit (construction's four phases in `--stages`), `m34_matrix` SHA-256 `d90d62f4f2455628339da83c4042fa92f0017b18a8de2452cafa392f04170a08` (`research/2753-air-count/build-main.json`), read plain and with `--stages`. Both `--release --locked` from a `git archive` into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, built by `tools/guard_protocol.py build`. grobx 0.202.2 `4062aef6` through the scored driver (`eba286ec…456d`) and `comparand_arm` (`7256d4c4…548e`). Bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), `tools/bench-job` publication job `9f011051e8aa` through the unattended drain on CPUs 8–39 (CCDs 1–4, reserved by the drain), 2027-01-01 18:51Z to 19:38Z.

**Issue:** #2753, M49 package C's count; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 C and §4. Follows the laptop split [`2749-air-stage-attribution.md`](2749-air-stage-attribution.md) (its counters and stage clocks are the instrument here), [`2750-grobx-structures.md`](2750-grobx-structures.md) (the candidates), [`2751-air-tall-chains.md`](2751-air-tall-chains.md) and [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md); Z0 and its cells are package A's (`m49-a-baseline.md` on PR #2764, not yet merged). Records: [`research/2753-air-count/`](../../research/2753-air-count/README.md); every table below is in its `tables.md`.

## 1. The call

One job, heights 1–4 at 1, 8 and 32 workers, three repetitions, four arms interleaved: Z0 (the
timing), `main`, `main` with `--stages`, and grobx. Medians in ms of the engine's clock (`call_ns`,
or grobx's `engine_solve_ns`); ratios are paired within a repetition, with #2279's bootstrap
interval.

| Height | Workers | Z0 | grobx | Z0 ÷ grobx [95%] | `main` ÷ Z0 | staged ÷ `main` |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 218.6 | 106.3 | 2.055 [2.020, 2.073] | 1.016 | 0.992 |
| 1 | 8 | 177.8 | 109.2 | 1.621 [1.598, 1.664] | 1.013 | 0.989 |
| 1 | 32 | 176.8 | 120.5 | 1.470 [1.463, 1.475] | 1.009 | 1.023 |
| 2 | 1 | 711.3 | 310.0 | 2.300 [2.246, 2.306] | 1.030 | 1.004 |
| 2 | 8 | 629.6 | 300.2 | 2.098 [2.066, 2.117] | 1.033 | 1.001 |
| 2 | 32 | 626.5 | 325.9 | 1.931 [1.880, 1.933] | 1.024 | 1.004 |
| 3 | 1 | 1,532.2 | 644.8 | 2.377 [2.359, 2.397] | 0.983 | 1.003 |
| 3 | 8 | 1,362.5 | 588.7 | 2.314 [2.274, 2.340] | 0.989 | 1.002 |
| 3 | 32 | 1,349.2 | 630.2 | 2.140 [2.114, 2.193] | 0.978 | 0.999 |
| 4 | 1 | 2,766.1 | 1,190.4 | 2.315 [2.302, 2.342] | 0.982 | 1.008 |
| 4 | 8 | 2,517.9 | 1,036.3 | 2.430 [2.379, 2.502] | 1.003 | 0.993 |
| 4 | 32 | 2,471.9 | 1,081.0 | 2.275 [2.117, 2.290] | 0.991 | 1.000 |

- **The route is `Shipping(SparseCubic)` at every height**, with a team of the requested size, and
  every attempt of every arm at a height returned one digest (`4e12d9b7…`, `fb8d35ab…`,
  `3c98edf3…`, `c6e78a0f…`), grobx's included.
- **Z0's cells repeat package A's** (0.176, 0.627, 1.366 and 2.510 s at 8 workers) to within 1%,
  and the ratios repeat A's short cells at heights 3 and 4 (2.376 and 2.454 at 8 workers) to
  within 3%. A 32-worker cell here is one session and ranks nothing (plan §4).
- **`main` stands for Z0.** It reads 0.98–1.03 of Z0 in every cell, as in package A (§5 there).
  The stage clocks cost nothing measurable on this route: the staged call is 0.99–1.02 of the
  plain one, not #1162's 4–12%.
- **Peaks.** grobx's call peak is 0.052, 0.110, 0.176 and 0.261 GiB at heights 1–4 (8 workers).
  Zeebra's process reaches 2.23, 7.71, 14.68 and 28.27 GiB by the end of the call, at every worker
  count; #2749 §6 found a `--route-only` run reaches the same peak, so it is the harness's catalog
  parse, not the engine. The engine's own peak is not separated here.

## 2. Work, and the parity check at heights 3 and 4

Zeebra's always-on counters (one worker; every counter below is identical at 8 and 32 workers, and
identical to #2749's laptop counts) beside grobx's round lines: its plain F4 from #2749's reports
(the counts are machine-independent) and the scored default from this job's kept reports.

| | h1 | h2 | h3 | h4 |
|---|--:|--:|--:|--:|
| Batches: Zeebra / grobx plain / grobx default | 49 / 49 / 48 | 97 / 97 / 96 | 145 / 145 / 144 | 193 / 193 / 192 |
| Pairs reduced: Zeebra / plain / default | 1,225 / 1,185 / 1,021 | 2,464 / 2,384 / 2,058 | 3,703 / 3,583 / 3,095 | 4,942 / 4,782 / 4,132 |
| Columns over all batches: Zeebra / plain / default | 25,027 / 22,987 / 16,456 | 51,294 / 47,212 / 34,136 | 77,561 / 71,437 / 51,816 | 103,828 / 95,662 / 69,496 |
| Initial nonzeros / entries: Zeebra / plain / default | 548,807 / 387,658 / 256,241 | 1,110,289 / 787,452 / 526,594 | 1,671,771 / 1,187,246 / 796,947 | 2,233,253 / 1,587,040 / 1,067,300 |
| Zeebra ÷ plain: pairs, columns, entries | 1.034, 1.089, 1.416 | 1.034, 1.086, 1.410 | 1.033, 1.086, 1.408 | 1.033, 1.085, 1.407 |
| Zeebra: pair updates / candidates visited / lcms formed | 1,412 / 996,166 / 9,230 | 2,822 / 3,980,431 / 18,786 | 4,232 / 8,952,796 / 28,342 | 5,642 / 15,913,261 / 37,898 |
| Zeebra: divisor queries / scan steps a query | 24,000 / 733 | 49,224 / 1,504 | 74,448 / 2,273 | 99,672 / 3,042 |
| grobx plain: `G_min` members, mean over its `tails` lines | 286 | 584 | 881 | 1,179 |

- **#1909's parity holds at heights 3 and 4 after #2522.** Against grobx's plain F4 the batches are
  equal, pairs 1.03×, columns 1.09× and entries 1.41× at every height, all linear in h. The entry
  gap is #2750's rank 3 (§6).
- **grobx's scored default does less matrix work than its plain F4** (0.86× the pairs, 0.66–0.67× the
  entries) because it substitutes the linear generators and runs its signature engine first, and it
  takes longer for it (§5; #1909 §2).
- **Two of Zeebra's counts are quadratic**: candidates visited are 996,166 h² (each insert visits
  every older element, of which under 1% share a variable: `pair_lcms`), and scan steps a query are 733h.
  Everything else is linear.

## 3. The call by stage

`main --stages` at 8 workers, medians in ms. *Dispatcher's scan* is the call less F4's total
(#2749 §4). The stages sum to the call. At 1 and 32 workers setup moves most: 53, 127, 239 and
349 ms at one worker, 8, 18, 30 and 52 ms at 32. Elimination is 14% slower at one worker (226 ms at
height 4); every other stage is within a few percent of its 8-worker figure (`tables.md` §3).

| Stage | h1 | h2 | h3 | h4 | Share at h4 | Growth exponent h1→h4 |
|---|--:|--:|--:|--:|--:|--:|
| Pair update | 30.4 | 166.4 | 372.2 | 726.6 | 29.0% | 2.29 |
| Symbolic preprocessing | 42.1 | 128.4 | 256.6 | 452.8 | 18.1% | 1.71 |
| Dispatcher's scan | 38.6 | 123.7 | 256.7 | 430.6 | 17.2% | 1.74 |
| Interreduction | 7.1 | 36.5 | 108.4 | 239.1 | 9.6% | 2.54 |
| Elimination | 21.2 | 61.5 | 119.0 | 198.0 | 7.9% | 1.61 |
| Matrix construction | 10.1 | 37.8 | 64.4 | 149.3 | 6.0% | 1.94 |
| &nbsp;&nbsp;of which sort / map / scatter | 5.8 / 2.6 / 1.7 | 18.8 / 13.7 / 5.3 | 32.5 / 21.3 / 10.9 | 73.2 / 56.2 / 20.5 | | |
| Setup | 11.8 | 31.0 | 57.3 | 99.7 | 4.0% | 1.54 |
| Extraction | 6.9 | 23.3 | 50.0 | 81.6 | 3.3% | 1.78 |
| Criteria | 2.4 | 9.7 | 18.8 | 36.9 | 1.5% | 1.98 |
| Basis insert | 2.3 | 8.8 | 12.6 | 26.4 | 1.1% | 1.76 |
| Selection | 1.0 | 4.2 | 9.0 | 18.4 | 0.7% | 2.11 |
| Other (output, between stages) | 3.7 | 12.4 | 24.4 | 41.1 | 1.6% | 1.74 |
| **Staged call** | 177.9 | 648.7 | 1,349.9 | 2,503.1 | | |

The order is #2749's with one change: the dispatcher's scan is 17% here against 13% on the laptop
(431 ms against 234 at height 4), and it passes the final interreduction. The pair update, at 2.29,
and the interreduction, at 2.54, grow fastest; they are why the ratio to grobx climbs from height 1
to height 4.

## 4. Cost per monomial

Each stage's staged median over the one-worker count of the work it does, at 8 workers (1 and 32
workers in `tables.md` §4). A cost a unit that rises with the height comes from walking more of
the basis or from walking exponent vectors whose width N = 16 + 298h grows with it.

| Unit | h1 | h2 | h3 | h4 |
|---|--:|--:|--:|--:|
| Pair update, ns a candidate visited | 30.6 | 41.8 | 41.6 | 45.7 |
| Symbolic, ns a column | 1,682 | 2,503 | 3,308 | 4,361 |
| Symbolic, ns an enqueued monomial | 76.7 | 115.6 | 153.5 | 202.8 |
| Dispatcher's scan, ns an input term | 297 | 475 | 657 | 827 |
| Construction, ns an initial nonzero | 18.4 | 34.1 | 38.5 | 66.8 |
| Elimination, ns a coefficient product | 6.0 | 8.6 | 11.1 | 13.8 |
| Extraction, ns an inserted term | 37.3 | 60.8 | 86.2 | 104.9 |
| Basis insert, ns an inserted term | 12.3 | 23.0 | 21.7 | 33.9 |
| Interreduction, ns an element added | 6,427 | 16,501 | 32,620 | 53,934 |
| Whole call, ns a column: Zeebra / grobx default (its columns) | 7,107 / 6,638 | 12,647 / 8,793 | 17,405 / 11,361 | 24,108 / 14,912 |

Two-term fits over the four heights (`tables.md` §5c), each stage as a cost a unit linear in h plus
one quadratic in h, with the worst relative residual over 1, 8 and 32 workers:

| Stage | Linear term | Quadratic term | Worst |
|---|---|---|--:|
| Dispatcher's scan | 102–113 ns an input term | 0.59–0.61 ns a term and variable | 4% |
| Extraction | 11–16 ns an inserted term | 0.074–0.076 ns a term and variable | 5% |
| Symbolic | 430–627 ns a column | 1.28–1.30 ns a scan step | 15% |
| Construction | — | 1.10–1.13 ns a column and variable | 23% |
| Pair update | — | 44–46 ns a candidate | 49% |

The dispatcher's scan and extraction are a fixed cost a term plus a walk of the full width; the
fits hold to 5%, and the width is about two thirds of the dispatcher's scan at height 1 already. The pair
update's cost a candidate rises with h (30.6 to 45.7 ns) as well as the count, so it fits neither
form.

## 5. grobx beside it

grobx's report gives per-round clocks (`select`, `symbolic`, `encode`, `reduce`, `backsub`,
`record`, `decode`, `update`) and phase lines, not stage clocks; here they are summed over every
run of the scored default (a signature run, then the hand-over to plain F4 at round 1). Medians in
ms at 8 workers.

| grobx phase | h1 | h2 | h3 | h4 |
|---|--:|--:|--:|--:|
| Solve | 109.2 | 300.2 | 588.7 | 1,036.3 |
| Inputs (parse into its table) | 22.0 | 53.1 | 89.3 | 132.9 |
| Substitution of linear generators (both runs) | 21.6 | 46.2 | 85.0 | 143.1 |
| Echelon of the inputs (both runs) | 38.0 | 96.9 | 166.3 | 242.2 |
| Enter (initial pairs) | 6.7 | 23.1 | 47.7 | 89.5 |
| Plain run's rounds: symbolic | 5.1 | 16.1 | 33.0 | 62.3 |
| Plain run's rounds: update / select | 2.2 / 0.3 | 7.7 / 0.8 | 17.8 / 1.7 | 38.6 / 3.0 |
| Plain run's rounds: encode / reduce + backsub / decode + record | 1.3 / 3.5 / 0.0 | 3.2 / 7.1 / 0.1 | 6.1 / 10.9 / 0.2 | 8.4 / 14.6 / 0.3 |
| Tails (reducing `G_min`'s tails between rounds) | 5.0 | 38.1 | 121.2 | 287.0 |
| Final interreduction | 0.1 | 0.3 | 0.6 | 1.2 |

The gap by stage group, ms on Z0's call (staged clocks scaled to Z0's call in the cell) against
grobx's phases for the same work. grobx's *rest* is substitution, echelon and the signature run's
bookkeeping, which its plain F4 does not do.

| Group (Zeebra stages; grobx phases) | h1 Z / g | h2 Z / g | h3 Z / g | h4 Z / g | Gap at h4 |
|---|--:|--:|--:|--:|--:|
| Pairs (pair update, criteria, selection; update, select, enter) | 34 / 9 | 175 / 32 | 404 / 67 | 787 / 131 | 656 |
| Input side (setup, dispatcher's scan; inputs) | 50 / 22 | 150 / 53 | 317 / 89 | 533 / 133 | 400 |
| Matrix (construction, elimination, extraction; encode, reduce, backsub, decode, record) | 38 / 5 | 119 / 11 | 236 / 17 | 431 / 23 | 408 |
| Symbolic | 42 / 5 | 125 / 16 | 259 / 33 | 455 / 62 | 393 |
| Basis (insert, interreduction; tails, inter) | 9 / 5 | 44 / 38 | 122 / 122 | 267 / 288 | −21 |
| Rest | 4 / 62 | 17 / 150 | 25 / 259 | 44 / 396 | −352 |
| **Call** | 178 / 109 | 630 / 300 | 1,362 / 589 | 2,518 / 1,036 | 1,482 |

- **Four groups carry the gap, in similar parts**, and each is 4–19× grobx's clock for the same
  work at height 4. The basis group is level: grobx's tails cost what Zeebra's final interreduction
  costs.
- **grobx gives back 352 ms at height 4** in substitution, echelon and its signature run, which is
  why its plain F4 is 2.2–2.6× faster than its default on this family (#2749 §1). The scored
  comparand is the default; a later grobx that ran plain F4 here would move every bar about 2×.

## 6. The candidates, projected

### 6.1 How each is projected

Every projection is a saving in ms on Z0's call at a height and worker count, worked from the
staged clocks scaled to Z0's call in the same cell (§3) and the one-worker counters (§2). Two
figures a candidate:

- **Projected**: what the count the build moves says it returns. Where the candidate removes one
  term of a two-term fit (§4) and that fit holds to 10% at every worker count, the projection
  removes that term. Otherwise it holds the stage's cost a unit at its height-1 figure, so it saves
  nothing at height 1 by construction and is the low side there.
- **Ceiling**: every stage the candidate acts on, removed.

| Candidate | Acts on | Projected | Count gate before any timing |
|---|---|---|---|
| #2750 rank 1, pairs over `G_min` (#1936 and #1938 folded in) | pair update (the ceiling adds criteria and selection) | the stage at height 1's cost an update, so it grows linearly as grobx's does; it keeps height 1's 996,166 visits' cost, which the index also cuts | `pair_candidates` from 996,166 h² to about `pair_lcms` (9,230 h) |
| #2750 rank 1, the reducer search over `G_min` | symbolic preprocessing | at height 1's cost a column (the fit, 15%, is not used) | scan steps a query from 733h to about \|G_min\|/2 |
| The dispatcher's scan over the import's sparse form | the dispatcher's scan | the fit's width term removed | — |
| #2750 rank 2, columns on sparse keys | construction, extraction | construction at height 1's cost a nonzero; extraction's width term removed | full-width monomials written a batch |
| #2769, minimization | the final interreduction's minimization | two thirds of the stage (#2749 §4's profile; this route leaves the split unfilled), its n² lead tests falling to n × survivors | `divides` calls |
| #2750 rank 3, fewest terms and tails | construction, elimination (the ceiling adds extraction) | scaled by grobx plain's entries over Zeebra's nonzeros | nonzeros against grobx's entries |
| #1936 alone | pair update | at height 1's cost a candidate | full-width lcms and tests an update |
| #1938 alone | selection | at height 1's cost a reduced pair | queue bytes |

### 6.2 Projections

Speed-up on Z0's call and the share of the gap to grobx it closes, from the projected figure.
Ceilings and the saved milliseconds are in `tables.md` §6.

| Candidate | 8 workers, h1–h4 | Gap closed at 8, h2 / h4 | 32 workers, h1–h4 | Gap closed at 32, h2 / h4 |
|---|---|--:|---|--:|
| #2750 r1, pairs over `G_min` | 1.000, 1.190, 1.264, 1.319 | 31% / 41% | 1.000, 1.194, 1.277, 1.335 | 34% / 45% |
| #2750 r1, reducer search over `G_min` | 1.000, 1.065, 1.104, 1.126 | 12% / 19% | 1.000, 1.072, 1.107, 1.128 | 14% / 20% |
| The dispatcher's scan on sparse input | 1.166, 1.174, 1.192, 1.178 | 28% / 26% | 1.150, 1.174, 1.190, 1.178 | 31% / 27% |
| #2750 r2, columns on sparse keys | 1.023, 1.055, 1.059, 1.076 | 10% / 12% | 1.024, 1.056, 1.060, 1.077 | 11% / 13% |
| #2769, minimization | 1.021, 1.030, 1.044, 1.053 | 6% / 9% | 1.021, 1.032, 1.044, 1.053 | 6% / 9% |
| #2750 r3, fewest terms and tails | 1.055, 1.047, 1.041, 1.042 | 9% / 7% | 1.055, 1.047, 1.042, 1.042 | 9% / 7% |
| #1936 alone | 1.000, 1.068, 1.081, 1.108 | 12% / 17% | 1.000, 1.069, 1.088, 1.114 | 13% / 18% |
| #1938 alone | 1.000, 1.003, 1.004, 1.006 | 1% / 1% | 1.000, 1.003, 1.005, 1.006 | 1% / 1% |

- **#1936 and #1938 are inside rank 1.** #1936 makes each visit cheaper and leaves the 996,166 h²
  visits; rank 1 removes the visits, and its projection already holds the stage at height 1's
  cost an update. #1938's pair records are a selection-stage cost of 18 ms at height 4; the
  memory premise is the harness parse, not the queue (§1).
- **#1939 is covered by ranks 1 and 2.** On this route the closure, the basis terms and the new rows
  already use 32-byte sparse keys (`sparse_symbolic`, `sparse_basis_terms`); what is still full
  width is the pair lcms (rank 1) and the batch columns (rank 2).
- **#1431 projects no saving.** The reduced basis is linear, but #1909 measured grobx's own
  substitution making grobx slower on this family (0.025 s plain against 0.038 s with echelon at
  height 1), and here grobx spends 143 ms at height 4 substituting and 242 ms in echelon while doing
  less matrix work than Zeebra, and is still behind its plain F4. #1421 read conventional F4 at
  1.025× with substitution. Zeebra's work is already at the plain F4's count (§2).
- **#2750 rank 3 changes the rows**, so it needs the full guard read, and it projects the least of
  the five at height 4. It is ranked but left out of the set below.
- **Rank 4 of #2750** (reusing reducer rows between rounds) has no counter on this route and is not
  projected.

### 6.3 Builds ranked, the gate and the tier

Builds in the order of their projected saving at height 4 with 8 workers. *Gate* is plan §3 C's:
1.15× or more on the call at 8 workers at some height from 2 to 4, no height slower.

| Build | Speed-up at 8 workers, h1–h4 | At 32 workers, h1–h4 | Gate |
|---|---|---|---|
| 1. #2750 rank 1, `G_min` for the pair update and the reducer search | 1.000, 1.283, 1.435, 1.547 | 1.000, 1.298, 1.457, 1.574 | clears |
| 2. The dispatcher's scan on the import's sparse form | 1.166, 1.174, 1.192, 1.178 | 1.150, 1.174, 1.190, 1.178 | clears |
| 3. #2750 rank 2, columns on sparse keys | 1.023, 1.055, 1.059, 1.076 | 1.024, 1.056, 1.060, 1.077 | does not clear |
| 4. #2769, minimization | 1.021, 1.030, 1.044, 1.053 | 1.021, 1.032, 1.044, 1.053 | does not clear |

Zeebra ÷ grobx after the first k builds, projected (the stages are disjoint, so savings add):

| | 8w h1 | 8w h2 | 8w h3 | 8w h4 | 32w h1 | 32w h2 | 32w h3 | 32w h4 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Z0 now | 1.63 | 2.10 | 2.31 | 2.43 | 1.47 | 1.92 | 2.14 | 2.29 |
| k = 1 | 1.63 | 1.63 | 1.61 | 1.57 | 1.47 | 1.48 | 1.47 | 1.45 |
| k = 2 | 1.40 | 1.32 | 1.24 | 1.20 | 1.27 | 1.20 | 1.13 | 1.11 |
| k = 3 | 1.36 | 1.21 | 1.11 | 1.03 | 1.24 | 1.09 | 1.01 | 0.95 |
| k = 4 | 1.33 | 1.15 | 1.02 | 0.91 | 1.21 | 1.03 | 0.92 | 0.83 |

- **The 2× line at every height is one build away.** It needs 1.05, 1.16 and 1.22× at heights 2–4
  with 8 workers and 1.07 and 1.14× at heights 3 and 4 with 32; build 1 projects 1.28–1.55× and
  1.30–1.57×. So the ranked set reaches Minimum's AIR clause, and build 1 alone does.
- **Successful is out of reach on these projections.** It needs heights 1 and 2 not behind at 8 or
  32 workers. After all four builds height 1 projects 1.33 and 1.21 and height 2 1.15 and 1.03. At
  height 1 the models save 17–19% of the call (only the dispatcher's scan, extraction's width and
  minimization reach it; the held models save nothing there by construction), and that is where the rest of the gap is: a cost a unit at N = 314,
  in every stage group (§5). The ceilings (`tables.md` §6) say that removing the stages would
  suffice; no count here says a build would.
- **Strong and Exceptional are further out** for the same reason.
- **Build 1 clears the gate.** Build 2 clears it as well, and the plan re-projects it on `main`
  after build 1 (§3 C). A third build (rank 2 or #2769) would not clear it alone.

## 7. What this does not say

- **The projections are models over one session's clocks**, not builds. The held-at-height-1 models
  are the low side at height 1 and may be high at heights 3 and 4 if a build leaves a per-visit
  cost that grows with the width. The two-term fits are used only where they hold to 10%.
- **Minimization's share is #2749's laptop profile.** `F4Statistics` splits the interreduction only
  on the division route; on this route the matrix interreduction leaves `interreduction_minimize`
  and `interreduction_reduce` at zero, so this study's instrument commit could not read it. The
  #2769 row takes two thirds of the stage at every height.
- **Zeebra's engine peak is not separated from the harness's parse** (§1).
- A 32-worker figure here is one session; a ranking at 32 workers needs two (protocol §7.5). The
  1- and 8-worker cells hold three pairs, not the nine a speed claim needs.
- grobx's per-round clocks are its own instrument and do not partition its call; the *rest* row
  is its solve less the named phases.
