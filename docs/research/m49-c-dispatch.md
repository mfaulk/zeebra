# M49 C: the dispatcher's feature scan read once, on the team, against Z0 and the guards (#2755)

**Verdict:** adopted. After #2754's `G_min` and #2769's minimization, the adaptive dispatcher's feature scan is a quarter of the Poseidon2 AIR chain's call at height 4 (424 ms of 1,712 at 8 workers), the largest stage but symbolic preprocessing. The count's model, re-run on `main`, projects 1.00, 1.12, 1.18 and 1.19× at heights 1–4 with 8 workers, which clears plan §3 C's gate. The build reads each generator once, where the scan read each monomial twice, and above 2^22 exponents it reads the generators on the caller's team. Against Z0 the chain's basis is 1.55, 1.66, 1.84 and 1.85× faster at heights 1–4 with 8 workers (`cand` ÷ Z0 0.646, 0.603, 0.543, 0.541, five pairs a cell), 1.58–1.97× with 32 and 1.27–1.59× with one. On top of `main` that is 1.28, 1.28, 1.31 and 1.25× at 8 workers (the staged read), more than the projection at every height. One basis digest holds at every height and on every guard row. The guard screen passes all 72 cells, with geometric means 0.970, 0.983 and 0.995 at 1, 8 and 32 workers against the limit of 1.01. No cell went to a layout read.
**Status:** M49 package C, #2755, 2027-01-02.
**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`, `research/2752-baseline/build-z0.json`, `m34_matrix` `59cf4c56…e2f4`); `main` `b6d67ae429d924c11517a38685a28e539b54be9b` (`research/2755-dispatch/build-main.json`, `l0` `575f7f10…f366`); `cand` `484ba8196d0f5de11e1152d3ee02403a3d78ea8b` (tag `measured/2755-dispatch`, this PR's code change on that `main` before its rebase onto #2768, which touches only the signature engine's ranked pass, `research/2755-dispatch/build-cand.json`, `l0` `66e7c2b8…a5b0`). All are `--release --locked` builds from a `git archive` of the commit into an empty target directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, built by `tools/guard_protocol.py build`. Bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), `tools/bench-job` through the unattended drain on CPUs 8–39, 2027-01-02.
**Issue:** #2755; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 C; the count [`m49-c-air-count.md`](m49-c-air-count.md) (#2753); the first build [`m49-c-gmin.md`](m49-c-gmin.md) (#2754); baseline [`m49-a-baseline.md`](m49-a-baseline.md). Records, manifests and tables: [`research/2755-dispatch/`](../../research/2755-dispatch/README.md).

## 1. The re-projection on `main`

The count ranked three hypotheses after #2750's rank 1: (2) the dispatcher's scan, 1.17–1.19× at 8 workers; (3) #2750's rank 2, sparse columns, 1.02–1.08×; (4) #2769, minimization, 1.02–1.05×. Rank 1 merged as #2754 and #2769 as PR #2784, so the count's models were re-run on `main` at `b6d67ae4`: job `7d799c10792a`, `main` plain and with `--stages` at heights 1–4 at 8 and 32 workers, three repetitions, 48 attempts, none flagged. `reproject.py` loads the count's `tables.py` unchanged and scales the stages to `main`'s call, not Z0's (`reproject.md`).

| Stage at 8 workers, ms | h1 `main` / count | h2 | h3 | h4 | Share of `main` at h4 |
|---|--:|--:|--:|--:|--:|
| Symbolic preprocessing | 38.9 / 42.1 | 126.1 / 124.6 | 254.5 / 259.0 | 448.7 / 455.5 | 26.2% |
| Dispatcher's scan | 38.1 / 38.6 | 125.7 / 120.1 | 267.2 / 259.1 | 424.1 / 433.2 | 24.8% |
| Elimination | 20.1 / 21.2 | 58.5 / 59.7 | 115.9 / 120.1 | 193.6 / 199.1 | 11.3% |
| Pair update | 10.2 / 30.4 | 37.3 / 161.5 | 85.3 / 375.7 | 156.2 / 730.9 | 9.1% |
| Matrix construction | 9.8 / 10.1 | 38.0 / 36.7 | 66.0 / 65.0 | 149.8 / 150.1 | 8.7% |
| Interreduction | 2.4 / 7.1 | 8.8 / 35.4 | 21.2 / 109.4 | 39.5 / 240.6 | 2.3% |
| **Call** | 146.8 / 177.8 | 480.8 / 629.6 | 981.9 / 1,362.5 | 1,712.2 / 2,517.9 | |

- **What moved.** `G_min` cut the pair update to a fifth and #2769 cut the interreduction to a sixth. The dispatcher's scan did not move; it is the same code, and now a quarter of the call.
- **#2769 changed what the count assumed.** The count took minimization as two thirds of a 240 ms interreduction at height 4. The whole stage is now 40 ms, so the reserve's minimization row projects 1.01×.
- **The re-projection, speed-up on `main`'s call at 8 workers, heights 1–4:** the dispatcher's scan 1.000, 1.115, 1.184, 1.189 (gate: clears); #2750 rank 2 1.029, 1.080, 1.085, 1.119 (does not clear); #2750 rank 3 1.02 (does not clear). At 32 workers the scan projects 1.000, 1.110, 1.191, 1.196.
- **Which model.** The count removed the width term of a two-term fit for the scan, a fixed cost a term plus 0.6 ns a term and variable. On `main` that fit misses by 14%, over the count's 10% bar, so `tables.py` falls back to its low side: the scan held at height 1's cost a term, which saves nothing at height 1 by construction. The fit itself (0.55 ns a term and variable) would project 1.18, 1.22, 1.25 and 1.25×.

## 2. The change

`scan_features` in `src/grobner/sigf4/dispatch.rs` read each input monomial twice: once for the generator's degree (`MultivariatePolynomial::degree`, a full-width sum over every term), then once over its nonzero exponents, and the top-degree terms a third time from cache. On the AIR chain a monomial is `N` = 16 + 298h `u32` exponents, 4.8 KB at height 4, and the 520,879 input terms are 2.5 GB, so each read is a pass over memory.

- **One read a generator** (`GeneratorScan::of`). One pass over each monomial's nonzero exponents gives its total degree, its variables, a pure power and a product of two variables. Each term's variables are kept, so the top form and the pure powers of the generator's degree are read from them once the degree is known.
- **A team** (`scan_features_on`). Above `SCAN_TEAM_MIN_EXPONENTS` = 2^22 exponents (terms × `N`, about half a millisecond of scan) the generators are read on a team of the caller's worker cap, one generator a claim. The merge runs in generator order. It takes each generator's variables, pure powers and products, so the two-colouring sees the same products in the same order.
- **Tests.** `test_the_team_scan_matches_the_three_walk_reference` forces the team below its threshold and compares it with #2642's three-walk reference on the dispatch corpus at 2, 3, 8 and 32 workers, including rows with a constant term. `test_the_scan_stays_serial_under_its_threshold` pins the threshold. Written red before the change.

This is not the count's *sparse form*. The engine's entry point takes dense polynomials, and the importer's sparse form does not reach it. The change removes the extra read and spreads the one that is left; the width term remains, divided among the team.

## 3. The A/B against Z0

Development mode, job `2a1e5dc23918`: a paired ratio of the engine's `call_ns` with its bootstrap interval, the arms rotated within each repetition, five pairs a cell, 120 attempts, none flagged (the drain's SMT fix, #2781, held).

| Height | Workers | Pairs | Z0 (s) | `cand` (s) | `cand` ÷ Z0 [95%] | Speed-up | `cand` ÷ grobx (derived) |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 5 | 0.220 | 0.174 | 0.789 [0.772, 0.795] | 1.27× | 1.63 |
| 1 | 8 | 5 | 0.177 | 0.114 | 0.646 [0.638, 0.650] | 1.55× | 1.05 |
| 1 | 32 | 5 | 0.177 | 0.111 | 0.632 [0.619, 0.643] | 1.58× | 0.92 |
| 2 | 1 | 5 | 0.710 | 0.519 | 0.731 [0.728, 0.733] | 1.37× | 1.68 |
| 2 | 8 | 5 | 0.626 | 0.377 | 0.603 [0.600, 0.606] | 1.66× | 1.26 |
| 2 | 32 | 5 | 0.620 | 0.358 | 0.576 [0.570, 0.589] | 1.74× | 1.10 |
| 3 | 1 | 5 | 1.540 | 1.015 | 0.659 [0.654, 0.663] | 1.52× | 1.57 |
| 3 | 8 | 5 | 1.387 | 0.754 | 0.543 [0.532, 0.545] | 1.84× | 1.28 |
| 3 | 32 | 5 | 1.364 | 0.708 | 0.519 [0.514, 0.523] | 1.93× | 1.12 |
| 4 | 1 | 5 | 2.776 | 1.747 | 0.629 [0.618, 0.637] | 1.59× | 1.47 |
| 4 | 8 | 5 | 2.509 | 1.355 | 0.541 [0.536, 0.543] | 1.85× | 1.31 |
| 4 | 32 | 5 | 2.474 | 1.260 | 0.507 [0.506, 0.519] | 1.97× | 1.17 |

- **Answers:** one basis digest across both arms and every attempt at each height: `4e12d9b7…`, `fb8d35ab…`, `3c98edf3…` and `c6e78a0f…`, the count's digests.
- **Against grobx:** derived, not read in one session: `cand`'s median over grobx's in the count's job (109.2, 300.2, 588.7 and 1,036.3 ms at 8 workers; 106.3, 310.0, 644.8 and 1,190.4 at one; 120.5, 325.9, 630.2 and 1,081.0 at 32). Every height is inside the 2× line at every worker count. Height 1 at 32 workers would be ahead of grobx, on figures from two sessions.
- **Peak:** the process's peak RSS is the same within 0.1% on both arms (2.39, 8.27, 15.76 and 30.35 GB at heights 1–4 with 8 workers). As the count found (§1 there), the harness's catalog parse sets that peak before the call; this read cannot separate the engine's own. The scan's new buffers are each generator's variable list and products, a few bytes a term.

## 4. Where the time went: the staged read

Job `88279ad2495b`: `main` and `cand` both with `--stages`, two repetitions, 48 attempts, none flagged (`staged.md`). These are attribution figures, not timings; the staged call is within 3% of the plain one on `main` (§1).

| Height | Workers | `main` scan (ms) | `cand` scan (ms) | Scan saved | `cand` ÷ `main`, staged call [95%] | Projected on `main` |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 38.0 | 27.5 | 10.5 | 0.928 [0.928, 0.928] | |
| 1 | 8 | 38.4 | 6.5 | 31.9 | 0.779 [0.775, 0.783] | 1.000 |
| 1 | 32 | 38.4 | 5.1 | 33.3 | 0.781 [0.778, 0.783] | 1.000 |
| 2 | 1 | 122.6 | 77.4 | 45.1 | 0.921 [0.915, 0.927] | |
| 2 | 8 | 126.2 | 20.0 | 106.2 | 0.784 [0.776, 0.791] | 0.897 |
| 2 | 32 | 122.4 | 9.2 | 113.2 | 0.761 [0.759, 0.762] | 0.901 |
| 3 | 1 | 273.1 | 148.2 | 124.9 | 0.879 [0.869, 0.889] | |
| 3 | 8 | 275.1 | 42.0 | 233.1 | 0.762 [0.760, 0.765] | 0.845 |
| 3 | 32 | 275.1 | 16.6 | 258.5 | 0.725 [0.720, 0.731] | 0.840 |
| 4 | 1 | 417.4 | 230.5 | 186.9 | 0.899 [0.898, 0.901] | |
| 4 | 8 | 418.0 | 71.5 | 346.6 | 0.799 [0.794, 0.804] | 0.841 |
| 4 | 32 | 418.7 | 25.6 | 393.1 | 0.758 [0.757, 0.758] | 0.836 |

- **The single read** about halves the scan on one worker at heights 3 and 4 (273 to 148 ms, 417 to 231). At height 1 it saves a quarter, because the fixed cost a term is a larger share there.
- **The team** takes the rest: the scan at 8 workers is 17% of `main`'s at height 4, and at 32 workers 6%. Eight members on one CCD read the 2.5 GB at about 35 GB/s, against about 11 GB/s for one.
- **Every other stage is unchanged** within the staged read's noise (0.91–1.06 of `main` at 8 workers, `staged.md`).
- **Against the projection.** The held model saves nothing at height 1, by construction, and the build saves 22% of the call there. The fit's model (1.18–1.25×, §1) is close to the build at heights 2–4 with 8 workers. The gain comes from the team and not from dropping the width term, so it is smaller at one worker.

## 5. The guards

The guard screen is `tools/guard_protocol.py manifest screen`: Z0 against `cand`, default links, M40's 24 rows at 1, 8 and 32 workers, three pairs a cell, in publication mode (job `27a0d3f7cf4f`, 432 attempts, 8 flagged). Six 32-worker cells were short of three clean pairs. They were re-read two pairs each (`screen-reread`, `80371c68e013`, 24 attempts, none flagged), committed before it ran. The gate then reads all 72 cells against Z0's floor (`research/2752-baseline/floor.json`; `tables.md` §B):

| Workers | Cells | Pass | Short | Geometric mean of `cand` ÷ Z0 | Limit |
|--:|--:|--:|--:|--:|--:|
| 1 | 24 | 24 | 0 | 0.9701 | 1.01 |
| 8 | 24 | 24 | 0 | 0.9829 | 1.01 |
| 32 | 24 | 24 | 0 | 0.9948 | 1.01 |

- **The re-read cells at 32 workers:** `babybear/eco-13` 0.995 [0.972, 1.005] (3 pairs), `babybear/eco-14` 0.999 [0.995, 1.006] (4), `babybear/gen-chandrasekhar-h-11` 1.007 [0.972, 1.056] (4), `w59/eco-12` 0.995 [0.992, 1.015] (4), `w59/gen-chandrasekhar-h-11` 1.002 [0.997, 1.030] (4) and `w59/katsura-12` 0.985 [0.978, 1.000] (3).
- **Answers:** every guard row returned one basis digest across both arms and all complete attempts.
- **Why one worker gains.** The guard rows are narrow and under the team's threshold, so only the single read applies. Noon-9 and noon-10 read 0.97 at one worker, where the scan is a larger share of a short call. No cell went to a layout read.

## 6. Limits

- The A/B ran in development mode, one layout (`l0`), five pairs a cell as the issue body asks. The guard screen ran in publication mode.
- `main` ÷ Z0 and `cand` ÷ `main` come from different jobs. The A/B against Z0 is the timing; the staged read attributes it.
- The projection's fit for the scan misses by 14% on `main`, so the count's rule used its low side. The build beat both models, because neither priced a team.
- At one worker the team does not apply, and the chain gains 1.08–1.14× over `main` from the single read alone.
- Package C's P620 time: this build used 1.63 h of attempts: about 0.20 h for the re-projection, 0.52 h for the A/B, 0.21 h for the staged read, and 0.71 h for the guard screen and its re-read. Package C stands at 3.43 h of its 9 h (`tools/bench-job hours C=2753,2754,2755`). Builds are counted beside that budget, not in it.
