# M43 R: the bench-host regret read of the frontier's route rules (#1878, #1895, #1850, #1858)

**Verdict:** adopted in part. `sparse_cubic_linear`: **adopt**, on by default (every cell it reroutes within 1.022 of the fastest forced route, where the default is 1.85–2.08; nothing else moves). `bilinear_conventional`: **reject as fitted**, stays off (52 of 52 Kipnis–Shamir cells within 1.018, but `gen-phosphorylation-7@p31` reads 1.409 at one worker and 1.118 at eight). `sparse_bilinear_conventional`: **defer**, not read. `sparse_cubic` (#1906) stays on: 38 of 40 cells inside the bound, two 9 ms cells at eight workers at 1.23–1.25. Panel within 1.005, 24 of 24 guard rows at or under 1.02, one digest a row on 56 rows.
**Status:** M43 package R, bench-host stage, declared and read 2026-12-13, 2.45 of 3.0 budgeted hours of child wall. The rules and their development reads are in [`m43-r-frontier-routes.md`](m43-r-frontier-routes.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `0fa5007cf85be97679816fabd4faf625e539c6b6` (`main` after the L flip #2059 and the K flip #2061; tag `measured/1878-r`), `--release`, `m34_matrix` SHA-256 `a036fa74…` (built with `research-sigf4`, every regret arm) and `95317df0…` (built as Z0 was, the guard arms). Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. The mode of each job is in the records' §0.
**Records:** [`research/1878-r-adoption/`](../../research/1878-r-adoption/README.md).
**Issue:** #1878, with #1895 (`sparse_cubic`), #1850 (`bilinear_conventional`) and #1858 (`sparse_bilinear_conventional`).

## 1. Declared before the read

### 1.1 The candidate, and why it is not Z0

- **Z0 (`9b61b171`) does not hold the rules.** `sparse_cubic_linear` merged after it (#1999), so the candidate is built: `origin/main` at `0fa5007c`, a `git archive` into empty target directories, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24`, once with `--features research-sigf4` (the forced signature arm needs it; every regret arm is that one binary) and once without (the guard arms, as Z0 was built).
- **The routes are the final ones.** `0fa5007c` holds L's flip (#2059, the small-prime lane on) and K's (#2061, the pair loop's team on), so a forced signature arm here is the signature route package F will run.
- **Every rule is a flag of that binary**: `m34_matrix --sparse-cubic-linear`, `--bilinear-conventional` and `--sparse-bilinear-conventional` set the `SignatureTuning` switches of the same names and nothing else. The dispatcher computes its features on every call whatever the switches say (`signature_route`, `src/grobner/sigf4/dispatch.rs`); a switch is one more branch of the route's `if` chain. So on a row whose route a switch does not change, both arms run the same code.
- **The guard's denominator is the candidate's default, not Z0's binary.** A rule is read as a flag against the same binary without it. What L and K did to the guards against Z0 is in [`m43-l-adoption.md`](m43-l-adoption.md) and [`m43-k-adoption.md`](m43-k-adoption.md).

### 1.2 The route census (nothing is solved)

`m34_matrix --route-only` over every row named below, the seven panel rows and M40's 24 guard rows, at 1, 8, 16 and 32 workers under each switch (`routes.tsv`, 59 rows, none refused). Against the default:

| Switch | Rows it moves | Which |
|---|--:|---|
| `sparse_cubic_linear` | 11, at one worker only | the Poseidon2 rows at KoalaBear, from `SparseCubic` back to the signature engine; both AIR chain rows keep `SparseCubic` at every count |
| `bilinear_conventional` | 14, at every count | the 13 overdetermined Kipnis–Shamir rows and `gen-phosphorylation-7@p31`, from the signature engine to `Bilinear` |
| `sparse_bilinear_conventional` | 11, at every count | Kipnis–Shamir rows only (with both switches set they keep the reason `Bilinear`) |

No switch moves a panel row or a guard row at any count, in route or in team: the six short panel rows and the 24 guard rows take the signature engine, and Poseidon2 at Goldilocks takes `SparseHighDegree`. The square pencil takes the signature engine at 1 and 8 workers and `WorkerCrossover` at 16 and 32 under every switch.

### 1.3 Rows, arms, repetitions

Arms, all the candidate under other flags: `default` (the dispatcher as shipped), `linear` (`--sparse-cubic-linear`), `bilinear` (`--bilinear-conventional`), `rules` (both), `sig` (`--engine sig`, the forced signature route) and `f4` (`--engine f4`, forced conventional F4).

| Job | Rows | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `r-cubic-w1` | the 8 distinct Poseidon2 systems at KoalaBear | 1 | `default`, `linear`, `sig`, `f4` | 3 | 23 min |
| `r-cubic-mw` | the same | 8, 16, 32 | `default`, `linear`, `f4`; `sig` on the four systems with R_P ≤ 2 | 3 | 13 min |
| `r-cubic-sig-mw` | the four R_P = 3 systems | 8, 16, 32 | `sig`, `f4` | 1 | 5 min |
| `r-air` | `poseidon2-air-chain-1` and `-2` at BabyBear | 1, 8, 16, 32 | `default`, `linear`, `f4` | 3 | 10 min |
| `r-air-sig` | the same | 1, 32 | `sig`, under a wall of 20 s and 60 s | 1 | 3 min |
| `r-ks` | 13 Kipnis–Shamir rows | 1, 8, 16, 32 | `bilinear`, `f4` (wall 120 s) | 3 | 10 min |
| `r-ks-slow` | the same | 1, 8, 16, 32 | `bilinear`, `f4`; `default` and `sig` on the six fitted shapes (wall 60 s); `sig` at 1 and 32 on the seven held out (wall 20 s) | 1 | 13 min |
| `r-small` | `gen-phosphorylation-7@p31`, a square Kipnis–Shamir pencil | 1, 8, 16, 32 | `default`, `bilinear`, `sig`, `f4` | 15 | 1 min |
| `r-panel-mw` | the six short panel rows | 8, 16, 32 | `rules`, `sig` | 3 | 36 min |
| `r-poseidon-w32` | `poseidon2-rf2-rp3-s0@goldilocks` | 32 | `rules`, `f4` | 1 | 4 min |
| `r-guards-w1` | M40's 24 guard rows (13 at BabyBear, 11 at 2⁶⁴ − 59) | 1 | `default`, `rules` | 3 | 27 min |
| `r-panel-w1` | the six short panel rows | 1 | `rules`, `sig` | 1 | 25 min |

- **The Poseidon2 rows at KoalaBear.** `sparse_cubic` takes 11 cached rows there. Three `T-PT1` rows are the equations of the `T-GB` row of the same name (`pt-…-rp2-s0`, `pt-…-rp2-s1`, `pt-…-rp3-s0`: one `normalized_input_digest` each), so eight systems are timed: two at R_P = 0, two at R_P = 2 and four at R_P = 3, `pt-poseidon2-rf2-rp3-s3` among them, which M42 held out. All are run as `--task gb`.
- **The clause acts below two workers only.** At 8, 16 and 32 workers `linear` and `default` take one route, and the cells there are the read of `sparse_cubic` itself at the counts #1906 left unread (32) or read unpinned. The forced signature route on the R_P = 3 systems is 3 to 4 times conventional F4 at eight workers in the laptop stage, so it is read once a cell there, beside forced F4.
- **The AIR chain's signature arm is bounded, not timed.** M42 ran it to four hours without a basis. It is asked whether it finishes inside 20 s on height 1 and 60 s on height 2, about ten and four times forced F4's call, at 1 and 32 workers.
- **Kipnis–Shamir rows** come from `tools/minrank_corpus.py catalog` (`minrank-ks-<pencil>`), 13 to 26 variables. `m34_matrix` builds a fixed list of (field, variable count) shapes, so each pencil is chosen to land on one; the fitted shapes of 17 and 19 variables have none and are not read. Six are shapes #1850's rule was fitted on (`m6-n6-k4-r3-s1`, `m6-n6-k5-r3-s1` and `-s2`, `m6-n6-k6-r3-s1`, `m7-n7-k4-r4-s1` at GF(31); `m8-n8-k5-r4-s1` at 2³¹ − 1): not the fitted inputs, since the corpus draws its own pencils, and not held out either. Seven are held out: `m7-n7-k4-r4-s2` at GF(32003), `m7-n7-k6-r4-s1` (18 variables), `m8-n8-k4-r4-s1` (20), `m8-n8-k6-r4-s1` (22), `m9-n9-k4-r5-s1` (24) and `m9-n9-k6-r5-s1` (26) at GF(31), and `m9-n9-k5-r5-s1` (25) at 2³¹ − 1. The shipped route there is the signature engine, 7 to 377 times forced F4 in the laptop stage, so `default` and `sig` are read once a cell under a wall, and on the held-out rows the signature route is only asked whether it finishes inside 20 s.
- **A sizing smoke** ran before this declaration, unpinned at eight workers, no figure kept: one attempt of each command line on four short rows, and forced F4 on the nine larger Kipnis–Shamir rows (all under 10 s), which set the walls above.
- **`gen-phosphorylation-7@p31`** is the one cached row outside its family that `bilinear_conventional` moves (1.44–1.49 in the laptop stage, on a call of 7–10 ms). It is read 15 times a cell.
- **The panel.** No switch moves a panel row (§1.2), so `rules` beside `sig` is the regret of the dispatcher on the routes as they stand after L and K. `bilinear-8x8-s1@babybear` and MinRank d=3 q=9 are not read: 2,856 s and 569 s a cell at 32 workers ([`m43-a-z0.md`](m43-a-z0.md) §1.2). Poseidon2 at Goldilocks, which `sparse_high_degree` routes, is read once at 32 workers beside forced F4.
- **Mode.** Publication mode's start check counts a job's own workers in `load1`, so every job that holds a multi-worker cell is dev mode on the reserved CCDs, labelled *pinned beside other sessions*. The three one-worker jobs are submitted in publication mode and fall back to dev mode if it refuses.

### 1.4 The gate, and how each rule is judged

Plan §6: M42's regret rule (the dispatcher's call within 1.10× of the fastest forced route at that count) on every panel row and every frontier row a rule fires on, at 1, 8, 16 and 32 workers; with it M42's guards (no M40 guard row slower than 1.02×) and unchanged digests.

- **Regret** of a cell (a row at a worker count) is the median of the per-repetition ratios of the dispatcher arm to the fastest forced route, the forced arm with the smaller median in that cell. A forced arm that does not finish inside its bound is not the fastest. Where the two arms share no repetition the ratio is median over median and says so.
- **A rule is adopted** when, with it on: every cell whose route it changes is within 1.10; no cell it leaves alone is slower than 1.02× of the default (the guard rows, timed; the panel rows by the census and by `rules` within 1.10 of `sig`); and every row returns one digest from every arm.
- **No floor for short calls.** A cell is over 1.10 or it is not, whatever its seconds; the seconds are printed beside any cell over. That includes `gen-phosphorylation-7@p31`: it is neither a panel nor a frontier row, but a flip changes its route, so it is judged by the same bound.
- **A cell over 1.10 with and without a switch, on one route, is charged to the rule that sends it there.** At 8, 16 and 32 workers that is `sparse_cubic`, not its clause. `sparse_cubic` is the default by the owner's decision (#1906) and is not a flip candidate here: the read reports the cells on which it meets the bound and the cells on which it does not, for the owner.
- **`sparse_bilinear_conventional` is not read and is deferred.** The laptop stage put it within 1.10 on 7 of 12 cells at one worker, with a threshold that separates neither the row it misses nor the row it loses on, and nothing in the rule has changed since. Its family has no catalog row (#1858's instrument is a research example with its own build), and the rows the stage asked for, over a second in the undecided band, have yet to be written. Its arm is in the census.
- Three pairs a cell is a read against the gate's bound and no speed claim. A failed gate is a reject; insufficient evidence at the cap is a defer.

### 1.5 Budget and what gives way first

3 bench-session hours of child wall, hard, in jobs with an aggregate cap each. The estimates sum to 2.8 hours, so the jobs run in this order and the last is entered only if its estimate and ten minutes remain: `r-cubic-w1`, `r-cubic-mw`, `r-cubic-sig-mw`, `r-air`, `r-air-sig`, `r-ks`, `r-small`, `r-ks-slow`, `r-panel-mw`, `r-poseidon-w32`, `r-guards-w1`, `r-panel-w1`.

What gives way, first to last: the panel's one-worker cells (`r-panel-w1`; no switch changes a panel route, and M42 read them with one pair); the guards fall back to five pairs on a sample of three (`eco-14@babybear`, `katsura-13@w59`, `noon-10@w59`; job `r-guards-sample`); the panel's 16-worker cells. A cell a cap cuts is recorded as not read. At the cap the read stops.

## 2. The read

Twelve jobs, 1661 attempts, 1647 complete (the 14 that are not are the bounded forced-signature arms, stopped at their wall), one flagged, **2.45 hours of child wall** against the 3.0 declared. The reservation of CCDs 1–4 was released when the last job ended. Full tables: [`research/1878-r-adoption/tables.md`](../../research/1878-r-adoption/tables.md).

- **`r-cubic-w1` ran in publication mode** (it waited once, about six minutes, for another session's compilers); `r-guards-w1` and `r-guard-reread` too. Every other job is dev mode, *pinned beside other sessions*: load on the other CPUs was 0–2 but for `r-cubic-mw`, where it reached 64.
- Every ratio below is the median of the per-repetition ratios inside a job, three pairs a cell unless it says otherwise, with the paired bootstrap's 95% interval in `tables.md`. None is a speed claim.

### 2.1 `sparse_cubic` and its linear clause: Poseidon2 at KoalaBear

Regret against the fastest forced route, `default` then `linear`. The fastest forced route is the signature engine at one worker and conventional F4 from eight, except on the two R_P = 0 systems, where the signature engine still wins at eight.

| System | 1 worker | 8 | 16 | 32 | Forced, 1 worker (s): sig, F4 | Forced, 32 workers (s): sig, F4 |
|---|---|---|---|---|---|---|
| `poseidon2-rf2-rp0-s0` | 2.072, **1.006** | 1.230, 1.237 | 1.004, 1.012 | 1.054, 1.001 | 0.0067, 0.0139 | 0.0195, 0.0115 |
| `pt-poseidon2-rf2-rp0-s3` | 2.078, **1.008** | 1.249, 1.236 | 1.006, 1.006 | 0.994, 0.961 | 0.0067, 0.0140 | 0.0196, 0.0122 |
| `poseidon2-rf2-rp2-s0` | 1.936, **1.004** | 0.997, 1.000 | 0.995, 1.006 | 1.004, 1.012 | 0.860, 1.66 | 0.954, 0.313 |
| `poseidon2-rf2-rp2-s1` | 1.944, **1.022** | 0.999, 1.000 | 0.999, 0.999 | 0.989, 0.987 | 0.857, 1.67 | 0.949, 0.314 |
| `poseidon2-rf2-rp3-s0` | 1.853, **1.002** | 0.994, 0.999 | 1.006, 0.998 | 0.995, 0.998 | 17.82, 33.14 | 19.26, 2.78 |
| `poseidon2-rf2-rp3-s1` | 1.864, **1.001** | 1.000, 1.004 | 0.998, 0.997 | 0.999, 0.992 | 17.76, 33.15 | 19.23, 2.78 |
| `pt-poseidon2-rf2-rp3-s2` | 1.858, **1.001** | 0.997, 1.002 | 0.997, 1.004 | 1.008, 1.021 | 17.83, 33.14 | 19.28, 2.76 |
| `pt-poseidon2-rf2-rp3-s3` (held out at M42) | 1.865, **1.005** | 1.001, 1.002 | 1.003, 0.993 | 0.995, 0.995 | 17.74, 33.35 | 19.31, 2.78 |

- **At one worker the default is 1.85–2.08 of the signature engine on all eight systems, and the clause is 1.001–1.022.** That is the laptop stage's reading (1.81–2.11 and 0.99–1.06), pinned, on twice the systems.
- **From eight workers the clause changes nothing**, as the census says: `linear ÷ default` is 0.95–1.02 on all 24 cells (median of the 32 cells the clause leaves alone, §2.2's among them: 1.002; largest 1.016), one route.
- **`sparse_cubic` at 32 workers, which #1906 left unread, holds**: conventional F4 takes the R_P = 3 basis in 2.8 s where the signature engine takes 19.3 s, and the dispatcher is within 1.054 of forced F4 on every system at 16 and 32.
- **Two cells are over 1.10 with and without the clause**: the R_P = 0 systems at eight workers, 1.23–1.25, where the signature engine takes 9 ms and conventional F4 11 ms. By §1.4 they are `sparse_cubic`'s. The gap is 2 ms.
- The forced signature route on the R_P = 3 systems at 8, 16 and 32 workers is one attempt a cell (17.2–19.6 s, three to seven times forced F4), which is all the cell needs.

### 2.2 `sparse_cubic` and its linear clause: the AIR chain

| Row | Arm | 1 worker | 8 | 16 | 32 | Forced F4 (s), 1 and 32 | Forced signature route |
|---|---|---|---|---|---|---|---|
| `poseidon2-air-chain-1@babybear` | `default` | 1.020 | 1.016 | 1.023 | 1.017 | 1.77, 1.77 | not inside 20 s at 1 or at 32 |
| | `linear` | 1.020 | 1.019 | 1.024 | 1.022 | | |
| `poseidon2-air-chain-2@babybear` | `default` | 1.014 | 1.012 | 1.014 | 1.014 | 8.91, 8.80 | not inside 60 s at 1 or at 32 |
| | `linear` | 1.019 | 1.016 | 1.014 | 1.012 | | |

- **Both rows keep `SparseCubic` under the clause at every count** and read 1.012–1.024 of forced F4. The clause costs nothing there: `linear ÷ default` is 0.997–1.005.
- **The dispatcher is a steady 1–2% over forced F4 on both rows** (35 ms on height 1, 100–140 ms on height 2), at every count and under both arms. It is the dispatcher's own cost on inputs of 314 and 612 generators, and it is inside the bound.
- Forced F4 does not move with the worker count on either row (1.77 s and 8.8–8.9 s from 1 to 32 workers).

### 2.3 `bilinear_conventional`: Kipnis–Shamir, and the row outside the family

Regret of `bilinear` against forced F4, which is the fastest forced route on all 13 rows at every count:

| Row | Variables | 1 worker | 8 | 16 | 32 | `bilinear` call (s), 1 and 32 | Shipped dispatcher ÷ forced F4, 1 and 32 (one pair) |
|---|--:|---|---|---|---|---|---|
| `m6-n6-k4-r3-s1@gf31` | 13 | 1.003 | 1.003 | 0.999 | 1.002 | 0.0078, 0.0080 | 6.7, 9.3 |
| `m6-n6-k5-r3-s1@gf31` | 14 | 1.006 | 0.996 | 0.981 | 1.005 | 0.0219, 0.0215 | 10.7, 10.4 |
| `m6-n6-k5-r3-s2@gf31` | 14 | 1.004 | 1.002 | 0.989 | 0.999 | 0.0219, 0.0222 | 9.7, 8.8 |
| `m6-n6-k6-r3-s1@gf31` | 15 | 0.983 | 0.994 | 0.997 | 1.005 | 0.0912, 0.0725 | 15.5, 9.7 |
| `m7-n7-k4-r4-s1@gf31` | 16 | 1.005 | 0.993 | 0.989 | 1.018 | 0.0631, 0.0402 | 10.1, 10.2 |
| `m8-n8-k5-r4-s1@m31` | 21 | 1.006 | 1.002 | 0.998 | 1.007 | 0.197, 0.152 | 174.6, 78.6 |
| `m7-n7-k4-r4-s2@gf32003` (held out) | 16 | 0.990 | 1.000 | 0.987 | 0.997 | 0.0652, 0.0391 | signature route 10.3, 10.8 |
| `m7-n7-k6-r4-s1@gf31` (held out) | 18 | 1.000 | 1.003 | 0.996 | 1.000 | 12.02, 1.72 | signature route not inside 20 s |
| `m8-n8-k4-r4-s1@gf31` (held out) | 20 | 0.984 | 0.989 | 0.998 | 0.992 | 0.112, 0.0603 | signature route 10.1, 9.2 |
| `m8-n8-k6-r4-s1@gf31` (held out) | 22 | 0.994 | 0.996 | 1.000 | 0.995 | 1.33, 0.689 | signature route not inside 20 s |
| `m9-n9-k4-r5-s1@gf31` (held out) | 24 | 1.004 | 0.992 | 0.981 | 0.984 | 0.253, 0.165 | signature route 67.7, 29.6 |
| `m9-n9-k5-r5-s1@m31` (held out) | 25 | 1.000 | 1.001 | 0.995 | 1.002 | 2.56, 1.59 | signature route not inside 20 s |
| `m9-n9-k6-r5-s1@gf31` (held out) | 26 | 1.003 | 0.997 | 0.999 | 0.993 | 24.70, 6.39 | signature route not inside 20 s |

- **On the family the rule is within 1.018 on 52 of 52 cells**, the seven held-out rows among them, where the shipped dispatcher is 7 to 175 times forced F4 on the six fitted shapes and the forced signature route is 9 to 68 times it, or outside 20 s, on the seven held out. Three pairs a cell on the rule; one on the shipped route.
- **`gen-phosphorylation-7@p31` fails the bound with the rule at one and eight workers.** 15 pairs a cell:

| Arm | 1 worker | 8 | 16 | 32 |
|---|---|---|---|---|
| forced signature route (s) | 0.0057 | 0.0081 | 0.0106 | 0.0155 |
| forced F4 (s) | 0.0084 | 0.0090 | 0.0102 | 0.0090 |
| `default`, regret | 1.008 | 1.002 | 1.045 | **1.711** |
| `bilinear`, regret | **1.409** | **1.118** | 1.000 | 1.011 |
| `bilinear ÷ default` | 1.397 [1.392, 1.404] | 1.115 [1.108, 1.151] | 0.953 | 0.587 |

  The rule costs it 2.4 ms at one worker and 1.0 ms at eight, and gives back 6.4 ms at 32, where the shipped route is the one outside the bound. The row is square, 24 generators in 24 variables; every Kipnis–Shamir row the rule was fitted for has more generators than variables.
- **The square pencil** (`minrank-ks-m5-n5-k4-r3-s1@gf31`) keeps its route under the rule at every count and reads 1.026, 1.263, 0.998 and 0.988; the shipped dispatcher reads 1.000, 1.252, 1.010 and 0.985. The eight-worker cell is the signature engine at 23 ms against conventional F4 at 18 ms, with and without the rule: the default's, not the rule's.

### 2.4 The panel

`rules` (both candidate switches) against the forced signature route, which is the route the dispatcher takes on these six rows with and without the switches (§1.2). Poseidon2 at Goldilocks is against forced F4.

| Row | 8 workers | 16 | 32 | `rules` call (s): 8, 16, 32 | Pairs |
|---|---|---|---|---|---|
| `mq-dense-20-s20@m31` | 1.004 | 1.001 | 1.005 | 19.99, 11.55, 7.89 | 3 |
| `mq-dense-20-s20@gf31` | 1.003 | 1.001 | 0.998 | 12.57, 7.82, 5.35 | 3 |
| `mq-full-14-s0@babybear` | 0.999 | 0.977 | 0.993 | 45.99, 26.22, 18.22 | 3 at 8; 2 at 16 and 32 |
| `mq-full-13-s0@goldilocks` | 1.000 | 0.999 | 0.990 | 17.87, 9.46, 5.74 | 2 |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 0.990 | 0.986 | 0.973 | 18.18, 11.90, 9.32 | 2 |
| `bilinear-4x12-s1@babybear` | 0.995 | 0.995 | 0.999 | 29.59, 23.56, 21.72 | 2 |
| `poseidon2-rf2-rp3-s0@goldilocks` | – | – | 0.998 | 111.4 at 32 (`SparseHighDegree`) | 1 |

- **The largest is 1.005.** Every row keeps the route the census gave it.
- **The job's cap cut the third repetition** after 85 of 108 attempts: a process on `mq-full-14` and MinRank spends 20–40 s outside the timed call (reading the record, writing and hashing the basis), which the estimate of §1.3 did not hold. By §1.5 the cells cut are not read, so four rows have two pairs at some counts.
- **The one-worker cells were not read** (`r-panel-w1`). When its turn came 33 minutes of the budget were left and §1.5 asks for its estimate and ten more, 35. It is the first thing §1.5 gives up. No switch changes a panel route at one worker (§1.2), and at one worker the two candidate switches are read on the guard rows (§2.5).

### 2.5 The guards, memory and digests

M40's 24 guard rows at one worker, `rules ÷ default`, the candidate built as Z0 was, three pairs a cell, publication mode:

| Field | Rows | Median of the rows' medians | Largest | Rows over 1.02 |
|---|--:|--:|---|--:|
| BabyBear | 13 | 1.003 | 1.026 on the first pass (`gen-chandrasekhar-h-13`, 10.8 s; pairs 1.002–1.031); 1.009 after the re-read (`noon-9`) | 1 on the first pass, 0 after the re-read |
| 2⁶⁴ − 59 | 11 | 0.999 | 1.009 (`noon-10`) | 0 |

- **The one row over 1.02 was read again with twelve pairs** (`r-guard-reread`, a job added after the first pass, as M42's guard read did): median **0.997**, pairs 0.966–1.005. Pooled with the first three, 0.998 [0.995, 1.004] over 15. The next largest rows are 1.009 (`noon-10@w59`, `noon-9@babybear`). No guard row is slower than 1.02×.
- Both arms take one route on every guard row, and the switches add no work to it (§1.1), so this is one program timed twice; the spread is the row's.
- **Guards at eight workers were not read**, and not declared.
- **Digests.** 56 rows completed an attempt, and each returned one basis digest from every arm at every count: the eight Poseidon2 systems, both AIR chain rows, the 14 Kipnis–Shamir rows, `gen-phosphorylation-7@p31`, the seven panel rows and the 24 guard rows.
- **Peak memory** (the attempt cgroup's), `rules ÷ default` on the guard rows: 0.985–1.008. The memory gate of plan §6 is over the workstation rows at their fastest count, where no switch changes a route.
- **Outside that gate, and reported for the owner:** at one worker the clause puts the Poseidon2 rows at KoalaBear back on the signature engine, whose peak there is 1.06 GiB against conventional F4's 0.48 GiB on the R_P = 3 systems (2.2×) and 1.56× on R_P = 2. It is the route's memory, the one those rows had before #1906.

## 3. Verdict

| Rule | Verdict | Deciding figure |
|---|---|---|
| `sparse_cubic_linear` | **adopt**: on by default | Every cell whose route it changes is within 1.022 of the fastest forced route (8 systems at one worker), where the default is 1.85–2.08. The 32 cells it leaves alone read 0.95–1.02 of the default. Both AIR chain rows keep conventional F4 at 1.012–1.024 |
| `sparse_cubic` | stays on (#1906); meets the bound on 38 of 40 cells with the clause | Over: the two R_P = 0 systems at eight workers, 1.23–1.25, on a 9 ms call (2 ms). At 16 and 32 workers, unread before, it is within 1.054 on all ten rows |
| `bilinear_conventional` | **reject as fitted**: stays off | The family passes, 52 of 52 Kipnis–Shamir cells within 1.018, seven rows held out. `gen-phosphorylation-7@p31`, which the rule also moves, reads 1.409 at one worker and 1.118 at eight (15 pairs each; 2.4 ms and 1.0 ms). §1.4 declared no floor for short calls |
| `sparse_bilinear_conventional` | **defer**: stays off | Not read (§1.4) |

- **Regret by worker count, worst cell.** `sparse_cubic_linear` on the cells it moves or guards: 1.022 at one worker (`poseidon2-rf2-rp2-s1`), 1.024 at 16 (AIR chain 1), 1.022 at 32 (AIR chain 1); at eight workers the worst cell it could be charged with is 1.019 (AIR chain 1), and the two R_P = 0 cells at 1.237 are `sparse_cubic`'s. `bilinear_conventional` on the cells it moves: 1.409, 1.118, 1.000 and 1.018 at 1, 8, 16 and 32 workers, the first two on the phosphorylation row; on Kipnis–Shamir alone 1.006, 1.003, 1.000 and 1.018.
- **Panel:** the dispatcher with both switches within 1.005 of the forced route on seven rows at 8, 16 and 32 workers; one worker not read. **Guards:** 24 of 24 rows at or under 1.02 at one worker.
- **`sparse_cubic_linear`'s flip is one line**, `sparse_cubic_linear: true` in `SignatureTuning::default()`, in its own pull request.
- **What would let `bilinear_conventional` in** is a clause that leaves the phosphorylation row to the signature engine below 16 workers, or the owner's word that a 2 ms loss on one generated row is inside the rule's intent. The row is square (24 generators, 24 variables) and every Kipnis–Shamir row read has more generators than variables, so "more generators than variables" separates the two; that is a fit to one row and wants a census of its own before it is read. #1850 stays open for it.

## 4. Limits of this read

- Three pairs a cell (15 on the two short rows, one on the bounded and slow arms, two on four panel rows). Bounds against a gate, not speed claims.
- Dev mode, pinned beside other sessions, for every job with a multi-worker cell; publication mode for `r-cubic-w1`, `r-guards-w1` and `r-guard-reread`. One attempt was flagged (`linear` on `pt-poseidon2-rf2-rp3-s2` at one worker; that cell has two pairs).
- **Not read:** the panel at one worker; the guards at eight workers; `bilinear-8x8-s1@babybear` and MinRank d=3 q=9; AIR chain heights 3 and 4; `sparse_bilinear_conventional`'s family; the equality corpus, which the flip's pull request runs on the flipped tree.
- **The Kipnis–Shamir rows are 13 to 26 variables.** The fitted shapes of 17 and 19 variables are not built by `m34_matrix` and were not read. The shipped route's figure there is one pair, and on five held-out rows only a bound.
- **The square pencil reads 1.024 [1.018, 1.027] of the default with `--bilinear-conventional` at one worker**, 15 pairs, on a 22 ms call it does not reroute (0.5 ms). Arms rotate in a fixed cyclic order, so the arm always runs after `default`; the read cannot tell an order effect from a cost, and the code has none to offer (§1.1). At 8, 16 and 32 workers the same cell reads 1.009, 0.988 and 1.003.
- **The forced signature arm on the AIR chain** was stopped at its wall (20 s, 60 s) at 1 and 32 workers and not read at 8 and 16; M42 read it to four hours at 16.
- The candidate reads the clause as a flag. The flipped tree is not timed here.
- `r-guard-reread` and the `--wall-s` override in `plan.py` were added after the declaration; the override was not used.
