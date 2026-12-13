# M43 R: the bench-host regret read of the frontier's route rules (#1878, #1895, #1850, #1858)

**Verdict:** pending: declared, not yet read. One verdict a rule: `sparse_cubic_linear`, `bilinear_conventional`, `sparse_bilinear_conventional`, and what the read says of `sparse_cubic`, which is already the default (#1906).
**Status:** M43 package R, bench-host stage, declared 2026-12-13. The rules and their development reads are in [`m43-r-frontier-routes.md`](m43-r-frontier-routes.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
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
