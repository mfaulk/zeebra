# M46 R: rules for the opt-in switches, and the read that adopts them (#2459, #2325, #2326, #997, #2374)

**Verdict:** adopted — eight options become defaults, five of them behind a rule on the input: the coprime stop on overdetermined signature input, the interreduction lane on a matrix at least half full, conventional F4 on the sparse bilinear shape from 8 workers, the promotion on quadratic input, the uncounted forward pass, the two forward lanes, and the dependence team's size rule (#2374). On the pinned read no guard is over 1.02 of Z0 with the rules on or off (worst 1.015 and 1.019), no cell regresses to a stop, every digest agrees, and the rules give 0.006–0.97 of the call on the rows they fire on. `dense_quadratic_fewest_fl` and the unconditioned `promote_first`, `coprime_stop`, `interreduction_lane` and `sparse_bilinear_conventional` stay opt-in. Nothing is removed.
**Status:** M46 package R, complete. The rules landed as options in #2476; the read of §6 ran on 2026-12-27 and the flip of §7 is the same pull request as this note.
**Measured at:** the pinned read (§6, every figure in §1's read column): `main` at `4110063b4b67f47ec54ebbfd27690141dda524e1` (`m34_matrix` SHA-256 `2ae1ea3d2ffce604664bb6dc108ba1f5d39ab010dafbeeea4aadba5288c74f74`, in the pinned store), with the rules off and under `--m46-rules`, against Z0, `v0.11.0` at `4d6333aef628e448ea94102e3d7349cbfdd85b01` (SHA-256 `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`); §6.2's three older trees are `228a1463a001`, `0c7f205a158c` and `17ea5556d969` from the pinned store. Sections 2 to 5: the rule branch `1d0366b1099d` (tag `measured/2459-rules-dev`: `main` at `10140682` plus the rule options) for the route census and §4's development A/Bs; the merged rule tree `228a1463a001a83da1b6c69a5c856b8c9a463bed` (`m34_matrix` SHA-256 `bf25c4a62b432d2bb226eb1b015a19730f599e9eb83df5a802e1a9ec92d9a6d6`, in the pinned store) is the staged read's binary, on which the census was repeated with the same 684 lines; the S tree `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`) for every ratio quoted from M45's reads; M45's final tree `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (`m34_matrix` SHA-256 `3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101`) for §2, §3.3's worker curve and §3.4's counts; `10140682` built with `research-sigf4,research-work` for §3.2's matrix shapes and §3.5's products.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). §6 is **publication mode**: `tools/bench-job run`, attended, CCDs 1–4 reserved (CPUs 8–39), arms rotated inside a repetition, `--release`, `CARGO_INCREMENTAL=0`, one binary for every arm but Z0 and §6.2's trees. Sections 3 and 4 are development figures or quotations of M45's publication records, as each says.
**Records:** [`research/2459-rules/`](../../research/2459-rules/README.md); the read's tables are [`tables.md`](../../research/2459-rules/tables.md).
**Issues:** #2459; inputs #2325, #2326, #997, #2374; the harness follow-up #2470. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 R and §4. What it starts from: [`m45-s-combined.md`](m45-s-combined.md) §5.

## 1. The result

M45 left 19 switches opt-in, each with the row that blocked it. This package takes the seven with a claimed gain and #2374's dependence team, states for five a condition on the input that does not hold on the blocking row, shows that two need none (§2) and finds none for one (§3.5), builds every condition into one binary, and reads that binary with the rules off and on against Z0 (§6).

| Switch (M45 id) | M45's blocker | Rule | Pinned read, rule ÷ no rule | Verdict |
|---|---|---|---|---|
| `coprime_stop` (S3) | two square guards, 1.023–1.026 of Z0 | `coprime_stop_on_overdetermined`: signature route and more generators than variables | dense MQ-20 (held out): **0.343** at 2³¹ − 1 and 0.543–0.544 at GF(31) at 8 workers, 0.388–0.551 at 32; planted 0.759–0.946; MinRank 0.994–1.001; nine pairs or more a cell | **default**, by rule |
| `interreduction_lane` (S2) | BabyBear Noon-9, -10 at 1 worker, 1.06–1.08 | `interreduction_lane_by_occupancy`: the sweep's matrix at least half full | MinRank q = 8: **0.821** at 8, 0.937 at 32; q = 7: 0.883, 0.986 (nine pairs); dense MQ guards 0.871–0.989; Noon guards silent | **default**, by rule |
| `sparse_bilinear_conventional` (R2) | one sparse row at 1 worker, 2.10× | `sparse_bilinear_parallel`: the shape from 8 workers | four admitted rows: **0.006–0.688** at 8, 0.006–0.404 at 32; the two rows the shape refuses 1.001–1.004 | **default**, by rule |
| `promote_first` (F3) | Poseidon2 R_P = 3 at 8 workers, 1.026 | `promote_first_on_quadratic` | seven held-out Kipnis–Shamir rows at 8 workers **0.590–0.968** (nine pairs, all seven switches on); R_P = 3 with the rule 0.994, with the unconditioned switch 1.005 [0.998, 1.028] | **default**, by rule; the unconditioned switch kept opt-in, blocking row Poseidon2 R_P = 3 |
| `uncounted_forward` (F4), forward lanes (F5) | one attempt's peak each, #2326 | none needed (§2) | nine serial rows, both together: **0.620–0.985** on eight, Noon-9 at Goldilocks 1.014 [1.008, 1.025] | **default** |
| dependence team (P5) | KoalaBear Poseidon2 R_P = 2 point rows, 1.07–1.09 | `DependenceTeam::Sized` (#2374): D ≥ 1,024, or 2,048 over a prime of 32 bits or fewer | Katsura-13's forced walk **0.363** at 16 workers (nine pairs), 0.411 at 32; four more forced walks 0.388–0.995; the blocking rows 1.001–1.005 (nine pairs) | **default**, by rule; a fixed team kept opt-in, blocking rows the same two at 1.091–1.171 |
| `dense_quadratic_fewest_fl` (F2) | `mq-random-10-s3`, 1.05–1.10 | none found (§3.5) | not read | **kept opt-in**, blocking row `mq-random-10-s3` |

The gates of plan §4, over the whole read: **no guard over 1.02 of Z0** in 72 cells with the rules off (worst 1.019, Eco-13 at BabyBear at 8 workers) or on (worst 1.015); **no cell stops** under an arm where another completes; **one digest a row** on every row that returns one; **median paired peak at most 1.0996** (bound 1.10; a 0.17 s row, 2 MB) and no pair above 1.151 (bound 1.25); of 162 rules-on cells against rules-off, none is over 1.02 (worst 1.016, Noon-9 forced onto conventional F4 at one worker). 4.52 h of child wall.

The first four rows of the table are the switches' rules, and M45's unconditioned switches all remain as options, off by default.

## 2. #2326: the peak excursion is the executable, not a switch

#2274 saw two attempts in 101 peak about 95 MB above their cell, one under `uncounted_forward` and one under the forward lanes, and the per-attempt gate of 1.25 blocked both switches. The excursion is the measurement.

- **It reproduces at about one process in 500, in every arm.** Katsura-11 at 2³¹ − 1, forced conventional F4, one worker, M45's final binary: 5 excursions in 3,138 runs (207–213 MB against 118 MB). In those runs `peak_live_entries`, every matrix size, the digest and the sequence of allocations of 4 MB or more are a normal run's, and RSS is already 87 MB high before the first such allocation.
- **`smaps` of an excursion** (`peak-2326/smaps-excursion.txt`): the heap is the normal run's to the kB, 47,532 kB. The binary's `r-xp` mapping holds `Rss` 96,572 kB, of which `FilePmdMapped` 96,256 kB; a normal run's holds 7,620 kB and 0. The 300 MB executable's text has been mapped with 2 MiB pages, and each one counts whole.
- **The condition is the load base.** Katsura-7, 28,800 runs with the base read from `LD_SHOW_AUXV` (`base-aslr.jsonl.gz`): the peak is 116 MB in place of 15 MB in 49 runs, and those are exactly the 49 whose base is `0x1ff000` modulo 2 MiB, which makes the text's addresses congruent to its file offsets. By arm: 17 of 9,600 with no switch, 12 under `--uncounted-forward`, 20 under `--lane31 --f4-lane64`; 1 in 512 expected, 1 in 588 seen. No aligned run is normal and no other run is high. With ASLR off (`setarch -R`), 0 of 7,200.

So F4 and F5 have no memory blocker, and both are in `--m46-rules`. Neither needs a shape rule: they act only in conventional F4's forward pass, which the dispatcher already confines. The publication reads will keep producing one such attempt in about 500 until the harness reads the gate's peak from anonymous memory or runs its children at a fixed base (#2470); until then an attempt whose peak is high by 90–100 MB with an unchanged `peak_live_entries` is this, and is re-run.

## 3. The rules

### 3.1 `coprime_stop_on_overdetermined` (S3)

`coprime_stop` ends the signature engine once the pairs left are all coprime. It gained on planted MQ (0.755 on 16×29) and was blocked on ÷ Z0 by two square guards, Chandrasekhar-H 13 at one worker (1.026) and Katsura-12 at eight (1.023). The rows that gain are overdetermined; no guard is. **Rule:** set the stop when the dispatcher keeps the signature route and the input has more generators than variables (`DispatchFeatures::overdetermined`). It fires on 38 census rows: the eight planted rows, the two MinRank minors systems, five dense MQ rows of the point controls and the panel (the three MQ-20 rows among them), and the 23 seeded sparse bilinear rows wherever they stay on the signature route. It fires on no guard and on no Kipnis–Shamir row, which conventional F4 ships.

### 3.2 `interreduction_lane_by_occupancy` (S2)

The interreduction lane gained 0.745 on MinRank and 0.88–0.94 on dense MQ and lost 1.06–1.08 on BabyBear Noon-9 and Noon-10 at one worker, with #1949's gate of 512 nonzeros a column on or off. The gate was read by the small lane alone: at a 31-bit prime `sweep_lane` took the lane whatever the gate said, so M45's `ir512` arm was its `ir0` arm on every BabyBear row. Nonzeros a column also does not separate the rows (Noon-10 258, Eco-13 262, dense MQ-11 450). The share of the matrix that is filled does (`interreduction-fill.tsv`):

| Rows | Fill | M45's lane ÷ off, 1 and 8 workers |
|---|--:|---|
| MinRank q = 7, 8 | 69% | 0.745 (claimed row) |
| dense MQ-11, MQ-12 | 59–60% | 0.88–0.89, 0.92–0.95 |
| Katsura-12, -13 | 45–46% | 1.00, 1.01 |
| Chandrasekhar-H 11–14 | 8–11% | 1.00–1.01, 1.01 |
| Eco-12 to -14 | 3–7% | 0.95–0.97, 0.98–1.00 |
| Noon-9, -10 | 2.5–3.3% | 1.06–1.08, 1.03 |

**Rule:** take the sweep's lane, either one, when the matrix is at least half full (`SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT = 50`), at a field that has a lane. It gives up Eco's 3–5% at one worker to keep Noon and Chandrasekhar-H out with a margin of five times. It takes the lane on two guards, dense MQ-11 and MQ-12 at BabyBear.

### 3.3 `sparse_bilinear_parallel` (R2)

`sparse_bilinear_conventional` sends #1858's sparse bilinear shape to conventional F4 and was blocked by one cell: `bilinear-7x7-s3-m17-d50@babybear` at one worker, 2.10× the signature route. On that row the loss is a function of the team (`sparse-bilinear-workers.tsv`, three pairs a count): 2.107, 1.510, 1.246, 1.063 at 1 to 4 workers, then 0.958, 0.848 and 0.708 at 5, 6 and 8. **Rule:** the same shape from 8 workers (`DispatchFeatures::SPARSE_BILINEAR_MIN_WORKERS`), a count M45 read on every sparse row; 5 to 7 workers are left on the signature route unread. The route moves on 15 of the 23 sparse rows at 8 and 32 workers and on no other row. On the eight the shape does not admit, the coprime rule fires instead.

### 3.4 `promote_first_on_quadratic` (F3), and #2325

`promote_first` gained 0.77–0.87 on quadratic serial rows and read 1.022–1.026 on Poseidon2 R_P = 3 at Goldilocks at eight workers, the one long row conventional F4 ships. The counts on that row go the other way (`promote-first-counts.tsv`, one loaded attempt an arm): row operations 566.5 M → 487.7 M (0.861), pivot inversions 8,156 → 2,843, backward products 62.3 G → 71.3 G (1.145), and the call 359.8 s → 325.1 s. On R_P = 2 at one worker the call is 0.935 with row operations at 0.873. So the switch does less arithmetic there and M45's 2–4% is not in any count this harness has; a development box cannot resolve 2% on a 300 s call, and #2325 stays open for the pinned read's `conventional` job, which reads the row under `off`, `rules` (the rule is silent there) and `rp3-promote`, the unconditioned switch.

**Rule:** promote when conventional F4 runs on input with a generator of degree two and none above (`F4Reduction::admits_quadratic`). Every row that claimed the gain is quadratic; Poseidon2 R_P = 3 (degree 7), the AIR chain (degree 3) and Cyclic are not. Under the dispatcher it fires on the 13 Kipnis–Shamir rows, the `mq-random-10` rows the worker crossover ships, and the sparse bilinear rows once §3.3's rule ships them. It gives up Cyclic-7's 0.903.

### 3.5 `dense_quadratic_fewest_fl` (F2), #997: no rule

The switch already has a shape condition (dense square quadratic, grevlex) and M45 read 0.758 on `mq-random-10-s1` and 1.05–1.10 on `-s3`. Thirty fresh seeds of the same generator (`fewest-fl/seeds.jsonl`; products of serial conventional F4, which are exact) say the two measured rows were the tails:

| | Seeds the rule admits | Products, rule ÷ off |
|---|--:|---|
| `mq-random-10`, seeds 1–24 | 12 | 0.759, 0.764, 0.964, 0.980, 1.017, 1.027, 1.074, 1.098, 1.115, 1.127, 1.161, 1.195 |
| `mq-random-11`, seeds 1–6 | 2 | 0.800, 0.911 |

Eight of the twelve ten-variable seeds do more work under the rule; the median is 1.05. Term count does not separate them (97 terms: 0.759 and 0.980; 106 terms: 0.764 and 1.017). No feature of the input known before the first batch tells a seed that gains from one that loses, so there is no rule to state. **Verdict: kept opt-in, out of the read.** The same data answers #997's question for the shipping route.

### 3.6 `uncounted_forward` and the forward lanes (F4, F5)

Unblocked by §2. No rule: `--m46-rules` sets them as they are.

## 4. Development A/Bs on the rule binary

`research/2459-rules/dev-ab.sh` is the batch: 51 paired cells, each rule on rows it fires on and on its blocking row, and `--m46-rules` on seven guards. A is no flag, B the rule's flag, pairs interleaved, one digest a pair asserted. **Twelve cells ran** (`dev-ab.txt`), on CPUs 40–48 with other sessions building on the box (load 13 to 37). The host ran #2456's publication chain from 22:18Z to 00:28Z and package C's census from 00:55Z, and no timing is taken beside a publication job; the other 38 are not run. **Development figures.**

| Rule | Row | Workers | Pairs | Rule ÷ no flag [range] | Peak |
|---|---|--:|--:|---|--:|
| coprime | planted 16×29 at GF(31) | 8 | 5 | 0.784 [0.754, 0.795] | 0.999 |
| | the same | 1 | 3 | 0.799 [0.795, 0.806] | 1.026 |
| | planted 15×30 at GF(32003) | 8 | 5 | 0.942 [0.936, 0.947] | 0.997 |
| | `mq-dense-18-s18@gf31` | 8 | 3 | 0.849 [0.842, 0.852] | 1.011 |
| | `mq-dense-14-s14@m31` | 8 | 3 | 0.949 [0.942, 0.950] | 1.002 |
| | MinRank q = 7 | 8 | 5 | 1.002 [0.997, 1.013] | 0.983 |
| | MinRank q = 8 | 8 | 3 | **1.065 [0.992, 1.099]** | 0.999 |
| | `bilinear-7x7-s3-m17-d50@babybear` | 1 | 3 | **0.273** [0.273, 0.278] | 0.380 |
| | `bilinear-7x7-s4-m21-d100@babybear` | 4 | 3 | **0.030** [0.027, 0.033] | 0.087 |
| lane | MinRank q = 7 | 1 | 3 | 0.737 [0.562, 0.779] | 1.002 |
| | the same | 8 | 5 | 0.880 [0.694, 0.902] | 0.976 |
| | MinRank q = 8 | 8 | 3 | 0.810 [0.798, 0.834] | 0.987 |

A thirteenth cell, the lane on dense MQ-12 at BabyBear at one worker, read 0.862 while a publication job was starting and is marked contaminated in the file.

Three things the twelve say:

- **The rules reproduce M45's ratios on the rows M45 read** (planted 16×29: 0.755–0.800 there, 0.784–0.799 here; MinRank under the lane: 0.745–0.892 there, 0.737–0.880 here).
- **The coprime rule may cost on MinRank.** 1.00 on q = 7 and 1.065 on q = 8, three loaded pairs whose range reaches 0.992. The minors systems have degree 6; every row the stop gains on is quadratic. The staged read has the rule alone on both rows at nine pairs (`over-coprime`). If it fails there, the rule narrows to overdetermined *quadratic* input, one more conjunct in `signature_route`.
- **The coprime rule is large on the sparse bilinear rows at low worker counts**: 0.27 at one worker on the very row that blocked R2 there, and 0.03 at four on another. These rows are overdetermined and stay on the signature route below eight workers, so the stop fires. M45 never read the stop on them. From eight workers `--m46-rules` sends 15 of them to conventional F4, where the stop does not act, so the two rules compete for the same rows; the staged `sparse` job reads `bilinear` and `coprime` as separate arms beside `rules` to say which should hold them.

What still rests on M45's reads of the unconditioned switch, not on the rule binary: the lane on dense MQ and its silence on Noon, the bilinear rule at 8 and 32 workers, the promotion rule everywhere, F4 and F5, and `--m46-rules` on the guards.

## 5. The three entries M45 left unread

- **R3, `SIGNATURE_CROSSOVER_WIDE_WORKERS = 16`: struck.** It is a fitted constant with no switch. Reading it means refitting the MQ crossover at 16 and 32 workers against a forced signature arm, which the shipped harness does not have, and package C changes the wide team's curve under it. A refit belongs after C's change, as its own issue.
- **R5, the library's worker caps of 16: struck here.** No note proposes a value, and the caps are what package C and the 32-worker columns of this milestone measure; a rule from this package would be fitted to a curve that is about to move.
- **P7, `SolveOptions::root_extraction`: struck.** Nothing claims a gain for either value (`m45-s-point.md`).

## 6. The pinned read

`research/2459-rules/plan.py`, modelled on `research/2277-combined`: publication mode on CCDs 1–4, rows and limits M45's. Two arms of one binary, `off` (no flag) and `rules` (`--m46-rules`), with a per-rule arm where two rules meet on a row, and Z0 beside them on the guards. 14 jobs, 2,769 attempts, 2,692 complete and unflagged, 16,268 s (**4.52 h**) of child wall against a ceiling of 7 h. Every manifest was pushed before its first attempt.

### 6.1 Guards against Z0

M40's 24 guard rows at 1, 8 and 32 workers, three pairs, then nine more on the cells that read over 1.02.

| Arm ÷ Z0 | Cells | Median | Worst at 1 | Worst at 8 | Worst at 32 | Over 1.02 |
|---|--:|--:|--:|--:|--:|--:|
| `off` | 72 | 0.999 | 1.011 | 1.019 | 1.012 | 0 |
| `rules` | 72 | 0.999 | 1.010 | 1.015 | 1.012 | 0 |

- **`rules` ÷ `off`:** 72 cells, median 1.000, worst 1.016; the lane rule takes the two dense MQ guards at BabyBear to 0.871–0.989 (the `lane` arm).
- **On three pairs** three `off` cells and one `rules` cell read over 1.02: Eco-13 at BabyBear at 8 workers (`off` 1.025, `rules` 1.021), Katsura-13 at BabyBear at 8 (`off` 1.025, interval [1.021, 1.035]) and Eco-13 at 2⁶⁴ − 59 at 32 (`off` 1.022). At eleven and twelve pairs they are 1.019 [1.018, 1.024], 1.016 [1.003, 1.025] and under 1.00; `rules` is 1.011 and 1.015 on the two BabyBear cells.

### 6.2 Where the two BabyBear cells' 1.5–1.9% comes from

The re-read ran three older trees beside `off` on those cells: `main` after #2476 (`228a1463`, this package's rule options and nothing of packages C or W after it), and #2457's two arms, `main` before and after the ranked pivot lane (`0c7f205a`, `17ea5556`).

| Cell | `228a1463` ÷ `off` | `0c7f205a` ÷ `off` | `17ea5556` ÷ `off` |
|---|--:|--:|--:|
| Eco-13, BabyBear, 8 | 1.004 | 0.997 | 1.000 |
| Eco-13, BabyBear, 32 | 1.000 | 1.000 | 0.997 |
| Katsura-13, BabyBear, 8 | 1.006 | 1.033 | 0.989 |
| Katsura-13, BabyBear, 32 | 1.004 | 1.016 | 0.995 |

Every tree since #2476 carries Eco-13's figure, so neither the ranked pivot lane (#2518) nor #1916's later changes put it there: it arrived between `v0.11.0` and `228a1463`, where the only changes to the engines are this package's options (#2476) and a counter (#2469). Katsura-13 moves by 4% between two trees that differ by a lane for bilinear input, which this row is not: that is the size of a binary's layout on the row, and no tree is ahead of `off` by more than 1.1%.

### 6.3 The rules on the rows they fire on

Rule ÷ `off`, one binary, median of paired ratios with its 95% interval in `tables.md`.

- **Coprime stop.** The panel's three dense MQ-20 rows, held out: 0.342–0.343 at 2³¹ − 1 at 8 workers (19.9 s to 6.8 s, package F's go-rule row) and 0.388–0.397 at 32; 0.542–0.551 at GF(31). Planted 16×29 0.754–0.767, 15×30 0.901–0.946. Peak 0.73–0.84 on MQ-20. **MinRank, where development read 1.065, is 0.994–1.001** at nine to thirteen pairs: the rule is not narrowed.
- **Lane.** MinRank q = 8 0.821 at 8 workers and 0.937 at 32, q = 7 0.883 and 0.986; with both rules MinRank reads 0.824–0.985.
- **Sparse bilinear rows** (six of M45's ten, nine pairs on most cells). On the four the shape admits, the bilinear rule alone reads 0.006–0.688 at 8 workers and 0.006–0.404 at 32, and the coprime rule alone, which keeps the row on the signature route, 0.006–0.297 and 0.010–0.322. With both on the dispatcher ships the row and the stop never runs: 0.006–0.538 at 8, 0.006–0.389 at 32. **At 8 workers the coprime rule alone is ahead on two rows** (`7x7-s3-m17-d50`: 0.269 against 0.425; `6x8-s6-m21-d150`: 0.297 against 0.538), and at 32 the shipped route is ahead or level on three of the four. Both rules are adopted as they are, since each cell is at most 0.54 of the default it replaces; which of the two should hold the shape at 8 to 16 workers is #2530.
- **Promotion.** Seven held-out Kipnis–Shamir rows, quadratic and shipped conventional, at 8 workers: 0.590, 0.858, 0.918, 0.928, 0.928, 0.936, 0.968. `mq-random-10` 0.835–0.998. Forced conventional F4: Katsura-11 0.507 at one worker and 0.852 at 8, Cyclic-7 0.698. On Poseidon2 R_P = 3, degree 7, the rule is silent (0.994) and the unconditioned switch reads 1.005 [0.998, 1.028] on three pairs of five minutes, where M45 read 1.026: #2325's slowdown is inside this read's interval and the rule keeps the row out either way.
- **Uncounted forward pass and forward lanes**, the nine serial rows forced onto conventional F4: Katsura-12 at 2³¹ − 1 0.620, the three `mq-random-10` rows 0.686–0.956, Eco 0.783–0.799, Katsura-11 at Goldilocks 0.895, Noon-7 0.985, **Noon-9 at Goldilocks 1.014 [1.008, 1.025]** at nine pairs. With the promotion as well (`rules`) the same rows read 0.487–0.995 and Noon-9 1.016 [1.012, 1.020]. Noon is not a row the dispatcher ships to conventional F4.
- **Rows no rule should slow:** the AIR chain 0.995–1.005 (eight cells), bilinear 4×12 0.995–0.998, and the six point controls 0.823–1.008, where the three dense MQ rows gain and the three Poseidon2 rows read 0.988–1.008.

### 6.4 The dependence team's rule (#2374)

`--sized-dependence-team` against no flag and against a fixed team of 16, on the rows #2374 owed.

| Row | D | Workers | Pairs | `rule` ÷ `off` | `team16` ÷ `off` |
|---|--:|--:|--:|--:|--:|
| KoalaBear Poseidon2 R_P = 2, point, two seeds (blocked P5) | 729 | 8, 32 | 8–9 | 1.001, 1.005, 1.001, 1.001 | **1.091, 1.171, 1.095, 1.137** |
| Eco-12 at 2⁶⁴ − 59, forced walk | 1,024 | 16 | 3 | 0.705 | 0.755 |
| Katsura-12 at 2⁶⁴ − 59, forced walk | 2,048 | 16 | 3 | 0.388 | 0.377 |
| Eco-12 at BabyBear, forced walk | 1,024 | 16 | 3 | 0.995 | **1.094** |
| Katsura-12 at BabyBear, forced walk | 2,048 | 16 | 3 | 0.924 | 0.911 |
| Katsura-13 at BabyBear, forced walk | 4,096 | 16 | 3 | 0.789 | 0.792 |
| Katsura-13 at 2⁶⁴ − 353, forced walk | 4,096 | 16 | 9 | **0.363** [0.360, 0.363] | — |
| the same | 4,096 | 32 | 3 | 0.411 | — |
| the same, default route (Wiedemann) | 4,096 | 16 | 3 | 1.000 | — |
| bilinear 4×12 at BabyBear, default route (the walk) | 1,820 | 8 | 3 | 0.991 | 0.973 |

The rule takes every row a fixed team gains on and neither row it loses on. **On the default route it almost never fires:** #2374's census of its 43 rows at 1, 8 and 32 workers on the read's binary (`dependence-census.tsv`, untimed) has 67 cells answered by Wiedemann and 33 by a classical walk under the thresholds, none of them touched by the rule, 23 that stop before FGLM, and one family where it fires: Noon-9 at BabyBear and at 2⁶⁴ − 59, where Wiedemann fails with a non-cyclic projection and the walk starts at D = 19,665 on a team of 16, at every worker count; neither finishes inside the census's limit with or without it. Like `wiedemann_workers`, the team is 16 whatever the caller's worker count.

### 6.5 Changed after staging, and what was cut

- **Cut to fit 7 h:** `claims9` lost six of the eight planted rows (kept: 16×29 at GF(31) and 15×30 at GF(32003)), six of the thirteen Kipnis–Shamir rows (kept: the seven held-out ones) and the 32-worker Kipnis–Shamir cells; the forced conventional guards and the point controls went from nine pairs to three; the sparse job from ten rows to six, without bilinear 8×8; `mq-random-10` lost its `promote` arm and the planted rows their `lane` arm; the D = 2,401 point left `dep`. The `rp3-promote` and `sp-coprime` arms stayed.
- **Added after a job was read**, each declared in a commit before its first attempt: `reread` (§6.1, §6.2), `again`, `claimsagain`, `sparseagain`, `convagain` (the cells of flagged attempts and of cells over 1.02 on three pairs, once more), `dephold` (#2374's held row) and `depclaim` (six more pairs of Katsura-13's forced walk).
- **`reread` stopped at 295 of 324 attempts** on its own aggregate-wall limit, which was set from an estimate that was too low; eight of its nine repetitions are complete.
- **77 attempts are flagged** and left out of every ratio: 71 by the harness (clock or sibling load) and six by hand (`excluded.json`) for #2326's executable-mapping peak, 94 to 117 MB over the cell with the solver's own `peak_bytes` unchanged. Six in 2,769 is 1 in 460.
- **Cells short of nine pairs after one re-read:** several of the sparse bilinear cells (five to eight; a 0.3 s row draws clock flags) and one Kipnis–Shamir row (eight).

## 7. The flip

One line a rule, in the pull request that carries this note:

| Rule | Line |
|---|---|
| coprime, lane, bilinear | `coprime_stop_on_overdetermined: true`, `interreduction_lane_by_occupancy: true`, `sparse_bilinear_parallel: true` in `SignatureTuning::default()` (`src/grobner/sigf4/mod.rs`), each with `false` in `F4Options::baseline()`'s literal |
| promote, uncounted forward | `promote_first_on_quadratic: true`, `uncounted_forward: true` in `F4Reduction::recommended()` (`src/grobner/f4/options/reduction.rs`) |
| forward lanes | `prime31_lane: true`, `prime64_lane: true` in `F4Lanes::recommended()` |
| dependence team | `dependence_team: DependenceTeam::Sized { workers: 16 }` in `FglmOptions::recommended()` (`src/grobner/fglm/options.rs`) |

`F4Options::with_pending_defaults()` is removed with the flip: nothing is pending. `m34_matrix --no-m46-rules` clears the seven conventional and signature switches and so reproduces this read's `off` arm on a later tree; each rule has its own `--no-` flag.

## 8. What is uncertain

- **The flipped tree is not the tree that was read.** The read's `rules` arm is `main` at `4110063b` under `--m46-rules`, which sets the same seven options the flip sets; the dependence rule was read as its own arm and not together with the other seven. The flip's binary has a different layout, and §6.2 shows a layout is worth up to a few percent on one guard.
- **Eco-13 at BabyBear at 8 workers is at 1.019 of Z0 with the rules off** (1.011 with them on), and the cause is not isolated beyond §6.2's bracket.
- **Noon-9 on forced conventional F4 costs 1.4–1.6%** under the forward lanes. It is under the bound and not a shipped route; a rule on reducer reuse per batch already gates the lanes (`forward_lane_min_reuse`), and this row passes it.
- **The peak gate's closest cell** is 1.0996 against 1.10, the forward lanes on a 0.17 s Goldilocks row whose solver holds 6–7 MB.
- **Which rule should hold the sparse bilinear shape at 8 workers** (§6.3, #2530).
- **The lane's threshold** sits in a gap with nothing measured inside it: Katsura at 46% (neutral) and dense MQ at 59% (gains).
- **Five to seven workers** on the sparse bilinear shape were not read; the rule leaves them on the signature route, where the coprime rule now acts.
- **The dependence rule's gain is on forced walks.** No default-route row that completes reaches it (§6.4), so the default changes what a caller of `ConversionStrategy::Classical`, or a Wiedemann fallback, gets.
- **#2325's cause is still not explained.** The read does not reproduce a loss it can tell from 1.00, and the rule does not depend on the answer.
- **`docs/guide/status.md`** still describes conventional F4's 31-bit lane as opt-in; it changes at milestone integration.
