# M46 R: rules for the opt-in switches, development stage (#2459, #2325, #2326, #997)

**Verdict:** pending — provisional, on development figures: four rules and two unblocked switches go to the pinned read as `--m46-rules`; `dense_quadratic_fewest_fl` gets no rule and stays opt-in; R3, R5 and P7 are struck. No default changes here.
**Status:** M46 package R, development stage (plan §3 R). The rules are merged as options that are off by default; the combined read is staged under `research/2459-rules/` and not submitted. 2026-12-26.
**Measured at:** the rule branch `1d0366b1099d` (tag `measured/2459-rules-dev`: `main` at `10140682` plus the rule options) for the route census and §4's development A/Bs; the merged rule tree `228a1463a001a83da1b6c69a5c856b8c9a463bed` (`m34_matrix` SHA-256 `bf25c4a62b432d2bb226eb1b015a19730f599e9eb83df5a802e1a9ec92d9a6d6`, in the pinned store) is the staged read's binary, on which the census was repeated with the same 684 lines; the S tree `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`) for every ratio quoted from M45's reads; M45's final tree `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (`m34_matrix` SHA-256 `3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101`) for §2, §3.3's worker curve and §3.4's counts; `10140682` built with `research-sigf4,research-work` for §3.2's matrix shapes and §3.5's products.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). Ratios in §1 and §3.2 are quoted from M45's publication-mode records. **Every timing taken here is a development figure** (§3.3's worker curve, §3.4's calls): interleaved pairs under `taskset`, other sessions on the box, `--release`, `CARGO_INCREMENTAL=0`, no publication job live. Routes, counts, digests and the #2326 result are deterministic.
**Records:** [`research/2459-rules/`](../../research/2459-rules/README.md).
**Issues:** #2459; inputs #2325, #2326, #997; the harness follow-up #2470. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 R and §4. What it starts from: [`m45-s-combined.md`](m45-s-combined.md) §5.

## 1. The result

M45 left 19 switches opt-in, each with the row that blocked it. This stage takes the seven with a claimed gain, states for each a condition on the input that does not hold on its blocking row, and builds every condition into one binary as an option that is off by default. `m34_matrix --m46-rules` (`F4Options::with_pending_defaults()`) turns them all on, so the pinned read is two arms of one binary.

| Switch (M45 id) | M45's blocker | Rule | Fires on | Development ratio, rule ÷ no flag | Provisional verdict |
|---|---|---|---|---|---|
| `coprime_stop` (S3) | on ÷ Z0, two square guards: Chandrasekhar-H 13 at 1 worker 1.026, Katsura-12 at 8 1.023 | `coprime_stop_on_overdetermined`: signature route and more generators than variables | 38 census rows (planted MQ, MinRank, dense MQ-14 to -20, sparse bilinear on the signature route); no guard | planted 16×29: 0.800, 0.755, 0.759 at 1, 8, 32 workers; 15×30: 0.982, 0.944, 0.888 | default by rule, if the read holds; MinRank q = 8 read 1.065 in development (§4) and may narrow it to quadratic input |
| `interreduction_lane` (S2) | BabyBear Noon-9 and -10 at 1 worker, 1.06–1.08 | `interreduction_lane_by_occupancy`: the sweep's matrix at least half full | MinRank (69% full), dense MQ (59–60%), two guards among them; not Noon (2.5–3.3%) | MinRank q = 8: 0.745, 0.828, 0.910; q = 7: 0.777, 0.892, 0.992; dense MQ-11, -12 at BabyBear: 0.88–0.89 at 1, 0.92–0.94 at 8 | default by rule, if the read holds |
| `sparse_bilinear_conventional` (R2) | `bilinear-7x7-s3-m17-d50` at 1 worker, 2.10× | `sparse_bilinear_parallel`: the same shape from 8 workers | 15 of the 23 sparse rows at 8 and 32 workers; no other row | 0.002–0.545 at 8 workers on the 15 | default by rule, if the read holds |
| `promote_first` (F3) | Poseidon2 R_P = 3 at 8 workers, 1.026 | `promote_first_on_quadratic`: conventional F4 on quadratic input | 13 Kipnis–Shamir rows, the `mq-random-10` crossover cells, the shipped sparse rows | forced engine: 0.77–0.87 at 1 worker on five quadratic rows, Katsura-11 0.855 at 8; **unread on the rows it fires on by default** | to the read; no verdict before it |
| `dense_quadratic_fewest_fl` (F2) | `mq-random-10-s3`, 1.05–1.10 | none found (§3.5) | — | products: 8 of 12 fresh seeds above 1.0, median 1.05 | kept opt-in, out of the read |
| `uncounted_forward` (F4) | one attempt's peak, #2326 | none needed (§2) | conventional F4's forward pass | 0.83–0.90 at 1 worker on six serial rows | default, if the read holds |
| forward lanes (F5) | one attempt's peak, #2326 | none needed (§2) | conventional F4 at one worker | Katsura-11 0.578, Katsura-12 0.598, `mq-random-10` 0.73 | default, if the read holds |
| dependence team (P5) | #2374, another package | its own (#2471, `--sized-dependence-team`) | — | [`2374-dependence-team-rule.md`](2374-dependence-team-rule.md) | the `dep` job of the staged read |

**The ratios in this table are M45's pinned reads of the unconditioned switch** (`research/2273-…`, `2274-…`, `2275-…`, S tree `dc6cdf88`, publication mode), on rows where the rule fires. On such a row the rule sets exactly that switch, and on every other row the options are the no-flag options, which the unit tests and the census assert. Twelve development cells on the rule binary itself agree with them and add two findings (§4).

No rule fires on any of M40's 24 guard rows at the dispatcher (`routes.tsv`, 342 cells, 0 violations). The lane rule acts inside the sweep, and takes the lane on two guards, dense MQ-11 and MQ-12 at BabyBear, where the lane gains; the staged read has it as its own arm there.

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

## 6. The staged read

`research/2459-rules/plan.py`, modelled on `research/2277-combined`: publication mode on CCDs 1–4, rows and limits M45's, arms `off` and `rules` from one binary, and a per-rule arm where the census puts a rule on a guard (`lane` on the two dense MQ guards) or two rules on one row (`coprime` and `lane` on MinRank, `bilinear` and `coprime` beside `rules` on the sparse rows, `forward` beside `rules` on the serial rows). 16,600 s (4.6 h) of child wall against a 9 h budget, with #2374's dependence-team arm (`dep`: `--sized-dependence-team` against no flag on the point controls, the D = 2,401 point and Katsura-13's lex task). That flag landed in #2471 after the staged binary was built, so `dep` has no manifest until the read's binary is rebuilt at or after `014f6211`. The manifests are in `jobs/`, generated against that binary; the README has the table, the cut order and the submit commands. The panel's three dense MQ-20 rows were not run in development and are the coprime rule's held-out rows, nine pairs.

**The flips**, one line each, for a rule the read adopts:

| Rule | Line |
|---|---|
| coprime, lane, bilinear | `coprime_stop_on_overdetermined: true`, `interreduction_lane_by_occupancy: true`, `sparse_bilinear_parallel: true` in `SignatureTuning::default()` (`src/grobner/sigf4/mod.rs`), each with `false` in `F4Options::baseline()`'s literal |
| promote, F4 | `promote_first_on_quadratic: true`, `uncounted_forward: true` in `F4Reduction::recommended()` (`src/grobner/f4/options/reduction.rs`) |
| F5 | `prime31_lane: true`, `prime64_lane: true` in `F4Lanes::recommended()` |

## 7. What is uncertain

- **Twelve of 51 development cells ran** (§4). `--m46-rules` as a whole has not been timed anywhere, and the promotion rule fires by default on rows (Kipnis–Shamir, the shipped sparse rows) where the promotion was never read. The pinned read is the first reading of both.
- **The coprime rule on MinRank**, 1.065 on q = 8 in development, and **which rule should hold the sparse bilinear rows** (§4).
- **Local tests.** Thirteen of the fourteen new unit tests passed on the bench host before the publication chain started; the fourteenth failed on its fixture (a five-variable system the dispatcher ships as small), was corrected, and was verified by PR CI, not locally. Clippy and the doctests were likewise left to CI.
- **The lane's threshold** sits in a gap with nothing measured inside it: Katsura at 46% (neutral) and dense MQ at 59% (gains). A row between them could fall either way.
- **Five to seven workers** on the sparse bilinear shape: conventional F4 is already ahead on the one row with a curve, and the rule leaves them on the signature route.
- **#2325 is not explained.** The counts say `promote_first` does less on Poseidon2 R_P = 3; M45 read it 2–4% slower. The rule sidesteps the row and does not account for it.
- **F4 and F5 at 8 and 32 workers.** Their claims are one-worker claims. The staged read takes `rules` on the shipped conventional rows at 8 and 32 (`conventional`, `claims9`) to see that they cost nothing there.
- **The `dep` job has no manifest**: its flag is newer than the staged binary (§6). `--m46-rules` does not set it; it is an FGLM option and is read as its own arm.
- **Estimates** are from M45's solver clocks times 1.3, and `claims9` has 1,818 short cells whose per-process overhead is a guess.
