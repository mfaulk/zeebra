# M45 S: the combined read of the adopted switch set, and the final tree (#2277, #2254)

**Verdict:** adopted: the final tree is `1d0cf1e0`: the candidate, two changes this read made, and what else `main` took meanwhile. **One adopted switch failed and went back to opt-in: P5**, the dependence team of 16. With it the two KoalaBear Poseidon2 R_P = 2 point rows read 1.067–1.092 of Z0 at 8 and 32 workers on nine pairs; `--dependence-workers 1` alone returns them to 0.991–0.998 (#2376). **One rule was adopted: `ranked_on_bilinear` is on by default** (#2378): the held-out BabyBear bilinear 4×12 row takes 0.569 [0.568, 0.572] of the kept cascade's call at 8 workers and 0.524 [0.522, 0.526] at 32 on nine pairs, and no row the rule fires on reads over 1.009. **The guards hold**: 24 rows at 1, 8 and 32 workers, worst 1.009 of Z0 on the candidate and 1.012 on the final tree, no cell over 1.02 on either once the cells near the gate had nine pairs; worst median paired peak 1.093 and worst single pair 1.208, inside 1.10 and 1.25; one digest a row everywhere. **The Successful tier's scaling clause is not met**: on the final tree with no flag the held-out 4×12 row's T32 ÷ T8 is 0.675 [0.673, 0.676] on nine pairs against a target of 0.60 (0.731 at Z0). Of the 35 frozen entries, 5 are defaults, 8 are removed, 19 stay opt-in with a blocking row each, and 3 were not read (§5).
**Status:** M45 package S, the combined read (plan §3 S, last step). Jobs declared in `research/2277-combined/plan.py` and pushed in PR #2341 before any attempt; every change made after staging is listed in the records' README. Read 2026-12-25.
**Measured at:** Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a`; the candidate `79ddca4a24607fc6b228c684aa8ef56a0fc6e75d` (tag `measured/m45-c-tree`), SHA-256 `38f41e195fb40560ba7ced76d3d4d49d170d3d5e297879e985901ea3302c62c3`; the final tree `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`), SHA-256 `3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101`. Each is a `--release` build of `m34_matrix` from a `git archive` of the commit into an empty target directory (`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `research/2277-combined/build.sh`), built under the exclusive bench lock and run from the pinned store (`/buildcache/bench-jobs/pinned`, keyed by the SHA-256).
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, `placement: whole-ccd`), `tools/bench-job` **publication mode**, attended, arms rotated one place a repetition, no retries.
**Records:** [`research/2277-combined/`](../../research/2277-combined/README.md): `plan.py`, the manifests, `routes.tsv` (the route census), `excluded.json`, `records.jsonl.gz` (2,537 attempts) and every table in [`tables.md`](../../research/2277-combined/tables.md).
**Issues:** #2277, #2254; tracker #2270. Rule: [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 S and §4. The four reads it combines: [`m45-s-signature.md`](m45-s-signature.md), [`m45-s-conventional.md`](m45-s-conventional.md), [`m45-s-dispatch.md`](m45-s-dispatch.md), [`m45-s-point.md`](m45-s-point.md).

## 1. What was read, and the rule

Three binaries. **Z0** is M45's frozen baseline. The **candidate** is `main` after the four S reads' adoptions landed (#2330, #2331, #2333, #2334, #2335): six switches newly default, eight removed. The **final tree** is what this read leaves. Arms: `z0`, `cand` (no flag), `ranked` (the candidate with `--ranked-on-bilinear`), `final` (no flag).

Gates, from plan §4: no guard cell slower than 1.02× Z0; the median paired peak at most 1.10 and every pair at most 1.25; identical digests; a speed claim needs nine pairs on a held-out row. A cell *fails* when its median paired `call_ns` ratio is over 1.02 and its 95% bootstrap interval lies above 1.02. A cell over 1.02 whose interval reaches 1.02 is re-read to nine pairs. A failure is bisected, escape flags first.

| Job | Rows, workers | Arms | Reps | Attempts | Child wall (s) |
|---|---|---|--:|--:|--:|
| `guards` `cbe0317103c4` | 24 guards at 1, 8, 32 | `z0`, `cand` | 3 | 432 | 2,763 |
| `guards-reread` `67540eba27da` | seven BabyBear guards at 1, 8, 32 | `z0`, `cand` | 1 | 42 | 418 |
| `guards-near` `1276a9fd8d58` | `gen-chandrasekhar-h-12@babybear` at 1 | `z0`, `cand` | 7 | 14 | 49 |
| `small9` `38bee9b1c40b` | six point controls, four conventional guards, the D = 2,401 point, phosphorylation-7 | `z0`, `cand`, `ranked` | 9 | 477 | 559 |
| `bisect-kb` `ce3cbbb59f22` | the two KoalaBear point controls at 8, 32 | `z0`, `cand`, six escape arms | 9 | 288 | 191 |
| `h412` `c26f21fea876` | held-out bilinear 4×12 at 8, 32 | `z0`, `cand`, `ranked` | 9 | 54 | 1,237 |
| `claims` `1cc484d24d55` | AIR chain (basis and point), 13 Kipnis–Shamir rows, 4×12 at Goldilocks | `z0`, `cand`, `ranked` | 3 | 282 | 2,196 |
| `sparse` `dfad8cbbd8ed` | ten sparse bilinear rows at 1, 8 | `cand`, `ranked` | 3 | 114 | 1,280 |
| `b8x8` `83ac97ab52f2` | bilinear 8×8 at BabyBear, 32 | `cand`, `ranked` | 1 | 2 | 2,831 |
| `confirm-4x12` `1f44195a2a49`, `e1c4139a4a7d` | held-out bilinear 4×12 at 8, 32 | `z0`, `final` | 9 + 1 | 40 | 841 |
| `confirm-point` `4366484a2260` | six point controls, the D = 2,401 point | `z0`, `final` | 9 | 252 | 404 |
| `confirm` `4fce5415b438` | 24 guards at 8 | `z0`, `final` | 3 | 144 | 597 |
| `confirm-near` `92ceb14ede6a` | `eco-14`, `eco-12`, `katsura-12` at BabyBear, 8 | `z0`, `final`, `cand` | 6 | 54 | 211 |
| `long` `14022a97920a` | the D = 16,807 point at 32, Katsura-13 lex at 16, 32, Poseidon2 R_P = 3 at 8 | `z0`, `final` | 3 | 24 | 3,650 |
| `confirm-wide` `d9caf47455b7` | 24 guards at 1, 32 | `z0`, `final` | 3 | 288 | 2,161 |
| `confirm-short` `3bc38eb24567` | five guard cells at 32 | `z0`, `final` | 3 | 30 | 18 |
| **total** | | | | **2,537** | **19,404** |

Total 19,404 s (5.39 h) of child wall against a cap of 6.0 h.

## 2. The guards against Z0, and the switch that failed

### 2.1 The 24 guards on the candidate

M40's 24 guard rows (13 at BabyBear, 11 at the 59-bit field) at 1, 8 and 32 workers, three pairs a cell, 72 cells. The peak columns give the worst median and the worst single pair, which need not be one cell.

| Workers | Cells | Best | Median | Worst `cand ÷ z0` | Worst peak, median / pair |
|---|---|---|---|---|---|
| 1 | 24 | 0.956 (`gen-chandrasekhar-h-13@babybear`) | 0.992 | 1.004 [1.001, 1.008] (`mq-full-12-s0@w59`) | 1.009 / 1.129 |
| 8 | 24 | 0.966 (`noon-9@babybear`) | 0.995 | 1.009 [1.007, 1.017] (`katsura-12@babybear`, nine pairs) | 1.011 / 1.040 |
| 32 | 24 | 0.959 (`katsura-12@babybear`) | 0.990 | 0.999 [0.995, 1.012] (`eco-12@w59`) | 1.041 / 1.044 |

No cell is over 1.02. Two things happened on the way to that table:

- **38 attempts are left out.** Another session's `scripts/preflight` compiled on the unreserved CPUs from about 07:03Z to 07:12Z, beside the first repetition of seven BabyBear rows at one worker. The harness flagged one attempt (a compiler seen) and held the next for 246 s. Every attempt that started before 07:12:36Z is excluded (`excluded.json`) and those seven rows were read once more at all three counts (`guards-reread`).
- **One cell was re-read to ten pairs.** With that repetition out, `gen-chandrasekhar-h-12@babybear` at one worker had two pairs, 0.977 and 1.106. Seven more (`guards-near`) put it at 0.975 [0.971, 0.977]; the 1.106 pair is one slow candidate attempt.

Two cells (`gen-chandrasekhar-h-11` at 32 workers, both fields) have two pairs, a bench-clock flag having cost each one attempt; they read 0.990 and 0.988.

### 2.2 The cells near the gate, nine pairs

The S tree had read 1.019–1.024 of Z0 on the KoalaBear Poseidon2 R_P = 2 point rows at 32 workers, so #2276's six point controls were read on nine pairs at 8 and 32 workers, with #2018's four conventional guards.

| Row | Workers | Pairs | Z0 (s) | Candidate (s) | `cand ÷ z0` | Verdict |
|---|---|---|---|---|---|---|
| `pt-poseidon2-rf2-rp2-s0@koalabear` (no point) | 8 | 9 | 0.630 | 0.672 | 1.067 [1.065, 1.070] | **fail** |
| | 32 | 9 | 0.535 | 0.584 | 1.091 [1.088, 1.112] | **fail** |
| `pt-poseidon2-rf2-rp2-s1@koalabear` (a point) | 8 | 9 | 0.630 | 0.675 | 1.070 [1.066, 1.073] | **fail** |
| | 32 | 9 | 0.534 | 0.585 | 1.092 [1.085, 1.168] | **fail** |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 8 / 32 | 9 / 8 | 4.053 / 4.406 | 2.795 / 2.553 | 0.689 / 0.582 | pass |
| `mq-full-11-s0@babybear` | 8 / 32 | 9 | 1.937 / 3.073 | 1.060 / 0.818 | 0.547 / 0.266 | pass |
| `mq-dense-18-s18@gf31` | 8 / 32 | 9 / 7 | 1.337 / 0.743 | 1.338 / 0.735 | 1.002 / 0.992 | pass |
| `mq-dense-14-s14@m31` | 8 / 32 | 8 / 7 | 0.088 / 0.096 | 0.089 / 0.095 | 1.008 / 0.988 | pass |
| `cyclic-5`, `cyclic-7`, `katsura-7`, `katsura-11` at M31 | 1, 8 | 6–9 | | | 0.998–1.019, no interval above 1.02 | pass |

The four KoalaBear cells fail. `cyclic-5@m31` at one worker reads 1.019 [0.998, 1.038] on a call of one millisecond.

### 2.3 The bisection: P5

The probe the orchestrator adds is not the cost: it stops as `Inapplicable` in 12 µs, and the complete route under it takes 584 ms against Z0's 535 ms. So each arm of the bisection is the candidate on `--point-route complete` with one escape flag, nine pairs on both rows at 8 and 32 workers (`bisect-kb`, 288 attempts).

| Arm | ÷ Z0 at 8 workers | ÷ Z0 at 32 workers | Conversion, `-s1` at 32 (ms) |
|---|---|---|---|
| `cand` (no flag) | 1.066, 1.068 | 1.100, 1.101 | |
| `--point-route complete` | 1.067, 1.068 | 1.083, 1.113 | 305 |
| … `--no-support-term-sort` (F1) | 1.065, 1.069 | 1.087, 1.088 | 288 |
| … `--no-moment-certificate` (P3) | 1.066, 1.069 | 1.089, 1.104 | 288 |
| … `--no-parked-products` (P4) | 1.066, 1.067 | 1.087, 1.092 | 286 |
| … **`--dependence-workers 1`** (P5) | **0.995, 0.997** | **0.991, 0.998** | **239** |
| … every escape | 0.996, 0.998 | 0.993, 1.008 | 242 |
| Z0 | 1 | 1 | 241 |

The basis stage is 287–291 ms on every arm; the whole loss is in the conversion, and one flag removes it. These rows convert by the classical walk, a quarter of a second long, and the team of sixteen costs it 45–65 ms.

**Decision.** P5 goes back to opt-in (#2376): `FglmOptions::recommended().dependence_workers` is 1 again and `with_dependence_workers(16)` asks for the team. What it gives up is Katsura-13's forced classical walk, 0.363 and 0.409 of the serial walk's call ([`m45-s-point.md`](m45-s-point.md) §5), a route the default does not take on that row. The alternative, a rule that keeps a short walk on one thread, is new code and a new read: #2374. The forced-walk arms of the `long` job, which read the default being reverted, were dropped.

### 2.4 The final tree

The final tree is `main` at #2378's merge: the candidate with P5 reverted (#2376), `ranked_on_bilinear` on (§4, #2378), and fourteen other merges (§7). The route census run again on its binary (`routes-final.tsv`, 192 cells) decides every cell as the candidate did with the flag: with no flag the rule fires on the same 27 rows, and `--no-ranked-on-bilinear` gives the candidate's no-flag decision. Its confirmation against Z0, no flag:

| Workers | Cells | Best | Median | Worst `final ÷ z0` | Worst peak, median / pair |
|---|---|---|---|---|---|
| 1 | 24 | 0.972 (`gen-chandrasekhar-h-13@babybear`) | 0.992 | 1.005 [1.004, 1.012] (`mq-full-11-s0@babybear`) | 1.002 / 1.011 |
| 8 | 24 | 0.977 (`noon-10@babybear`) | 0.997 | 1.011 [1.003, 1.013] (`katsura-12@babybear`, nine pairs) | 1.008 / 1.085 |
| 32 | 24 | 0.962 (`katsura-12@babybear`) | 0.989 | 1.012 [0.997, 1.015] (`eco-14@babybear`) | 1.093 / 1.191 (`eco-12@babybear`) |

No cell of the 72 is over 1.02. Three pairs a cell, with these exceptions:

- **`eco-14@babybear` at 8 workers was re-read.** Its first three pairs read 1.015, 1.026 and 1.026: over 1.02, the interval reaching it. Six more pairs (`confirm-near`), with the candidate as a third arm, read 0.994–1.003, and the nine together are 1.001 [0.997, 1.026]; the candidate beside it is 0.998 [0.991, 1.003]. The three high pairs are consecutive and from one job, and nothing in the records separates them from the six. `eco-12` and `katsura-12` at 8 workers were taken to nine pairs with it: 0.992 [0.987, 1.015] and 1.011 [1.003, 1.013].
- **Five cells at 32 workers have four or five pairs**: bench-clock flags left them with one or two, and three more repetitions were added (`confirm-short`).
- **The peak nearest its gate** is `eco-12@babybear` at 32 workers: median 1.093 on five pairs, one pair at 1.191, on a call of half a second.

The point controls and the D = 2,401 point on the final tree, nine pairs, where the candidate had failed:

| Row | Workers | `cand ÷ z0` | `final ÷ z0` |
|---|---|---|---|
| `pt-poseidon2-rf2-rp2-s0@koalabear` | 8 / 32 | 1.067 / 1.091 | 0.998 [0.996, 1.003] / 0.999 [0.990, 1.012] |
| `pt-poseidon2-rf2-rp2-s1@koalabear` | 8 / 32 | 1.070 / 1.092 | 0.999 [0.992, 1.000] / 1.006 [1.003, 1.016] |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 8 / 32 | 0.689 / 0.582 | 0.688 / 0.592 |
| `mq-full-11-s0@babybear` | 8 / 32 | 0.547 / 0.266 | 0.545 / 0.267 |
| `mq-dense-18-s18@gf31` | 8 / 32 | 1.002 / 0.992 | 0.999 / 0.996 |
| `mq-dense-14-s14@m31` | 8 / 32 | 1.008 / 0.988 | 0.996 / 1.006 |

The revert removes the loss and costs none of the gains on these rows. The held-out bilinear 4×12 row on the final tree, no flag, reads 0.568 [0.567, 0.569] of Z0 at 8 workers (ten pairs) and 0.525 [0.521, 0.529] at 32 (nine).

## 3. The rows each newly default switch claimed

Three pairs unless marked; `cand ÷ z0` for the rows read before the bisection, `final ÷ z0` for the rest.

| Switch | Rows | Workers | Result |
|---|---|---|---|
| F1 `support_term_sort` | Poseidon2 AIR chain heights 1–4 at BabyBear, basis | 8, 32 | 0.884–0.942 of Z0 on all eight cells |
| P1 the orchestrator | AIR chain heights 1 and 2, point | 8, 32 | 0.072–0.073 at height 1 and 0.050–0.051 at height 2, every point verified |
| R1 `bilinear_conventional` | nine Kipnis–Shamir rows Z0 finishes | 1, 8, 32 | 0.005–0.175 of Z0 on 27 cells |
| | the four rows Z0 does not finish in 120 s | 1, 8, 32 | all complete on the candidate; no ratio |
| P3, P4 | the D = 2,401 point (`pt-poseidon2-rf2-rp2-s0@goldilocks`, conversion-led) | 16, 32 | candidate 0.561 and 0.590 (nine pairs); final 0.567 [0.512, 0.586] and 0.603 [0.594, 0.607] (nine pairs) |
| P3, P4 | the D = 16,807 point | 32 | final 0.743 [0.724, 0.754] of Z0: 322.0 s to 239.3 s |
| P3, P4 | Katsura-13, lex, default route | 16, 32 | final 0.510 [0.508, 0.564] and 0.666 [0.622, 0.678]: 14.2 s to 7.2 s, 14.5 s to 9.7 s |
| F1, as a guard | Poseidon2 R_P = 3, basis, the row conventional F4 ships on | 8 | final 1.012 [0.991, 1.015]: 297.5 s and 301.1 s, no gain and no loss the pairs can see |

Katsura-13's forced walk, P5's claimed row, was not read: its default was reverted (§2.3).

## 4. The ranked cascade on bilinear shapes (#2254)

`SignatureTuning::ranked_on_bilinear` (#2335) sets the ranked cascade for an input the dispatcher keeps on the signature route and whose `DispatchFeatures::bilinear` holds. **Declared rule:** adopt as the default only if no row it fires on reads slower than 1.02 on ÷ off with the interval above 1.02, peaks are inside the gates, digests are identical, and the held-out 4×12 row gains on nine pairs.

The route census on the candidate binary (`routes.tsv`, 192 cells at 1, 8 and 32 workers) has the rule firing on 27 rows, all bilinear and all on the signature route, and on none of the 24 guards; it moves no route and no team size.

| Row | Workers | Pairs | Off (s) | On (s) | `ranked ÷ cand` | Peak, median / pair |
|---|---|---|---|---|---|---|
| `bilinear-4x12-s8014@babybear`, held out | 8 | 9 | 29.711 | 16.919 | 0.569 [0.568, 0.572] | 0.992 / 0.995 |
| | 32 | 9 | 21.700 | 11.387 | 0.524 [0.522, 0.526] | 0.998 / 1.014 |
| `bilinear-4x12-s1@goldilocks` | 8 | 3 | 76.745 | 48.649 | 0.634 [0.634, 0.634] | 0.994 / 0.996 |
| | 32 | 3 | 45.437 | 23.816 | 0.524 [0.522, 0.525] | 1.009 / 1.017 |
| `bilinear-8x8-s1@babybear` | 32 | 1 | 1,972.8 | 810.7 | 0.411 | 1.011 |
| `bilinear-8x8-s6-m23-d150@babybear` | 8 | 3 | 57.210 | 44.737 | 0.783 [0.781, 0.783] | 1.004 / 1.005 |
| `gen-phosphorylation-7@p31` | 1 | 9 | 0.006 | 0.006 | 1.009 [0.999, 1.013] | 1.000 / 1.069 |
| | 8 | 9 | 0.008 | 0.008 | 0.943 [0.914, 0.977] | 0.999 / 1.067 |
| | 32 | 9 | 0.015 | 0.015 | 0.956 [0.893, 0.993] | 1.006 / 1.208 |
| nine sparse bilinear rows at BabyBear | 1 | 3 | 0.5–31.2 | | 0.990–1.006 | at worst 1.000 / 1.004 |
| | 8 | 3 | 0.4–18.4 | | 0.639–0.828 | at worst 1.052 / 1.052 |

The nine sparse rows are five that #1858's dispatch rule was fitted on and four held out from it, 6×8 and 7×7 shapes, and the sparse 8×8 row is a fifth held out; per row in `tables.md`. At one worker the rule does nothing a pair can see, as it should: the ranked cascade is a way of sharing a batch. At 8 workers every row gains.

**Every clause holds**, so the rule is the default (#2378): no fired row is over 1.02 (the worst, 1.009, is a six-millisecond call), the worst median peak is 1.052 and the worst pair 1.208, each row has one digest across its arms, and the held-out row gains on nine pairs at both counts. `F4Options::baseline()` keeps it off; `options.signature.ranked_on_bilinear = false` and `m34_matrix --no-ranked-on-bilinear` are the escape. `ranked_cascade` itself, the unconditioned switch (S1), stays opt-in: its blocking guard, BabyBear Eco-14, is not bilinear and the rule does not fire on it.

## 5. The final state of the 35 frozen entries

The list is [`m45-a-baseline.md`](m45-a-baseline.md) §4. *By citation* means M45 did not read the entry and the cited note decides it. S1′ is not one of the 35: it is S1 under a shape condition, built during M45.

| # | Option | State on the final tree | Verdict | Blocking row, or why | Where decided |
|---|---|---|---|---|---|
| S1 | `SignatureTuning::ranked_cascade` | off; `--ranked-cascade` | kept opt-in | BabyBear Eco-14 at 8 workers, 1.036 [1.032, 1.040] on ÷ off. Its bilinear rule is `ranked_on_bilinear`, below | [`m45-s-signature.md`](m45-s-signature.md) §4; #2254 |
| S1′ | `SignatureTuning::ranked_on_bilinear` (#2335, not on the frozen list: S1 under a shape condition) | **on** (#2378); the field, `--no-ranked-on-bilinear`; off in `F4Options::baseline()` | **default, adopted here** | none | §4 here |
| S2 | `SignatureTuning::interreduction_lane` (gates 0 and 512) | off | kept opt-in | BabyBear Noon-9 at 1 worker, 1.072 ungated and 1.083 gated; Noon-10 1.064 and 1.063 | `m45-s-signature.md` §4; #1949 |
| S3 | `SignatureTuning::coprime_stop` | off | kept opt-in | on ÷ Z0 only: BabyBear Chandrasekhar-H 13 at 1 worker, 1.026; Katsura-12 at 8, 1.023 | `m45-s-signature.md` §4; #1538 |
| S4 | `SignatureTuning::band_width = 8` | 4 | kept opt-in | BabyBear Chandrasekhar-H 13 at 8 workers, 1.053 [1.044, 1.054] | `m45-s-signature.md` §4; #2280 |
| S5 | `SignatureTuning::shared_lane_reducers` | off | kept opt-in | BabyBear dense MQ-11 at 8 workers, 1.047 [1.032, 1.054] | `m45-s-signature.md` §4; #1595 |
| S6 | `SignatureTuning::narrow_columns` | **removed** (#2333) | removed | no row gains; last carried by `8c3652bd` | `m45-s-signature.md` §4 |
| S7 | `SignatureTuning::packed_keys` | **removed** (#2333) | removed, by citation | turns `parallel_symbolic` off; last carried by `8c3652bd` | [`m45-a-baseline.md`](m45-a-baseline.md) §5; [`m38-n-symbolic.md`](m38-n-symbolic.md) |
| S8 | `SignatureTuning::row_reuse` | **removed** (#2333) | removed, by citation | peak 1.13–1.24× of off; last carried by `8c3652bd` | `m45-a-baseline.md` §5; [`m39-u-flat-reuse.md`](m39-u-flat-reuse.md) |
| S9 | `SignatureTuning::prime64_lane` | off | kept opt-in, by citation | slower on every 64-bit row but Noon (1.09–1.82×) | `m45-a-baseline.md` §5; [`reducer-column-scan.md`](reducer-column-scan.md) |
| S10 | `SignatureTuning::table_prefetch` | **removed** (#2333) | removed, by citation | no arm moved the call 1.5%; last carried by `8c3652bd` | `m45-a-baseline.md` §5; [`monomial-table-probes-m38.md`](monomial-table-probes-m38.md) |
| S11 | `SignatureTuning::syzygy_levels` | **removed** (#2333) | removed, by citation | its go rule failed; last carried by `8c3652bd` | `m45-a-baseline.md` §5; [`m38-n-bookkeeping.md`](m38-n-bookkeeping.md) |
| S12 | `SigF4Options::sketch_zeros` | off | kept opt-in, by citation | changes the guarantee: it cannot be an exact default | `m45-a-baseline.md` §5; #1496 |
| F1 | `F4Reduction::support_term_sort` | **on** (#2334); the field, `--no-support-term-sort` | default | none | [`m45-s-conventional.md`](m45-s-conventional.md) §2; §2 and §3 here |
| F2 | `F4Reduction::dense_quadratic_fewest_fl` | off | kept opt-in | `mq-random-10-s3`: 1.046, 1.101, 1.062 at 1, 8, 32 workers | `m45-s-conventional.md` §2; #997 |
| F3 | `F4Reduction::promote_first` | off | kept opt-in | Poseidon2 R_P = 3 at 8 workers, 1.026 (two pairs) | `m45-s-conventional.md` §2; #2325 |
| F4 | `F4Reduction::uncounted_forward` | off | kept opt-in | one attempt's peak 1.740× its pair (`mq-random-10-s3`, 1 worker) | `m45-s-conventional.md` §4; #2326 |
| F5 | `F4Lanes::prime31_lane`, `prime64_lane` | off | kept opt-in | one attempt's peak 1.817× its pair (Katsura-11, 1 worker) | `m45-s-conventional.md` §4; #2326 |
| F6 | `F4Reduction::fit_parallel_workers` | off | kept opt-in, by citation | Poseidon2 R_P = 4, which M45 does not attempt; peak 80.1 against 36.4 GiB | `m45-a-baseline.md` §5; #2136 |
| F7 | `F4Reduction::batch_order = FaugereLachartre` | `Forward` | kept opt-in, by citation | `cyclic-7`, 0.67–0.86× of the forward team's speed | `m45-a-baseline.md` §5; [`residual-split.md`](residual-split.md) |
| F8 | `F4Reduction::tail_only_interreduction` | **removed** (#2333) | removed, by citation | nothing measurable at the default; last carried by `8c3652bd`. The `TailsOnly` kernel stays | `m45-a-baseline.md` §5 |
| F9 | `F4Pairs::hilbert` | `Off` | kept opt-in, by citation | any other mode leaves the signature engine | `m45-a-baseline.md` §5; [`hilbert-driven.md`](hilbert-driven.md) |
| F10 | `F4Verification::monte_carlo` | `None` | kept opt-in, by citation | changes the guarantee | `m45-a-baseline.md` §5 |
| R1 | `SignatureTuning::bilinear_conventional` | **on** (#2334); the field, `--no-bilinear-conventional` | default | none | [`m45-s-dispatch.md`](m45-s-dispatch.md) §3; §2 and §3 here |
| R2 | `SignatureTuning::sparse_bilinear_conventional` | off | kept opt-in | `bilinear-7x7-s3-m17-d50@babybear` at 1 worker, 2.10× the signature route | `m45-s-dispatch.md` §3; #1858 |
| R3 | `SIGNATURE_CROSSOVER_WIDE_WORKERS = 16` | 16 | **unread** | a constant with no switch; a refit is new work | `m45-a-baseline.md` §5; #1141 |
| R4 | `SignatureTuning::team_by_work` | **removed** (#2333) | removed, by citation | lost to the variable-count cap; last carried by `8c3652bd` | `m45-a-baseline.md` §5; [`m42-r-row-sized-rules.md`](m42-r-row-sized-rules.md) |
| R5 | the library's worker caps (`F4Parallel` 16, `BorderBatch::workers` 16) | 16 | **unread** | no note proposes the flip | `m45-a-baseline.md` §5 |
| P1 | `first_point` orchestrator as the point entry | **on** (#2331); `--point-route complete` | default | none | [`m45-s-point.md`](m45-s-point.md) §2; §2 and §3 here |
| P2 | `transform::fill_gate`, `solve_one_projected` | **removed** (#2330) | removed | 1.18–1.29× slower on the AIR rows it was written for; last carried by `e924fecb` | `m45-s-point.md` §2 |
| P3 | `FglmControl` moment certificate | **on** (#2330); `--no-moment-certificate` | default | none | `m45-s-point.md` §2; §2 and §3 here |
| P4 | `FglmControl` parked products (25,000) | **on** (#2330); `--no-parked-products` | default | none | `m45-s-point.md` §2; §2 and §3 here |
| P5 | `FglmOptions::dependence_workers = 16` | **1**: made 16 by #2330 and taken back by #2376; `with_dependence_workers(16)`, `--dependence-workers 16` | kept opt-in, **reverted here** | the two KoalaBear Poseidon2 R_P = 2 point rows at 8 and 32 workers, 1.067–1.092 of Z0 on nine pairs; the size rule is #2374 | §2 here; `m45-s-point.md` §5 |
| P6 | `FglmOptions::with_border_ceiling`, `ClosureRows::Multipliers` | off | kept opt-in, by citation | Katsura-14's peak, 6.24× of its operators against 6× | `m45-a-baseline.md` §5; #1778 |
| P7 | `SolveOptions::root_extraction` | `Eager` | **unread** | nothing claims a gain | `m45-a-baseline.md` §5 |
| P8 | `SolveOptions::monte_carlo` | `None` | kept opt-in, by citation | the exact route was faster on M36's rows | `m45-a-baseline.md` §5; [`m36-point-solving.md`](m36-point-solving.md) |

Counts over the 35: **5 default** (F1, R1, P1, P3, P4), **8 removed** (S6, S7, S8, S10, S11, F8, R4, P2), **19 kept opt-in** (S1–S5, S9, S12, F2–F7, F9, F10, R2, P5, P6, P8), **3 unread** (R3, R5, P7).

## 6. The Successful tier's scaling clause

Plan §4 asks for the held-out bilinear 4×12 row's T32 ÷ T8 at most 0.60 on the final tree with no flag.

| Tree, flags | Pairs | T8 (s) | T32 (s) | T32 ÷ T8 |
|---|---|---|---|---|
| Z0 | 19 | 29.798 | 21.716 | 0.730 [0.727, 0.733] |
| candidate | 9 | 29.711 | 21.700 | 0.731 [0.730, 0.732] |
| candidate, `--ranked-on-bilinear` | 9 | 16.919 | 11.387 | 0.673 [0.670, 0.674] |
| **final, no flag** | 9 | 16.941 | 11.427 | **0.675 [0.673, 0.676]** |

**Not met.** The rule makes the row 1.76× faster at 8 workers and 1.91× at 32, which moves the ratio from 0.730 to 0.675, short of 0.60. At Goldilocks the same shape reads 0.593 without the rule and 0.489 with it (three pairs).

## 7. What this read does not show

- **One pair on the 8×8 row at 32 workers**, as declared: a ratio with no interval.
- **P5's gain was not re-read.** Katsura-13's forced walk stands on [`m45-s-point.md`](m45-s-point.md) §5.
- **`main` moved under the read.** The candidate was frozen at `79ddca4a`. The final tree is `main` sixteen merges later: this read's two, and fourteen others, ten of which add modules under `src/` (fields, linear algebra, polynomials, ideal operations, Hilbert invariants, the msolve adapter). None of the fourteen changes a file of the F4, signature or FGLM engines, but the binary is a different link, which is why the final tree was read against Z0 on every guard at every count and not at 8 workers alone. The rows of §3 and §4 read on the candidate were not repeated on the final binary, apart from those in §2.4 and §3.
- The four Kipnis–Shamir rows Z0 does not finish have no ratio, only a completion.
