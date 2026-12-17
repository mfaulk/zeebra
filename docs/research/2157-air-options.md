# M44 D: the AIR representation and pair options against Z0 at heights 1–3 (#2157)

**Verdict:** adopted: `F4Pairs::sparse_leads`, `F4Reduction::ordered_row_insert` and `F4Reduction::indexed_term_sort` each pass package D's gates and should be on by default. `F4Reduction::sparse_symbolic` passes the same gates. Together the three make the AIR chain call 2.5–5.9× faster than Z0 (heights 1–3, 1, 8 and 32 workers), and with `sparse_symbolic` 2.8–7.5×. Every cell meets the 2× target. Alone, against today's defaults, `sparse_leads` is 1.31–2.07×, `ordered_row_insert` 1.19–1.33×, `indexed_term_sort` 1.04–1.07× and `sparse_symbolic` 1.05–1.08×. The basis is identical in all 1,563 attempts, and no option is slower on the narrow guards (Cyclic-7, Katsura-11). The stretch target of at most 5× grobx's default is missed: the best arm is 6–9× grobx's default and 10–15× its plain F4. Workers do not help: every arm's 32-worker call is within 3% of its one-worker call. The flips themselves are #2244.

**Status:** M44 package D, staged 2026-12-16 and read 2026-12-17 under one reservation. Publication mode, 1,563 attempts, 5 flagged and excluded (§1).

**Measured at:** Zeebra `7e10f19d521df8a9479452d8543fb29b8d94b5f5` (tag `measured/2157-air-options`): one `m34_matrix` (SHA-256 `426c708e…`) built `--release --locked` into an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, thin LTO, 16 codegen units, rustc 1.99.1. The options are flags of that one binary. Z0 is `9b61b171` through #2145's pinned binaries (`61f7bcd6…`, and `zeebra-z0h` `fca464a8…` for height 3). grobx 0.202.1 `0ac297af` runs through #2168's driver (`2258840b…`), and its plain F4 through `grobx-plain.sh` (`cf910c20…`). Threadripper PRO 5995WX, CCDs 1–4 reserved, CPUs 8–39, SMT siblings idle.

**Records:** [`research/2157-air-options/`](../../research/2157-air-options/README.md): `plan.py`, `jobs/`, `records.jsonl.gz`, `tables.md`.

**Issue:** #2157, M44 package D ([`MILESTONE-FOUR-HOUR-BARRIER.md`](../MILESTONE-FOUR-HOUR-BARRIER.md) §3 D, §4). It reads the candidates [`2148-air-gap.md`](2148-air-gap.md) ranked: [`1939-sparse-pair-leads.md`](1939-sparse-pair-leads.md), [`2177-ordered-row-insert.md`](2177-ordered-row-insert.md), [`1941-indexed-term-sort.md`](1941-indexed-term-sort.md) and [`1939-sparse-symbolic.md`](1939-sparse-symbolic.md). Z0 is [`m44-z0.md`](m44-z0.md).

## 1. Method

- **Arms.** `z0` and `z0h` are Z0. `main-default` is the build with no flags, every option off as at every preset. `main-<set>` adds the options' flags: `leads` (`--sparse-pair-leads`), `ordered` (`--ordered-row-insert`), `indexed` (`--indexed-term-sort`), `symbolic` (`--sparse-symbolic`), `ordered-indexed`, `leads-ordered-indexed` (*all three*) and `all-four`. `grobx-gb` is grobx's default, as in #2145. `grobx-plain` is the same driver with `signatures: false`, its public plain-F4 route.
- **Jobs**, all on the same reservation and mask, 600 s per attempt (300 s for `narrow`), interleaved with the arm order rotated:

  | Job | Label | Arms | Reps | Attempts | Flagged | Child wall |
  |---|---|---|--:|--:|--:|--:|
  | `cc7a08d70e78` | `air-main` | `z0` (heights 1, 2), `z0h`, default, leads, ordered-indexed, all three, grobx default, grobx plain | 7 | 483 | 0 | 2.19 h |
  | `0ee96ce5b598` | `air-single` | `z0h`, default, ordered, indexed, symbolic, all four | 7 | 378 | 0 | 2.05 h |
  | `ec76dc1caf53` | `air-stages` | `--stages`: `z0h`, default, leads, ordered-indexed, all three, all four | 3 | 162 | 0 | 0.79 h |
  | `54f6ce4a579f` | `narrow` | Cyclic-7 and Katsura-11 at 2³¹ − 1, `--engine f4`: `z0`, default, leads, ordered-indexed, all three, all four | 15 | 540 | 5 | 0.24 h |

  The rows are the AIR chain at heights 1–3 (`poseidon2-air-chain-{1,2,3}@babybear`; 314, 612 and 910 variables; `--engine adaptive`, route `Shipping(SparseCubic)` on every attempt) at 1, 8 and 32 workers. The five flagged attempts are Katsura-11 at 32 workers, one in each of five arms, all for a busy SMT sibling. That leaves those cells 14 pairs.
- **Statistics.** A cell is the median of clean attempts, on Zeebra's `call_ns` and grobx's `solve_ns`. A ratio is the median of per-repetition ratios inside one job, with `tools/bench_stats.py`'s paired 95% bootstrap interval. Every interval is within ±0.03 of its median unless shown.
- **The base is not Z0.** `7e10f19d` carries #1936's one-lcm pair update, which Z0 does not. Its Cyclic-7 regression (#2018) was fixed after this build, by #2201 (PR #2241, `e0dd04a2`). Option effects are therefore read against `main-default`, the same tree. Z0 ratios are reported for the 2× target and for the guard, and a guard cell the base explains is marked so (§4).
- **The harness control holds.** `z0` ÷ `z0h` on heights 1 and 2 is 0.99–1.02 at every count, so height 3's Z0 cells (`z0h`) stand.

## 2. Each option alone, against the defaults

`main-default` ÷ arm; above 1 the option is faster. Leads and ordered-indexed come from `air-main`; ordered, indexed, symbolic and all four from `air-single`. Each column has its own `main-default`, inside its own job.

| Height | Workers | leads | ordered | indexed | symbolic | ordered-indexed | all three | all four |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 1.32 | 1.33 | 1.07 | 1.08 | 1.47 | 2.25 | 2.66 |
| 1 | 8 | 1.33 | 1.33 | 1.07 | 1.08 | 1.48 | 2.31 | 2.66 |
| 1 | 32 | 1.31 | 1.33 | 1.07 | 1.06 | 1.47 | 2.27 | 2.61 |
| 2 | 1 | 1.64 | 1.24 | 1.05 | 1.08 | 1.32 | 2.72 | 3.36 |
| 2 | 8 | 1.66 | 1.25 | 1.06 | 1.06 | 1.33 | 2.82 | 3.31 |
| 2 | 32 | 1.65 | 1.25 | 1.05 | 1.06 | 1.33 | 2.79 | 3.29 |
| 3 | 1 | 2.02 | 1.19 | 1.05 | 1.07 | 1.25 | 3.30 | 4.19 |
| 3 | 8 | 2.07 | 1.19 | 1.05 | 1.05 | 1.26 | 3.52 | 4.07 |
| 3 | 32 | 2.05 | 1.19 | 1.04 | 1.05 | 1.25 | 3.44 | 4.11 |

- **The options compound.** Leads and ordered-indexed act on different stages, so all three come out near the product of the two: at height 3 and one worker, 2.02 × 1.25 = 2.53 against a measured 3.30. They do better than the product because each removes a fixed share of a call the other has already shortened. Symbolic adds 1.19–1.27× on top of all three.
- **The pair update's share grows with height**, and so does leads' gain, as #2148 predicted: 1.3× at height 1, 2.0× at height 3. Ordered insert does the reverse: its share falls as the pair update grows.
- **The laptop and dev reads hold on the bench host.** #1939 measured 1.29–1.31× and 1.57–1.67× for leads at heights 1–2; here it is 1.31–1.33× and 1.64–1.66×. #2177 measured 1.44–1.47× for ordered-indexed at height 1; here it is 1.47–1.48×.

## 3. Against Z0, the 2× target, and grobx

Z0 ÷ arm (paired, inside the job), call medians in seconds:

| Height | Workers | Z0 (s) | default (s) | all three (s) | all four (s) | Z0 ÷ default | Z0 ÷ all three | Z0 ÷ all four |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 2.086 | 1.779 | 0.791 | 0.669 | 1.17 | **2.64** | **3.12** |
| 1 | 8 | 1.921 | 1.794 | 0.775 | 0.679 | 1.07 | **2.48** | **2.82** |
| 1 | 32 | 1.968 | 1.778 | 0.785 | 0.682 | 1.11 | **2.51** | **2.90** |
| 2 | 1 | 14.565 | 9.217 | 3.377 | 2.736 | 1.58 | **4.31** | **5.27** |
| 2 | 8 | 11.576 | 9.073 | 3.226 | 2.749 | 1.27 | **3.58** | **4.22** |
| 2 | 32 | 12.611 | 9.088 | 3.253 | 2.763 | 1.38 | **3.88** | **4.57** |
| 3 | 1 | 42.340 | 23.696 | 7.184 | 5.649 | 1.79 | **5.90** | **7.53** |
| 3 | 8 | 31.932 | 23.077 | 6.564 | 5.662 | 1.38 | **4.85** | **5.58** |
| 3 | 32 | 36.039 | 23.379 | 6.795 | 5.691 | 1.54 | **5.31** | **6.33** |

Z0 and default are from `air-main`; all four's times and ratio are from `air-single`, against that job's own `z0h`.

- **The 2× target is met in every cell**, by all three alone and by all four. The narrowest margin is height 1 at 8 workers, 2.48 [2.47, 2.49].
- **Default ÷ Z0 is already 1.07–1.79×.** That is the work merged between `9b61b171` and `7e10f19d`, #1936 among it, and not any option here.
- **Workers do not help.** Every `main-*` arm is level across 1, 8 and 32 workers (all four: 0.669, 0.679, 0.682 s at height 1; 5.649, 5.662, 5.691 s at height 3). Z0 gains a little at 8 workers from its parallel symbolic stage, which `sparse_symbolic` replaces with a serial pass that is faster than it.
- **grobx.** All three ÷ grobx default is 7.1–7.5 (height 1), 10.1–10.8 (2) and 11.0–11.2 (3), down from Z0's 16–66. All four ÷ grobx default is about 6.3, 8.7 and 8.8 at one worker. Those come from medians in different jobs, so they are descriptive. The stretch target of at most 5× is missed at every height. grobx's plain F4 is faster than its default on these rows: 0.067, 0.192 and 0.384 s at one worker against 0.106, 0.313 and 0.643. All three ÷ plain is 10.2–11.8, 15.5–17.6 and 16.8–18.7. Each comparand cell is one session, so all of them stay descriptive (`m44-z0.md` §1.7 item 3).
- **Memory.** Solver peaks are unchanged or lower: per matched cell, the median paired peak ratio to the defaults is 0.96–1.00 for every option set. The worst attempt is 1.16, on leads (Cyclic-7, a 0.2 s row), under the §4 limit of 1.25. Peaks stay 2.3, 8.4–8.7 and 14.7 GiB at heights 1–3, because the basis still stores full-width terms.

## 4. Narrow guards

Conventional F4 (`--engine f4`), 15 pairs a cell (14 for Katsura-11 at 32 workers). Default ÷ arm and Z0 ÷ arm, above 1 the arm is faster:

| Row | Workers | default ÷ leads | default ÷ ordered-indexed | default ÷ all four | Z0 ÷ default | Z0 ÷ ordered-indexed | Z0 ÷ all four |
|---|--:|--:|--:|--:|--:|--:|--:|
| Cyclic-7 | 1 | 1.00 | 1.05 | 1.07 | *0.94* | 0.99 [0.98, 1.01] | 1.00 |
| Cyclic-7 | 8 | 1.00 | 1.18 | 1.17 | *0.86* | 1.01 | 1.01 |
| Cyclic-7 | 32 | 1.00 [0.98, 1.00] | 1.16 | 1.16 | *0.87* | 1.01 [0.99, 1.03] | 1.02 |
| Katsura-11 | 1 | 1.00 | 1.01 | 1.01 | 1.00 | 1.00 | 1.01 |
| Katsura-11 | 8 | 1.00 | 1.05 | 1.05 | 0.99 | 1.04 | 1.04 |
| Katsura-11 | 32 | 1.00 [0.97, 1.02] | 1.11 | 1.11 | 1.00 | 1.10 | 1.10 |

- **No option is slower than the defaults on either guard.** `sparse_leads` and `sparse_symbolic` install only above 32 variables, so on these rows they read level by construction (1.00). Ordered insert and the indexed sort are faster on both rows, up to 1.18×.
- **The base explains the Cyclic-7 guard failure.** `main-default` and `main-leads` are 1.15–1.17× slower than Z0 on Cyclic-7 (italic). That is #1936's regression (#2018 measured 1.167× at 8 workers), present in the base and fixed by #2201 after this build. It is not an option's effect: leads is 1.00 against the defaults there. With ordered-indexed the row is back to Z0 (0.99–1.01), and Katsura-11 is level or faster than Z0 in every arm.
- **Not read here:** M40's 24 guard rows (their default route is the signature engine, which these conventional-F4 options do not enter) and planted MQ-20. Poseidon2 R_P = 3, whose default route `Shipping(SparseHighDegree)` is conventional F4, is not read either. #2244 reads them before the defaults change.

## 5. Where the call goes now

Stage clocks (`air-stages`, three repetitions, `--stages`), height 3, one worker, seconds:

| Arm | call | symbolic | interreduction | pairs | criteria | update | other |
|---|--:|--:|--:|--:|--:|--:|--:|
| Z0 (`z0h`) | 42.88 | 17.51 | 1.32 | – | – | – | – |
| default | 23.62 | 2.08 | 1.32 | 11.40 | 0.99 | 2.34 | 0.15 |
| leads | 11.73 | 2.06 | 1.32 | 1.02 | 0.02 | 2.33 | 0.15 |
| ordered-indexed | 18.97 | 2.05 | 0.12 | 11.30 | 1.00 | 0.01 | 1.91 |
| all three | 7.17 | 2.03 | 0.11 | 1.01 | 0.02 | 0.01 | 1.91 |
| all four | 5.66 | 0.24 | 0.11 | 1.01 | 0.02 | 0.17 | 1.90 |

Elimination is 0.14–0.15 s and selection 0.12 s in every arm. Z0's route reports no remainder split (`m44-z0.md` §2.2).

- On the defaults, the pair update is 48% of the call at height 3. Leads takes it from 11.4 s to 1.0 s, 11×.
- Ordered insert moves work out of `update` (2.34 → 0.01 s) and interreduction (1.32 → 0.12 s) into `other` (0.15 → 1.91 s). `other` is the call less every named stage. With ordered insert it includes building the returned polynomials after the loop (#2177 §1). That attribution is inferred, not clocked. The net saving is 2.2 s of 3.8 s.
- **With all four on, the largest cost is `other`:** 1.90 s, 34% of a 5.66 s call. Next come the pair update, 1.01 s (18%), and symbolic, 0.24 s. Splitting `other` is the next AIR question (§6).

## 6. Decisions and what follows

| Option | Decision | Evidence |
|---|---|---|
| `F4Pairs::sparse_leads` | adopt (above 32 variables, as gated) | 1.31–2.07× over the defaults on AIR; level on both guards; basis identical |
| `F4Reduction::ordered_row_insert` | adopt | 1.19–1.33× on AIR; 1.01–1.18× on the guards |
| `F4Reduction::indexed_term_sort` | adopt (its four-variable width gate stays) | 1.04–1.07× on AIR alone; on the guards, together with ordered insert, 1.01–1.18×; peak unchanged |
| `F4Reduction::sparse_symbolic` | adopt (above 32 variables, as gated) | 1.05–1.08× alone, 1.19–1.27× on top of all three; level on the guards |

- **Indexed alone was not read on the guards.** It ran only in `air-single`, not in `narrow`. The guard evidence for it is the ordered-indexed pair. #1941 read it alone at 1.00× on Katsura-11, planted MQ-16 and Eco-12 (development figures).
- **#2244** turns the four defaults on and reads, before merging, the guard rows not read here: M40's guard rows, planted MQ-20, and Poseidon2 R_P = 3 on its conventional-F4 route. It runs them on a tree that carries #2201's fix.
- **No re-read is needed for these decisions.** Each is a ratio inside one tree. The Z0 target is met by arms in which `sparse_leads` replaces #1936's update above 32 variables, so #2201's change to that update does not touch them. `air-repeat` (`3a90dd66e05c`, staged, not run) would make the comparand cells scoreable. No decision here depends on it, so it is cancelled rather than rebuilt.
- **Next on the AIR chain:** split `other` (34% of the all-four call; most likely `ordered_row_insert`'s deferred polynomial build) (§5); then the pair update, which is still 18%.

## 7. Limits

- One session for every cell. The 2× target is met with wide margins (narrowest 2.48 [2.47, 2.49]), but a published speed claim needs nine pairs on a held-out row (plan §4), and that is #2161's.
- The all-four ÷ grobx ratios are cross-job medians, descriptive only.
- `grobx-plain` sets `signatures: false` in the request. That it changes grobx's route is inferred from its different clocks, not from a reported route.
- Height 3's Z0 cells come from `zeebra-z0h`, whose harness control here is 0.99–1.02.
