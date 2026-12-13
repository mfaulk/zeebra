# M43 V: the pinned adoption read of the dependence stage's team (#1845, #1778)

**Verdict:** rejected: `dependence_workers` stays 1 in `FglmOptions::recommended()`. The gate's row does not move. With the flip, conversion at D = 16,807 at 32 workers is 0.986 [0.969, 0.987] of its 16-worker time against a bar of 0.75 (Z0 itself: 0.962), because that row takes the Wiedemann route, which never reads the switch. The guards hold: `flip ÷ z0` is 0.915–1.006 on every row and count read, and every digest and the peak are Z0's. Where the walk runs the team works: 0.92 of Z0 on Katsura-10 by default, and on the forced walk a stage of 26.6 s against 105.3 s on Katsura-13 and of 189 s on Katsura-14. The route's own team at 32 members is 1.09 slower than at 16. Under the border ceiling Katsura-14's walk completes three times at 5.3–5.8× its operators.
**Status:** M43 package V, bench-host stage, read done 2026-12-13; §1 was declared before any attempt. No default changes. The switch, the count and the development read are in [`m43-v-dependence-crew.md`](m43-v-dependence-crew.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `9b61b171` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`): every arm is that one binary under other flags. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. **Dev mode, pinned beside other sessions**: a ratio is paired inside one job, and absolute seconds are not quiet-box figures.
**Records:** [`research/1845-v-adoption/`](../../research/1845-v-adoption/README.md).
**Issue:** #1845, with #1778's border ceiling on Katsura-14.

## 1. Declared before the read

### 1.1 What is read, and with which binary

- **The candidate is a flag of Z0's binary.** `m34_matrix --dependence-workers 16` sets `FglmOptions::dependence_workers = 16` and nothing else (`examples/m34_matrix.rs` at Z0, `fglm_options`); Z0 holds #1922's one-team stage. That is the flip the laptop stage names: `dependence_workers: 1` to `16` in `FglmOptions::recommended()`. No candidate is built. The library caps the team at the process's available parallelism, which under `bench-job` is the cell's CPUs, so the flag is a team of 8 at 8 workers and of 16 at 16 and 32.
- **Where the switch is read.** `dependence_workers` is read in one place, `on_team` in `src/grobner/fglm/conversion.rs`, after the Wiedemann attempt has declined or been refused. A conversion that the Wiedemann route completes never reads it. The `dependence` clock that package A's table shows on the D = 16,807 row (71.1 s and 74.1 s, [`m43-a-z0.md`](m43-a-z0.md) §5) is that route's reconstruction and certificate (`scalar_certificate_ns` 73.2 s of the 74.1 s), which `wiedemann_workers` already puts on a team of 16; it is not the walk's dependence stage. The read therefore expects the flip to leave the gate's row where Z0 has it, and says so before reading it.
- **What would move that row** is read once beside it: `--wiedemann-workers 32`, the route's own team at the cell's 32 workers. It is not this package's flip and gets no verdict here.
- **Limits and command line** are package A's for each row: Z0's conversion job (`5bc0aab1256c`) for D = 16,807, M42's conversion jobs for Katsura-13 and -14 (`a0773ea59f70`, `97ddaf561c16`), the discovery tier's flags on all, through `research/1805-r-adoption/adoption_manifest.py`. The plan as code is `research/1845-v-adoption/plan.py`.

### 1.2 Rows, arms, repetitions

Arms: `z0` (no flag); `flip` (`--dependence-workers 16`); `ww32` (`--wiedemann-workers 32`); `walk` (`--conversion classical --border-ceiling 64G`, the walk on one thread); `teamN` (the same with `--dependence-workers N`); `walk-no-ceiling` (the forced walk without the ceiling).

| Job | Row | Workers | Arms | Repetitions | Estimate |
|---|---|---|---|--:|--:|
| `v-small` | Katsura-10, -11, -12 at 2⁶⁴ − 353 (D = 512 to 2,048) | 1, 8, 16, 32 | `z0`, `flip` | 5 | 10 min |
| `v-point` | `pt-poseidon2-rf2-rp3-s0@goldilocks` (D = 16,807) | 16, 32 | `z0`, `flip`; `ww32` at 32 | 3 | 86 min |
| `v-k13` | `conv-katsura-13@wide64` (D = 4,096) | 8, 16, 32 | `z0`, `flip`; `walk` at 8; `team8` at 8 and 16; `team16` at 16 and 32; `team32` at 32 | 3 | 27 min |
| `v-k14-w8` | `conv-katsura-14@wide64` (D = 8,192) | 8 | `team8` | 3 | 46 min |
| `v-k14-guard` | the same | 16 | `z0`, `flip` | 3 | 11 min |
| `v-k14-stop` | the same | 8 | `walk-no-ceiling` | 1 | 1 min |
| `v-k14-w16` | the same | 16 | `team8`, `team16` | 1 | 22 min |
| `v-point-w8` | the D = 16,807 row | 8 | `z0`, `flip` | 1 | 21 min |

- **The gate's row is package A's**, seed 0, whose 16- and 32-worker cells are Z0's (204.7 s and 211.8 s of conversion). The laptop stage named seed 1, M42's held-out row; Z0's record and limits are for seed 0.
- **The small rows are the ones the flip can move.** With #1835's rule Katsura-13, Katsura-14 and the D = 16,807 row take the Wiedemann route by default, so on them `flip` and `z0` run the same code and the pair reads the session's noise. The laptop stage found Katsura-10 on the walk by default. `v-small` reads the route and the pair at D = 512, 1,024 and 2,048, where the default may be the walk, at 1, 8, 16 and 32 workers. The rows are Z0's generator's (`small_base.py`).
- **The forced walk** carries `--border-ceiling 64G` on both Katsura rows: without it Katsura-13's walk peaks at 21 GiB at 8 workers and 38 GiB at 16 (M42 S) and would reach the tier's 64 GiB at 32, and Katsura-14's is stopped at 43 s (M42 O). `v-k14-stop` reads that stop once at Z0.
- **The border ceiling's last read** (#1778) is `v-k14-w8`: three attempts of the forced walk under the ceiling at 8 workers, judged as M42 O's was (peak RSS at most 6× the operators' bytes, the row completing in the discovery tier). Z0's arm without the ceiling does not finish construction, so the 1.05× construction bound has no denominator on this row.
- **Mode.** Every job has more than one worker or sits beside one that has, so all are dev mode on the reserved CCDs, *pinned beside other sessions*: publication mode's start check reads the machine's `load1`, which holds a job's own workers. A ratio is paired by repetition inside one job, arms rotated.

### 1.3 The gate, and how each part is judged

Plan §6, *V's adoption*: conversion at D = 16,807 at 32 workers takes at most 0.75 of its 16-worker time, the lex basis is the default route's, and no conversion row is slower than 1.02× of Z0. Carried over: peak memory at most 1.10× of Z0's cell.

- **32 ÷ 16** is read on the `flip` arm of `v-point`: the conversion clock (`fglm_ns`) at 32 workers over the same repetition's at 16, the median of three with the paired bootstrap's interval. The same ratio on `z0` is beside it. At or under 0.75 passes; over it the gate fails, and a failed gate is a reject.
- **Slower than 1.02×** is a row whose median `flip ÷ z0` of the conversion clock is above 1.02, on any row and count read. A median at or under 1.02 whose interval reaches past it is reported as such.
- **Memory** is the solver's peak RSS, `flip ÷ z0` paired, largest attempt over largest as M42 read it.
- **Digests.** Every arm of a row returns one lex digest, Z0's.
- **The laptop stage's own bar for the team** (not the plan's gate): on the forced walk the dependence stage at 16 members takes at most 0.85 of its time at 8, on Katsura-13 (`team16 ÷ team8` at 16 workers, three pairs) and Katsura-14 (one pair).
- Fewer than nine pairs is a read against a bound and no speed claim.

### 1.4 Budget and what gives way first

4 bench-session hours of child wall, hard. The estimates sum to 224 minutes. The jobs run in the table's order, each with an aggregate cap of about 1.15× its estimate, and a job is entered only while its cap fits what is left. What gives way first is the table's tail: `v-point-w8` (the pair at 8 workers, on a route the switch does not reach), then `v-k14-w16`. Not declared and not read: Katsura-14's walk at 32 workers; the forced walk at D = 16,807, which the laptop stage estimates at half an hour of dependence stage beside the construction of every operator; Katsura-15; Feistel-MiMC at 9 rounds, which takes the Wiedemann route in every arm M42 read. At the cap the read stops, and insufficient evidence is *defer*.

### 1.5 Amended at the first submit: the solver's wall on the short jobs

`bench-job submit` refused the first job: a job's aggregate cap may not be under one attempt's cap, the tier's 1,860 s. No attempt had run. The short jobs therefore lower the solver's wall, which no declared cell is expected to approach: 120 s on `v-small` and `v-k14-stop`, 600 s on `v-k13`, 400 s on `v-k14-guard`, 1,200 s on `v-k14-w16` and 900 s on `v-point-w8`. `v-point` and `v-k14-w8` keep the tier's 1,740 s. `v-k14-stop`'s cap is 300 s. Rows, arms, repetitions and order are unchanged. This amendment was committed a few minutes after `v-small` was resubmitted with its lowered wall, not before: the commit that should have preceded it was refused by the session's command filter and was made again while the job ran. Every other job was submitted after it.

### 1.6 Amended after `v-point`: the caps, and one corrective job

`bench-job` refuses an attempt once the job's child wall plus one attempt's cap passes the job's budget, so `v-point` (budget 5,900 s, attempt cap 1,860 s) stopped after 12 of its 15 cells with 4,238 s spent: the third repetition's three 32-worker cells were not run. Written when those 12 cells had been seen and before any other job was submitted:

- **One corrective job, `v-point-fix`:** the three missing cells (`z0`, `flip`, `ww32` at 32 workers, one repetition), solver wall 600 s. Its `flip ÷ z0` and `ww32 ÷ z0` are a third pair inside one job. Its 32-worker cells are paired with the third repetition's 16-worker cells of `v-point` for 32 ÷ 16; that pair is across two jobs on one reservation and is marked so.
- **The remaining jobs' caps** become the estimate with a margin plus one attempt's cap (`plan.py`), and `v-k14-w8` lowers its solver wall to 1,300 s so that three attempts fit a cap. Rows, arms and repetitions are unchanged. The four hours are kept by the order: a job is entered only while its estimate fits what is left of them.

## 2. The read

Nine jobs, 185 attempts, 184 complete, 3.66 hours of child wall, all dev mode on CPUs 8–39 with the load on the other CPUs between 0 and 64. The one attempt that did not complete is the stop `v-k14-stop` was run to read. Every declared job ran; nothing gave way. Full tables: [`research/1845-v-adoption/tables.md`](../../research/1845-v-adoption/tables.md). Every ratio is the median of the per-repetition ratios with the paired bootstrap's 95% interval; fewer than nine pairs is a read against a bound and no speed claim.

### 2.1 The gate's row, D = 16,807

`pt-poseidon2-rf2-rp3-s0@goldilocks`, the conversion clock in seconds. Every attempt takes the Wiedemann route (one operator, 33,613 products) and returns the lex digest `5a19eea56abd`.

| Workers | `z0` | `flip` | `flip ÷ z0` | Pairs | `ww32` | Peak (GiB) |
|--:|--:|--:|---|--:|--:|--:|
| 8 | 296.5 | 298.3 | 1.006 | 1 | – | 7.5 |
| 16 | 206.1 | 202.3 | 0.993 [0.982, 1.013] | 3 | – | 7.6 |
| 32 | 196.8 | 199.5 | 1.000 [0.968, 1.048] | 3 | 216.7 | 7.6 |

| 32 ÷ 16, paired by repetition | Conversion | Sequence | Certificate |
|---|---|---|---|
| `flip` | **0.986** [0.969, 0.987] | 0.998 | 0.962 |
| `z0` | 0.962 [0.954, 1.000] | 0.970 | 0.949 |

- **The gate is not met: 0.986 against 0.75.** Three pairs; the two inside `v-point` are 0.969 and 0.987, and the third (0.986) pairs `v-point-fix`'s 32-worker cell with `v-point`'s 16-worker cell of the same repetition (§1.6). Every pair is over 0.96.
- **The flip does nothing here, as §1.1 said it could not.** `flip` and `z0` run the same code on this row and read 0.993, 1.000 and 1.006 of each other, with pairs from 0.968 to 1.048: that spread is the session's.
- **The 74 s that package A's table calls dependence is the Wiedemann certificate** (66–74 s here, with 0.9 s of reconstruction), already on the route's team of 16. Package A's two cells read 32 ÷ 16 as 1.03; these three pairs read 0.96 on the same binary.
- **The route's own team at 32 members is slower than at 16.** `ww32 ÷ z0` at 32 workers is 1.094 [1.052, 1.121] on three pairs inside a job: the sequence 1.081 and the certificate 1.104. So the 0.75 is not reached by raising `wiedemann_workers` either; with a team a product, 32 members cost more than they return. That is the 32-member cell #1969 lists as never read, and its hypothesis (a team parked between products) is what remains for this bar.
- 16 ÷ 8 on the same row is 0.69 (206.1 s against 296.5 s, one read at 8).

### 2.2 The rows the flip can move

Katsura-10, -11 and -12 at 2⁶⁴ − 353, the default route, five pairs a cell.

| Row | D | Route at 1 worker | at 8, 16, 32 | `flip ÷ z0` at 1 | at 8 | at 16 | at 32 |
|---|--:|---|---|---|---|---|---|
| Katsura-10 | 512 | Wiedemann | **Classical** | 0.999 | **0.915** [0.906, 0.924] | **0.924** [0.915, 0.929] | **0.925** [0.903, 0.940] |
| Katsura-11 | 1,024 | Wiedemann | Wiedemann | 0.997 | 0.997 | 0.995 | 1.005 |
| Katsura-12 | 2,048 | Wiedemann | Wiedemann | 0.990 | 1.001 | 1.000 | 1.001 [0.996, 1.350] |

- **One row of those read reaches the walk by default: Katsura-10 at 8 workers and more.** There the flip is 8% faster on every pair (0.903–0.940), on a conversion of 0.3 s whose dependence stage goes from 0.22 s to 0.19 s.
- Every other cell takes the Wiedemann route in both arms and reads 0.990–1.005. Katsura-12 at 32 workers has one pair at 1.350 on that route, where the two arms run the same code.
- On the route the flip does not touch, more workers are slower by default on these quotients: 16 ÷ 8 is 1.13 on Katsura-11 and -12, and 32 ÷ 16 is 1.05–1.08 on Katsura-11, -12 and -13 (`tables.md` §3).

### 2.3 Katsura-13 and -14: the default route, and the forced walk on its team

`flip ÷ z0` on the default route (Wiedemann in every attempt), the conversion clock:

| Row | Workers | `z0` (s) | `flip ÷ z0` | Pairs |
|---|--:|--:|---|--:|
| Katsura-13 (D = 4,096) | 8 | 17.2 | 0.997 [0.989, 0.997] | 3 |
| | 16 | 12.4 | 0.997 [0.981, 1.012] | 3 |
| | 32 | 13.1 | 0.999 [0.998, 1.003] | 3 |
| Katsura-14 (D = 8,192) | 16 | 87.7 | 1.000 [0.983, 1.005] | 3 |

The forced walk under `--border-ceiling 64G`, seconds; the stage is the walk's dependence stage:

| Row | Workers | Arm | Conversion | Operators | Stage | Peak (GiB) | Attempts |
|---|--:|---|--:|--:|--:|--:|--:|
| Katsura-13 | 8 | `walk` (one thread) | 152.4 | 46.3 | 105.3 | 5.6 | 3 |
| | 8 | `team8` | 73.3 | 45.8 | 26.6 | 5.5 | 3 |
| | 16 | `team8` | 52.5 | 25.1 | 26.5 | 8.5 | 3 |
| | 16 | `team16` | 44.9 | 24.9 | 19.2 | 8.5 | 3 |
| | 32 | `team16` | 50.1 | 22.5 | 26.8 | 8.4 | 3 |
| | 32 | `team32` | 46.1 | 21.6 | 23.5 | 8.4 | 3 |
| Katsura-14 | 8 | `team8` | 856.7 | 665.5 | 189.5 | 26.0 | 3 |
| | 16 | `team8` | 764.1 | 573.8 | 187.8 | 27.4 | 1 |
| | 16 | `team16` | 720.6 | 585.9 | 131.5 | 29.8 | 1 |

| Stage ratio, paired inside a job | Katsura-13 | Katsura-14 |
|---|---|---|
| `team8 ÷ walk` at 8 workers | 0.254 [0.253, 0.263], 3 pairs | not read here; 189.5 s against M42 O's 867.5 s on one thread |
| `team16 ÷ team8` at 16 workers | **0.724** [0.721, 0.727], 3 pairs | **0.700**, 1 pair |
| `team32 ÷ team16` at 32 workers | 0.883 [0.846, 0.946], 3 pairs | not read |
| `team16` at 32 workers ÷ at 16 | 1.391 [1.016, 1.450], 3 pairs | not read |

- **The laptop stage's bar for the team is met on both rows**: sixteen members take 0.72 and 0.70 of eight's time, against 0.85. With a team a product M42 S read 0.84 on Katsura-13.
- **Eight members take a quarter of one thread's stage** on Katsura-13 (26.6 s against 105.3 s); a team a product took 30.7 s in M42 S's read.
- **A team of 16 is slower on 32 CPUs than on 16**: the Katsura-13 stage is 26.8 s at 32 workers and 19.2 s at 16, pairs 1.016, 1.391 and 1.450. That is the flip's own cell at 32 workers, since the flip is 16 members. The laptop stage named a job waiting on its slowest member as the first thing to look for at 32; this read does not say whether that is the cause. A team of 32 there reads 23.5 s, still over the 16-worker cell.
- **The walk is not a route to prefer at these sizes.** On its best team it converts Katsura-13 in 44.9 s where the default route takes 12.4 s, and Katsura-14 in 720.6 s against 87.7 s. Operator construction is the larger part and is not the team's: 665 s of Katsura-14's 857 s at 8 workers.
- Every walk attempt returns the default route's digest: `0db8cc0c4398` on Katsura-13 and `ae892d2f132f` on Katsura-14.

### 2.4 Memory and digests

- **Digests.** Six rows completed an attempt, and each returned one lex digest from every arm at every count (`tables.md` §5).
- **Peak memory**, the solver's peak RSS, `flip ÷ z0`: the median paired ratio is 0.983–1.007 on every cell. Largest attempt over largest it is 0.998–1.001 on the D = 16,807 row, Katsura-13 and Katsura-14, and 0.999–1.017 on Katsura-10 where the team runs.
- **Three cells of the small rows are outside 1.10 on their largest attempt, in both directions, on the route the switch does not reach**: Katsura-11 at one worker 1.78 (0.17 GiB against 0.10) and at 8 workers 0.54 (0.10 against 0.18), Katsura-12 at 32 workers 0.79. Each is a peak under 0.4 GiB that moves from attempt to attempt, and it falls on `z0` as often as on `flip`. It is the Wiedemann route's own, not the flip's.

## 3. The border ceiling on Katsura-14 (#1778)

| Arm, 8 workers | Outcome | Operators' bytes | Peak RSS (GiB) | Peak ÷ operators | Operators (s) | Process wall (s) |
|---|---|--:|--:|--:|--:|--:|
| forced walk, no ceiling | stopped at the tier's 64 GiB RSS limit after 40 s, ×1 | – | over 64 | – | – | – |
| forced walk, `--border-ceiling 64G`, `team8` | complete ×3 | 4,829,747,536 | 23.7, 25.3, 26.0 | 5.27, 5.62, **5.78** | 647–668 | 867–888 |

- **Peak RSS is under 6× the operators on all three attempts**, where M42 O's single read was 6.24× (28.1 GiB). The row completes in the discovery tier each time, in half the tier's wall.
- **At 16 workers the peak is over 6×**: 6.08× on `team8` and 6.62× on `team16`, one attempt each. M42 O's gate is stated at 8 workers. On Katsura-13 under the ceiling the peak is 5.2–5.3× at 8 workers and 8.0–8.1× at 16 and 32, on operators of 1.13 GB.
- **The construction bound has no denominator here**: Z0 without the ceiling does not finish construction. M42 O read 0.954 on Katsura-13.
- The stopped attempt was flagged by dev mode for foreign load, which does not bear on a memory stop.
- The arm carries the dependence team, which M42 O's did not; the two were not read apart.
- This is the read #1778 left open, and its bound is met where its gate states it. The ceiling stays opt-in here: its default is #1778's to change, and this package's flip is not that switch.

## 4. Verdict

| Gate | Result | Deciding figure |
|---|---|---|
| Conversion at D = 16,807 at 32 workers at most 0.75 of its 16-worker time | **not met** | 0.986 [0.969, 0.987] with the flip, 3 pairs; Z0 0.962 |
| The lex basis is the default route's | met | one digest a row, every arm and count |
| No conversion row slower than 1.02× of Z0 | met | medians 0.915–1.006 on six rows. The interval reaches past 1.02 on five cells, each one where the two arms run the same code: the largest are 1.350 (Katsura-12 at 32) and 1.049 (Katsura-10 at one worker) |
| Peak at most 1.10× of Z0's | met where the switch is read | 0.998–1.017; three small cells outside on the other route, in both directions (§2.4) |

- **Rejected.** A failed gate is a reject, and the first line fails with every pair over 0.96. `dependence_workers` stays 1 in every preset; there is no flip pull request.
- **The gate could not have been met by this switch.** It is stated on a row that takes the Wiedemann route, and `dependence_workers` is read only on the classical walk. #1969 says the same of #1845 and carries this bar for the Wiedemann side. This read adds that raising `wiedemann_workers` to 32 as the route stands makes the row 9% slower.
- **What the read says of the switch on its own rows**, for whoever poses its gate again: it is faster wherever the walk ran (0.92 on the one default cell, a quarter of the stage on the forced walk), sixteen members pay over eight (0.72, 0.70), and it changes no digest and no peak. Against it: a team of 16 on 32 CPUs is 1.4× slower than on 16 on Katsura-13, and among the rows read only Katsura-10 reaches the walk by default.

## 5. Limits of this read

- Dev mode, pinned beside other sessions, on every cell. Three pairs a cell on the gate's row and on Katsura-13, five on the small rows; one read at 8 workers on the gate's row and one pair on Katsura-14's teams. None is a speed claim.
- The third 32 ÷ 16 pair on the gate's row is across two jobs (§1.6).
- The candidate is a flag of Z0's binary, not a build of a flipped tree.
- `m34_matrix` passes the flag to the library, which caps the team at the cell's CPUs. A library caller with fewer threads to give than `dependence_workers` would get the larger team; the `zeebra` adapter caps it at the call's workers.
- Not read: Katsura-14's walk at 32 workers; the forced walk at D = 16,807; Katsura-15; Feistel-MiMC at 9 rounds; a quotient on which the Wiedemann attempt declines for a reason other than density, where the walk is the fallback at any size; the border ceiling at a ceiling near 6× the operators; the walk's coefficient for the routing rule (#1968), for which the stage clocks of §2.3 are the pinned figures.
- **Bench hours:** 3.66 of the 4 hours of child wall, in nine dev-mode jobs between 09:31 and 13:27 UTC. The reservation of CCDs 1–4 was released at the end.
