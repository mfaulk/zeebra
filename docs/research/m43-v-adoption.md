# M43 V: the pinned adoption read of the dependence stage's team (#1845, #1778)

**Verdict:** pending: declared, not yet read.
**Status:** M43 package V, bench-host stage, declared 2026-12-13 before any attempt. The switch, the count and the development read are in [`m43-v-dependence-crew.md`](m43-v-dependence-crew.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `9b61b171` (Z0, tag `measured/1908-z0`), `--release`, package A's frozen `m34_matrix` (SHA-256 `61f7bcd6…`): every arm is that one binary under other flags. Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle.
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
