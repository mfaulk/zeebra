# M41 C: the stage table at 32 and 64 workers (#1733)

**Verdict:** reference. Package B's go rule is not met; package M's is met on three rows by a
proxy.
**Status:** done, 2026-12-09. On four workstation rows the signature route is 17–34× faster at
64 workers than at one on three and 2.6× on the fourth. From 32 to 64 workers the call gains
1.19–1.45× on those three and nothing on the fourth. Two things bound it. The parts outside the
elimination's team are 19–39% of the call at 32 workers and 24–40% at 64 on three rows, and
83–84% on bilinear 4×12. And the team parts themselves fall only 1.06–1.56× from 32 to 64
workers. Bookkeeping is the second one-thread part on bilinear 4×12 only (31% of the call); on
the other three rows it is 1–3%. Cache and dTLB miss rates do not move with the count, spreading
workers across CCDs is never faster, and 128 threads are no faster than 64 workers. Under the
dispatcher, Poseidon2 R_P = 3 spends 65–83% of its call on a signature attempt it abandons
(#1769), and the point task's conversion is 6.5 s at every count.
**Measured at:** Zeebra `8acc419b` (Z0, tag `measured/1732-z0`), `m34_matrix` built from a
`git archive` of that commit with `--release --features research-sigf4` in an empty target
directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Threadripper PRO 5995WX (64 cores, 8 CCDs,
502 GB), 2026-12-08 and 09, through `tools/bench-job`: 1 and 8 workers on CPUs 8–15 in
publication mode, 32 and 64 workers and 128 threads in a whole-box session in dev mode.
**Records:** [`research/1733-stage-table/`](../../research/1733-stage-table/README.md); every
table below is from its `tables.md`.

## 1. What was read

Five workstation rows of package A and one `T-PT1` row, under the discovery tier's explicit
limits (30 minutes, 64 GiB live), two repetitions:

| Row | Family | Route read |
|---|---|---|
| dense MQ-14, BabyBear | W31 | signature, forced |
| bilinear 4×12, BabyBear | W31 | signature, forced |
| MinRank (3, 2, 8, 2), GF(32003) | WS | signature, forced |
| dense MQ-13, Goldilocks | W64 | signature, forced |
| Poseidon2 R_F = 2, R_P = 3, Goldilocks | W64 | the dispatcher's (§8) |
| Poseidon2 R_F = 2, R_P = 2 point task, Goldilocks | `T-PT1` | the dispatcher's (§8) |

The stage clocks are the signature route's (`--engine sig --stages`), in M39 T's ten parts
(`docs/research/m39-t-scaling-attribution.md`). Three parts are the claim elimination's team:
phase A, the cascade and the redo pass. The other seven ran on the calling thread at M39. Since
M40 the symbolic stage and interreduction give part of their work to the team, and the clocks
do not split a part between the calling thread and the team. So "one-thread part" below means
a part outside the elimination's team, and §3 shows how far each still falls with the count.

Poseidon2 R_P = 3 was first read with the signature route forced. It stops on the live-byte
limit after 556–559 s at 8 workers, so dense MQ-13 is the 64-bit signature row.

## 2. The call and its occupancy

Seconds of the library call. ¹ marks a cell whose attempts were all flagged (#1762).

| Row | 1 | 8 | 32 | 64 | 128 threads | 1 ÷ 64 | 32 ÷ 64 |
|---|---:|---:|---:|---:|---:|---:|---:|
| bilinear 4×12 | 74.1 | 36.5 | 28.5 | 29.0 | 32.7 | 2.6 | 0.98 |
| MQ-14 | 267.5 | 47.1 | 18.3 | 15.3¹ | 15.2 | 17.4 | 1.19 |
| MinRank | 444.4 | 63.4 | 18.9 | 13.0¹ | 13.7 | 34.1 | 1.45 |
| MQ-13, Goldilocks | 123.4 | 18.1 | 5.9 | 4.3 | 4.4 | 28.8 | 1.38 |

Occupancy is the call's CPU seconds over (call seconds × threads):

| Row | 1 | 8 | 32 | 64 | 128 threads |
|---|---:|---:|---:|---:|---:|
| bilinear 4×12 | 0.99 | 0.44 | 0.19 | 0.15 | 0.18 |
| MQ-14 | 0.99 | 0.90 | 0.70 | 0.63 | 0.61 |
| MinRank | 0.99 | 0.96 | 0.84 | 0.74 | 0.71 |
| MQ-13, Goldilocks | 0.99 | 0.94 | 0.79 | 0.68 | 0.65 |

At 64 workers a quarter to a third of the thread-seconds are idle on the three rows that
scale, and 85% on bilinear 4×12.

## 3. The stages

Seconds at 1, 8, 32 and 64 workers. The full table, with the whole-box read at 8 and the
128-thread arm, is in `tables.md` §3.

| Part | bilinear 4×12 | MQ-14 | MinRank | MQ-13, Goldilocks |
|---|---|---|---|---|
| bookkeeping | 8.72 / 8.88 / 8.77 / 8.76 | 0.45 / 0.51 / 0.50 / 0.51 | 0.21 / 0.23 / 0.23 / 0.23 | 0.12 / 0.13 / 0.13 / 0.13 |
| symbolic | 3.09 / 0.94 / 0.99 / 1.08 | 11.77 / 2.16 / 1.89 / 1.91 | 9.78 / 1.94 / 1.69 / 1.68 | 2.90 / 0.57 / 0.57 / 0.59 |
| setup | 0.76 / 0.82 / 0.69 / 0.42 | 2.76 / 2.55 / 2.16 / 1.78 | 0.13 / 0.12 / 0.13 / 0.13 | 0.10 / 0.11 / 0.11 / 0.11 |
| phase A (team) | – / 6.69 / 2.18 / 1.77 | – / 31.40 / 9.32 / 7.59 | – / 51.75 / 13.33 / 8.30 | – / 14.37 / 3.78 / 2.39 |
| cascade (team) | – / 1.26 / 1.28 / 1.80 | – / 3.14 / 1.83 / 1.63 | – / 5.07 / 1.99 / 1.53 | – / 1.64 / 0.78 / 0.61 |
| redo pass (team) | – / 4.63 / 1.39 / 1.02 | 0 | 0 | 0 |
| serial pass | 55.62 / 12.04 / 12.51 / 13.56 | 205.37 / 0 / 0 / 0 | 406.67 / 0 / 0 / 0 | 112.84 / 0 / 0 / 0 |
| settle | 0.30 / 0.31 / 0.32 / 0.32 | 0.40 / 0.47 / 0.47 / 0.46 | 0 | 0 |
| interreduction | 5.44 / 0.82 / 0.26 / 0.17 | 46.72 / 6.80 / 2.06 / 1.40 | 27.53 / 4.02 / 1.21 / 0.84 | 7.42 / 1.20 / 0.44 / 0.34 |

At one worker the whole elimination is the serial pass. What the table shows:

- **Bookkeeping does not move with the count** on any row, and neither does settle.
- **The symbolic stage stops at 8 workers.** It falls 5–5.5× from 1 to 8 on three rows and
  then stays: 1.9 s on MQ-14 and 1.7 s on MinRank from 8 to 64.
- **Interreduction keeps falling**: 33× on MQ-14 and MinRank from 1 to 64.
- **Bilinear 4×12 keeps a serial pass** of 12.0–13.6 s at every count above one. It is the
  elimination work the claim team does not take on this row, and with bookkeeping it is 75–77%
  of the call at 32 and 64 workers.

## 4. The one-thread parts, ranked

Each part outside the elimination's team, largest first, as seconds and share of the call.

**32 workers**

| Row | All | First | Second | Third | Fourth |
|---|---:|---|---|---|---|
| bilinear 4×12 | 83% | serial pass 12.51 (44%) | bookkeeping 8.77 (31%) | symbolic 0.99 (3%) | setup 0.69 (2%) |
| MQ-14 | 39% | setup 2.16 (12%) | interreduction 2.06 (11%) | symbolic 1.89 (10%) | bookkeeping 0.50 (3%) |
| MinRank | 19% | symbolic 1.69 (9%) | interreduction 1.21 (6%) | other 0.31 (2%) | bookkeeping 0.23 (1%) |
| MQ-13, Goldilocks | 23% | symbolic 0.57 (10%) | interreduction 0.44 (7%) | bookkeeping 0.13 (2%) | setup 0.11 (2%) |

**64 workers**

| Row | All | First | Second | Third | Fourth |
|---|---:|---|---|---|---|
| bilinear 4×12 | 84% | serial pass 13.56 (47%) | bookkeeping 8.76 (30%) | symbolic 1.08 (4%) | setup 0.42 (1%) |
| MQ-14¹ | 40% | symbolic 1.91 (12%) | setup 1.78 (12%) | interreduction 1.40 (9%) | bookkeeping 0.51 (3%) |
| MinRank¹ | 24% | symbolic 1.68 (13%) | interreduction 0.84 (6%) | other 0.30 (2%) | bookkeeping 0.23 (2%) |
| MQ-13, Goldilocks | 30% | symbolic 0.59 (14%) | interreduction 0.34 (8%) | bookkeeping 0.13 (3%) | setup 0.11 (3%) |

The symbolic stage is the first one-thread part at 64 workers on the three rows that scale,
at 12–14% of the call. No single part outside the team is above 14% there.

### The team parts

The three team parts together, in seconds:

| Row | 8 | 32 | 64 | 128 threads | 8 ÷ 32 | 32 ÷ 64 |
|---|---:|---:|---:|---:|---:|---:|
| bilinear 4×12 | 12.54 | 4.85 | 4.59 | 6.47 | 2.58 | 1.06 |
| MQ-14 | 34.24 | 11.15 | 9.22 | 9.14 | 3.07 | 1.21 |
| MinRank | 56.67 | 15.32 | 9.84 | 10.38 | 3.70 | 1.56 |
| MQ-13, Goldilocks | 15.98 | 4.55 | 3.00 | 3.08 | 3.51 | 1.52 |

Four times the workers give 2.6–3.7× from 8 to 32, and twice the workers give 1.06–1.56× from
32 to 64. On MQ-14 at 64 workers the team parts are 9.2 s of a 15.3 s call: removing every
one-thread part would leave the call at 60% of what it is, and the team parts would still be
twice the 4.3 s that linear scaling from 8 workers gives. The cascade's waits grow with the
count on that row: 6,970 announcement waits at 8 workers, 54,020 at 32 and 124,405 at 64.

## 5. Hardware counters

User-mode counts over the whole process; PKI is per thousand instructions.

| Row | Count | Instructions per cycle | L1d misses PKI | Cache misses PKI | dTLB load misses PKI | Instructions (10¹²) |
|---|---|---:|---:|---:|---:|---:|
| bilinear 4×12 | 1 / 8 / 32 / 64 | 4.11 / 3.68 / 3.52 / 3.44 | 50.4 / 49.2 / 45.2 / 37.1 | 2.47 / 3.21 / 3.09 / 2.88 | 0.11 / 0.15 / 0.15 / 0.14 | 1.4 / 1.9 / 2.0 / 2.4 |
| MQ-14 | 1 / 8 / 32 / 64 | 2.84 / 2.53 / 2.41 / 2.28 | 48.7 / 48.7 / 46.6 / 40.1 | 2.33 / 2.36 / 2.28 / 2.18 | 0.26 / 0.26 / 0.25 / 0.22 | 3.8 / 3.8 / 3.9 / 4.5 |
| MinRank | 1 / 8 / 32 / 64 | 3.68 / 3.68 / 3.64 / 3.60 | 10.0 / 10.0 / 10.1 / 10.1 | 1.76 / 2.50 / 2.50 / 2.58 | 0.10 / 0.10 / 0.10 / 0.10 | 7.4 / 7.4 / 7.4 / 7.4 |
| MQ-13, Goldilocks | 1 / 8 / 32 / 64 | 3.93 / 3.96 / 3.85 / 3.79 | 13.5 / 13.5 / 13.6 / 13.6 | 2.16 / 3.07 / 2.84 / 3.18 | 0.13 / 0.12 / 0.13 / 0.12 | 2.3 / 2.3 / 2.3 / 2.3 |

- **Miss rates do not grow with the count.** dTLB load misses are 0.10–0.26 per thousand
  instructions at every count, and last-level cache misses 1.8–3.2. Nothing here supports huge
  pages, prefetch or placement work on rows of this size (peak 1.3–8.3 GiB), which is what the
  CPU review found on rows that fit L2 (`docs/research/cpu-performance-review.md`).
- **On MinRank and MQ-13 the work is the same at every count**: instructions are flat and
  instructions per cycle fall 2–4% from 1 to 64 workers. What those rows lose at 64 workers is
  occupancy (§2), not slower execution.
- **On bilinear 4×12 and MQ-14 instructions grow** by 71% and 18% from 1 to 64 workers while
  L1d misses per instruction fall, which is what waiting in user mode looks like.
- **The clock.** The busiest core the runner sampled is at 4.54 GHz at one worker and at
  3.93–3.99 GHz at 32 and 64, 12–13% lower. The runner's median counts a core while its worker
  is parked and is not a worker's clock.
- **128 threads.** Instructions per cycle fall to 1.53–2.27, and the call is 0.99–1.13 of the
  64-worker call. SMT gives these rows nothing.

## 6. Packed against spread

The same count on whole CCDs (the default placement) and on an equal share of every CCD:

| Row | Count | Packed (s) | Spread (s) | Spread ÷ packed |
|---|---:|---:|---:|---:|
| bilinear 4×12 | 8 | 36.1 | 36.9 | 1.02 |
| bilinear 4×12 | 32 | 28.5 | 28.8 | 1.01 |
| MQ-14 | 8 | 46.6 | 64.4 | 1.38 |
| MQ-14 | 32 | 18.3 | 20.5 | 1.12 |
| MinRank | 8 | 63.3 | 66.9 | 1.06 |
| MinRank | 32 | 18.9 | 19.6 | 1.04 |
| MQ-13, Goldilocks | 8 | 18.1 | 19.3 | 1.07 |
| MQ-13, Goldilocks | 32 | 5.9 | 6.1 | 1.03 |

Spread is never faster. It is 1–7% slower on three rows and 12–38% slower on MQ-14, where the
loss is in phase A (31.1 s packed, 45.6 s spread at 8 workers). The default stays.

## 7. Memory against the count

Peak resident size of the call, in GiB:

| Row | 1 | 8 | 32 | 64 | Growth from 1 to 64 | Growth ÷ peak at 64 |
|---|---:|---:|---:|---:|---:|---:|
| bilinear 4×12 | 0.85 | 1.19 | 1.27 | 1.28 | 0.43 | 34% |
| MQ-14 | 7.20 | 7.26 | 8.17 | 8.25 | 1.05 | 13% |
| MinRank | 3.24 | 3.71 | 4.02 | 4.04 | 0.80 | 20% |
| MQ-13, Goldilocks | 1.93 | 2.11 | 2.31 | 2.33 | 0.40 | 17% |

The growth from one worker to 64 stands in for per-worker state; the reply does not report
per-worker state itself. Poseidon2 R_P = 3 under the dispatcher peaks at 34.1, 35.4 and
36.6 GiB at 8, 32 and 64 workers.

## 8. The dispatcher's route

**The point task** (Poseidon2 R_P = 2 over Goldilocks; the dispatcher takes the signature
route and a Wiedemann conversion). Seconds:

| Count | Call | Occupancy | Basis | Conversion | of it: sequence | of it: certificate | Search |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 78.04 | 0.99 | 71.32 | 6.45 | 4.65 | 1.68 | 0.26 |
| 8 | 35.04 | 0.39 | 28.31 | 6.47 | 4.66 | 1.68 | 0.26 |
| 32 | 31.90 | 0.13 | 25.23 | 6.41 | 4.63 | 1.65 | 0.26 |
| 64 | 31.79 | 0.08 | 25.07 | 6.46 | 4.65 | 1.68 | 0.26 |

Conversion is on one thread: 6.4–6.5 s at every count, 20% of the call at 32 and 64 workers.
The basis stage gains 2.5× from 1 to 8 workers and 1.13× from 8 to 64. The point task's reply
carries no stage clocks for its signature run, so what holds the basis stage at 25 s is not
read here.

**Poseidon2 R_P = 3.** The dispatcher starts on the signature route, which stops on the
live-byte limit (126.6 GB asked against 68.7 GB), and finishes on F4. Seconds:

| Count | Call | Abandoned attempt | F4 | F4: forward | F4: backward |
|---|---:|---:|---:|---:|---:|
| 8 | 853.2 | 551.3 | 301.9 | 257.8 | 20.1 |
| 32 | 521.3 | 415.9 | 105.4 | 71.9 | 11.5 |
| 64¹ | 504.9 | 418.9 | 86.0 | 50.3 | 11.6 |

65–83% of the call is the attempt the dispatcher throws away, and that attempt does not get
shorter past 32 workers. With the route forced at 8 workers its symbolic stage alone is 253 s
of 559 s. Package A read this row at 128.7 s at 32 workers (flagged) with only a ceiling
stated, where the derived live share stops the attempt sooner. Filed as #1769.

## 9. The go rules

**Package B (#1734): not entered.** The rule is that bookkeeping is the first or second
one-thread part at 32 workers on two workstation rows. It is second on one, bilinear 4×12 (8.8 s,
31% of the call), and third or fourth at 1–3% on the other three. The laptop count that bounds
B at 1.34–1.41× was on Chandrasekhar-H 13; of the rows here only bilinear 4×12 has that shape.

**Package M (#1735): the rule is met on three rows, by a proxy.** The rule is per-worker state
of at least 15% of peak RSS at 64 workers on two rows. Growth in peak RSS from one worker to 64
is 34%, 20% and 17% of the 64-worker peak on three rows and 13% on MQ-14. Two cautions for
whoever enters M: the growth is 0.4–1.05 GiB on rows that peak at 1.3–8.3 GiB, and on the three
rows that meet the rule 45–79% of it is already there at 8 workers.

## 10. What bounds 32 and 64 workers

In order of what the table supports:

1. **The team parts stop scaling between 32 and 64 workers** (1.06–1.56×, §4), with occupancy
   at 0.63–0.74. This is the largest term on the three rows that scale.
2. **The symbolic stage** is the first one-thread part at 64 workers on those rows (12–14%)
   and does not fall past 8 workers.
3. **Bilinear 4×12's serial pass and bookkeeping** are 75–77% of its call. This is one row.
4. **The dispatcher's abandoned attempt** on Poseidon2 R_P = 3 (#1769), and **conversion** on
   the point task, each bound a `W64` or `T-PT1` row no stage of the signature route does.

## 11. What this does not support

- No clean 64-worker cell on MQ-14 or MinRank: both repetitions carry the park-thread flag
  (#1762). Their 128-thread cells are clean and agree within 6%.
- The whole-box job ran in dev mode (#1762), so its cells did not wait for a quiet box. The
  8-worker cells read in both sessions agree within 1.2%.
- Dense MQ-13 over Goldilocks has one repetition at 1 and 8 workers, and Poseidon2 R_P = 3 one
  at 8: the second lane job reached its time cap.
- The clocks do not split the symbolic stage or interreduction between the calling thread and
  the team.
- The frequency read is the runner's sampling, not a per-worker clock.
- No row above 37 GiB was read. The issue's question about rows of 100 GB is still open.
