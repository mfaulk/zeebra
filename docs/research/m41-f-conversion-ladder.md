# M41 F: order conversion and one point at quotient dimension 4,096–19,683 (#1452)

**Verdict:** reference. Dense conversion stops at D = 8,192 in operator construction, on memory; the point task stops at D = 16,807 in the Wiedemann scalar sequence, on one thread.
**Status:** done, 2026-12-09. Katsura-13 (D = 4,096) converts inside the 64 GiB tier; Katsura-14 (D = 8,192) does not at any worker count, and completes under the 256 GiB tier at 8 workers in 1,286 s with a 117 GiB peak. Operator construction's memory grows with the worker count and is about 26× its output. The classical walk's dependence stage and the Wiedemann route's scalar sequence take the same time at every count. Sparse rows are a different regime: Feistel-MiMC at 9 rounds (D = 19,683) converts in 7.7 s. Every returned point passes the independent verifier. Katsura-15, Katsura-16 and Cyclic-10 were not run. No comparand pipeline was run; the best eligible baseline stays with #1764.
**Measured at:** Zeebra `8548a407` (the first ladder job at `254a8dc5`), `--release` with `research-sigf4`, Threadripper PRO 5995WX (64 cores, 502 GB), CPUs 8–23 reserved, publication mode, one attempt a cell, 2026-12-09.
Records: [`research/1452-conversion-ladder/`](../../research/1452-conversion-ladder/).

## 1. What was run

`m34_matrix --engine adaptive --stages` under the campaign's tiers: `--task lex` (`T-GB-conv`: the grevlex basis, then FGLM to the lex basis) on Katsura at 2⁶⁴ − 353 and on Feistel-MiMC at 2⁶⁴ − 59, and `--task point` (`T-PT1`: one verified point) on the permutation rows. The discovery tier is 30 minutes and 64 GiB; the selected tier is 4 hours and 256 GiB. Each tier sets the conversion's operator and span bytes and a quotient-dimension cap of 40,000.

A completed basis is not a completed conversion, and neither is a completed point task; the tables keep the three clocks apart.

## 2. A cap the tiers did not move

At `254a8dc5` Katsura-13 and Katsura-14 both stopped in operator construction on `BorderBatchExceeded { reason: "reducer entries", limit: 20000000 }`. That count is fixed in `BorderBatch::recommended`, and neither `--conversion-mb` nor a stated ceiling changed it, so the conversion stopped at D = 4,096 whatever the tier. The runner now bounds the border batch by the conversion bytes, at 16 bytes an entry (`8548a407`, with its test), and every row below is read with that. The library's own derived limits still leave the count as it is (#1778).

## 3. The dense ladder

Katsura, `T-GB-conv`. Wiedemann declined on every row (`DenseOperator`), so the route is the classical walk.

| Row | D | Tier | Workers | Outcome | Call (s) | Basis (s) | Operators (s) | Dependence (s) | Operators (GiB) | Peak RSS (GiB) |
|---|--:|---|--:|---|--:|--:|--:|--:|--:|--:|
| Katsura-13 | 4,096 | discovery | 1 | complete | 319.5 | 18.7 | 199.6 | 100.7 | 1.05 | 4.4 |
| Katsura-13 | 4,096 | discovery | 4 | complete | 162.6 | 5.0 | 56.5 | 100.6 | 1.05 | 12.7 |
| Katsura-13 | 4,096 | discovery | 16 | complete | 129.6 | 2.1 | 26.2 | 100.6 | 1.05 | 36.7 |
| Katsura-14 | 8,192 | discovery | 1 | wall, in operator construction | 1,740.5 | 132.9 | 1,605.9 | | | 20.4 |
| Katsura-14 | 8,192 | discovery | 4 | memory ceiling, in operator construction | 77.1 | 39.7 | 35.1 | | | 54.4 |
| Katsura-14 | 8,192 | discovery | 16 | killed by the RSS guard 12 s into the conversion | | | | | | 68.9 |
| Katsura-14 | 8,192 | selected | 8 | complete | 1,286.3 | 25.8 | 460.6 | 797.8 | 4.50 | 116.7 |
| Katsura-14 | 8,192 | selected | 16 | memory ceiling, in operator construction | 88.8 | 16.1 | 70.4 | | | 198.0 |

The 1- and 4-worker rows and the selected-tier rows also state the tier's ceiling, which arms the conversion's resident check and turns the guard's kill into a typed stop naming the stage.

- **Operator construction is the stage that stops the ladder, and it stops on memory.** Its peak is 4.4, 12.7 and 36.7 GiB at 1, 4 and 16 workers for 1.05 GiB of operators at D = 4,096, and 117 GiB at 8 workers for 4.5 GiB at D = 8,192. More workers make it faster and larger, so the 64 GiB tier has no count that completes D = 8,192: one worker runs out of time and four run out of memory (#1778).
- **The dependence stage is serial.** 100.6 s at every count on Katsura-13, 798 s on Katsura-14: 7.9× for twice the dimension. At 16 workers it is 79% of Katsura-13's conversion (#1779).
- **The basis is not the cost.** It is 2–26 s at 8 and 16 workers on these rows, 2% or less of the calls that complete at those counts.
- **Not run:** Katsura-15 (D = 16,384), Katsura-16 and Cyclic-10. #1452 promotes a rung when the one below completed with 4× headroom in wall and 2× in memory; Katsura-14 has 11× and 2.2× at 8 workers under the selected tier, so Katsura-15 was admissible. It was not entered because the growth from 13 to 14 (about 7× the memory per worker and 8× the dependence time) puts it at a memory or wall stop in the same stage, and the attempt would have taken 4 of the package's 6 hours to say so. That is a projection, not a reading.

## 4. Sparse rows and the point task

| Row | Task | D | Workers | Outcome | Call (s) | Basis (s) | Conversion (s) | Sequence (s) | Search (s) | Peak RSS (GiB) | Point |
|---|---|--:|--:|---|--:|--:|--:|--:|--:|--:|---|
| Feistel-MiMC, 8 rounds | conv | 6,561 | 16 | complete | 1.0 | 0.0 | 1.0 | 0.4 | | 0.03 | |
| Feistel-MiMC, 9 rounds | conv | 19,683 | 16 | complete | 7.7 | 0.0 | 7.7 | 3.9 | | 0.04 | |
| Feistel-MiMC, 3 rounds | point | 27 | 1, 8, 16 | complete | 0.0 | 0.0 | 0.0 | | 0.0 | 0.01 | verified |
| Poseidon2 R_P = 2, KoalaBear, seed 0 | point | 729 | 1, 8, 16 | complete | 1.2 | 0.9 | 0.3 | 0.2 | 0.0 | 0.10 | none in the base field |
| Poseidon2 R_P = 2, KoalaBear, seed 1 | point | 729 | 1, 8, 16 | complete | 1.2–1.3 | 0.9 | 0.3 | 0.2 | 0.0 | 0.10 | verified |
| Poseidon2 R_P = 2, Goldilocks | point | 2,401 | 1 | complete | 79.2 | 71.9 | 7.0 | 5.0 | 0.3 | 4.2 | verified |
| Poseidon2 R_P = 2, Goldilocks | point | 2,401 | 8 | complete | 36.1 | 28.9 | 7.0 | 5.1 | 0.3 | 4.5 | verified |
| Poseidon2 R_P = 2, Goldilocks | point | 2,401 | 16 | complete | 32.6 | 25.4 | 6.9 | 5.0 | 0.3 | 4.6 | verified |
| Poseidon2 R_P = 3, Goldilocks | point | 16,807 | 16 | wall, in the Wiedemann sequence | 1,741.9 | 641.4 | 1,100.6 | 1,098.5 | | 34.6 | |

All of these take the Wiedemann route except the 27-dimensional row. "Verified" is `tools/permutation_models.py` accepting the point on the original statement and rejecting every one-coordinate mutation of it; that code shares no evaluation with the equations. A verified point does not certify a complete solution list.

- **Dimension alone does not stop a sparse conversion.** Feistel-MiMC at D = 19,683 is past every dense rung here and takes 7.7 s and 40 MiB: one operator, read as a sparse matrix.
- **The scalar sequence is serial.** 5.0 s at 1, 8 and 16 workers at D = 2,401. The plan asks that the Krylov step's worker count be chosen by measurement; the measurement is that the count does not reach it.
- **Poseidon2 R_P = 3 at Goldilocks stops in that sequence.** It had made 25,024 of about 33,600 products when the wall came, 44 ms each on one thread against an operator of 24.4 million entries. The whole sequence would be about 1,480 s, after 641 s of basis on 16 workers: the row is one serial stage away from fitting the tier (#1779).
- The basis is 78–91% of the Goldilocks R_P = 2 call and scales 2.8× from 1 to 16 workers; the conversion does not scale at all.

## 5. The solving read

M41's solving read asks F to return a verified point on a held-out row of two families, one of them R7 or R8, against the best eligible baseline, or to name the stage that stops it.

- Verified points: Feistel-MiMC at 3 rounds, Poseidon2 R_P = 2 at Goldilocks and at KoalaBear (seed 1). These are R7 rows of two primitives. None is held out: package A read the same rows at 1 and 8 workers.
- The stage that stops the next rung is named: the Wiedemann scalar sequence at D = 16,807.
- No baseline was run. No comparand pipeline exists for a `T-PT1` row in this repository, and #1764 carries that item from package A.

## 6. What follows

- #1778: bound operator construction's memory, so Katsura-14 fits the 64 GiB tier.
- #1779: put the scalar sequence's operator–vector product on the team, and say whether the dependence stage can follow.
- #1233 (read the last operator off a stable staircase) is unchanged by this read: Wiedemann declined on Katsura as `DenseOperator`, which is the routing rule that issue re-derives.

The package used about 1.6 of its 6 bench-host hours.
