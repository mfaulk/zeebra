### 13.7 The frontier, with the comparand column

M42's table (M42 §13.7) with package F's campaign beside it
([`m43-f-frontier.md`](research/m43-f-frontier.md) §2). **Nothing in this table was read at the
final tree.** F ran at `b49e7e85` (tag `measured/1910-f`), `main` after the three flips; the
final tree differs from it in no default. Zeebra at 32 workers, staged; a comparand at the count
it was fastest at on the rung below; the selected tier (4 hours, 256 GiB); twelve jobs, all
publication mode; **one attempt a cell, so no time here is a speed claim** (plan §6). A
comparand's time is its engine's own clock.

| Family, field | Largest rung completed through M42 | M43's rung | Zeebra | grobx | msolve | Counts for §7 |
|---|---|---|---|---|---|---|
| R3 dense MQ, 2³¹ − 1 | 15 | 16 | **completed**, 904.8 s, 174.9 GiB | not attempted | not attempted | no: no comparand outcome |
| R3 dense MQ, BabyBear | 15 | 16, held | not entered | – | – | unattempted |
| R3 dense MQ, Goldilocks | 15 | 16 | **completed**, 2,168.3 s, 184.0 GiB | not attempted | refuses the field | no: grobx not attempted |
| R3 dense MQ, 2⁶⁴ − 59 | 15 | 16, held | not entered | – | – | unattempted |
| R3 planted MQ, 2³¹ − 1 | 20 | 22 | **completed**, 74.2 s, 6.4 GiB | at 32: **completed**, 77.1 s, 1.2 GiB | at 16: **completed**, 208.0 s, 1.6 GiB | **yes** |
| R3 planted MQ, 64-bit | 18 | 20, selected | not entered | – | – | unattempted |
| R3 planted MQ, GF(31) | 22 | 24 | **completed**, 265.6 s, 12.5 GiB | at 32: **completed**, 193.4 s, 5.1 GiB | at 32: **completed**, 1,332.2 s, 10.8 GiB | **yes** |
| R6 bilinear, 31-bit | 8×8 at BabyBear (M42, selected tier) | 9×9 at BabyBear | **time stop** at the wall, 104.8 GiB (flagged) | at 16: stopped by the campaign's budget at 5,655 s; not a tier outcome | at 32: **time stop** at the wall, 131.1 GiB | no: not completed |
| R6 bilinear, 64-bit | 7×7, 4×12 | 8×8 at Goldilocks | **completed**, 4,929.0 s, 32.3 GiB | not attempted | refuses the field | no: grobx not attempted |
| R5 MinRank d=3, GF(32003) | q = 9 (M42, selected tier) | q = 10 | not entered: no verified input (#1451) | – | – | unattempted |
| R5 MinRank d=2, GF(32003) | q = 10 | q = 11 | **completed**, 7.2 s, 3.8 GiB | at 8: **completed**, 11.9 s, 2.6 GiB | at 32: **completed**, 114.9 s, 1.0 GiB | **yes** |
| R5 MinRank d=2, 2³¹ − 1 | q = 10 | q = 11, selected | not entered | – | – | unattempted |
| R7 Poseidon2 R_F=2, Goldilocks | R_P = 3 | R_P = 4 | **time stop** at the wall, 53.4 GiB | at 16: **time stop** at the wall, 16.5 GiB | refuses the field | no: not completed |
| R7 Poseidon2 R_F=2, KoalaBear | R_P = 3 | R_P = 4, selected | not entered | – | – | unattempted |
| R7 Poseidon2 R_F=2, 2³¹ − 1 | R_P = 0 | R_P = 2 | not entered | – | – | unattempted |
| R7 Feistel-MiMC, 2⁶⁴ − 59 | 9 rounds | 10 rounds (lex) | **completed**, 69.2 s, 0.1 GiB | not attempted | not entered: the arm reads `T-GB` rows | no: grobx not attempted |
| R8 Poseidon2 AIR chain, BabyBear | height 1 | height 3 | **completed**, 23.5 s, 14.8 GiB | at 16: driver error, `input exceeds the 8 MiB driver limit` | at 32: **completed**, 52.9 s, 13.2 GiB | see below |
| | | height 4 | **completed**, 54.1 s, 33.5 GiB | not entered (the ladder rule) | at 32: **completed**, 114.9 s, 30.1 GiB | no: grobx not entered |

- **Three families complete a rung above M42's table with both comparands' outcomes on it**:
  planted MQ at 2³¹ − 1 (22 variables), planted MQ at GF(31) (24) and MinRank d=2 at GF(32003)
  (q = 11). Each was checked against M42's row: M42 has 20, 22 and q = 10 as the largest rung
  completed and the next rung *not entered*. On all three grobx and msolve complete too, and
  Zeebra's and grobx's `reduced-basis-v1` digests are equal.
- **The AIR chain would be a fourth, by plan §6's wording.** Zeebra and msolve complete height
  3; the pinned grobx driver's reader stops on the input size, which the arm types `error`, and
  plan §6 lists *error* among a comparand's outcomes. It says nothing about grobx's engine, and
  the tier does not need it, so it is not counted. Height 2 completes in 12.0–12.8 s at Z0
  (`m43-a-z0.md` §5) where M42 stopped at the wall: the route changed (#1906), not the engine.
- **Four more ladders moved with no comparand beside them**: dense MQ-16 at 2³¹ − 1 and at
  Goldilocks, bilinear 8×8 at Goldilocks and Feistel-MiMC at 10 rounds. The comparands' ten
  hours ended at rung 7 of eleven, so grobx has no outcome on these and they count toward no
  tier. They are Zeebra's first completions of each.
- **No rung separates the engines.** On the seven rungs with a comparand outcome, no comparand
  completed a rung Zeebra stopped on and Zeebra completed no rung that both comparands stopped
  on. Both of Zeebra's walls (Poseidon2 R_P = 4, bilinear 9×9) are walls for the comparand
  that ran them to a tier outcome.
- **The two stops are named.** Poseidon2 R_P = 4: one thread in the dense accumulator's
  reduction (`linalg::dense::accumulator::eliminate_rows`) on every batch from the 95th second.
  Bilinear 9×9: batch 10's elimination, open 9,440 s with 32 threads busy; batch 9 held one
  thread for about an hour in `linalg::lane::LaneWorkspace::reduce`.
- **Six ladders end on a rung nobody has attempted**: dense MQ-16 at BabyBear and at 2⁶⁴ − 59,
  planted MQ-20 at 64 bits, MinRank d=2 q = 11 at 2³¹ − 1 and Poseidon2 R_P = 4 at KoalaBear,
  all classed held or selected, and MinRank d=3 q = 10, which has no verified input. None was
  on plan §11.6's list but the last. Poseidon2 at 2³¹ − 1 was not entered either; its first
  uncompleted rung is classed *timeout* from the discovery tier.
- No permutation rung at or past a published attack was run.
