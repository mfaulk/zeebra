### 13.5 Guards and the memory gate

F ÷ Z0 on M40's 24 guard rows, three pairs a cell, publication mode.

| Rows | Workers | Cells | Call: range of cell medians | Over 1.02 | Peak: largest median ratio |
|---|--:|--:|---|--:|--:|
| 13 at BabyBear | 1 | 13 | 0.958–1.002 | 0 | 1.007 |
| | 8 | 13 | 0.537–0.958 | 0 | 1.005 |
| 11 at 2⁶⁴ − 59 | 1 | 11 | 0.993–1.005 | 0 | 1.003 |
| | 8 | 11 | 0.671–0.993 | 0 | 1.003 |

- **All 48 cells hold**, the 64-bit rows included, which M42's integration did not read. At 8
  workers every guard row is faster than at Z0, by up to 1.86×: K's team reaches them.
- **The memory gate holds on every cell by the median of the paired peak ratios.** The largest
  is 1.045 (planted MQ-20 at 2³¹ − 1, 8 workers, three pairs); the guards are within 1.007 and
  the other panel cells within 1.031.

**L's 8-worker cell** (planted MQ-20 at GF(31), nine pairs, the re-read the owner asked for):

| | Attempts, MiB | Median |
|---|---|--:|
| Z0 | 709, 711 × 8 | 711 |
| F | 689, 691, 691, 692, 715, 716, 743, 769, 794 | 715 |

- **By median: 1.006 of Z0, inside 1.10.** On twelve pairs, with the panel job's three, 1.026.
- **By the largest attempt: 1.117, outside it.** One attempt of nine is over 1.10. L read 1.08
  and 1.15 on three pairs.
- **The flip stands on the owner's reading, and no owner action is filed.** What the cell shows
  is a spread: F's peak varies by 15% between attempts of one input where Z0's varies by 0.3%.
- **Recommendation: the gate should name its statistic.** Plan §6 says "1.10× of Z0's peak"
  and does not say of which attempt. Proposed wording for the next plan: *the median of the
  paired peak ratios is at most 1.10, and no attempt is over 1.25*; the second clause keeps a
  bound on the largest attempt, which is what a memory ceiling meets. Under it this cell
  passes (1.006; 1.117).
