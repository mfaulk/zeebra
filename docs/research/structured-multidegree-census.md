# Multidegree peaks on structured F4 inputs (#1986)

**Verdict:** rejected as evidence for starting a multidegree engine.
Two MinRank models and small Poseidon2 slices show large area ratios,
but their rows mix degrees and share columns across groups. The counts
cannot establish the early independent work required by #1931.

**Measured at:** `bc517405` with conventional grevlex F4.
[Inputs and checks](../../research/1986-structured/README.md) ·
[Per-system counts and bilinear support strata](../../research/1986-structured/tables.md).

## Where the ratio comes from

Following [#1034](bilinear-feasibility.md), S divides the largest batch
area by the largest group area over all batches. Area is rows times
distinct columns. Group each row by the componentwise maximum of its
terms' block degrees. The two peak degrees below are the largest total
column degrees of the batches that set each maximum. Ranges span inputs.

| Family | Runs | Matrix peak | Group peak | Median S | S ≥ 2 |
|---|---:|---:|---:|---:|---:|
| Kipnis–Shamir | 15 | 3–4 | 3–4 | 3.543 | 15 |
| Minors | 15 | 3–5 | 3–5 | 1.214 | 0 |
| Support-minors | 15 | 2–4 | 2–4 | 4.355 | 12 |
| Poseidon2 | 3 | 7 | 7 | 6.464 | 3 |
| AIR chain 1 | 1 | 3 | 3 | 1.081 | 0 |
| Feistel-MiMC | 3 | — | — | — | — |

The 45 [MinRank](../../research/1789-minrank/smoke.jsonl) systems split
the x variables from the kernel or minor coordinates when present.
All reduced bases match Singular. None of the 201 batches satisfies the
block-diagonal test. In 156, a column appears in multiple groups. Even
the minors model, with only one variable block, can have S above one
because affine rows have different total-degree bounds. For support-minors
on the widest split (4 + 19), both peaks occur at degree two and the
returned basis is linear.

On public Goldilocks Poseidon2 slices with two full rounds, the kept input
forms the first block. Each partial round adds one variable and the final
round adds eight together. With zero, one and two partial rounds S grows
from 2.128 to 6.464 to 9.044. Both peaks stay at degree seven, below
the respective maximum basis degrees of 8, 14 and 20. Counting columns
separately in each group multiplies the total by 1.636, 2.718 and 4.524.
All 78 batches fail the diagonal test.

AIR chain 1 separates the 16 bound public values from the single trace
row of 298 variables. The largest matrix has 4,416 rows and 5,277
columns. Its (0,3) group retains 4,084 rows and every column. S through
degree one is 2.062, yet including the cubic peak reduces it to 1.081.
All 49 batches share columns across groups.

Feistel-MiMC has one variable per round. At four, six and eight rounds
the leading cubes involve distinct variables. F4 returns the basis
without building any batch, so S is undefined.

## Relation to the homogeneous controls

The [multiblock study](multigraded-hilbert-census.md) establishes the
non-bilinear example in hypothesis (a). The homogeneous (2,1) control
reaches S = 4.922 with a matrix peak at degree six and a group peak at
five. Its rows genuinely separate. The Hilbert forecast overcounts on
the four-block control.

The balanced #1034 archive contributes 108 completed dense and sparse
runs at sides five through seven. At 8 × 8 the affine arm has 17 failures
and one skip, the homogeneous arm one failure and 17 skips. No ratio
is available there. The [degree replay](bilinear-degree-peaks.md)
locates the homogeneous 7 × 7 drop at degree 11, the highest returned
basis degree. Median S falls from 14.457 through degree ten to 2.891
through eleven and ends at 2.888. A cutoff at the last basis degree
therefore retains almost the whole drop. Actual regularity remains
unknown, so hypothesis (b) in terms of regularity is unresolved.
