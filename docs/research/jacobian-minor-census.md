# Which residual zero rows have Jacobian-minor signatures? (#1987)

**Verdict:** pending. Minor signatures clear 20% of products on dense affine systems and two Kipnis–Shamir inputs.
They account for about a third of the zero rows on balanced affine inputs.
A limited criterion experiment is worth testing. The full affine membership
question remains open.

**Measured at:** `4e73aef1` (probe on `56724ad6`, counts only, GF(31)).

[Per-degree tables and totals](../../research/1987-minors/tables.md) ·
[Reproduction and per-row traces](../../research/1987-minors/README.md)

## What remains after the existing criteria

Each fraction of work below divides the coefficient products on matched
zero rows by **all** coefficient products recorded by SigF4. Shares describe
work charged to rows in this run. Changing the criteria can change the
queue, reducers and costs of subsequent rows.

| Blocks | Homogeneous hits / zeros | Products | Affine hits / zeros | Products |
|---|---:|---:|---:|---:|
| 5×5 | 56 / 181 | 14.87% | 240 / 689 | 31.14% |
| 6×6 | 240 / 828 | 15.38% | 990 / 2,906 | 31.20% |
| 7×7 | 990 / 3,422 | 17.15% | 4,004 / 11,701 | 33.51% |
| 4×12 | 2,016 / 4,982 | 53.02% | 8,128 / 14,194 | 56.80% |

The unbalanced fixture is particularly informative. On homogeneous 4×12,
3,033 zeros reach a possible minor bidegree but only 2,016 have matching
signatures. Counting by bidegree alone would give 66.29% of products.
Only the unbalanced affine row clears both halves of the hypothesis among
these four affine fixtures.

The two strongest confirmed KS results are m7-n7-k4-r5 (1,195 of 4,049,
31.25% of products) and m8-n8-k4-r6 (4,028 of 10,100, 44.09%).
Even including all untested full-degree candidates on each of these two
rows leaves the hit count below half. All three m6-n6-k5-r3 seeds finish
without a full-degree candidate. Dense MQ-10 has zero matches among 374
zeros by construction. Its same-block quadratic terms exclude this
bilinear criterion before any minor computation.

## Counting and matching

The probe uses the default SigF4 options and graded reverse lexicographic
order. It records each zero at settlement and reconciles the zero count,
products on zeros and all products with the corresponding engine counters.
Singular rows contribute only to the denominator. The dense generator uses
seed 1 and support 1000 per mille. With N variables there are N−2 homogeneous
equations or N planted affine equations, as in the
[bilinear study](bilinear-feasibility.md). The other fixtures use the
eleven GF(31) `ks-*` inputs and the planted 10-variable, 20-equation control
from #1850. Extension fields and separate corpus inputs are outside this panel.

For each choice of differentiated block x of width b, write the homogeneous
system as f = A(y)x. Its Jacobian A has b columns. On any b+1 equations,
take the signed b-row determinants obtained by omitting one equation at a
time. The resulting vector annihilates A by expansion of a determinant with
a repeated column. It therefore annihilates f. Its multiplier degree is b
in y and zero in x. Repeat with the blocks exchanged.

For affine inputs write f = A(y)x + c(y) and use **[A(y), c(y)]** with
b+1 columns, including the coefficient of the homogenizing variable.
Ordinary derivative minors can leave a nonzero residual on c. For example,
the relation (z, −y) on the x derivatives of xy+1 and xz leaves z.
The augmented determinants give identities even after setting the
homogenizing variables to one. The code keeps only their highest possible
degree d = b+1 in y by taking the linear parts of the matrix entries.
Every surviving leading term lifts to an actual affine relation since the
discarded parts have strictly lower degree and every input lead has
bidegree (1,1). If top parts cancel, lower-degree leads can appear.
This census gives lower bounds on the full affine module.

For either case, order module terms by the engine's shifted monomial
(multiplier times input lead), then by generator index, largest first.
The probe preserves generator order and verifies distinct monic inputs.
Scaling a generator rescales the corresponding module coordinate by a
unit and preserves the pivot positions. The analysis streams the signed
cofactor matrix one column per ordered module term. A column that increases
rank is exactly a possible leading term of a linear combination of rows.
This accounts for cancellations between individual determinants.

Strip the input lead from each shifted signature. With y degree below d
there is no match on this side. At degree d, factor out the x multiplier
and query the pivot at the same index. Distinct x multipliers have disjoint
module support, and multiplication preserves order. This tests all x
multiples at that y degree. For the homogeneous panel these two orientations
cover every candidate. No queried multiplier can contain both types of
minor at once. A certified leading syzygy divides the signature, so a
representation can be lowered by subtracting a suitable multiple. No
completeness assumption about the criterion in the [earlier study](bilinear-feasibility.md)
is needed for this implication.

## Bounds and next experiment

The tables isolate untested cases with y degree above d or matrices above
10,000 cofactor rows or 40 million entries in the final determinant array.
In particular the m8-n8-k5-r4 input has 32 equations and over three million
seven-row subsets. Its 2,968 candidate zeros still need a membership test.
Untested columns in the tables bound additional work in this full-degree
screen only. They cannot bound contributions from affine degree drops.

A follow-up can partition KS relations by kernel column multidegree and
include y multiples before elimination. A prototype should first verify
the augmented identities and compare bases with and without the criterion
on the balanced affine and two high-share KS inputs above. It would need
to charge for generating the pivots. This experiment skips no rows and
makes no speed claim.
