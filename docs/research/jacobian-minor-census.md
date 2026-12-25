# Which residual zero rows have Jacobian-minor signatures? (#1987)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). Minor signatures clear 20% of products on dense affine systems and four Kipnis–Shamir inputs.
They account for about a third of the zero rows on balanced affine inputs.
Including all three kernel columns raises the m7-n7-k4-r4 product share from 28.10% to 41.42%.
The counts are exact through the working degree on all four dense affine
traces. A limited criterion experiment is worth testing. Within each trace’s degree
bound only four of the thirteen KS inputs can clear 20%. Only the two
8×8 inputs can still reach both 20% of products and half the zero rows.
Exact membership
of individual KS signatures remains open.

**Measured at:** `4e73aef1` (probe on `56724ad6`, counts only, GF(31)), reanalyzed at `5a1ce1ee`.
The dense multiplier calculation uses `8caec5cb` and the restricted maps use `00616ea5`.
The KS upper bounds use `fc1f5da0` with the affine check at `045c084c`
and verified solution constraints at `82d4ac35`. The two-group kernel
check extends through the highest queries at `ab0099c3`. The per-degree
breakdown uses `693360dd`, extended by sparse affine elimination at `98d11af4`.
The GF(31) affine analysis uses `65e25817` for constant combinations and
`13922e81` for polynomial multiples, extended to kernel-column pairs at `a94ce85b`.
Joint elimination of linear multiples on pairs uses `c1084ca7`.
The linear calculation on m7-n7-k4-r5 uses `44d36e17`.
The constant span across all three columns uses `590cc304`.
The five-column triple calculation uses `5c483da0`, with joint elimination at `38cad00c`.
The joint rank check introduced at `287ac002` also runs at `65e25817`.
The GF(16) and GF(256) traces use `8cf91559` (counts only), with affine
elimination on pairs at `73061eeb` and all three columns at `a3984781`.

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

Four KS inputs clear the 20% product threshold. Their zero-row shares
all fall below half in the full-degree screen.

| KS input (seed 1) | Hits / zeros | Products | Untested |
|---|---:|---:|---:|
| m7-n7-k4-r4 | 549 / 3,633 | 26.48% | 0 |
| m7-n7-k4-r5 | 1,278 / 4,049 | 32.11% | 0 |
| m8-n8-k4-r6 | 4,241 / 10,100 | 45.43% | 0 |
| m8-n8-k5-r4 | 2,968 / 14,905 | 49.77% | 0 |

All three m6-n6-k5-r3 seeds finish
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
eleven GF(31) and two binary extension `ks-*` inputs and the planted
10-variable, 20-equation control from #1850. Separate corpus inputs are
outside this panel.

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
homogenizing variables to one. The initial screen keeps only their highest possible
degree d = b+1 in y by taking the linear parts of the matrix entries.
Every surviving leading term lifts to an actual affine relation since the
discarded parts have strictly lower degree and every input lead has
bidegree (1,1). If top parts cancel, lower-degree leads can appear.
This census gives lower bounds on the full affine module.

### Binary extension fields

For m6-n6-k5-r3 seed 1, the two variable blocks have widths 5 and 9.
The top-degree screen requires degree 6 in y or 10 in x. Each
generator has a bilinear lead. After the signature shift the necessary
condition is y degree at least 7 or x degree at least 11. In both traces
the maximum y degree is 5 and the maximum x degree is 7. These are
separate maxima over all settled zero rows.

| Field | Zero rows | Products on zeros | All products | Full-degree hits |
|---|---:|---:|---:|---:|
| GF(16) | 1,676 | 12,594,982 | 55,699,939 | 0 |
| GF(256) | 1,672 | 14,006,935 | 59,723,959 | 0 |

The degree test above uses only monomial support. To check lower terms,
the [affine calculation](../../research/1987-minors/affine.md) also examines
all three pairs of kernel columns in each field. Each pair gives 792
cofactor rows with rank 738. Their pivot sets are disjoint, giving joint
rank 2,214 in each field. All 630 pivots below the full degree have
shifted bidegree (1, 6). No recorded zero reaches y degree six. This
rules out additional matches from constant combinations of these rows
and multiples of their leads.

Including determinants that span all three columns adds **888 matches**.
The [per-degree tables](../../research/1987-minors/all-columns.md) count
a zero once when a lower-degree lead divides its shifted signature at
the same generator index.

| Field | Degree 5 hits | Degree 6 hits | Total hits | Matched products | Share of all products |
|---|---:|---:|---:|---:|---:|
| GF(16) | 110 | 336 | 446 | 5,925,173 | 10.64% |
| GF(256) | 110 | 332 | 442 | 6,529,213 | 10.93% |

Both fields give rank 16,563 on all 31,824 cofactor rows. Combining
the local bases adds 119 pivots on GF(16) and 120 on GF(256). Each
field has 117 pivots of shifted degree five, 1,494 of degree six and
4,224 of degree seven. The first two degrees were absent from the pair
calculation. The product shares are close to the GF(31) seed 1 result
of 10.89% and below the 20% threshold for a criterion experiment.

The coefficient bytes encode polynomials modulo x⁴+x+1 and
x⁸+x⁴+x³+x²+1 respectively. Determinants use table multiplication
and XOR for addition. Both signs in the Laplace expansion coincide
in characteristic two. The pair calculation packs one field element
per byte and stores the scalar multiples of each normalized pivot.
An independent check expanded each column over GF(2) using the polynomial
basis and recovered the same pivot indices for all six matrices.

The all-column calculation uses the [same histogram split](#what-do-determinants-spanning-all-three-kernel-columns-add)
as GF(31). To keep storage bounded, the Rust helper stores each normalized
pivot once and looks up scalar products as needed. In the quotient,
addition and subtraction both use XOR. Solving for a new coordinate
multiplies by the inverse of its coefficient in the trace field.
On small systems in both fields, the full pivot sets agree with unsplit
elimination using the packed Python helper.

### Elimination over GF(31)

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

## Splitting the Kipnis–Shamir calculation

For the x Jacobian, group y variables by kernel column. Equation i uses
only group i mod (n−r) in the linear part of its augmented Jacobian row.
The implementation checks this support and the input leads. Give the
module coordinate for i one unit of degree in that same group. Every term
of a signed cofactor vector then has the histogram of its selected equations.
Omitting equation i removes one unit and the module coordinate restores it.
The shifted signature already includes that unit in its input lead.

Distinct histograms have disjoint support. Within a histogram h, generate
the cofactor rows with that histogram at total degree d+1. At d+2, for
each variable in group j multiply the rows of histogram h minus one unit
in j by that variable. Eliminate **all** these families together so their
leading terms can cancel. The same grouping applies recursively to the
smaller determinants in the Laplace expansion. This argument applies to
the top parts. The lower affine terms can mix groups.

Use every row for blocks with up to 10,000 constant combinations or
32,000 rows from linear multiples. For blocks exceeding their limit
the analysis selects 8,000 distinct cofactor rows with NumPy seed 1987
and keeps up to the first 12,000 module terms in descending signature order.
Within that prefix it stops at the last query. An earlier column can
affect a pivot even if nobody queried it, so every intervening column
participates. Later columns cannot change an earlier rank increase.

For constant blocks with queries still undecided, repeat the calculation
through the last pending query among the first 26,000 columns. Draw
a fresh sample with the same seed, taking the larger of 16,000 and
the retained column count, capped at the number of available rows.
This gives the projection enough rows to accommodate even a full-rank
prefix when the block is tall enough. It does not guarantee full rank.

Keep pivots from either pass. A column dependent on its predecessors
would remain dependent after restricting to any subset of rows, so a
rank increase in either sample proves a hit. Sampled non-pivots and
queries outside both prefixes stay unresolved.
The tables count both as untested. The other orientation and dense cases
retain the original limits of 10,000 rows and 40 million final determinant
entries.

For m8-n8-k4-r6, four linear blocks exceeded the earlier 10,000-row
limit. Each query has shifted y degree seven. There are eight equations per kernel
column. The histogram counts equations in the cofactor subset plus one
unit for the multiplier variable. For example, at (2, 5) there are six choices of multiplier in
each group, yielding 6 × (C(8,1) C(8,5) + C(8,2) C(8,4)) = 14,448 rows.
Retaining every row and every column through the last query makes a
non-pivot conclusive within the full-degree screen. It cannot rule out
lower terms from affine cancellation.

The four blocks account for 396 previously unresolved signatures.
Of these, 213 match and 183 do not. This adds 316,928,113 products
to the confirmed work on this fixture. The prefix rank counts all
pivots through the last query, including those at non-query columns.

| Histogram | Rows | Columns through last query | Prefix rank | Queries | Hits | Hit products |
|---|---:|---:|---:|---:|---:|---:|
| (2, 5) | 14,448 | 31,537 | 6,608 | 152 | 83 | 22,863,690 |
| (3, 4) | 30,576 | 43,529 | 10,780 | 124 | 55 | 15,118,909 |
| (4, 3) | 30,576 | 41,289 | 10,780 | 33 | 2 | 645,475 |
| (5, 2) | 14,448 | 23,929 | 6,160 | 87 | 73 | 278,300,039 |

The [previous screen](https://github.com/mfaulk/zeebra/pull/2116) skipped
a sampled block if its last query fell beyond the limit. Keeping earlier
queries [through column 5,000](https://github.com/mfaulk/zeebra/pull/2118)
added 895 hits on m8-n8-k5-r4 and raised its lower bound from 21.66% to
39.78%. Extending the prefix preserves those witnesses because the sample
and column order stay fixed. The wider prefix adds 500 matches at shifted
degree eight, accounting for 2,464,056,765 products. This raises the
fixture's lower bound to 48.03%.

The second pass finds all 96 remaining signatures across 21 constant
blocks on m8-n8-k5-r4. Of these, 36 lay beyond column 12,000 and 60
were inside the prefix but lacked a pivot in the first sample. The
longest retry, histogram (2, 2, 1, 2), uses 25,759 rows and columns
and reaches rank 13,928. All 96 hits occur at shifted degree eight and
account for 517,396,269 products. That brings the share to 98.42% at
that degree and 49.77% overall.

Normalized GF(31) pivot entries lie in 0–30 and fit in one byte. The
working column still uses 32-bit accumulators. With 8,000 sampled rows,
the pivot suffixes store at most 8,000 × 8,001 / 2 entries. The upper
bound for the matrix and pivot payload together falls from 168,016,000
bytes (5,000 columns and four-byte pivots) to 128,004,000 bytes (12,000
columns and one-byte pivots). These are array sizes. They exclude cached
minors, temporary files and other process memory. On the 8,000-row,
9,919-column block with histogram (1, 1, 1, 4), both implementations
returned the same 4,920 pivot indices.

The test suite compares the grouped and ungrouped answers on the m5-n5-k4-r3
trace at the original degrees. A separate toy case expands 2×2 determinants,
forms every linear multiple and compares all module terms with direct row
reduction. It also checks that sampling returns only correct decisions.

## Additional affine signatures below the degree thresholds

Retaining lower terms confirms **799 additional zero rows** across seven
of the eleven GF(31) KS inputs. The largest gain is 2.36 percentage
points of total coefficient products. The same four inputs clear 20%.
The [additional counts by degree](../../research/1987-minors/affine.md)
give all thirteen KS fixtures, including the six without new matches.

| KS input (seed 1) | Additional hits | Additional product share | Combined hits | Combined product share |
|---|---:|---:|---:|---:|
| m4-n4-k4-r2 | 7 | 2.36% | 12 | 9.32% |
| m5-n5-k4-r3 | 15 | 1.31% | 54 | 9.74% |
| m7-n7-k4-r4 | 125 | 1.62% | 674 | 28.10% |
| m7-n7-k4-r5 | 140 | 1.31% | 1,418 | 33.42% |
| m8-n6-k5-r3 | 90 | 2.31% | 546 | 6.41% |
| m8-n8-k4-r6 | 266 | 0.98% | 4,507 | 46.41% |
| m8-n8-k5-r4 | 156 | 0.16% | 3,124 | 49.93% |

For the x Jacobian, keep the augmented column and replace every constant
entry term by that constant times a new variable. Expand determinants as
before. Each monomial in a degree-d determinant has a unique exponent of
the new variable given its other exponents. Setting the variable to one
therefore preserves the coefficients. Do this **before** ordering the
shifted terms and computing pivots. A pivot of shifted degree below d+2
witnesses a genuine affine relation whose top degree vanished.

Use all equations when possible. Otherwise take every largest fitting set
of whole kernel columns and the equations belonging to those columns.
Each determinant array must fit 40 million entries, including at
intermediate degrees. The packed Python extension helper accepts 1,024 rows.
Over GF(31), the limits are 32,000 rows and 1.4 GB for the temporary
file. With m equations and t active y variables, the file holds
C(m, d+1) rows by m × C(t+d, d) columns at one byte per entry.

For m8-n6-k5-r3 and m8-n8-k5-r4, a pair of kernel columns gives
16 equations and C(16, 7) = 11,440 rows. This exceeded the earlier
10,000-row cutoff. Even the wider of the two fits the limits with
48,048 columns and 24,048,024 entries in the final determinant array.
These pairs add 246 matches beyond the single-column calculation.
On m8-n6-k5-r3 they account for 123,591 products. On m8-n8-k5-r4
they account for 47,055,980 products, including 44,065,294 at degree six.

A relation on a subset extends by zero on other equations. Preserving the original order of
equations and variables keeps the signature comparison unchanged.

Count a settled zero once if a dropped lead divides its signature at the
same index and its shifted degrees fall below **both** earlier thresholds.
This excludes every candidate from the full-degree screen.
For example, the m6-n6-k5-r3 seed 1 calculation finds 630 distinct dropped
leads but none divides a qualifying zero signature. The bounds cover
constant combinations across the selected sets and multiples of their
leading terms.

### Can cancellations across the selected sets expose more signatures?

No additional leading terms arise on the nine inputs with more than
one set. Six have disjoint pivot sets. On m7-n7-k4-r4 seed 1, the
individual ranks sum to 8,271. The three pairs of sets each share one
kernel column with seven equations. Its six-equation cofactor subsets
account for seven common pivots per pair. The [joint rank](../../research/1987-minors/affine.md#joint-spans-for-fixtures-with-multiple-sets)
is 8,250.

On the two eight-row inputs, each singleton contributes eight pivots
and appears in every pair containing its kernel column. With g kernel
columns each singleton is counted g−1 times in the sum of ranks, giving
8g(g−2) redundant pivots. For m8-n6-k5-r3 the rank drops by 24 from
13,452 to 13,428. For m8-n8-k5-r4 it drops by 64 from 51,576 to 51,512.
The 799 additional matches therefore stand after allowing constant
combinations between sets.

The check adds one set at a time. Let U be the previous span and V the
new one. Every pivot of their intersection must appear in both pivot
sets. For every shared pivot, the check finds a vector with that leading
term by eliminating cofactors on equations common to the new set and
one earlier set. Each such vector belongs to both spans. Distinct leading
terms give independent vectors, so the intersection dimension equals the
number of shared pivots. By the dimension formula, the union of the pivot
sets already has the rank of U + V. This proves that no other pivot can
appear. The check stops if a shared pivot lacks a witness.

This argument covers combinations of the cofactor rows already generated.
It does not include a determinant that requires equations from outside
every individual selected set.

### What do determinants spanning all three kernel columns add?

On four GF(31) traces, the [all-column census](../../research/1987-minors/all-columns.md)
adds **2,449 zero rows** beyond the earlier pairs. On m7-n7-k4-r4,
922 new matches are at degree five and 202 at degree six. They account
for 35,130,133 products. The three m6-n6-k5-r3 seeds previously had no
matches. Each now clears 10% of products, still below the 20% threshold
for proposing a criterion on this family.

| Fixture | Earlier hits | New hits | Combined hits / zeros | Combined product share |
|---|---:|---:|---:|---:|
| m6-n6-k5-r3 seed 1 | 0 | 442 | 442 / 1,672 | 10.89% |
| m6-n6-k5-r3 seed 2 | 0 | 441 | 441 / 1,672 | 10.79% |
| m6-n6-k5-r3 seed 3 | 0 | 442 | 442 / 1,672 | 10.76% |
| m7-n7-k4-r4 seed 1 | 674 | 1,124 | 1,798 / 3,633 | 41.42% |

The x Jacobian calculation includes every seven-equation subset of 18
on m6 (31,824 rows) and every six-equation subset of 21 on m7 (54,264
rows). Group subsets by how many equations come from each kernel column.
Give each group of variables its own homogenizer for the constant terms
of its equations. Within a subset, deleting an equation fixes the degree
in each group of the corresponding minor. The exponents of the ordinary
variables therefore determine the three homogenizer exponents uniquely.
Setting them to one preserves the coefficients within that block.

Order the shifted terms **after** setting the homogenizers to one.
Different blocks can now have the same term, so combine them by
[joint elimination](#how-the-joint-elimination-works). This adds 119 or
120 pivots beyond the union on m6 and 336 on m7. The joint ranks are
16,563 and 33,939 respectively. As in the earlier affine screen, only
count a new match below both full-degree thresholds when a dropped
lead divides the signature at the same generator index.

On all five m6-n6-k5-r3 traces, including the [binary extension
results](#binary-extension-fields), these counts are **exact through
degree eight**. Only constant x-Jacobian cofactors fit that bound.
The replay checks each recorded signature against the joint pivot set
directly. Every divisibility match is itself a pivot, and every pivot
match was already counted. The affine kernel test below admits four
additional candidates per trace, all excluded by direct elimination.

On m7-n7-k4-r4, the working degree also allows linear multipliers.
The [solution check](#why-must-cofactors-vanish-at-a-solution) rules out
any additional recorded matches from those multipliers.

### What do triples explain on a five-column input?

On m6-n8-k5-r3 seed 2 over GF(31), the full-degree screen and all ten
pairs had zero hits. Testing [all ten triples](../../research/1987-minors/triples.md)
separately finds **625 of 4,619 zeros**, accounting for **20,202,803 of 1,897,971,608
products (1.06%)**. The 505 matches at degree five account for 19,723,955
products. The remaining 120 are at degree six. Degrees seven and eight
account for over 80% of the products and have no matches in this read.

Each triple keeps 18 of the 30 equations. Restrict the histogram counts
of the other two kernel columns to zero, keeping the original variable
order and generator indices. The 31,824 cofactor rows per triple have
rank 16,563 after joint elimination within that triple. The ten spans
give 147,216 distinct leading terms, including 50,496 below degree eight.
Count each zero at most once across the union.

The ranks sum to 165,630. Of the 18,414 repeated leading terms, 14,760
have independent witnesses in the shared pairs. Each pair has rank 738
and appears in three triples. Its second and third appearances each
repeat those 738 pivots, and distinct pairs have disjoint pivot sets.

To combine the triples, first split each one by equation counts per
kernel column. At shifted degree eight, subtract the generator lead
from the term. The remaining six variables identify the groups of the
six determinant factors. Adding the generator’s group recovers the
histogram. Distinct histograms thus have disjoint columns at this degree,
and repeated copies of a histogram have identical rows. All top-degree
cancellations can be computed within each histogram.

Keep the 10,728 top pivots per triple for the union. Eliminate the
remaining rows within each triple to get 5,835 lower-degree pivots.
When an earlier triple already contains a pair, replace the local
echelon rows at that pair’s lower pivots with the pair witnesses.
This preserves the basis by triangularity. The replacement rows already
belong to the earlier span, so omit them before joint elimination.

The 54,150 remaining rows have 50,496 distinct lower pivots.
[Joint elimination](../../research/1987-minors/joint-triples.md) of
the 3,654 residual directions adds **2,349 pivots** for an exact joint
rank of **149,565**. This explains 1,261 more zeros, bringing the total
to **1,886 of 4,619** and the product share to **57,337,037 of
1,897,971,608 (3.02%)**. Of these additional matches, 45 occur at
degree four, 1,210 at degree five and six at degree six. Degrees seven
and eight still have no matches. Cofactors using four or five kernel
columns in a single relation remain outside this calculation.

## What changes when the cofactors have polynomial multipliers?

On m5-n5-k4-r3 seed 1, **58 more zero rows** have signatures in the
bounded affine span. The total rises from 54 to 112 of 408 zeros, or
from 9.74% to 19.07% of products. All 58 settle at degree seven and
account for 738,544 products. Thirteen first appear at bound eight
and 45 at bound nine. A criterion using only relations generated
through the current degree would miss all 58. On m4-n4-k4-r2 seed 1
the total stays at 12 of 100 zeros (9.32% of products).

The [per-degree table](../../research/1987-minors/multiples.md) compares
the two bounds. The working degree D is the largest shifted degree in
the trace. For a Jacobian with d augmented columns, give a cofactor
times a monomial of degree j the nominal bound d+2+j, before any
cancellation. At each bound up to D, include all products within that
bound in a single span over GF(31). On the two small inputs this covers
both orientations and every generator subset. Combinations of higher
nominal degree can still expose lower terms outside this calculation.

For the x Jacobian, pad the y multipliers to each requested degree with
the homogenizing variable, multiply the determinants, then set that
variable to one before ordering columns. This includes constant and
lower-degree multipliers in each successive elimination. The x factor
can be handled separately. Each distinct x monomial has disjoint module
support, and multiplication preserves leading terms. Charge its degree
against the same bound. Reverse the roles for the y Jacobian. The two
sets of shifted pivots are disjoint on both inputs, so the union of
their echelon bases has distinct leading terms. The analysis stops if
that condition fails, since joint elimination would then be necessary.

### Do polynomial multipliers explain more dense zeros?

The [dense replay](../../research/1987-minors/dense.md) finds **no
additional matches** on three GF(31) inputs. The full-degree screen
already captures every recorded zero signature in the span through
the working degree on these inputs. The ranks below include both
Jacobians and all mixed multipliers within that bound.

| Input | Working degree | Rank | Hits / zeros | Product share |
|---|---:|---:|---:|---:|
| Homogeneous 5×5 | 9 | 2,846 | 56 / 181 | 14.87% |
| Affine 5×5 | 11 | 37,508 | 240 / 689 | 31.14% |
| Homogeneous 6×6 | 11 | 65,408 | 240 / 828 | 15.38% |

For homogeneous inputs, multipliers of different degrees have disjoint
module support. Eliminate each exact degree separately. For affine
5×5, use the padded multipliers above through degree three. In each
orientation, before multiplication in the differentiated block, the
cumulative ranks are 120, 450, 1,110 and 2,254. Keeping only the top
parts of the augmented matrix and eliminating by exact multiplier
degree gives ranks 120, 330, 660 and 1,144. These account for every
rank increase, so cancellation exposes no additional lower pivots.

The replay checks that the two orientations have disjoint leading
terms and that every earlier hit is present. On affine 5×5 all 240
matches occur at degree eight. The 45 zeros at degrees nine through
eleven still have no witness. Higher nominal bounds and the larger
affine inputs remain outside this comparison.

### Can cancellations explain more zeros on the dense affine inputs?

For the four dense affine traces, the full-degree counts are **exact
through the working degree**. This covers 6×6, 7×7 and 4×12 in addition
to the direct 5×5 comparison. The [rank checks](../../research/1987-minors/kernel.md)
give a lower bound on the degree of every nonzero relation in each
orientation. This avoids expanding all polynomial multiples.

Write k for the number of x variables, t for the number of y variables
and m = k+t for the equation count. Transpose the augmented coefficient
matrix to get a d × m matrix B(y), with d = k+1. Every signed cofactor
vector h satisfies B h = 0. Since B is independent of x, this holds
separately for the coefficient vector of each x monomial in any
polynomial combination of these cofactors.

Suppose a nonzero coefficient vector has y degree at most d−1.
Homogenize it to degree d−1 and B to degree one with a new variable z.
Their product is still zero. Restrict to z = 0 and test the linear map
sending a homogeneous vector of degree d−1 to its product with the
restricted matrix. Its dimensions are

    m C(t+d−2, d−1) = d C(t+d−1, d).

If the map is injective, it is also injective in every lower degree,
since multiplication by a monomial lifts any counterexample. The same
test works on any coordinate hyperplane. Indeed, divide the homogenized
vector by the highest common power of the variable being set to zero.
The product remains zero, and restriction now leaves a nonzero vector.
Thus one full-rank restriction rules out the proposed relation.

The leading term for each fixed x monomial therefore has y degree at
least d before shifting, hence at least k+2 after the bilinear shift.
Graded order selects a term of maximal y degree for that x monomial.
Distinct x monomials have disjoint support within each generator.
Exchanging the blocks gives shifted x degree at least t+2 for the other
orientation. A common leading term would have degree at least m+4.
Every working bound here is smaller, so the two leading terms cannot
cancel. The replay checks that every zero meeting either necessary
condition already has a full-degree witness. This argument leaves
combinations above the working bound and the KS inputs open.

On 7×7 the x orientation has rank 24,023 out of 24,024 at z = 0.
Setting the first y variable to zero instead and retaining z gives
rank 24,024. All other maps reach full rank on the first restriction.

### Linear multiples on m7-n7-k4-r4

On seed 1 the working degree is eight. The x Jacobian has five
augmented columns, so constant and linear multipliers fit. Testing
the three kernel-column pairs jointly adds **no new matches**
to the 549 full-degree hits and 125 earlier affine witnesses. The
[combined count](../../research/1987-minors/multiples.md#ks-m7-n7-k4-r4-s1-with-linear-multiples-on-kernel-column-pairs)
stays at 674 of 3,633 zeros and 28.10% of products.

Each pair selects 14 equations and eight y variables. For every
six-equation subset include the constant and all eight active y
multipliers in one elimination. This gives 9 × C(14, 6) = 27,027 rows
and 14 × C(14, 6) = 42,042 columns, with rank 9,551 per pair.
The four x variables and four omitted y variables each give a disjoint
copy of the constant span, adding 8 × 2,757 pivots per pair.

The three ranks sum to 94,821, with 93,919 distinct pivots. Joint
elimination finds **560 additional pivots**, giving exact rank
**94,479**. This reaches the earlier upper bound since 342 of the
902 repeated pivots have independent witnesses on shared equations.
The additional pivots have degree seven (187) or eight (373).
None matches a recorded zero signature. Cofactors using all three
kernel columns in a single determinant enter the separate
[constant calculation](#what-do-determinants-spanning-all-three-kernel-columns-add) above.

#### How the joint elimination works

Stacking the matrices would exceed the helper's row limit. Instead,
save the coordinates of every column in its local normalized basis,
in order of discovery. A local pivot introduces a new coordinate
with a nonzero coefficient. The same holds for each shifted copy
because adding a fixed exponent vector preserves the module order.

Visit the combined columns in descending module order. Whenever a
column introduces one or more coordinates, it is independent of
all earlier columns. Count it once and set its image to zero in the
quotient. If it introduces k coordinates, choose k − 1 new unit
vectors and solve for the last image using its nonzero coefficient
in GF(31). This leaves one free dimension per repeated pivot, 902
in all. Later discoveries cannot create relations among earlier
coordinates since each solves for a fresh coordinate. Consequently
the remaining columns retain their original pivot decisions when
eliminated in order in this quotient. Reversing the block order
gives the same set of 94,479 leading terms.

### Linear multiples on m7-n7-k4-r5

For seed 1 over GF(31), the x Jacobian has five augmented columns and
14 equations. Each of the C(14, 6) = 3,003 cofactor rows contributes
one constant copy and ten copies multiplied by individual y variables.
The resulting 33,033 rows exceed the 32,000-row limit for multiples.
Eliminate the constant rows once. Each copy has the same rank of
3,003 because multiplication by a fixed variable preserves module order
and all linear dependencies. Shift the column names and reuse the same
coordinates for all ten copies. The union has 15,113 distinct pivots.
The quotient calculation above therefore needs 17,920 rows and 96,999
columns. This replay allows 1.8 GB for that temporary file. The default
for other inputs stays at 1.4 GB.

The [per-degree replay](../../research/1987-minors/linear.md) finds
**135 additional zeros** carrying **33,635,693 products**. The total
rises from 1,418 to 1,553 of 4,049 zeros and from 33.42% to **34.75%**
of products. Joint elimination adds 760 pivots, 210 at degree seven and
550 at degree eight, for rank **15,873**. A separate calculation
grouping the eleven factors into batches of four, four and three
produced the same set of leading terms.

Check divisibility at every degree, giving earlier hits precedence.
The 140 pivots below degree seven were already present with constant
multipliers. All 135 new matches are exact degree-seven pivots from
the joint elimination. A screen restricted to signatures below the
constant threshold would miss them. These witnesses use nominal bound
eight, one degree later than the rows they explain. This calculation
leaves higher-degree multipliers open.

### Other orientations

Two larger GF(31) inputs also reach the y Jacobian's nominal bound.
For m7-n7-k4-r5 and m8-n8-k4-r6 this happens only at the last degree.
All 91 and 120 constant cofactor rows respectively have independent
top parts. No lower-degree pivot appears in that orientation. The
other seven GF(31) KS inputs stop below its nominal bound. Polynomial
combinations on the larger x Jacobians and cofactors spanning more
kernel columns than the selected sets remain open.

## How many more KS signatures could match?

The [upper bounds](../../research/1987-minors/upper.md) settle the
20% product threshold for the bounded span across all thirteen KS traces.
Four already clear it in the full-degree screen. The two small GF(31)
inputs reach 9.32% and 19.07% by direct elimination through the working
degree. For the remaining seven, even the more permissive divisibility
test stays below 20%.

| Input | Witnessed share | Divisibility ceiling |
|---|---:|---:|
| m6-n6-k5-r3, three GF(31) seeds and two binary fields | 10.64–10.93% | 10.70–11.00% |
| m6-n8-k5-r3 seed 2 | 3.02% | 3.84% |
| m8-n6-k5-r3 seed 1 | 6.41% | 17.52% |
| m7-n7-k4-r4 seed 1 | 41.42% | 41.42% |
| m7-n7-k4-r5 seed 1 | 34.75% | 40.28% |
| m8-n8-k4-r6 seed 1 | 46.41% | 51.71% |

On the five-column input, even determinants using four or five groups
cannot bring the bounded share to 5%. On m7-n7-k4-r4 seed 1 the
lower and upper tests agree on **all 3,633 rows**. The exact count
through degree eight is **1,798 hits** carrying **109,298,969 of
263,907,690 products (41.42%)**.

### Which degrees can decide the half-row threshold?

Of the four traces above 20% of products, both 7×7 traces fall short
even at their ceilings of 1,798 / 3,633 and 1,868 / 4,049 rows. That
rules out the joint hypothesis on eleven of thirteen KS traces.
For the other two, compare the [per-degree ceilings](../../research/1987-minors/upper.md#ceilings-by-shifted-signature-degree)
with the [full-degree matches](../../research/1987-minors/tables.md)
and [additional affine matches](../../research/1987-minors/affine.md).
The working bound stays fixed across degrees within each trace.

| Input | Witnessed rows | Rows needed for half | Ceiling | Degrees with a gap |
|---|---:|---:|---:|---|
| m8-n8-k4-r6 seed 1 | 4,507 | 5,050 | 5,464 | 7, 8 |
| m8-n8-k5-r4 seed 1 | 3,124 | 7,453 | 8,758 | 5, 6, 7 |

On m8-n8-k4-r6, degree seven has 4,001 witnesses and at most 4,692
matches. Degree eight has 213 witnesses and at most 479 matches.
Even if all 266 additional degree-eight candidates match, at least
**277 more degree-seven matches** are needed to reach half. Finding
543 more at degree seven alone would suffice.

On m8-n8-k5-r4, degree eight is settled at 2,968 matches carrying
98.42% of that degree’s products. Yet even granting every candidate
outside degree five yields only 5,286 rows. At least **2,167 of the
3,472 degree-five candidates** must match to reach half. None has
a witness in these two screens.

### A necessary condition on a leading term

Fix an x monomial in a combination of x-Jacobian cofactors. Its vector
of coefficients in y annihilates the augmented matrix, as in the dense
argument. Hence its highest homogeneous part annihilates the linear
part of that matrix. Strip the common x multiplier from the queried
signature. The remaining leading term must occur in this homogeneous
kernel. This also holds after multiplying a witness by any monomial.

Give each equation the group of its kernel column. Each linear entry
uses only y variables from that group. Replacing the equation index by
one of these variables preserves the histogram of group counts, so
different histograms have disjoint output coordinates. Within one
histogram, form a column for every generator times a y monomial of
the required degree. Its entries are the coefficients after applying
the linear matrix. Visit these columns in **ascending** shifted module
order. A column dependent on earlier columns gives a kernel vector
with precisely that leading term. An independent column rules it out.
Columns beyond the last query cannot affect the answers. Output rows
untouched by every column through that query are zero on the prefix,
so omit them. For the two-group inputs this lets the linear check reach
all queries, including shifted y degrees six and seven. Wider inputs
retain candidates at or above the full y threshold in this pass.

For k x variables and working degree D, a direct x-side witness has
shifted x degree at most 1 + D − (k+3). The cofactor already costs
k+3 and each x multiplier costs another degree. The divisibility column
drops this cap to allow further shifts of a bounded witness. On the two
inputs reaching the opposite Jacobian, only its constant cofactors fit.
The replay checks that their pivots have shifted x degree D−1, strictly
above the x-side cap. They cannot cancel an x-side lead. Since these
pivots already have total degree D, only exact matches fit the trace.

### Which leading terms survive the constant coefficients?

A kernel vector for the linear part still needs lower terms that cancel
the constant contributions. Test this by giving the constant coefficients
a common homogenizer. For a candidate of shifted y degree s, the
coefficient vector has degree s−1. Pad every monomial through degree
q−1 with the homogenizer, where q is the largest shifted y degree in the
trace that fits the height budget. Set the homogenizer to one when
ordering columns. A dependence using only earlier columns now cancels
the whole polynomial, including its constant terms.

The single homogenizer couples the kernel columns. The second pass
therefore uses one block and includes **all** earlier columns, even those
that failed the first test as leading terms. Its height for t ordinary y
variables is (k+1) C(t+q, q). Above q retain the first pass’s decision.
A surviving vector need not belong to the bounded cofactor span.

### What changes on the two-group inputs?

On m7-n7-k4-r5 seed 1, testing the linear part through degree seven
excludes 41 of the earlier 1,950 candidates. Extending the affine
check from shifted y degree five to six excludes another 41. This
leaves **1,868 candidates carrying 40.28% of products**, down from
40.70%. The degree-six affine matrix uses 40,040 coefficient rows
and 14 evaluation rows across 42,042 columns.

On m8-n8-k4-r6 seed 1 the linear check excludes 110 of 5,672 candidates.
This lowers the ceiling from 52.10% to 51.98%. For example, the degree-seven
histogram (3, 4) has 35,280 possible output rows. Only 25,505 are touched
through the last query, which is column 30,952 counting from one.

### Extending the affine test with sparse columns

On the same 8×8 input, extending the affine test from shifted y degree
five through seven excludes **98 more signatures** carrying 63,253,086
products. All 98 have shifted y degree six and total degree seven.
Degree eight retains all 479 candidates. The ceiling is now **5,464
of 10,100 rows and 51.71% of products**. Five other GF(31) inputs
reach a higher affine degree without changing their ceilings.

At q = 7 the coefficient matrix has 5 C(19, 7) = 251,940 rows plus
16 point constraints. Each input column touches at most six ordinary
variables, the homogenizer and one evaluation row, hence at most
36 entries. Stream only those entries. Order output powers by descending
grevlex with the homogenizer last, so the highest ordinary degrees come
first. This row permutation preserves every column dependence.

During elimination, store only nonzero blocks of 64 consecutive
coefficients in each normalized pivot. Clear the whole range touched
by a column before starting the next one, including any blocks reached
during reduction. The pivot order on input columns stays ascending.
As a cross-check, a separate replay with all 297,024 columns through
q = 7 gave the same counts as stopping at the last query.

### Why must cofactors vanish at a solution?

At a solution (a, b) of the affine system, the augmented x-Jacobian
evaluated at y = b has (a, 1) in its right kernel. Its maximal minors
all vanish. Each coordinate of a cofactor vector is such a minor up
to sign. Thus every polynomial combination vanishes at y = b for
**every** x. This remains true separately for the coefficient of
each x monomial, including after any further monomial shift.

The replay substitutes a stored GF(31) assignment into every input
equation before using it. For the affine pass through degree q, append
one row per generator. The column for generator i and monomial p has
p(b) in row i and zero in the other evaluation rows. Set the homogenizer
to one. This requires any dependence to cancel both the coefficient
matrix product and the evaluation of each coordinate. The test is
necessary even when other solutions exist.

On m7-n7-k4-r4, the affine equations alone leave five extra candidates
at degree five, entries 98, 99, 118, 119 and 120 in the zero-based
`zeros` array. Evaluation rules out all five, accounting for 50,326
products. The all-column replay compares the remaining candidates
directly with the constant pivot set at each signature. The two tests
agree even when further monomial shifts are allowed.

## Bounds and next experiment

The split resolves all 4,650 untested KS rows from the
[first census](https://github.com/mfaulk/zeebra/pull/2115).
It finds 4,274 additional hits and rules out 376 within the full-degree
screen. All 456 candidates on m8-n6-k5-r3 match, yet account for just
4.10% of products. The completed screen still gives only a lower
bound on affine membership because cancellation can expose lower terms.

A criterion prototype should verify the augmented
identities and compare bases with and without the criterion on the balanced
affine and four high-share KS inputs above. It would need to charge for
generating the pivots. This experiment skips no solver rows and makes no
speed claim.
