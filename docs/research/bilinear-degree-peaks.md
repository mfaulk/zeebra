# Why the homogeneous 7 × 7 bilinear ratio falls (#1986)

**Verdict:** reference. Degree 11 accounts for the median drop. The (4, 7) block sets the denominator in 17 of 18 runs.

Later degrees matter for one sparse exception.

**Measured at:** `6d0b7e29`, conventional grevlex F4, matrix counts only.
[Inputs, records and reproduction](../../research/1986-bilinear-degrees/README.md)
and [all degrees](../../research/1986-bilinear-degrees/tables.md).

## What changed at degree 11

The [original census](bilinear-feasibility.md#51-instrument)
defined S as the largest matrix area divided by the largest bidegree block
area. Area is rows times columns. The two peaks can occur at different
degrees. For each prefix ending at degree d, take both maxima over all
matrices through d, divide, then take the median across the 18 inputs.

| Shape | Median S through degree 8 | Through 9 | Through 10 | Through 11 | Final |
|---|---:|---:|---:|---:|---:|
| 6 × 6 | 12.448 | 12.448 | 10.423 | 10.423 | 10.423 |
| 7 × 7 | 14.217 | 14.975 | 14.457 | 2.891 | 2.888 |

On 7 × 7 the median largest block within a degree grows from 197 million
entries of rectangular area at degree 10 to 988 million at degree 11.
The whole matrix has already peaked at degree 9 on 16 inputs. For example,
at GF(32003), full support, seed 1, the degree-9 matrix has area
2,845,559,460. The degree-11 matrix has area 2,096,023,230 and its
(4, 7) block alone occupies 988,489,054. The ratio through degree 11
therefore uses the earlier matrix and this later block.

On 6 × 6 every matrix peak is at degree 8. The (4, 6) block sets the
block peak on 17 inputs at degree 10. The corresponding growth in median
block area is much smaller, from 9.90 million at degree 8 to 11.80 million
at degree 10. This accounts for the smaller decline at that size.

## How late is late?

The affine regularity bound in [§4 of the feasibility note](bilinear-feasibility.md#4-assumptions-table-draft)
assumes a different system. Here each input is homogeneous with 2k − 2
equations in 2k variables. We use the highest degree in the returned
reduced basis as an observable cutoff. This leaves the actual degree
of regularity undetermined.

Every 7 × 7 basis reaches degree 11. Matrices strictly beyond that degree
contribute a median 10.4% of summed matrix area. Removing them leaves
the median S at 2.891. The hypothesis that work strictly after the last
basis degree explains the typical drop fails on these inputs.

The exception is GF(32003), support 300 per thousand, seed 2. Its S is
5.858 through degree 11. At degree 12 the matrix peaks at 61,246,548,224.
The entire degree-13 matrix is one (6, 7) block of area 59,863,196,379.
This takes S down to 1.023. A single prefix cutoff would miss that case.

## Checks and scope

All 36 reconstructed runs match #1034 on the matrix count, maximum column
degree, largest and summed matrix and block areas, and column count.
Disjoint columns within each homogeneous matrix make this reconstruction
possible. Affine rows can duplicate columns across blocks. The ratio
describes the observed rows and gives no execution-time guarantee for a
new schedule. The multi-block families and Hilbert series in #1986 remain open.
