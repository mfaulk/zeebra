# Multiblock F4 counts and Hilbert predictions (#1986)

**Verdict:** rejected as an exact stopping rule. The four-block forecast overcounts new leads at four multidegrees on each seed.

**Measured at:** `1deaead3`. [Records and replay](../../research/1986-multigraded/README.md)
and [per-seed results](../../research/1986-multigraded/tables.md).
These are counts on dense homogeneous controls over GF(32003).

## Where the matrix area concentrates

The [example](../../examples/multigraded_census.rs) supplies a split with
two variables per block to the existing `BidegreeCensus`. Its grouping key
already takes any number of degrees. Each observed matrix must split into
disjoint multidegrees preserving rows, columns and nonzeros.

As in [#1034](bilinear-feasibility.md), S divides the largest matrix area
by the largest block area across the run. The two maxima can occur at
different degrees. Each area is rows times columns. The three seeds agreed
on every entry below.

| Input degree | Equations | Matrix peak degree | Block peak degree | Highest basis degree | S through highest basis degree | Final S |
|---|---:|---:|---:|---:|---:|---:|
| (1,1) | 3 | 4 | 4 | 3 | 4.000 | 4.667 |
| (2,1) | 3 | 6 | 5 | 6 | 4.922 | 4.922 |
| (1,1,1) | 4 | 7 | 7 | 6 | 24.667 | 48.421 |
| (1,1,1,1) | 5 | 11 | 27 | 26 | 863.596 | 516.928 |

The mixed (2,1) control exceeds two before the last matrix. In four
blocks the degree-11 matrix reaches area 18,660,572. The largest block
grows from 21,608 through degree 26 to 36,099 at degree 27, reducing S.
The highest basis degree is an observable cutoff as in the
[bilinear study](bilinear-degree-peaks.md). Regularity remains undetermined.
These ratios describe rectangular storage opportunities on the observed
rows. They establish neither speedup nor the two cryptographic families
required by #1931.

## Exact check and forecast

For a target multidegree t, let B count monomials left after removing
multiples of all final leads of strictly lower total degree. Let H count
those left using the full leading ideal. Then B − H counts new minimal
leads at t. A monomial of equal total degree can divide another only by
being identical. These are final reduced basis counts, excluding temporary
pivots.

[hilbert.py](../../research/1986-multigraded/hilbert.py) computes a quotient
series by inclusion-exclusion. Start with the unit monomial of weight one.
For each generator g, subtract each old weight at the least common multiple
of its monomial and g. Combine equal monomials before grouping by degree.
Discard a term exceeding t in any block because subsequent least common
multiples cannot decrease an exponent. Divide the resulting numerator by
the product of (1 − zᵢ) raised to the size of block i, extracting coefficients
with binomial counts. Integer arithmetic is exact. The intermediate set of
least common multiples can still grow exponentially.

To forecast H, substitute the formal regular-sequence numerator
(1 − zᵈ)ᵐ for m equations of multidegree d and clip the resulting coefficient
at zero. Forecast max(0, B − forecast H) using the actual lower-degree
leads. This is a conditional prediction. No regular-sequence assumption
enters the exact calculation.

An independent elimination of all input multiples at each queried degree
checked the quotient dimension and the presence of each reported lead
among the grevlex pivots. All 1,614 checks agreed. This includes 1,050
cells through six extra degrees and 564 later positive cells. The panel
is exploratory. The first four extra degrees showed no misses, so the
window was widened.

As a separate full-basis check, Singular 4.4.1 returned the same 2,520
leading exponent vectors across the 12 cases. For each record, form the
input ideal from the stored terms and coefficients over GF(32003) in
variable order x₀, x₁, … with order `dp`. Set `option(redSB)`, compute
`std(I)`, and sort the `leadexp` vectors before comparing them with
`leads`. This checks the leading ideals only.

## A counterexample on every seed

For (1,1,1,1) inputs at target (1,3,3,3), there are 128 columns and
5 × 27 = 135 multiples. The forecast clips 128 − 135 to zero. Direct
elimination gives rank 125, leaving H = 3. The smaller leads leave B = 6,
so F4 adds three leads where the forecast expects six. All four permutations
of this target fail on each seed. The forecast totals 809 against 797
observed per seed. The other shapes match throughout the checked grid.

The remaining #1986 panel includes broader bilinear sizes, MinRank
modellings, round-separated systems and AIR. Affine or mixed-degree rows
need separate eligibility checks before applying this homogeneous count.
