# Which MinRank degrees and matrix sizes transfer across pencils? (#1789)

**Verdict:** reference. The GF(31) reference predicted both engines’ maximum degrees on all 45 seed-2 inputs. Exact matrix dimensions transferred on 41 of 45 conventional F4 rows and 33 of 45 signature rows.

**Measured at:** `62953e1decb60d4e9644270a9bcfbdf0db2f3c84`, 2026-12-13,
Apple M4 Pro, macOS arm64, rustc 1.95.0, serial development counts.
[All 90 rows](../../research/1789-degrees/tables.md) ·
[Protocol and replay](../../research/1789-degrees/README.md)

## Which degree?

Run the [five planted pencils](minrank-modellings.md) through all three
modellings at GF(31), GF(32003) and GF(2³¹ − 1), with seeds 1 and 2.
Both Zeebra engines agreed with msolve and Singular on every reduced
grevlex basis, including the 23-variable support-minors rows.

The same quotient dimension can accompany very different work. Take
the 5 × 5 rank-three pencil with four unknown coefficients. The table
shows seed 1 at GF(31), where D = 50 in each presentation.

| Model | First empty degree | F4 max column degree | F4 peak | Max signature degree with a matrix | Signature peak |
|---|---:|---:|---|---:|---|
| Kipnis–Shamir | 3 | 4 | 1,220 × 753 | 9 | 2,099 × 2,124 |
| Minors | 7 | 8 | 124 × 125 | 7 | 124 × 125 |
| Support minors | 3 | 4 | 1,776 × 1,013 | 9 | 1,059 × 1,100 |

Minors reaches the highest conventional column degree while building
the smallest matrices. Its largest conventional matrix occurs at degree
five. The maximum degree and maximum area describe different events.
The two engines label their batches differently, so compare degrees
within each engine.

## A prediction from the dimension

Start with the generic D from the pencil shape. Assume monomials through
degree d span min(D, C(n+d,d)) independent classes in n variables.
Taking successive differences gives the most compact possible degree
histogram at that dimension. This matched the entire staircase on 78 of
90 rows, including all 54 rows with D = 1.

All twelve misses are determined pencils in the minors presentation.
For D = 50, the model fills the last 15 places at degree four.
The actual tail is 10, 4, 1. There are 35 degree-four monomials in
four variables and 25 input minors. The observed degree-four deficit
of 25 already accounts for the delay. At D = 20 the analogous tail is
4, 1 in place of 5. These histograms were stable across both seeds
and all fields.

The homogeneous semiregular estimate matches the first empty degree
on none of the 90 rows. It matches the conventional maximum column
degree on 36. Affine degree falls and structured equations limit the
usefulness of this baseline. For example, the 6 × 6 rank-three
Kipnis–Shamir input at GF(31) seed 1 finishes with a linear basis,
yet its signature route reaches degree seven and 5,548 × 5,120.

## A prediction from a small-field run

After examining seed 1, use its GF(31) measurements to predict seed 2
at each field, matching shape and modelling. All 45 maximum degrees
per engine transferred. The largest multiplicative error in peak area
was 1.180 for conventional F4 and 1.286 for signature F4. The latter
includes a change from 54 × 51 to 63 × 34 on the 4 × 4 rank-two minors
input with three unknowns. A degree match does not guarantee a memory
budget. These five small shapes give no bound for larger rungs.

This covers item 4 on the small panel. Ladder admission and first
non-completion by engine, field and modelling remain with
[#1789](https://github.com/mfaulk/zeebra/issues/1789).
