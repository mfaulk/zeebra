# Weighted Hilbert series, a weighted-homogeneous corpus, and what accepts a weighted order (#2427)

**Verdict:** adopted. `WeightedHilbertSeries` is library API and agrees with Singular on 60 of 60 instances; weighted degree is the measure to report on weighted-homogeneous input; no routing change.

**Status:** laptop stage, 2026-12-25. Counts only. The paper that prompted the issue (ePrint 2026/3510) has not been read.

**Measured at:** `96a26a3f`, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, `--release`,
Singular 4.4.1. Every figure is a count and does not depend on the machine.
[Records and replay](../../research/2427-weighted-hilbert/README.md) and the
[complete table](../../research/2427-weighted-hilbert/tables.md).

## What was missing

Weighted orders have existed since #306, with a Singular oracle (#624), a detector (#1192) and a
rejected selection rule (#1989). Hilbert series were graded by total degree only, so a
weighted-homogeneous system had no expected invariant to check a basis against, and no test
corpus existed with known quotient dimensions under unequal weights.

## The series

`WeightedHilbertSeries` is `numerator(z) / Π (1 − z^{w_j})` under `deg x_j = w_j`. It is the
existing recursion with the pivot's shift measured in its weight. Its tests compare it with
enumeration under four weight vectors, with `HilbertSeries` at unit weights, and with
`Π d_i / Π w_j` on a monomial complete intersection.

## The corpus

Ten weight and degree vectors in three to six variables, quotient dimensions 16 to 1,296, over
GF(2³¹ − 1). Each generator has every monomial of its weighted degree with a random nonzero
coefficient (*homogeneous*), or every monomial up to that degree (*affine*, a planted quotient
dimension). Three seeds each, 60 instances.

Every instance passes every check:

| Check | Result |
|---|---|
| Quotient dimension from the series, under both orders, equals `Π d_i / Π w_j` | 60 of 60 |
| FGLM's quotient dimension equals it, from both bases | 60 of 60 |
| Numerator equals `Π (1 − z^{d_i})`, under both orders (homogeneous rows) | 30 of 30 |
| Lex bases converted from the grevlex and the weighted basis are equal | 60 of 60 |
| Buchberger's leading ideal under the weighted order equals F4's (dimension ≤ 150) | 36 of 36 |
| Singular under `wp(w)`: membership, leading ideal, `vdim`, weighted numerator | 60 of 60 |

The three seeds of a row give identical counts on all 20 rows. The Singular check fails when
handed the grevlex basis or an altered numerator, so it is not vacuous.

## What accepts a weighted order

Read from the code and exercised by the corpus where marked. The table is in the
[guide](../guide/grobner-bases.md#what-accepts-a-weighted-order). No entry point was found that
takes a weighted order and silently grades by another one. Two behaviours are worth knowing:

- Conventional F4 accepts the order and still selects pairs by total degree. That is the
  arrangement #1989 measured and kept.
- Under `GradedEngine::Adaptive` a weighted order goes to conventional F4 and
  `F4Statistics::graded_route` is `None`, not `Shipping(Order)`. The route record does not say
  why the signature engine was not considered.

## Is weighted degree the more informative measure?

On weighted-homogeneous input, yes, for two reasons the table shows.

**The top degree is predictable in weighted degree and not in total degree.** On all ten
homogeneous rows the largest weighted degree of a minimal leading monomial is at most
`Σ d_i − Σ w_j + max w_j`, under both orders, and equals it on six. This is the shape of the
bound in Faugère, Safey El Din and Verron for weighted homogeneous systems; that paper was not
consulted here. The top pair degree by total degree has no such formula on these rows: it is 13
under grevlex and 17 under the weighted order on `n4-w1.2.3.4`.

**Total-degree batches under a weighted order end with batches that find nothing.** On
`n4-w1.2.3.4-d12.12.12.12` the weighted order runs 78 batches against 32, and its batches at
total degree 14 to 17 add no basis element. Across the 20 rows the weighted order has more
batches on 14 and never fewer.

The weighted order itself is mixed, as #1192 and #1989 found:

| Count, weighted against grevlex | lower | equal | higher |
|---|---:|---:|---:|
| Basis size | 15 | 5 | 0 |
| Zero rows | 13 | 5 | 2 |
| Pairs reduced | 12 | 6 | 2 |
| Largest matrix, columns | 2 | 4 | 14 |
| Batches | 0 | 6 | 14 |

The basis is smaller and fewer rows reduce to zero, but the largest matrix is usually wider.
Nothing here is a reason to reopen routing.

## Not answered

- Whether the weighted series predicts per-degree pivot counts. F4's batches are by total
  degree, so a batch mixes weighted degrees and its rank is not a coefficient of the series.
  Answering it needs selection by weighted degree, which is #1989's private overlay and was
  not rebuilt.
- Wall time and memory. Bench-host columns are still open on #1192.
- The use of weighted orders in ePrint 2026/3510.
