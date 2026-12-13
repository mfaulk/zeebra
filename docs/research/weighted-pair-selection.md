# Does weighted degree improve F4 pair selection? (#1989)

**Verdict:** rejected. Only sd-ellipsoid-2 cleared the 1.5× matrix reduction required on two fixtures. Its smaller peak came with an extra batch.

**Measured at:** `08b0a373` with a private queue overlay, Apple M4 Pro, macOS 15.7.3
arm64, rustc 1.95.0 release without LTO. [Records and replay](../../research/1989-weighted/README.md)
and [complete table](../../research/1989-weighted/tables.md).

## Fixed order, different batches

[The detector study](weight-vector-detector.md) changed the monomial order.
Here both arms use the same weighted order with reverse lexicographic ties.
Conventional F4 selects the pairs of minimum LCM degree, measured either by
the sum of exponents or by their dot product with the weights. The private
driver caches that key at insertion and uses it for heap order and batch
boundaries. The monomial comparisons, within-batch tie break, pair criteria
and total degrees used in divisibility filters stay fixed. Hilbert scheduling
is off. The experiment changes neither default selection nor routing.

The three ellipsoid systems are weighted homogeneous over GF(2³¹ − 1) with
weights (2, 1, …, 1). The peak is the largest actual batch by rows times
columns. This measures matrix dimensions, without assuming dense storage.
Calls are unpinned medians of ten after one warmup per arm, with matrix
tracing in a separate process. Small timing differences are inconclusive.

| Ellipsoid | Total → weighted peak | Batches | Call (µs) |
|---|---|---|---|
| 2 | 87 × 204 → 55 × 135 | 7 → 8 | 106.6 → 109.7 |
| 4 | 96 × 270 → 96 × 270 | 10 → 10 | 138.5 → 140.2 |
| m2 | 121 × 254 → 121 × 254 | 4 → 4 | 131.3 → 133.2 |

The first peak falls by a factor of 2.39. On ellipsoid-4 the middle batches
change but the ninth still dominates. On m2 every batch dimension repeats.
All ten synthetic chains use the detector weights from #1192, which already
make the leading monomials pairwise coprime. They build no matrices.
Feistel-MiMC r5 over GF(2⁶⁴ − 59) also builds none with input weight 1 and
weight 3 for each new left branch after a cubic round. This last model is
inhomogeneous and tests a heuristic weighting.

## Checks and scope

Every surviving pair still enters completion unless a criterion discards it.
Changing the selection order preserves the unique reduced basis in the fixed
order. All 15 paired basis digests agree. With all weights set to one on
ellipsoid-2, the four matrix dimensions also agree batch by batch.
A caller still has to request a weighted order. For a zero-dimensional ideal
FGLM can use that basis as its source for lex conversion. There is no general
conversion back to grevlex for the positive-dimensional ellipsoid rows.
