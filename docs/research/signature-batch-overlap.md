# Can the signature engine start the next batch early? (#1954)

**Verdict:** rejected. Only Eco-13 clears half of symbolic work through early selected pairs. On dense MQ-14 and bilinear 4×12 every selected pair needs a newly inserted element.

**Measured at:** `c55b878f8ec6d44e48c3ba6dbc37d86e64963f5b`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release with LTO off and
`research-sigf4`. Development counts on BabyBear, grevlex, forced signature
route. Historical stage shares at `8acc419b` on the Threadripper PRO 5995WX.
[Protocol and records](../../research/1954-overlap/README.md) ·
[Every matrix](../../research/1954-overlap/tables.md).

## The queue overstates the opportunity

| System | Raw pairs queued early | Selected pairs known early | Same reducer | Stable terms | Reached terms | Regular terms |
|---|---|---|---|---|---|---|
| Eco-13 | 99.36% | 4,548 / 5,594 | 97.46% | 92.49% | 65.68% | 56.31% |
| Full MQ-14, seed 0 | 94.20% | 0 / 8,442 | 84.71% | 76.24% | 0% | 0% |
| Affine bilinear 4×12, seed 1 | 95.85% | 0 / 20,475 | 95.50% | 67.01% | 0% | 0% |

One and eight workers gave identical input and ordered basis digests and
identical counts for all 56 matrices.

On bilinear, 3,722,709 of 3,883,729 pairs were in the queue before the
preceding elimination finished. None supplied the pair retained by selection.
Even though 400,996 reducer rows survive the update checks, a scheduler
starting from the retained early pairs has no starting row. MQ gives the
same result. Predicting columns from other sources, such as pairs that will
be rejected, would be a different experiment with potentially substantial
wasted work.

On Eco-13 one of the 4,548 early selected pairs fails the lead check. The
other 4,547 reach 97,021 of 160,630 reducer rows, falling to 81,886 (50.98%)
under strict signature order. The latter rows contain 32,093,331 of
56,990,133 reducer terms. All of that opportunity comes when the degree
advances. None of the 127 pairs selected at a repeated degree were queued
one matrix early. Across the three systems the rewriter test removed no
additional reducer rows after the lead check.

## Which rows can be prepared?

Count adjacent **nonempty matrices** in execution order. A later matrix can
have the same shifted degree as its predecessor. The trace retains the basis
length just before the preceding matrix added elements. The difference from
the current length is **Added** in the [tables](../../research/1954-overlap/tables.md).

1. **Queued** counts raw pairs with both element IDs in that prefix. Pairs
   are created upon insertion of the later element. **Known** repeats the test
   on the specific pair retained per signature after syzygy, rewrite and
   duplicate filtering. Input generators are excluded from both denominators.
2. **Same** counts reducer choices that predate the update. Removing the new
   suffix cannot change an old winner of the least-ratio search, including
   the newest-on-ties rule. **Clean** further requires that no new lead
   divide the column, even if the old winner still wins. **Stable** also
   excludes rows for which a new element becomes the canonical rewriter.
   The probe uses the engine's shifted signatures, equal-index divisibility
   and greatest-ratio rule with ties going to the latest element.
3. **Seeds** are known selected targets passing those same vetoes. **Reached**
   follows their actual column handles to stable reducers, recursively. This
   permits symbolic assembly regardless of signature order. **Regular** only
   follows edges where the reducer multiple has strictly smaller signature
   than its parent. A row reached from multiple parents counts once. The
   last three columns weight stable, reached and regular rows by their term
   counts, divided by all reducer terms. A row with many terms costs more
   to materialize than a short one.

This measures a specific policy that discards invalid paths. It uses hindsight
about which queued pairs survive selection and which matrix comes next.
An implementation could waste work on rejected pairs or guess the wrong
degree. Conversely, speculation from additional sources could reach other
stable rows. Regular paths allow local signature-safe reductions. They do
not authorize committing a pivot out of order. The counts omit the cost of
revalidation, remapping columns and sharing workers with the current batch.

## Decision

The two-of-three requirement fails even before requiring strict signature
descent. This holds by reducer rows and by entries, aggregated over all
transitions. No overlap prototype follows. For context, the two clean
32-worker [M41 stage reads](m41-c-stage-table.md) put symbolic preprocessing
at 10.20–10.42% of MQ-14 and 3.47–3.51% of bilinear. The former clears the
10% timing bar but has no early selected pair. Eco-13 has no matching row
in that table. Its timing cannot change the decision. The counts measure
potential reuse on this forced route and imply no speedup for conventional F4.
