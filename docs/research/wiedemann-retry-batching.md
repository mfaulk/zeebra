# Should Wiedemann batch the two remaining projections? (#1962)

**Verdict:** rejected. Neither target retries today. On a separate GF(2) panel with genuine retries, the width-two sequence sweep gives only 1.011× overall.

**Measured at:** `93191f94`, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0 release
without LTO, unpinned development measurements.
[Records and replay](../../research/1962-retry/README.md) · [Tables](../../research/1962-retry/tables.md)

## Why the original opportunity disappeared

[The earlier block study](block-krylov-conversion.md) paid for three projections
on powers. Since [#1264](certified-noncyclic-projection.md), a short recurrence
that annihilates the class of 1 proves that its Krylov space has dimension below
the quotient dimension D. Changing the random projection cannot enlarge that space.
[The prefix check](wiedemann-early-stop.md) can establish this even before 2D terms.

On GF(65537), both forced Wiedemann and adaptive conversion take **one attempt**
on each requested fixture. Powers (five variables, D = 3,125) and cyclic-7
(D = 924) fall back to classical FGLM with `NonCyclicProjection`. Cyclic-7
uses just 714 operator products. The shape control wd-4-8 (D = 4,096)
certifies its first projection. Both strategies return matching basis digests
on each fixture. A retry-only branch would never run here.

## What if the first projection really is unlucky?

Over GF(2), take `x - y, y^D - 1` for every D from 128 through 159. The powers
of y span the quotient, so a short recurrence cannot certify closure below D.
The shipping solver succeeds at once on 15 rows and retries on 17. Each result
agrees with classical FGLM.

For those 17 rows, replay the fixed projection stream in order. Compare only the
remaining sequence work, using #731's operator mirror and full 2D sequences for
both queried classes. The scalar sweep stops at the observed attempt count.
The paired sweep interleaves projections two and three. Both lanes match their
serial counterparts term for term. The first full-degree recurrence agrees with
the certified attempt, including the six cases where all three fail.

| Retry outcome | Rows | Serial | Paired | Serial / paired |
|---|---:|---:|---:|---:|
| Second succeeds | 7 | 120.1 µs | 180.5 µs | 0.666× |
| Third needed | 10 | 322.6 µs | 257.4 µs | 1.253× |

Times sum the per-row medians of ten alternating-order pairs. Computing an
unneeded third sequence consumes almost all the savings on rows that need both.
This is a sequence microbenchmark. It excludes reconstruction and certification,
and the mirror collects variable moments beyond the D used in production.
The requested 1.3× gain has no support on this panel. Keep the scalar path
unchanged, including the shape control. No production change was timed against
the 1% control bound.
