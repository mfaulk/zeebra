# When does small-prime lane conversion pay? (#1948)

**Verdict:** rejected. Keep four predicted products per matrix entry per worker. Neither lowering the threshold to two nor forcing the lane gained 1.05× on two families.

**Measured at:** `3ad0896aebd68cc48900196cf7a750460d88e79e`, 2026-12-13.
Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release with LTO off and
`research-sigf4`. Unpinned development runs at one and eight workers.
[Protocol and records](../../research/1948-lane/README.md) ·
[All 248 batch observations and call ratios](../../research/1948-lane/tables.md).

## The same matrix size can give different answers

On GamBa MinRank q = 7 at eight workers, the last three matrices each
hold roughly eleven million entries. The lane wins the first of these and
loses the last two. Times are median milliseconds over three solves per arm.
Setup includes allocation and packing the reducer block.

| Degree | Predicted reuse | Actual reuse | Field | Forced lane | Of which setup | Shipped choice |
|---|---|---|---|---|---|---|
| 15 | 9.91 | 10.43 | 78.71 | 61.71 | 47.04 | Lane |
| 16 | 3.48 | 3.46 | 25.44 | 26.68 | 21.50 | Field |
| 17 | 0.69 | 0.73 | 7.24 | 29.71 | 28.31 | Field |

Forcing the last batch converts 10,542,023 coefficients into the lane and
returns none. Setup alone takes nearly four times the entire field elimination.
Across all MinRank batches at eight workers the highest losing reuse was
3.68 and the lowest winning reuse was 7.99. Four falls between them.

## Where the threshold matters

The [shipped rule](m43-l-adoption.md) scales the preceding batch's credited
products per entry by the ratio of current to preceding target counts, then
divides by workers. The tables compare this prediction with realized reuse.
The observed break-even interval runs from the highest loss to the lowest
win at positive product counts. Several families have overlapping ranges,
including Eco-12 and Cyclic-8 at both widths. Tiny batches can reverse the
ordering. These are observations from individual shapes, with no fitted cutoff.

- On planted MQ-18 at GF(31) and GF(32003), four admits over 99.99% of
  credited products at both widths. On MinRank it admits 96.35% at eight.
- On Cyclic-8 at eight workers, admitted batches account for 88.09% of
  1.19 billion credited products. The lane actually executes 1.78 billion
  products including discarded work. The reuse predictor sees the credited
  count. The conversion census counts every pass.
- On Noon-9, four admits no batch. Forcing the lane costs 1.122× at one
  worker and 1.235× at eight, outside the 1.02× guard. Two takes 1.019×
  and 0.999× respectively, but its best whole-call gain anywhere is about 1.02×.

The structured fixtures use GF(32003). Katsura-11 and -12 follow
[#1843](1843-small-prime-lane-rule.md)'s variable counts. All 224 calls
agreed on the ordered basis digest within each fixture. The evidence covers
signature elimination at these widths only. No default change or bench-host
adoption run follows.
