# Last-round-first under grevlex (#1979)

**Verdict:** rejected. No rule met the 1.3× basis gain on two families with every slowdown at or below 1.05×. Keep the imported order by default.

**Measured at:** `a72b1980c21fab2b6b8fd6fd73d00f42f43ab7b0`, 2026-12-13,
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0 release without LTO.
[Full table](../../research/1979-orders/tables.md) ·
[Inputs, limits and replay](../../research/1979-orders/README.md)

## Where did the basis gain go?

The [earlier Poseidon result](structure-experiments.md) motivated a test
on the current Poseidon2 point fixtures. Keep grevlex fixed and reverse the
round blocks, preserving variable order within each block. On RF2 RP2 seed 0
the direction of the basis gain repeated in both fields. Its value for a
point task depended heavily on conversion.

| Field | Order | F4 ms | FGLM ms | Sum ms | Process peak MiB |
|---|---|---:|---:|---:|---:|
| KoalaBear | Imported | 1047 | 247 | 1294 | 397 |
| KoalaBear | Last round first | 75 | 1145 | 1220 | 2808 |
| Goldilocks | Imported | 4256 | 5013 | 9269 | 571 |
| Goldilocks | Last round first | 26 | 1852 | 1877 | 78 |

On KoalaBear a 13.94× basis gain became a 6% saving over both stages,
with about seven times the peak RSS. Direct read-off of the last operator
lost 490 of 505 border columns. On Goldilocks it lost 2,051 of 2,058,
yet Wiedemann conversion also sped up and the two stages together ran
4.94× faster. Both imported staircases allowed full read-off. Neither
staircase stability nor maximum matrix area alone predicts the winner.
Both incidence rules produced the imported order on every Poseidon2 row.

At RP3 the imported bases exceeded the 12 s cooperative limit in both
fields. Full reversal and round reversal finished F4 in 306–314 ms on
KoalaBear and 60–62 ms on Goldilocks. Neither completed conversion.
KoalaBear hit the 20 million reducer-entry limit and Goldilocks reached
the 8 s Wiedemann deadline. These comparisons have no speedup ratio.

## Why leave selection open?

- Full reversal also gained 1.312× on the height-one AIR, where swapping
  the public and trace blocks alone cost 1.016×. Greedy minimum degree
  gained 1.166× and decreasing incidence frequency cost 1.141×.
- On Feistel-MiMC, round reversal equals full reversal. Neither gained
  1.3× on any rung. At r9 F4 went from 103 to 113 microseconds (1.10×
  cost), outside the screen. These tiny calls build no observed matrix.
  Two unpinned reads cannot establish a durable regression of that size.
  Conversion took about 4.62 s either way.
- Full reversal gained 1.20× on Katsura and was within 1% on dense MQ.
  All other rules coincided with import on these controls.

For [#1945](https://github.com/mfaulk/zeebra/issues/1945), compare the
combined cost and memory of an order and its conversion route. Goldilocks
RP2 is a candidate for a targeted follow-up. The development screen gives
no basis for a universal helper or point-task option.

The table covers six rules, ten fixtures and two passes over 30 distinct
fixture/order pairs. Repeated completed bases matched by digest within
each order. Available quotient dimensions and point outcomes agreed across
orders. Every returned point satisfied the original equations after inverse
relabelling. MiMC r8 and r9 completed conversion above the extraction cap,
so their point outcomes remain unknown.
