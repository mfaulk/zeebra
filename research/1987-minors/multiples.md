# Affine cofactor multiples through the working degree (#1987)

See the [degree bounds](../../docs/research/jacobian-minor-census.md). The last column uses all coefficient products. The +1 and +2 columns count new hits first witnessed one or two degrees later.

## ks-m4-n4-k4-r2-s1

Ranks by multiplier degree starting at zero are [28] for the x Jacobian and [28] for the y Jacobian, before multiplying by monomials in the differentiated block.

| Degree | Zeros | Hits by this degree | Hits by final degree | New hits | +1 | +2 | New products | Hit products | All products | Hit share |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 160 | 0.00% |
| 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2935 | 0.00% |
| 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 13951 | 0.00% |
| 5 | 31 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 69829 | 0.00% |
| 6 | 48 | 0 | 7 | 0 | 0 | 0 | 0 | 4750 | 85362 | 5.56% |
| 7 | 21 | 5 | 5 | 0 | 0 | 0 | 0 | 14030 | 29284 | 47.91% |
| Total | 100 | 5 | 12 | 0 | 0 | 0 | 0 | 18780 | 201521 | 9.32% |

## ks-m5-n5-k4-r3-s1

Ranks by multiplier degree starting at zero are [210, 870, 2355] for the x Jacobian and [45] for the y Jacobian, before multiplying by monomials in the differentiated block.

| Degree | Zeros | Hits by this degree | Hits by final degree | New hits | +1 | +2 | New products | Hit products | All products | Hit share |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 334 | 0.00% |
| 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8604 | 0.00% |
| 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 93869 | 0.00% |
| 5 | 36 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 822761 | 0.00% |
| 6 | 137 | 0 | 15 | 0 | 0 | 0 | 0 | 103602 | 3180368 | 3.26% |
| 7 | 185 | 25 | 83 | 58 | 13 | 45 | 738544 | 1092758 | 2721577 | 40.15% |
| 8 | 31 | 5 | 5 | 0 | 0 | 0 | 0 | 12106 | 687651 | 1.76% |
| 9 | 19 | 9 | 9 | 0 | 0 | 0 | 0 | 300973 | 398300 | 75.56% |
| Total | 408 | 39 | 112 | 58 | 13 | 45 | 738544 | 1509439 | 7913464 | 19.07% |

## Larger inputs reaching the y Jacobian threshold

| Fixture | Working degree | Cofactor rows | Pivots | Lower-degree pivots |
|---|---:|---:|---:|---:|
| ks-m7-n7-k4-r5-s1 | 13 | 91 | 91 | 0 |
| ks-m8-n8-k4-r6-s1 | 15 | 120 | 120 | 0 |
