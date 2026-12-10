# Reductions per product at BN254, and a delayed-reduction lane for 4-limb fields (#1801)

**Verdict:** pending. The go rule of §1 is declared; the count has not been read.

**Status:** go rule committed before the instrument ran (this commit carries no figure).

## 1. The go rule, declared before the count

The shipped forward kernel on a 4-limb field is `cell -= value.mul_prepared(&factor)`: one
Montgomery product, which is a 4 × 4 limb product and a 4-round reduction interleaved, and one
modular subtract, per coefficient product. So the count of reductions per product *today* is one
by construction. What a count can decide is how many of those reductions a lane would keep.

A delayed-reduction lane accumulates the unreduced 8-limb product into a wide cell and reduces a
cell once, when it is read. Per target row it pays

- one integer multiply-add per coefficient product (`P` of them),
- one wide reduction per cell read (`R`: every cell the row loaded or a product touched),
- one extra field product per pivot application (`A`), which rescales the multiplier (§3).

The instrument measures `P`, `R` and `A` on the captured batches of each row, the shipped
kernel's forward time `T` on the same batches, and the three unit costs in a cache-resident loop:
`t_field` (the shipped product and subtract), `t_madd` (the lane's multiply-add) and `t_read`
(the wide reduction). The lane's **ceiling** on a row is

```text
ceiling = T / (T − saved),    saved = P · (t_field − t_madd) − R · t_read − A · t_field
```

It is a ceiling because it charges the lane nothing for its wider cells (72 bytes against 32),
for scanning them, or for converting rows in and out.

- **Build rule.** The prototype of §4 is built only if the ceiling is at least **1.10** on
  *both* rows, Katsura-9 and the dense MQ row, over BN254 Fr. In the issue's terms: the share of
  forward time a lane can remove, `saved / T`, is at least 9.1% on both. Under it, this note is a
  stop record and nothing is built.
- **Complete-solve rule.** A complete-solve read is justified only if the prototype's
  matrix-level ratio against the shipped kernel is at least **1.10** on both rows on the bench
  host, pinned, with the echelon identical entry for entry. A development figure on an unpinned
  host decides nothing beyond whether that read is worth a bench hour.
