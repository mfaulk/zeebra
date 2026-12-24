# Reductions per product at BN254, and a delayed-reduction lane for 4-limb fields (#1801)

**Verdict:** pending. The count clears the build rule and a 9-limb lane is 2.7× the same loop on reduced products at matrix level; the library lane and the pinned read are not done.

**Status:** count, bound and matrix-level prototype done, 2026-12-10, all in an instrument on the
public API. Nothing in `src/` changed and no default moved. The ratios are development figures.

**Measured at:** `18a98271` (`examples/wide_reduction_count.rs`, §2 and §4), with the count first
read at `edd9bf68`, before the prototype existed. Threadripper PRO 5995WX, rustc 1.99.1, the
crate's `release` profile, `CARGO_INCREMENTAL=0`. **Unpinned, with other sessions building
(load 9 to 30): every duration is a development figure.** The counts are exact. Records:
[`research/1801-wide-reduction/`](../../research/1801-wide-reduction/README.md). The commits
named here are tagged `measured/1801-go-rule`, `-count`, `-control` and `-lane`.

## 1. The go rule, declared before the count

This section was committed alone, as `caeea0b0`, before the instrument existed.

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

## 2. The count

`wide_reduction_count` runs conventional F4 at one worker and, on every batch matrix handed to
its observer before elimination, puts the reducer block first and replays the forward pass
(`reduce_rows_against_pivots_with(Backend::Adaptive, ..)`, the accumulator kernel). A counting
replica of that kernel is held to the shipped rows entry for entry on every batch. Katsura-9 is
`katsura::<10, _>`; its 465,765,546 products are the 465.8 M of
[`gpu-kernel-classification.md`](gpu-kernel-classification.md), the row the issue cites.
`mq-dense-12` is 24 quadratics in 12 variables with every monomial of degree at most two, the
shape of the corpus's `mq-dense` rows.

| | Katsura-9 | `mq-dense-12` |
|---|---:|---:|
| Batches, widest matrix (columns) | 10, 5,018 | 6, 1,260 |
| Target rows, of which reduce to zero | 3,329, 1,710 | 2,071, 855 |
| Pivot applications `A` | 3,936,682 | 544,592 |
| Coefficient products `P` | 465,765,546 | 77,779,702 |
| Cells read `R` | 5,830,256 | 734,005 |
| Products per read | 79.9 | 106.0 |
| Reductions per product today | 1 | 1 |
| Reductions per product in a lane, `(R + A) / P` | 0.0210 | 0.0164 |
| Most products in one cell before its read | 1,023 | 650 |

The counts are the same over BLS12-381 Fr: they depend on the supports, not on the field.

**A lane keeps one reduction in 48 on Katsura-9 and one in 61 on dense MQ.**

Accumulations per cell before it is read, as shares of the reads and of the products that
landed in those cells:

| Products in the cell | Katsura-9 reads | Katsura-9 products | `mq-dense-12` reads | `mq-dense-12` products |
|---|---:|---:|---:|---:|
| 0 (loaded only) | 3.8% | 0 | 9.1% | 0 |
| 1 to 4 | 32.5% | 0.8% | 12.2% | 0.2% |
| 5 to 27 | 24.8% | 3.9% | 19.6% | 2.5% |
| 28 to 64 | 11.3% | 6.2% | 14.7% | 6.1% |
| 65 to 256 | 16.7% | 28.6% | 30.0% | 41.0% |
| 257 to 1,024 | 11.0% | 60.6% | 14.4% | 50.2% |

The edges 4 and 27 are what an 8-limb cell admits with no carry limb, `⌊2⁵¹² / p²⌋`, over
BLS12-381 Fr and BN254 Fr. Cells within them hold under 1% and under 5% of the products. An
8-limb cell is not a design: the products are in cells that take hundreds.

**Where the shipped kernel's time goes**, from the unit costs (BN254 Fr; ns per step over 256
cache-resident cells: shipped step 20.9 to 21.6, lane multiply-add 7.4 to 8.1, lane read 12.3 to
13.7):

| | Katsura-9 | `mq-dense-12` |
|---|---:|---:|
| Shipped forward pass | 13.46 s | 2.04 s |
| Multiply and accumulate, `P · t_madd / T` | 28% | 28% |
| Reduction and modular subtract, `P · (t_field − t_madd) / T` | 47% | 51% |
| Outside the arithmetic | 25% | 20% |
| **Ceiling** | **1.84** | **2.02** |

Reduction is 1.7 to 1.8 times the multiplication it follows. At `edd9bf68`, before the prototype
was written, the ceiling read 1.85 and 1.99 over BN254 Fr and 1.89 and 1.86 over BLS12-381 Fr.
**The build rule (1.10 on both rows) is met.**

## 3. The bound

Let `p` be an odd prime with top limb `p₃ < 2⁶³ − 2³⁰`, so `p < 2²⁵⁵`, and write `x̃ = x · 2²⁵⁶ mod p`
for the Montgomery form of `x`, the representation the field already stores. A cell is nine
limbs, an integer `C` in `[0, 2⁵⁷⁶)`, with the invariant

```text
C ≡ x · 2⁵⁷⁶ (mod p)        where x is the cell's field value.
```

- **Load.** `C = x̃ · 2³²⁰`: the four limbs of `x̃` placed in limbs 5 to 8. No arithmetic.
- **Multiplier.** To subtract `f` times a pivot, once per application:
  `m = REDC((p − f̃) · s)` with `s = 2³²⁰ mod p`. This is one field product, and `m` is the
  Montgomery form of `−f · 2⁶⁴`, in `[1, p − 1]` for `f ≠ 0`.
- **Step.** `C += ṽ · m`, the unreduced 8-limb product of a pivot entry and the multiplier, with
  the carry into limb 8. `ṽ · m ≡ v · 2²⁵⁶ · (−f) · 2³²⁰ = −f v · 2⁵⁷⁶`, so the invariant holds.
- **Read.** Five Montgomery rounds divide by `2³²⁰`: `U = (C + Q p) / 2³²⁰` with `Q < 2³²⁰`, and
  `U ≡ x · 2²⁵⁶ = x̃`. Two conditional subtracts of `p` finish.

**Capacity lemma.** After `n ≤ 2³²` products into a loaded cell,
`C ≤ (p − 1) · 2³²⁰ + n (p − 1)²`, and `C + 2³²⁰ p < 2⁵⁷⁶`. With `b = p₃ + 1 ≤ 2⁶³ − 2³⁰` and
`p < b · 2¹⁹²`:

```text
C + 2³²⁰ p  <  p · 2³²¹ + n p²  <  2⁴¹⁶ (b · 2⁹⁷ + b²)  <  2⁴¹⁶ (2¹⁶⁰ − 2¹²⁷ + 2¹²⁶)  <  2⁵⁷⁶.
```

So no step carries out of limb 8, and the read's additions do not either. A row applies each
pivot at most once, so a cell takes at most one product per column of the matrix; the kernel
asserts the width is below `2³²`.

**Read lemma.** `U < C / 2³²⁰ + p ≤ 2p + n p² / 2³²⁰ < 2p + p · 2³² · 2²⁵⁵ / 2³²⁰ = (2 + 2⁻³³) p < 3p`,
and `U < 2²⁵⁶` by the capacity lemma, so `U` is four limbs and two subtracts reach `[0, p)`.

**Zero test.** Every load and every product is a positive integer and nothing wraps, so a cell is
the integer zero exactly when it was never loaded or added to. A cell whose value cancelled is
nonzero as an integer and reads as the residue zero. The lane needs no touched bitmap.

| | BN254 Fr | BLS12-381 Fr |
|---|---:|---:|
| Bits of `p` | 254 | 255 |
| `p₃ < 2⁶³ − 2³⁰` | yes | yes |
| Products an 8-limb cell admits, `⌊2⁵¹² / p²⌋` | 27 | 4 |
| Products a 9-limb cell admits before `C + 2³²⁰ p` reaches `2⁵⁷⁶` | 2⁶⁸·¹ | 2⁶²·⁹ |
| `(C + 2³²⁰ p) / 2⁵⁷⁶` at `n = 2³²` | 0.378 | 0.906 |
| Largest `U / p` at `n = 2³²` | 2 + 4.4 × 10⁻¹¹ | 2 + 1.1 × 10⁻¹⁰ |

The table is exact integer arithmetic. The instrument's tests run every step in a debug build,
where a carry out of limb 8 panics: random runs of 1 to 300 products over both fields, 5,000
products of `(p − 1)` by the largest multiplier into a load of `p − 1`, a cancelled cell reading
zero, and a modulus at `p₃ = 2⁶³ − 2³⁰` refused. The four lemmas are the 64-bit lane's
([`64-bit-lane.md`](64-bit-lane.md) §1) with a carry limb in place of its fold: at four limbs a
fold of `2⁵¹² mod p` would cost eight more add-with-carries on every product, and the carry limb
costs one.

A modulus of a full 256 bits (secp256k1's two fields) is outside the bound as written, and its
case is not worked out here.

## 4. The prototype, at matrix level

`lane_forward` in the instrument is the forward pass on 9-limb cells: pivots as columns and
Montgomery limbs apart, a walk that reads a cell when it reaches it, multiply-adds with no
reduction. It reproduces the shipped kernel's rows entry for entry on every batch of both rows
over both fields. It is not in the library: the public API reaches a field element's limbs only
through its canonical residue, so the instrument converts rows in and out and clocks that apart.
A kernel inside the library would read the stored Montgomery limbs and pay no conversion.

Sum over batches of the best of three repetitions, the arms' order rotating each repetition:

| Row | Shipped (s) | Shape control (s) | Lane (s) | Conversions (s) | Shipped ÷ lane | With conversions |
|---|---:|---:|---:|---:|---:|---:|
| Katsura-9, BN254 Fr | 13.46 | 11.84 | 4.33 | 0.15 | **3.11** | 3.00 |
| Katsura-9, BLS12-381 Fr | 13.72 | 11.64 | 4.27 | 0.15 | **3.21** | 3.10 |
| `mq-dense-12`, BN254 Fr | 2.04 | 1.82 | 0.66 | 0.02 | **3.09** | 3.01 |
| `mq-dense-12`, BLS12-381 Fr | 2.11 | 1.76 | 0.62 | 0.02 | **3.41** | 3.31 |

**The lane ran past its ceiling, and the ceiling was not wrong about the arithmetic.** A change
of arithmetic alone cannot beat 1.84 to 2.02. The prototype's loop also drops work the shipped
accumulator kernel does on every product: two zero tests and two counter updates to keep the
row's nonzero count, a 40-byte `(usize, F)` entry where the lane reads a column and a value
apart, the product on each pivot's lead, and a scale of a new pivot's whole span where the lane
scales its nonzeros. The ceiling assumed the lane kept all of that.

So the instrument has a third arm, `shape_forward`: the lane's loop, layout and bookkeeping with
field cells and the field's own reduced product. It also reproduces the shipped rows. The ratio
splits:

| Row | Shape alone: shipped ÷ control | Delay alone: control ÷ lane |
|---|---:|---:|
| Katsura-9, BN254 Fr | 1.14 | **2.74** |
| Katsura-9, BLS12-381 Fr | 1.18 | **2.73** |
| `mq-dense-12`, BN254 Fr | 1.12 | **2.75** |
| `mq-dense-12`, BLS12-381 Fr | 1.20 | **2.84** |

An earlier read of the same three arms at `51fe45cd` gave 1.14 to 1.17 and 2.66 to 2.79.

- **Delaying the reduction is 2.7× on the kernel.** That is the unit costs' ratio,
  `t_field / t_madd` = 2.7 to 2.8, nearly undiluted, because the reads and multipliers are 2% of
  the products (§2) and the lean loop has little else in it. The lane spends 9.3 ns a product on
  Katsura-9 against a multiply-add of 8.1 ns.
- **The shape is 1.12 to 1.20× on its own**, with no lane, on the conventional accumulator
  kernel. It is a separate finding (#1818) and is not the lane's to claim.
- **The cells' width did not show.** 72-byte cells over 5,018 columns are 361 kB, inside L2, and
  the rows here are dense enough that the walk is nearly sequential. A matrix whose working row
  leaves L2 is not among these rows.

Against the complete-solve rule: 3.0 to 3.4 against the shipped kernel and 2.7 against the
control are far past 1.10 on both rows, but they are unpinned. **The rule asks for the pinned
read, which is not taken here.**

## 5. What this does not show

- **The default route.** The batches are conventional F4's. Under the default options both rows
  take the signature engine at one worker: 0.73 s for Katsura-9 and 1.67 s for `mq-dense-12`
  over BN254 Fr, whole call, against forward passes of 13.5 s and 2.0 s on the conventional
  route. The signature engine's field reducer already has the lean shape (no nonzero count, the
  lead skipped), so of the two factors only the delay would carry over. Its
  accumulation depth, and so its reads per product, is not counted here: its matrices are much
  smaller on Katsura, and a cell that takes 5 products where these take 80 keeps about one
  reduction in 5, not one in 48. **A count on the signature engine's batches comes before any wiring.**
  That count is [`1817-signature-cell-depth.md`](1817-signature-cell-depth.md): the cells are
  deeper, not shallower, and a lane keeps one reduction in 43 to 408 there.
- **A complete solve.** Forward elimination was 95% of Katsura-9 at one worker on the
  conventional route ([`gpu-kernel-classification.md`](gpu-kernel-classification.md)); nothing
  here measures a call.
- **More than one worker,** where a 72-byte cell is 2.25 times the working row per worker.
- **Memory.** A lane's pivots are the field's own limbs, so only the working row grows.
- **aarch64.** The carry chains differ, and this read is x86-64 only.

## 6. Against the earlier lanes

| Lane | Per product, the lane removes | Verdict |
|---|---|---|
| 31-bit ([`31-bit-lane.md`](31-bit-lane.md)) | a `u64` remainder | adopted in the signature engine |
| 64-bit ([`64-bit-lane.md`](64-bit-lane.md)) | the reduction's two word multiplies | opt-in; lost to the column scan as a default ([`reducer-column-scan.md`](reducer-column-scan.md) §6) |
| 4-limb, this note | 16 of 32 limb multiplies, their carries and a modular subtract | 2.7× at matrix level, unpinned |

The 64-bit lane had one word multiply to keep and two to remove, and a `u128` cell beside a
`u64` value. Here the product that stays is as large as the reduction that goes, which is why the
[CPU review](cpu-performance-review.md)'s O4, "lazy reduction for 256-bit fields", sized medium
to large and unmeasured, measures at 2.7× on the kernel. Its "9-limb cells, carry proof" is §3.

## 7. What remains

1. **The library lane** (#1817): the kernel beside the three lanes of `src/linalg/lane.rs`,
   reading stored Montgomery limbs, behind an off-by-default switch with the instrument's
   equality tests; first a count on the signature engine's batches, then its field reducer.
   The kernel now exists, unwired: `src/linalg/lane/wide.rs` (`WideLane`, with §3's arithmetic,
   admission and this section's tests, held to the shipped rows). The instrument runs it as a
   fourth arm, `library_lane_ns`. The switch now exists too, off by default on both engines
   (`SignatureTuning::wide_lane`, `F4Lanes::wide_lane`); the reads of item 2 remain.
2. **The pinned matrix-level read** on the bench host, which the complete-solve rule waits on,
   and the complete-solve read after it (#1817, item 4).
3. **The accumulator kernel's bookkeeping** (#1818), which is independent of the lane.

The instrument stays for #1817, which builds the kernel from its prototype and holds it to its
tests: `examples/wide_reduction_count.rs`, `# Owner: #1801, #1817` above its entry in
`Cargo.toml`. It is an example on the public API with no `research-*` feature, no `cfg` site in
the library and no nightly set, as `linear_generator_count` and `band_screen` are.
