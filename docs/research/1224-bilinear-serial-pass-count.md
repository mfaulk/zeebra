# M43 M: bilinear's serial pass, counted by signature bidegree (#1224)

**Verdict:** rejected: no-go on the count. A multidegree split of the batch removes or divides 2.4% of the serial pass on bilinear 4×12 and 3.8–9.2% on 5×5 to 7×7, which is about 1% of the 32-worker call against a go rule of 20%. The pass's time sits in one batch past the degree of regularity, where one bidegree class holds 96% of the work (4×12) or 62% of the products use another class's pivot (7×7). Nothing is built.
**Status:** laptop stage done, 2026-12-12: the count, and a provisional no-go that no 32-worker read can change (§4). Bilinear 8×8 was not counted. The instrument was never merged (§6).
**Measured at:** Zeebra `3760bc1f` (tag `measured/1224-serial-pass-count`: `main` `d048561f` with the instrument), `m34_matrix` built `--release --locked --features research-pass-count` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1; the stage clocks from the same tree built `--features research-sigf4`. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-12, **unpinned, no reservation, beside five other sessions' builds** (load 15–46): every count is exact, every second is a development figure. The 32-worker figures are quoted from [`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) (`9b409cbc`).
**Records:** [`research/1224-serial-pass-count/`](../../research/1224-serial-pass-count/README.md).
**Issue:** #1224, with #1034; plan [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §4 package M, §6 *M's go rule*.

## 1. What the serial pass is

The loop in signature order in `Engine::eliminate` (`src/grobner/sigf4/engine.rs`), run on a
batch that `Engine::claim` gave up. Above one worker a batch goes to the parallel cascade, whose
target set is fixed when the batch starts. When an element's lead is the lead of a reducer row of
the same degree and larger signature, design 1 *promotes* that reducer row to a target (#961).
`claim` finds this from the cascade's outcomes. `keep_cascade` (#1649) keeps the batch if no
promoted row ends as an element. Otherwise the batch is counted in `claim_promotion_fallbacks`,
its products are discarded, the team reduces every target against the reducer block again
(`elimination_prereduce_ns`), and the loop finishes every row on the calling thread. The stage
table's `serial_pass` is `elimination_ns` less its five named clocks
([the guide](../guide/benchmarking.md), *Stage clocks above one worker*), and above one worker it
is this loop on those batches, plus `claim_promoted_ns` (0.60 s on 4×12).

On the default route (the dispatcher takes the signature engine on all four rows at 8 workers),
forced `sig` for the clocks, one attempt a cell:

| Row at BabyBear | Call s at 1 / 8 workers | Pass s at 1 / 8 | Pass share at 1 / 8 | Batches redone at 8, of all |
|---|---|---|---|---|
| bilinear 5×5 | 0.088 / 0.080 | 0.042 / 0.009 | 47% / 11% | 4 of 10 |
| bilinear 6×6 | 2.52 / 1.50 | 1.51 / 0.32 | 60% / 21% | 5 of 12 |
| bilinear 7×7 | 120.4 / 68.9 | 82.6 / 20.5 | 69% / 30% | 6 of 14 |
| bilinear 4×12 | 101.2 / 44.3 | 75.4 / 14.6 | 74% / 33% | 11 of 15, and 3 kept |

At one worker the pass is all of elimination's reduction. On 7×7 the cascade's discarded
products are 81.1 of 264.7 billion.

## 2. What was counted

`sigf4::pass_count` (feature `research-pass-count`, on with `ZEEBRA_PASS_COUNT_X=k`), hooked into
the loop and nowhere else. For each row the pass reduces:

- **Its class**, the bidegree `(d_x, d_y)` of its signature. A signature is stored as
  `t·lm(f_i)`, and every input's lead is an `x·y` product, so this is the bidegree the row has
  once the input is bihomogenized: the block a multidegree-separated matrix (#1224's
  construction) would put it in.
- **Its products in the pass**, split by pivot: a reducer row, the final row of an earlier row
  of the batch in its own class (*same*), or in another class (*cross*). Reducer rows are read
  only, so only the last two order the rows.
- **Its group.** Two rows are joined when one applies the other's final row, or one is the
  promoted row the other's element caused. Classes are joined when a group holds rows of both.

A split can do two things with a group. A group with **no promoted row** ends as the cascade
left it, so its redo is *removed*. The **promoted groups** are independent serial jobs a team
could take: what that *divides* is their work less the longest job (or an even split, if longer).
Batches are summed by seconds, each batch's product shares applied to its own loop clock.

## 3. The count

At 8 workers, `--engine adaptive`. Every figure is a share of the pass.

| Row | Rows (promoted) | Loop s | Largest batch: degree, share | There: classes joined, cross | Split removes | Split divides at 32 | Together |
|---|--:|--:|---|---|--:|--:|--:|
| bilinear 5×5 | 633 (67) | 0.008 | 7, 89% | 6 of 6, 52% | 9.2% | 0.0% | 9.2% |
| bilinear 6×6 | 2,465 (230) | 0.305 | 8, 92% | 7 of 7, 57% | 6.3% | 0.0% | 6.3% |
| bilinear 7×7 | 9,802 (787) | 19.76 | 9, 94% | 8 of 8, 62% | 1.8% | 2.0% | 3.8% |
| bilinear 4×12 | 11,846 (1,934) | 12.18 | 6, 74% | 3 of 5, 6.5% | 2.1% | 0.4% | 2.4% |

Grouping by rows and grouping by classes give the same figures to a tenth of a point on every
row: inside a class, the rows that carry work are one group. The count is the engine's, not the
team's: on 6×6 it is the same line for line at 2, 8 and 32 workers. Per-batch and per-class
tables are in [`tables.md`](../../research/1224-serial-pass-count/tables.md).

**In the low-degree batches the split is exact, and they are small.** On the balanced shapes
every redone batch of signature degree 3 to `n` has no cross product at all, each class is its
own group, and all promoted rows fall in one or two classes (`(d − 1, 1)`, then `(d − 2, 2)`).
There a split removes 2–57% of a batch and, at degrees 6 and 7 on 7×7, leaves two promoted
classes of 42% and 29–39%. Those batches are 6–11% of the pass. On 4×12 the same holds at
degrees 3 to 5, where a split removes 50–99.9% of a batch, and they are 2.7% of the pass.

**The pass's time is in the next batch, and it does not split.** On the balanced shapes the
batch at degree `n + 2`, past the degree of regularity, holds 89–94% of the pass. There the
classes share columns, as rows that have fallen below their signature degree do: 52–62% of its
products apply a pivot from another class, and every class is in one group with every promoted
row. On 4×12 the batch at degree 6 holds 74%.
Its class `(1, 5)` alone has 3,338 of 4,464 rows, 1,218 of 1,249 promoted rows and 95.6% of the
products, and it is joined to two more. The seven later batches are each one group but for
0–7%.

## 4. The go rule

Plan §6: the count puts at least 20% of bilinear's 32-worker call in work a multidegree split
removes or divides among blocks.

**Not met.** On bilinear 4×12 a split touches 2.4% of the pass. The pass is 12.57 s of the
30.23 s call at 32 workers, 42% (`m42-t-team-idle-count.md` §2), so the estimate is **1.0% of
the 32-worker call**. On 7×7 it is 3.8% of a pass that is 30% of the 8-worker call: 1.1% there,
and 1.6% if the pass reaches 4×12's 42% at 32 workers.

The estimate assumes that the 32-worker call redoes the batches the 8-worker call redoes (the
count does not depend on the team, checked on 6×6), that the pass's seconds do not move with the
count above one worker (12.0–13.6 s from 8 to 64 workers,
[`m41-c-stage-table.md`](m41-c-stage-table.md) §3), and that a batch's products turn into
seconds at one rate. It does not need the 42%: were the pass the whole call, the share would be
2.4%. No bench-host read is asked for, and M's four bench hours return (plan §8).

**Provisional no-go; no prototype.** Not counted: bilinear 8×8 (bench host), other seeds and
fields, and sparse supports. From 5×5 to 7×7 the share falls with size.

## 5. What the count does not judge, and one thing it found

- **#1224's own construction.** A bihomogenized computation is block-diagonal by construction
  and exchanges nothing across degrees, where this engine's affine batches do past the degree of
  regularity. Whether it builds less in total is #1034's question and its ≥ 1.3× gate. This note
  says only that the batches this engine builds cannot be regrouped that way.
- **What a promotion reaches.** A second count, of rows instead of blocks: a row is *reached*
  if it is promoted or applies the final row of a reached row. Every other row ends as the
  cascade left it, by the argument of [`1649-keep-cascade.md`](1649-keep-cascade.md) applied to a
  row. Reached rows hold 41.5%, 39.5% and 38.3% of the pass on 5×5, 6×6 and 7×7, and 90.4% on
  4×12 (95.2% of its degree-6 batch). Keeping the unreached rows would take about three fifths
  of the pass on the balanced shapes and a tenth on the row the plan scores. It is a change to
  `Engine::claim` and `Engine::reduce_promoted`, not a multidegree split, and the equality of
  the kept rows is argued here, not tested. It is tested in
  [`1918-promotion-reach.md`](1918-promotion-reach.md) (#1918): no unreached row differs from
  the cascade's, and the cascade's outcomes foresee the reached set exactly.

## 6. What was run, and the instrument

- The instrument's three unit tests (`cargo nextest run --lib --features research-pass-count -E
  'test(pass_count)'`), and the counts and stage reads above. The basis digest of every count
  attempt is the uninstrumented build's.
- `sigf4::pass_count`, its hooks in `Engine::eliminate` and the `research-pass-count` feature
  were never merged. `3760bc1f` (tag `measured/1224-serial-pass-count`), one commit above `main`
  `d048561f`, is the only commit that carries them.
