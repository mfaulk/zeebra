# M44 C: signature-safe pivot groups in the serial pass (#2147)

**Verdict:** reference: a go for #2156, with a different cut. The dominant bidegree class does not split into large independent groups. On bilinear 4×12 it holds 90% of the serial pass, and 87% of its products sit in rows that are alone at their depth of the dependency graph. What can be parallelized is the pass as a whole. A cascade that inserts each promoted row into its rank order when the promoter announces replays every pass at 2.0–2.8× the serial pass on 8 and 32 workers. The realized dependency graph bounds that at 2.9–4.4×. On bilinear 8×8 the fallback batch at degree 10 costs 346 s of discarded banded cascade and 1,287 s on one thread, out of a 3,099 s call at 16 workers. That is #2137's batch 9. #2156 should build that cascade and drop the fallback, not a split by class.
**Status:** laptop stage done, 2026-12-15: exact counts on bilinear 5×5, 6×6, 7×7 and 4×12 at BabyBear and Goldilocks, and 8×8 at BabyBear. The counts are the same in both fields, product for product. 9×9 was not counted (§5). The instrument is not merged (§6).
**Measured at:** Zeebra `874d8ad7` (tag `measured/2147-pivot-groups`: `main` `b7ed49be` with the instrument), `m34_matrix` built `--release --locked --features research-pivot-groups` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Threadripper PRO 5995WX, 2026-12-15, **unpinned, no reservation, beside other sessions' builds**. Every count is exact. Every second is a development figure.
**Records:** [`research/2147-pivot-groups/`](../../research/2147-pivot-groups/README.md).
**Issue:** #2147, for #2156 and #2137; plan `MILESTONE-FOUR-HOUR-BARRIER.md` §3 C.

## 1. What is serial, and why

The one-thread stage in #2137 is the loop in signature order in `Engine::eliminate`
(`src/grobner/sigf4/engine.rs`). It reduces through `Workspace::reduce_pivots`, which goes to
`LaneWorkspace::reduce` at BabyBear and to `subtract_field` at Goldilocks. It runs only on a batch
that `Engine::claim` gave up. The parallel cascade (`claim.rs`, banded in `claim/band.rs`) fixes
its targets when the batch starts. An element whose lead is a same-degree reducer row's lead
*promotes* that row (#961). If a promoted row ends as an element (#1649 keeps the rest), the
cascade's products are discarded. The team then reduces every target against the reducer block
again, and one thread finishes every row in signature order
([`1224-bilinear-serial-pass-count.md`](1224-bilinear-serial-pass-count.md) §1).

So the stage is **ordered by signature, but not serial by nature**. A row waits for three things.
It needs the final rows of the earlier rows it applies. A promoted row exists only after its
promoter's lead is known. At its first column with no pivot, it needs every earlier row to have
announced. The cascade already handles the first and third. The fallback exists only because the
cascade cannot add a row after it starts.

## 2. What was traced

`sigf4::pivot_groups` is behind the feature `research-pivot-groups` and is on with
`ZEEBRA_PIVOT_GROUPS_X=k`. It hooks the loop and nowhere else, and records each row in pass
order:

- its signature bidegree class (the first `k` variables form the `x` block, as in #1224);
- its steps in column order:
  - `Work(p)`: reducer products;
  - `Final(j, p)`: products applying earlier row `j`'s final row;
  - `Lead`: the first column with no pivot;
- the row whose element promoted it.

Three schedules replay each trace in products:

- **Serial oracle:** the sum, which is the loop on one thread.
- **Realized graph:** each row on its own worker from time 0, or from its promoter's lead. It
  waits only for the final rows it applies. No scheduler that discovers pivots while reducing can
  beat this lower bound.
- **Dynamic-rank cascade:** the claim cascade's own waits. A row's lead waits for every earlier
  row to announce, and `Final(j)` waits for `j`'s final row. A promoted row joins the rank order
  when its promoter announces, and a free worker takes the least rank available. This is
  simulated at 8, 32 and unbounded workers.

*Groups* are rows at the same depth of the realized graph. Such rows are pairwise independent.
The batch-level `pivot-groups-claim` line records, for each batch the cascade took, the
following: phase A and cascade walls, the band decision, products, kept, and fallback.

Deterministic examples, each a unit test in the tagged commit:

- **Independent:** two rows that apply nothing of each other overlap fully. The later row only
  holds its lead until the earlier row announces.
- **Ordered:** a row that applies another's final row waits for it under every schedule.
- **Promoted:** row 0 promotes row 1, which is row 2's pivot. With two workers, the rows taken
  first are 0 and 2, and row 2 waits on row 1. The cascade does not deadlock: row 0's worker takes
  row 1 next as the least rank available.
- **Checks:** one worker reproduces the serial oracle with zero idle time, and as many workers as
  rows reproduce the unbounded cascade.

## 3. The count

The runs used `--engine adaptive --workers 8 --stages`, and every row took the signature route.
The 8×8 run used `--workers 16 --wall-s 7200 --memory-ceiling 64G --live-budget-mb 48000`, because the harness's default limits stop it in its degree-10 batch. The basis digests equal #1224's on the four shapes #1224 counted. The 4×12 degree-6 batch has #1224's 4,464
rows and 1,249 promoted rows. The table sums over the batches the pass reduced; batches run one
after another, so spans add. The first four rows are identical at BabyBear and Goldilocks
([`tables.md`](../../research/2147-pivot-groups/tables.md)).

| Row | Batches redone | Pass products | Largest batch: deg, share | Serial ÷ realized graph | Serial ÷ cascade at ∞ / 8 / 32 | Dominant class share | Dominant products in groups of 1 / 2–31 / 32–255 / 256+ |
|---|--:|--:|---|--:|---|--:|---|
| 5×5 | 4 | 7.5 M | 7, 89% | 4.17 | 2.62 / 2.36 / 2.59 | 41% | 34 / 0 / 66 / 0% |
| 6×6 | 5 | 414 M | 8, 92% | 4.36 | 2.52 / 2.25 / 2.49 | 37% | 32 / 0 / 68 / 0% |
| 7×7 | 6 | 25.2 G | 9, 94% | 4.23 | 2.38 / 2.13 / 2.33 | 34% | 26 / 0 / 1 / 73% |
| 4×12 | 11 | 18.2 G | 6, 74% | 2.86 | 2.79 / 2.54 / 2.77 | 90% | 87 / 0 / 13 / 0% |
| 8×8, BabyBear, 16 workers | 7 | 1.51 T | 10, 95% | 4.16 | 2.25 / 2.03 / 2.20 | 33% | 27 / 0 / 0 / 73% |

The dominant class is the class with the most products in a batch. Its groups are counted within
the class, with dependencies on other classes taken as met. That is the most favourable reading
for a split by class.

**The dominant class does not hold legal independent groups on 4×12.** The degree-6 batch has
4,464 rows at 3,338 depths. Its class `(1, 5)` holds 95.6% of the products, and alone it runs
only 2.57× faster than serial even with unbounded workers. On the balanced shapes the dominant
class looks parallel by itself: 7×7's degree-9 batch has 74% of class `(7, 2)` in groups of
more than 256 rows. That class is only a third of the pass, though, and its rows wait on other
classes. Inside a class every row that matters waits on other rows, which #1224 also found
(§3 there).

**What parallelizes is the pass, at a fixed bound.** The realized graph gives 2.9× on 4×12 and
4.2–4.4× on the balanced shapes. The cascade with promotions inserted reaches most of that on
4×12, at 2.79×. On 7×7 it reaches 2.38×. The difference is the wait at the lead for every earlier
announcement, which costs 44% of the realized graph's bound on 7×7 and 2% on 4×12. Workers stop
helping past about 8: from 8 to 32 workers, 7×7 goes from 2.13× to 2.33× and 8×8 from 2.03×
to 2.20×. On 8×8 the bound does not grow: the degree-10 batch has 20,538 rows at 7,567 depths,
and the realized graph allows 4.03× and the cascade 2.11× at 32 workers.

The reducer-only prefix is 0.0% everywhere. After phase A, the first nonzero column of every row
either belongs to an earlier row or is its lead. Frozen pivots cannot reach any of the pass's
products.

## 4. The proposed rule, for #2156

**Dynamic-rank cascade.** Use the claim cascade unchanged, with three changes:

1. When an element announces, compute its promotion (`Engine::promotion`) at once. Insert the
   promoted row into the rank order and start it from its reducer entries.
2. The announcement counter runs over the merged order.
3. A free worker takes the least available rank, preferring a promoted row to the next original.

Each row then applies exactly what design 1 applies: the admissible reducers, and the final rows
of every row of smaller signature, promoted rows included. Here is why:

- A promoted row exists before the counter can pass its rank. Its promoter's signature is
  smaller, the promoter announces it before advancing the counter, and the counter stops at an
  unannounced row.
- An element announces only after every earlier row has announced (the wait at its lead). Zero
  rows announce without waiting, but they promote nothing. So promotions are decided in rank
  order, and the `taken` set that guards a signature from being promoted twice matches the
  serial pass's.
- Termination holds: the least unfinished row is either held and waits on nothing unfinished, or
  it is a promoted row that the promoter's worker or any free worker takes next. The 2-worker
  example in §2 is the case that would deadlock under "promoted rows last".

This removes the fallback and its three costs: the discarded cascade, the repeated phase A, and
the one-thread loop. The loop becomes a cascade at ≥2.1× on 8 workers. On 4×12 at 32 workers,
#1224 put the loop at 12.6 s of a 30.2 s call. At 2.77× the call saves about 8 s (27%), before
counting the cascade and phase A that are no longer thrown away. On 8×8 at 16 workers, the
degree-10 batch's loop would go from 1,287 s to about 630 s (at 2.05×). Its 346 s of discarded
cascade would also go. Together that is about 1,000 s of the 3,099 s call (32%), before the
repeated phase A. #2156 must still test row
equality on the corpus with the adversary (`cascade_tests.rs`). The realized graph caps
the pass at 2.9× on 4×12 for any schedule.

**What it does not need:** a partition by bidegree class. A class-level split gives at most the
class's own span, 2.57× on 4×12's main batch, which the cascade already reaches.

## 5. Counters for #2137, and what was not counted

**Batches 9 and 10.** The `pivot-groups-claim` line tells the two stack shapes apart:

- One thread in `reduce_pivots` is a batch with `"fallback":true`, followed by a `pivot-groups`
  line whose `loop_ns` is that thread's wall.
- 32 threads in `band_worker` is the cascade's `cascade_ns` on a batch with `"band":true`. That
  batch either finished (`"fallback":false`) or was never reported because the wall stopped it.

On 8×8 at BabyBear, 16 workers, batch 9 (degree 10, 19,284 targets) falls back. It spends 94 s
in phase A and 346 s in the banded cascade, which is then discarded, and 1,287 s in the loop on
one thread. Batch 10 (degree 11, 29,832 targets) completes in the banded cascade alone: 165 s of
phase A and 60 s of cascade, with no promotion kept or lost. That is the stack #2137 saw on 9×9:
one thread in `LaneWorkspace::reduce` under `reduce_pivots` in batch 9, and every thread in
`band_worker` in batch 10. Batch numbering puts the degree-10 batch at 9 on both shapes. 7×7
shows the same pattern one degree lower: degree 9 falls back and degree 10 completes in the
cascade. A 9×9 attempt with the instrument would confirm it from the two lines.

**Not counted:** bilinear 9×9 (bench host, hours), 8×8 at Goldilocks, other seeds, and sparse
supports. From 5×5 to 8×8 the realized-graph bound holds at 4.2–4.4× and the cascade's ratio
falls slowly (2.62, 2.52, 2.38, 2.25 at unbounded workers). Nothing here suggests 9×9's main batch is more serial than 7×7's, but that is an
extrapolation. Costs are counted in products with no per-row overhead or memory traffic, so the
ratios are upper bounds on the speedup.

## 6. The instrument

`sigf4::pivot_groups`, its hooks in `Engine::eliminate` and `Engine::claim`, and the
`research-pivot-groups` feature are carried only by `874d8ad7` (tag `measured/2147-pivot-groups`).
That tag is one commit above `main` `b7ed49be`. Its eight unit tests ran with `cargo nextest run
--lib --features research-pivot-groups -E 'test(pivot_groups)'`. #2156 can restore the
trace and the simulator from the tag to check its schedule against the serial oracle.
