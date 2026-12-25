# Promotion in the exact structured pass (#1423)

**Verdict:** rejected as a default: `promote_first` stays opt-in after M45's pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §2; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: Poseidon2 R_P = 3 at 8 workers, 1.026 of off on two pairs (#2325). When written: The opt-in prototype met its work-count gate, and a pinned read is needed for default adoption.

**Status:** Step 1 answered, census taken, gate met on two families, prototype added behind
`F4Options::promote_first` (off at every preset). The deciding wall read is the bench host's.
**Measured at:** `8e9c31e4`, `cargo build --release --features external-runners --example
exact_promotion_census` with thin LTO and 16 codegen units, rustc 1.95.0, Apple M4 Pro laptop,
one worker. Product and row-operation counts are deterministic and machine-independent
(`laptop-dev`). The walls in §5 are **unpinned development figures** taken beside other sessions'
builds. They are not a measurement under the protocol.
**Inputs:** [`m36-screening-census.md`](m36-screening-census.md) §2 fact 3 and §3 (#1322).

## 1. Answer

**The exact pass already promotes, but only a row that arrives first at its lead.** Under the
defaults (`ReductionStrategy::Structured`, `BatchOrder::Forward`, `Backend::Adaptive`,
`reduce_batch_rows`):

- `reduction.rs:290` selects `BlockPlan::ReducersFirstBlock`. `structured.rs:281` moves the
  reducers first and keeps the pair rows in arrival order (`macaulay.rs:466`), and
  `structured.rs:300` runs `reduce_rows_against_pivots_with` over the pair rows (`echelon.rs:134`
  dispatches to `accumulated_reduce_rows_against_pivots`).
- That pass **head-reduces**. In `eliminate_from` (`src/linalg/dense/accumulator.rs:401–432`) a
  row loops on its leading column. If a pivot holds the column, the row subtracts that pivot. If
  none does, it normalizes, registers as the pivot and `break`s. A pair row whose lead is free on
  arrival therefore becomes a pivot **after zero subtractions, with its tail unreduced**. This is
  the Monte Carlo screen's promotion, already in place.
- The finishing pass (`candidate::finish`) never touches that row. It reduces only rows whose lead
  is a candidate column (`candidate.rs:111`), and a pair row's lead is a pair lcm, which is in the
  batch's leading set. Later rows that meet the row's lead subtract it unreduced, in both passes.

The census's "exact reference" reduced every pair row fully against the reducer block. The shipped
pass does not do that. The opt-in `BatchOrder::FaugereLachartre` does
(`faugere_lachartre.rs:151`), because it sweeps every pair row against the whole reducer block
before `D'`.

What the shipped pass misses is **order**. It reads the pair rows in arrival order, and a pivot
made by head-reducing an earlier row often takes a lead before the pair row that would have been a
pivot there arrives. That row is then reduced against the made pivot, whose tail is full of
fill-in. On MQ10, 896 of the 1,437 promotable rows arrive first. The census's 1,437 counts the
rows that would be promoted if they were taken first.

## 2. Counts

Exact conventional F4, default options, one worker, grevlex. Every batch matrix is replayed from
the observer hook. The *shipped* replay reproduces the run's own row operations and candidate
products exactly; the example asserts both. A product is one coefficient multiplication. "Made"
pivots are pair rows that became pivots after at least one subtraction. "Promotable" rows are the
first pair row at each lead no reducer holds.

| Target | Batches | Reducer rows | Pair rows | Promoted on arrival | Promotable | Made pivots |
|---|---:|---:|---:|---:|---:|---:|
| MQ10 / 2^31 − 1 (ladder `mq-random-10`) | 10 | 49,225 | 3,215 | 896 | 1,437 | 791 |
| MQ11 / Goldilocks (wide row `mq-random-11`) | 12 | 49,833 | 10,365 | 2,228 | 3,306 | 1,844 |
| Katsura-12 / 2^31 − 1 | 12 | 186,786 | 16,211 | 1,753 | 6,362 | 5,649 |
| Eco-12 / 2^31 − 1 | 23 | 149,040 | 12,990 | 5,241 | 5,783 | 1,418 |

Promoted on arrival per batch, mean and maximum: MQ10 89.6 and 289, MQ11 185.7 and 463,
Katsura-12 146.1 and 382, Eco-12 227.9 and 1,305. The MQ rows are not interchangeable: MQ10 is
the sparse ladder generator and MQ11 the dense wide-corpus row. Katsura-12 and Eco-12 are the M36
panel's rows, at its field.

Shipped products in millions, by phase and by the kind of pivot subtracted:

| Target | Forward: reducers | Forward: promoted | Forward: made | Finish | Total |
|---|---:|---:|---:|---:|---:|
| MQ10 | 270.7 | 10.2 | 237.4 | 23.6 | 541.9 |
| MQ11 | 14,568.9 | 466.5 | 4,297.6 | 1,044.0 | 20,377.0 |
| Katsura-12 | 25,506.9 | 250.7 | 13,821.6 | 1,500.3 | 41,079.5 |
| Eco-12 | 4,540.6 | 126.8 | 913.6 | 342.7 | 5,923.7 |

The issue asked for three numbers: the products spent reducing promotable rows today, the products
later rows spend against their unreduced tails, and the net.

| Target | Spent on promoted rows today | Sweeping their tails would cost | Later rows' extra cost against unreduced tails | Sweeping ÷ shipped |
|---|---:|---:|---:|---:|
| MQ10 | 0 | 201.7 M | +97.6 M | 1.192 |
| MQ11 | 0 | 5,862.0 M | +1,077.2 M | 1.235 |
| Katsura-12 | 0 | 6,087.2 M | −271.6 M | 1.155 |
| Eco-12 | 0 | 4,127.8 M | −498.4 M | 1.781 |

The middle column is the *reduced* arm: each row promoted on arrival is swept against every pivot
present before it registers, as the census's reference does. The next column is shipped products
minus the reduced arm's products net of that sweep. On Katsura-12 and Eco-12 the reduced tails cost
later rows more than the unreduced ones, because the sweep fills them in. Promotion as shipped saves
13–44% of the reduced arm's products, so there is nothing to change there.

The Faugère–Lachartre sweep spends 162.3 M of its 381.1 M sweep products on promotable rows on
MQ10, 1,998.0 M of 15,921.8 M on MQ11, 5,547.1 M of 24,325.5 M on Katsura-12, and 1,738.5 M of
5,551.2 M on Eco-12. That order cannot promote as it stands: a promoted row would carry reducer
columns into `D'`, and `D'` is defined as the matrix with no reducer columns left.

## 3. The saving that is left: promote first

The *first* arm is the shipped pass with the promotable rows moved ahead of the other pair rows,
keeping arrival order within each group. Then every promotable row is a pivot on arrival.

| Target | Shipped | Promote first | Ratio | Made pivots: shipped → first | Products against made pivots |
|---|---:|---:|---:|---:|---:|
| MQ10 | 541.9 M | 329.1 M | **0.607** | 791 → 250 | 243.8 M → 36.5 M |
| MQ11 | 20,377.0 M | 18,557.0 M | 0.911 | 1,844 → 766 | 4,445.8 M → 2,571.4 M |
| Katsura-12 | 41,079.5 M | 31,692.7 M | **0.772** | 5,649 → 1,040 | 14,204.2 M → 3,617.4 M |
| Eco-12 | 5,923.7 M | 5,690.1 M | 0.961 | 1,418 → 876 | 964.4 M → 474.9 M |

Every batch's candidates are identical between the arms, coefficient for coefficient, and the
example asserts it. They are the reduced echelon form of one row space on the candidate columns,
which is unique. The saving comes from made pivots: a made pivot is a head-reduced row with a long
tail, and a row reduced against it inherits that tail. Promoting first replaces most of them with
original rows, which have short tails. Products against promoted rows rise (MQ10 10.3 M → 23.7 M),
but by far less.

**Gate.** The net is 39.3% on MQ10 and 22.8% on Katsura-12, above the 10% gate on two families. It
is 8.9% on MQ11 and 3.9% on Eco-12.

## 4. Prototype

`F4Options::promote_first` (default `false`, off in `baseline` and `recommended`) calls
`MacaulayMatrix::promote_first` (`macaulay.rs:503`) before elimination when the reduction is
`Structured` and the order is `Forward` (`reduction.rs:274`). It reorders the pair rows and does
nothing else. The partition that follows keeps their relative order. The Monte Carlo screen, the
packed GF(2) route and the worker pass are unchanged and see the reordered matrix.

Checks:

- On all four targets, the library run with `promote_first` returns the same basis as the shipped
  run, and its `row_operations` equal the *first* arm's exactly. So the option is the arm that was
  counted (`examples/exact_promotion_census.rs`, asserted).
- `test_promoting_first_returns_the_same_candidates_batch_by_batch`
  (`src/grobner/f4/tests/structured.rs`) checks Cyclic-5 and Katsura-6 under every order. Every
  batch's candidates must be equal, the final basis must be equal, and the total row operations
  must fall, so that the check is not vacuous.

## 5. Development walls

Three alternating runs of each arm, seconds, default options at one worker (forward and symbolic
serial). They were taken on a shared laptop, and the spread on MQ11 and Katsura-12 is larger than
any effect. They do not settle anything.

| Target | Shipped | Promote first |
|---|---|---|
| MQ10 | 0.580, 0.590, 0.577 | 0.410, 0.408, 0.400 |
| MQ11 | 31.5, 29.0, 49.6 | 23.4, 34.3, 62.4 |
| Katsura-12 | 54.1, 42.0, 103.8 | 49.0, 70.6, 34.5 |
| Eco-12 | 9.25, 6.66, 6.31 | 7.15, 6.12, 6.14 |

MQ10 is the only row quiet enough to read: 0.70× the wall for 0.61× the products.

## 6. Left open

- **The bench-host read.** `promote_first` at one and 16 workers on the M36 panel and MQ10, under
  the protocol, before any default changes. The products say MQ10 and Katsura-12. Whether it pays
  on rows the dispatcher keeps on conventional F4 (wide degree spread, small systems, graded-lex)
  is the question #1423's *Why it may not matter* asks, and it is still open.
- **Worker pass.** Under `ParallelForward::Auto` the reordered matrix goes to the workers, but
  which row takes a lead first depends on the schedule there. Only the serial pass was counted.
- **Faugère–Lachartre.** That order spends 13–43% of its sweep on promotable rows. Promoting there
  needs `D'` to admit rows that still carry reducer columns. That is a different design, and it is
  not prototyped here.

## 7. Reproduce

```sh
cargo build --release --features external-runners --example exact_promotion_census
B=target/release/examples/exact_promotion_census
$B --target mq10-m31            # one JSON line: §2 and §3, with the library check
$B --target katsura12-m31 --reps 3   # adds §5's alternating walls
```

Targets: `mq10-m31`, `mq11-goldilocks`, `katsura12-m31`, `eco12-m31` (and `katsura9-m31`, a
seconds-long smoke). Katsura-12 takes about three minutes of replay on the laptop.
