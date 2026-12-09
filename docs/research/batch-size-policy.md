# Smaller batches as a performance policy: grobx's two rules, counted (#1420)

**Verdict:** rejected. Neither of the tested grobx batching rules met the product-count gate.

**Status:** Counted. The gate (either rule cuts products by at least 15% on two families) is not
met, so there is no prototype and no timed read. Both rules are rejected at grobx's thresholds.
**Measured at:** `1b10766a`, `cargo build --release --example batch_policy_census` with thin LTO
and 16 codegen units, rustc 1.95.0, Apple M4 Pro laptop, one worker. The runs used the same example
on `169f581d`, and no library source differs between the two. Every figure is a count: deterministic
and independent of the machine (`laptop-dev`). No wall time is reported.
**Inputs:** grobx 8005a2a `MANUAL.md`, *Pairs*; [`exact-pass-promotion.md`](exact-pass-promotion.md)
(#1423); [`f4-batch-splitting.md`](f4-batch-splitting.md) (#685).

## 1. Answer

grobx shrinks rounds in two ways (its *Pairs* section):

- **Split.** Where the least degree holds more than 2,048 live pairs, the round takes the 512
  whose lcms are least in the run's order and leaves the rest in the set. Over a prime field a
  degree splits once, and the next selection takes the rest whole.
- **Defer.** An element *falls* when its leading degree is below the degree of the round that made
  it. A pair with a fallen element counts one degree past its lcm's, until the first update that
  begins with more than 128 live pairs, which ends the step for the rest of the run.

On the four rows the issue names, neither rule reaches the gate:

| Row (2^31 − 1) | Plain products | Split | Defer | Defer, unbounded | Split + defer |
|---|---:|---:|---:|---:|---:|
| Dense MQ-11 (`mq-full-11-s0`) | 20,377.0 M | 1.000 (does not fire) | 1.000 (no fall) | 1.000 | 1.000 |
| Eco-12 | 5,923.7 M | 1.000 (does not fire) | **0.967** | 0.926 | 0.967 |
| Katsura-12 | 41,079.5 M | **0.905** | 1.000 (no fall) | 1.000 | 0.905 |
| Chandrasekhar-H 11 | 2,806.3 M | **0.994** | 1.000 (no fall) | 1.000 | 0.994 |

Each ratio is the arm's coefficient products over the plain run's. The best result is the split's
9.5% on Katsura-12. Each rule fires on at most two of the four rows. Neither drops a pair the
plain run reduces, except the deferral on Eco-12, which drops 18.

- **Split: reject.** It fires on Katsura-12 and Chandrasekhar-H 11 and reduces exactly the pairs
  the plain run reduces. Its 9.5% and 0.6% come from matrix shape, not from the criteria (§3).
- **Defer: reject.** Only Eco-12 has falls. The 128-pair bound ends the step at batch 1 to 3 on
  every row, so it moves 23 pairs on Eco-12 and saves 3.3%. Without the bound it saves 7.4%.
- **`max_pairs_per_batch` does not express the split** (§4). Set to 512, it is the largest
  effect here: 21.4% on Katsura-12, but under 15% on the other three rows.

## 2. Method

`examples/batch_policy_census.rs` drives the library's batch reduction
(`reduce_batch_observed_in`, default options, forward and symbolic passes serial) from a pair loop
of its own. That loop copies `PairQueue` under `PairCriteria::ALL`: Gebauer–Möller B, M and F at
insertion, the product and chain criteria at selection, and every pair of the least degree per
batch, ordered by lcm and then by index. The example asserts that the plain arm reproduces
`f4_observed` matrix for matrix (pair rows, reducer rows, forward and finishing products, row
operations), and that it reduces the same pairs. The arms change selection only.

A product is one coefficient multiplication. Each batch matrix is replayed from the observer hook
in the shipped order, as `examples/exact_promotion_census.rs` does: reducers first, pair rows
head-reduced in arrival order, then `candidate::finish`. The replay's row operations and candidate
products are asserted equal to the run's.

**The basis does not change.** Every arm's basis is interreduced and its digest is compared with
the library run's; the example asserts equality. The plain digests are, by row: MQ-11 `d2e1bb33…`
(767 elements), Eco-12 `8d1e8dc6…` (743), Katsura-12 `4bfe350c…` (1,050), Chandrasekhar-H 11
`6f69efeb…` (2,047).

Rows: MQ-11 is the M36 panel's `mq-full-11-s0` at 2^31 − 1, built by `m33_qualify`'s `full_mq`.
At Goldilocks, the same construction is the frozen wide-corpus `mq-random-11`, and the example
checks this (`--target mq11-goldilocks`). Its plain products, 20,377.0 M, equal the Goldilocks
figure in `exact-pass-promotion.md` §2. Eco-12 and Katsura-12 come from `benchmark_systems`.
Chandrasekhar-H 11 is M34's public record `gen-chandrasekhar-h-11@p31`, which is the M36 panel's
`@m31` row (`research/1333-m36-panel/README.md`). These are the M36 handover panel's rows at its
field (`m36-handover.md` §1).

## 3. Step 1: the split

The issue's counts, plain and split. "Criteria" counts every pair a criterion removed, at insertion
or at selection. The product and chain criteria at selection removed none on any row, in any arm.

| Row | Arm | Batches | Pair rows | Reducer rows | Pairs reduced | Criteria | Products |
|---|---|---:|---:|---:|---:|---:|---:|
| MQ-11 | plain = split | 12 | 10,365 | 49,833 | 7,059 | 294,417 | 20,377.0 M |
| Eco-12 | plain = split | 23 | 12,990 | 149,040 | 7,202 | 386,626 | 5,923.7 M |
| Katsura-12 | plain | 12 | 16,211 | 186,786 | 9,849 | 542,977 | 41,079.5 M |
| Katsura-12 | split | 14 | 16,212 | 220,677 | 9,849 | 542,977 | 37,184.7 M |
| Chandrasekhar-H 11 | plain | 11 | 31,668 | 118,268 | 18,434 | 2,075,647 | 2,806.3 M |
| Chandrasekhar-H 11 | split | 15 | 31,670 | 141,295 | 18,434 | 2,075,647 | 2,788.6 M |

The split needs a degree holding more than 2,048 live pairs. The most any degree holds is 1,650
on MQ-11 and 1,795 on Eco-12, so it never fires there. On Katsura-12 it fires at degrees 8 (2,436
live pairs) and 9 (2,064), and leaves 3,476 pairs. On Chandrasekhar-H 11 it fires at degrees 6 to
9 (2,838, 4,158, 4,290 and 3,135 pairs), and leaves 12,373.

**No pair a split leaves is dropped.** Every one is reduced in a later round, and the total
criteria count does not move. The split only moves pairs between the criteria: on
Chandrasekhar-H 11, criterion B removes 1,111 pending pairs that M removes in the plain run. That
outcome is forced when no element falls. Gebauer–Möller B drops a pending pair `(i, j)` of degree
`d` for a new element `h` only if `lm(h)` divides `lcm(i, j)` and both `lcm(i, h)` and
`lcm(h, j)` differ from it. If `lm(h)` has degree `d`, it *is* `lcm(i, j)`, and the inequality
fails. So the first piece's elements can witness against the rest only if they fell. The chain
criterion needs a witness `k` whose pairs with `i` and `j` are already handled. A new `k` of
degree `d` makes those pairs at degree `d`, and they are selected with the rest, in the same batch,
so they are not witnesses. Katsura-12 and Chandrasekhar-H 11 have no falls.

So the split's saving is matrix shape. Katsura-12's forward products fall from 39,579.2 M to
35,778.9 M, and its finishing products from 1,500.3 M to 1,405.8 M. Reducer rows *rise* by 18%,
because two smaller matrices each need their own reducer block. A plausible mechanism is the one
#1423 measured: fewer pair rows per matrix means fewer made pivots whose fill-in later rows inherit.
Under `promote_first` the split saves 5.5% on Katsura-12 instead of 9.5% (§5), which fits that
mechanism, but nothing here isolates it.

## 4. `max_pairs_per_batch` is not the split

`F4Options::max_pairs_per_batch = Some(512)` differs from the split in two ways:

- It caps **every** selection at every degree, and again for each later piece. The split acts once
  per degree, and only above 2,048 live pairs.
- Its 512 are the first under `PairSchedule::DegreeThenLcm`, which breaks ties within a degree by
  the lcm's derived `Ord`. That is the lexicographic order of the exponent tuple, not the run's
  order. The split takes the 512 least in the run's order (grevlex here).

As a policy it is the largest effect in this census:

| Row | Batches | Reducer rows | Pairs reduced | Products | Ratio |
|---|---:|---:|---:|---:|---:|
| MQ-11 | 22 | 106,628 | 7,059 | 18,702.9 M | 0.918 |
| Eco-12 | 27 | 177,909 | 7,187 | 5,695.6 M | 0.962 |
| Katsura-12 | 27 | 468,504 | 9,849 | 32,298.3 M | **0.786** |
| Chandrasekhar-H 11 | 44 | 319,562 | 18,434 | 2,765.3 M | 0.985 |

That is one family over 15%. The cap is not one of the issue's two rules, and it does not meet the
issue's gate either.

## 5. Step 2: falls, and what deferring them does

| Row | Elements added | Fell | Pairs formed with a fallen element | Bounded step ends at batch |
|---|---:|---:|---:|---:|
| MQ-11 | 766 | 0 | 0 | 3 |
| Eco-12 | 876 | 84 | 2,124 | 2 |
| Katsura-12 | 1,040 | 0 | 0 | 3 |
| Chandrasekhar-H 11 | 2,036 | 0 | 0 | 1 |

Three of the four rows have no falls, so the rule has nothing to defer. On Eco-12 the pair set
passes 128 live pairs in the update after batch 2, before most falls happen, so the bounded rule
moves 23 pairs. Criterion B removes 6 of them while they wait. The other 17 are reduced a degree
later, and the selection criteria remove none.

| Eco-12 arm | Batches | Pair rows | Reducer rows | Pairs reduced | Elements added | Products | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| plain | 23 | 12,990 | 149,040 | 7,202 | 876 | 5,923.7 M | 1.000 |
| defer (bounded at 128) | 21 | 12,959 | 137,388 | 7,184 | 876 | 5,725.7 M | 0.967 |
| defer, unbounded | 19 | 14,070 | 127,194 | 7,804 | 1,004 | 5,485.3 M | 0.926 |

The unbounded arm answers "how many of their pairs would the criteria have removed, had they
waited a degree": 1,222 of 8,369 deferred pairs, all by criterion B, and none at selection. That
arm follows a different trajectory, though. Its batches mix degrees, so more elements count as
fallen (827, measured against the batch's effective degree) and more are added (1,004). It reduces
602 *more* pairs than the plain run and still spends 7.4% fewer products. Like the split's, that
saving is matrix shape, not pairs avoided.

## 6. With `promote_first`

`--promote-first` reruns every arm, the library's included, with #1423's option on. That is the
question whether the savings stack on what #1423 already found.

| Row | Plain products (promote first) | Split | Defer | Defer, unbounded | Cap 512 |
|---|---:|---:|---:|---:|---:|
| MQ-11 | 18,557.0 M | 1.000 | 1.000 | 1.000 | 0.944 |
| Eco-12 | 5,690.1 M | 1.000 | **0.930** | 0.929 | 0.871 |
| Katsura-12 | 31,692.7 M | **0.945** | 1.000 | 1.000 | 0.840 |
| Chandrasekhar-H 11 | 2,806.3 M | **0.994** | 1.000 | 1.000 | 0.985 |

The split's saving on Katsura-12 shrinks, and the bounded deferral's on Eco-12 grows, from 3.3% to
7.0%. Neither reaches 15%, and the cap reaches it on Katsura-12 alone. `promote_first` changes
nothing on Chandrasekhar-H 11. Every batch there already takes its promotable rows first.

## 7. Verdict

| Rule | Fires on | Best cut | Gate | Decision |
|---|---|---:|---|---|
| Split (> 2,048 live → 512 least) | Katsura-12, Chandrasekhar-H 11 | 9.5% | not met | **reject** at grobx's thresholds |
| Defer fallen pairs (until > 128 live) | Eco-12 | 3.3% (7.0% with `promote_first`) | not met | **reject** |

Neither rule removes work through the criteria on these rows. The split cannot when nothing falls
(§3), and the bounded deferral ends too early to matter. What both change is matrix shape, and
the cap shows that more directly than either rule.

## 8. Left open

- **Smaller matrices on Katsura-12.** A 512-pair cap saves 21.4% of products there (16.0% under
  `promote_first`), with no pair avoided. That is a property of the elimination, not of pair
  selection. A row-count or fill-based batch bound, rather than a pair count, would be the thing
  to test. It is below the gate on the other three rows, and a wall read would be the bench
  host's. [`batch-row-limit.md`](batch-row-limit.md) (#1458) counts that bound: it meets #1458's
  gate only where most batches hold one or two pairs.
- **Rows the dispatcher keeps on conventional F4.** The issue's *Why it may not matter* still holds:
  these four rows run faster on the signature engine (`m36-handover.md` §1). Rows with many falls
  (wide degree spread) are where the deferral could matter, and none of the four is one.
- **Worker pass.** Only the serial forward pass was counted.

## 9. Reproduce

```sh
cargo build --release --example batch_policy_census
B=target/release/examples/batch_policy_census
$B --target katsura12-m31                  # plain, split, defer, defer-always, both, cap512
$B --target eco12-m31 --promote-first      # §6
$B --target mq11-m31 --arms plain,split    # a subset of arms
```

Targets: `mq11-m31`, `eco12-m31`, `katsura12-m31`, `chandra11-m31`, `mq11-goldilocks` and
`katsura8-m31` (a sub-second smoke). Each line is one arm's JSON. Every arm interreduces its basis
by division to check the digest. All six arms on Chandrasekhar-H 11 took about half an hour on the
laptop.
