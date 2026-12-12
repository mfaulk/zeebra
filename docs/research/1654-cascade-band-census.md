# M40 P: the band census of the parallel cascade (#1654)

**Verdict:** reference. The cascade census passed package P's build gate.

**Status:** counted 2026-12-05. **P's go rule passes, on all three rule rows.** At 8 workers,
reducer reads that two or more lanes of a band share hold 85.7% of the cascade's sparse-arm
products on Eco-13, 88.5% on Katsura-13 and 72.7% on Chandrasekhar-H 13 with four adjacent
targets to a claim, and 82.0–82.7%, 83.2–84.1% and 61.2–61.8% with each worker's claims grouped
four at a time as the cascade makes them today. The rule needs two rows at 50%.

**Measured at:** `b5f80b63` (tag `measured/1654-cascade-census`: `main` at `05fad799` plus the
instrument). Every figure is a count of `examples/m34_matrix` built with
`--release --locked --features research-cascade-census,research-abandon-census` (Thin LTO, 16
codegen units, `-C target-cpu=x86-64-v3`), `CARGO_INCREMENTAL=0`, rustc 1.99.1, x86-64; binary
SHA-256 `fc319b117f1d4c47…`.

**Mode:** nothing here is a timing and no bench hour was spent. Threadripper PRO 5995WX, one
process at a time, unpinned, no reservation, other agents' builds running. The machine's load
enters one family of figures only, the worker bands, which depend on the schedule and are given
as the least and greatest of five runs (§5).

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B2), §4 (package P),
§6 ("P's go rule"), §10.
**Data:** [`research/1654-cascade-band-census/`](../../research/1654-cascade-band-census/README.md);
every figure is in its generated
[`tables.md`](../../research/1654-cascade-band-census/tables.md).

## Outcome

| Question (#1654) | Answer |
|---|---|
| 1. How does the cascade's sparse arm split? | At 8 workers phase A, every target against the reducer block, is 69.7% of it on Eco-13, 91.0% on Katsura-13, 81.1% on Chandrasekhar-H 13 and all of it on dense MQ-12. The cascade pass adds reducers to any extent on Eco-13 only (18.8%). Earlier targets are 9.0–18.9% (§2) |
| 2. How many lanes share a reducer read, with a worker's claims four at a time? | At 8 workers reads of two or more lanes hold **82.0–82.7%** of the sparse arm on Eco-13, **83.2–84.1%** on Katsura-13, **61.2–61.8%** on Chandrasekhar-H 13 and 96.5–98.0% on dense MQ-12; a read has 3.00–3.02, 2.38–2.40, 2.01–2.03 and 3.22–3.33 lanes in the mean (§3) |
| The same with four adjacent targets to a claim | **85.7%**, **88.5%**, **72.7%** and 99.8%; 3.40, 3.09, 2.59 and 3.91 lanes a read (§3) |
| 3. What does claiming four change? | Nothing that is counted. Products, refusals, abandoned batches, the basis and every target's sequence of pivot applications are the same to the unit on all four rows at 4 and 8 workers (§4) |
| 4. Do the counts depend on timing? | A target's work does not: one hash of every target's applications over the 7 counted attempts of a row at a worker count. Which worker claims which target does, so the worker bands move from run to run, by at most 0.8 points of the rule's share on a rule row (§5) |
| The go rule | **PASS**: three of three rule rows, on either grouping and on either reading of "the cascade's products" (§6) |

Three things the rule does not ask and P's build should know (§7):

- On Eco-13, 82.0% of what the cascade makes is in batches the engine then abandons and redoes
  on one thread. A band over the cascade sweeps work that is thrown away there until #1649 keeps
  it.
- At 8 workers the lane rule leaves two of Chandrasekhar-H 13's fourteen batches on field rows
  that are on the lane at 4 workers: 12.1% of the cascade's products there are out of a lane
  band's reach, against 2.2% at 4.
- The schedule matters little. A worker's four consecutive claims span 23 ranks at 8 workers,
  not 4, and still share within 3.7 points of adjacent targets on Eco-13 and 5.3 on Katsura-13;
  Chandrasekhar-H 13 loses 11.4.

## 1. What was counted

Rows: Eco-13, Katsura-13, Chandrasekhar-H 13 and dense MQ-12 at 2³¹ − 1, from M37's panel
catalog: the plan's kernel rows (§5). Each attempt is a fresh process of
`m34_matrix --engine sig --stages`, the forced signature arm, as M39's census and #1637 took it.

| Arm | Request | Runs | What it is |
|---|---|--:|---|
| `serial` | one worker | 1 | the basis digest and the one-worker products |
| `plain` | 4 and 8 workers | 1 each | the digest and counters the counted attempts are held to |
| `one` | 4 and 8 workers, `--cascade-census 1` | 5 each | the cascade as shipped, counted |
| `four` | 4 and 8 workers, `--cascade-census 4` | 2 each | a claim takes four adjacent targets |

**The cascade.** Above one worker the engine reduces a batch with `sigf4::claim`
(`Engine::claim`). It has two passes. In **phase A** every target is reduced against the reducer
block alone. In the **cascade pass** a target takes the reducers the signature rule admits to
what phase A left, and the final rows of earlier targets. In each pass a worker claims the next
target, in signature order, when it comes free. When the outcomes show that the one-worker pass
would promote a reducer row (#961) the engine abandons the batch and redoes it on one thread;
the cascade has by then finished it whole ([`1637-eco-abandoned.md`](1637-eco-abandoned.md) §1).

**The instrument** is `sigf4::cascade_census` (feature `research-cascade-census`). With the
feature off nothing of it is compiled: its hooks in `claim.rs` and `Engine::claim` are each
behind the feature, and the cascade's loops are as they were. It logs every pivot application
against its target and the worker that claimed it: the column, the pivot's length, its arm, and
whether the pivot is a reducer's row or an earlier target's. The grouping into bands is done
after the batch, from the log, so one run gives both groupings.

**The two groupings** the issue names:

- **Worker bands.** Each worker's claims of a pass, four at a time in the order it made them:
  the band a worker would hold if the cascade kept claiming one target at a time and swept every
  four. Which targets these are depends on the schedule.
- **Adjacent bands.** Targets 4i to 4i + 3 of a batch in signature order, the last band of a
  batch possibly short: what a worker holds when a claim takes four targets, which is what a
  banded cascade would do. These do not depend on the schedule.

A **read** is one reducer row in one band, and its **lanes** are the band's rows that applied it:
the rows whose cell at the reducer's lead was nonzero when the row reached it and whose signature
admits it. A read's products are its length times its lanes. This is M39's definition
([`m39-band-census.md`](m39-band-census.md) §1), applied to both passes of the cascade. In phase A
a target's cells depend on no other target, so the lanes of a read there are exactly the rows a
four-row band would subtract that reducer from.

**The share the rule reads**, fixed in `census.py` before any record was read: sparse-arm
products in reducer reads of two or more lanes, both passes, over all of the cascade's sparse-arm
products, both passes and both pivot sources, in every batch the cascade ran. Earlier-target
reads are in the whole and not in the part. Two other readings are printed beside it: with the
abandoned batches left out of both, and with earlier-target reads added to the part (§3). A
worker band's row is held to the bar on the greatest of its five runs; the least is printed with
it and no verdict here turns on which is taken.

**Checks** (`census.py table` refuses the records otherwise):

- every attempt of a row returns the one-worker basis digest;
- counting moves no engine counter but the two wait counts: each counted attempt's counters equal
  the uncounted attempt's at its worker count;
- the logged applications sum to the products the cascade's outcomes report, in kept and in
  abandoned batches, and the abandoned total is #1637's count to the unit (4,335,936,311 on
  Eco-13);
- each grouping holds every application exactly once;
- with claims of four the worker bands are the adjacent bands, count for count.

## 2. The cascade's sparse arm by pass and source

| Row | Workers | Batches (abandoned) | Cascade products | Sparse arm | Share | Phase A: reducers | Cascade pass: reducers | Cascade pass: earlier targets |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 8 | 27 (9) | 5,286,210,767 | 4,840,444,961 | 91.6% | 69.7% | 18.8% | 11.5% |
| Katsura-13 | 4, 8 | 15 (6) | 11,428,985,231 | 9,309,841,951 | 81.5% | 91.0% | 0.0% | 9.0% |
| Chandrasekhar-H 13 | 4 | 14 (0) | 8,094,607,283 | 7,407,263,880 | 91.5% | 82.6% | 0 | 17.4% |
| Chandrasekhar-H 13 | 8 | 14 (0) | 8,094,607,283 | 6,779,480,428 | 83.8% | 81.1% | 0 | 18.9% |
| dense MQ-12 | 4, 8 | 12 (0) | 12,269,906,657 | 267,232,549 | 2.2% | 100.0% | 0 | 0 |

The last three columns are shares of the sparse arm. Eco-13 at 4 workers differs from 8 by one
small batch (4,840,491,587 sparse-arm products) and is in `tables.md` §2 with the dense arm and
the field rows.

Readings:

1. **Reducers are 81–100% of the cascade's sparse arm**, as they were of the one-worker pass's
   (M39: 81–95%). The risk the plan names for a band, that the work is target against earlier
   target, does not hold in the cascade either.
2. **Only Eco-13 applies reducers in the cascade pass to any extent**: 908,796,613 products,
   18.8% of its sparse arm, against 158,232 on Katsura-13, all in abandoned batches, and none on
   the other two rows. A reducer reaches a target there only when an earlier target's row refilled a
   column the rule had refused that earlier target (M39 §4); the rule refuses 317,410 times on
   Eco-13, 697 times on Katsura-13 and never on the other two rows.
3. **The lane rule reads the worker count.** `Engine::eliminate` asks for `min_reuse × workers`
   predicted products before a batch goes on the lane, so a batch can be on the lane at 4 workers
   and on field rows at 8. The eliminations are the same (one digest over a target's applications
   with the arm left out, and equal counted products); what moves is how much of them a lane
   band can reach. Chandrasekhar-H 13 has 8 lane batches at 4 workers and 6 at 8, and its
   field-row products go from 174,200,461 to 977,534,411.
4. **Eco-13's cascade mostly works on batches it loses.** The 9 abandoned batches hold
   4,335,936,311 of the cascade's 5,286,210,767 products, 82.0%. The 18 kept ones have a sparse
   arm of 792,119,638 products.

## 3. Lanes a reducer read

Sparse arm, reducer reads of both passes, every batch the cascade ran. Each share is of the
cascade's sparse-arm products at that worker count (§2). A range is the least and greatest of
five runs.

| Row | Workers | Bands | Mean lanes a read | 1 lane | 2 lanes | 3 lanes | 4 lanes | **2 or more** |
|---|--:|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 4 | worker | 3.17–3.18 | 4.4–4.7% | 7.5–8.5% | 11.5–12.2% | 63.9–64.7% | **83.7–84.1%** |
| | 8 | worker | 3.00–3.02 | 5.8–6.4% | 8.9–10.5% | 12.4–13.2% | 59.4–60.5% | **82.0–82.7%** |
| | 8 | adjacent | 3.40 | 2.7% | 6.1% | 9.2% | 70.4% | **85.7%** |
| Katsura-13 | 4 | worker | 2.64–2.65 | 4.7–5.0% | 8.0–9.1% | 13.0–13.7% | 64.0–64.9% | **86.0–86.3%** |
| | 8 | worker | 2.38–2.40 | 6.9–7.7% | 10.6–12.2% | 14.4–15.9% | 56.7–57.7% | **83.2–84.1%** |
| | 4, 8 | adjacent | 3.09 | 2.5% | 4.9% | 8.6% | 75.0% | **88.5%** |
| Chandrasekhar-H 13 | 4 | worker | 2.17 | 15.7–16.0% | 14.3–15.5% | 13.6–15.3% | 36.9–38.2% | **66.6–66.9%** |
| | 8 | worker | 2.01–2.03 | 19.3–19.9% | 17.4–18.3% | 15.4–16.8% | 27.0–28.1% | **61.2–61.8%** |
| | 4 | adjacent | 2.59 | 8.3% | 13.9% | 10.9% | 49.4% | **74.2%** |
| | 8 | adjacent | 2.59 | 8.5% | 14.5% | 11.3% | 46.8% | **72.7%** |
| dense MQ-12 | 4 | worker | 3.57–3.63 | 1.0–1.4% | 2.0–3.9% | 2.7–4.9% | 90.9–92.0% | **98.6–99.0%** |
| | 8 | worker | 3.22–3.33 | 2.0–3.5% | 4.7–9.3% | 5.6–9.6% | 82.4–85.8% | **96.5–98.0%** |
| | 4, 8 | adjacent | 3.91 | 0.2% | 0.5% | 1.1% | 98.1% | **99.8%** |

Eco-13's adjacent bands at 4 workers read the same to the decimal as at 8. The columns do not
sum to 100%: the rest of the sparse arm is earlier-target applications, 9.0–18.9% (§2).

Readings:

1. **Most of the cascade's sparse arm is in reads all four lanes share** with adjacent targets:
   70.4% on Eco-13, 75.0% on Katsura-13, 46.8% on Chandrasekhar-H 13 at 8 workers.
2. **The cascade's own claims share nearly as much.** At 8 workers a worker's band of four
   claims spans 22.7 to 24.7 ranks of its batch in the mean, where four adjacent targets span
   4.0 (`tables.md` §3d): the worker holds about every eighth target. Its bands still hold
   82.0–82.7% and 83.2–84.1% on Eco-13 and Katsura-13, 3.1–3.7 and 4.5–5.3 points under adjacent
   bands. Rows of one batch read largely the same reducers wherever they sit in it.
3. **Chandrasekhar-H 13 is the row that needs adjacency**: 61.2–61.8% against 72.7%, and one-lane
   reads go from 8.5% to 19.3–19.9% of the sparse arm. It is the weakest rule row on either
   grouping, as Chandrasekhar-H 12 was on the one-worker pass (M39 §3).
4. **More workers, less sharing, under today's claims only.** From 4 to 8 workers the worker
   bands lose 1.4–1.7 points on Eco-13, 2.3–2.7 on Katsura-13 and 5.0–5.3 on Chandrasekhar-H 13,
   whose whole also shrinks (§2, reading 3). Adjacent bands do not depend on the count, the lane
   rule's change aside.
5. **By pass** (`tables.md` §3a). Phase A's own sparse-arm reducer products are 96.3%, 97.3% and
   89.6% in reads of two or more lanes with adjacent bands. Eco-13's cascade-pass reducer reads
   are shared even more, 99.3% at 3.59 lanes a read: a refill reaches every row of a band after
   the refused one.
6. **Earlier targets** (`tables.md` §3b). A band can share an earlier target's row as it shares
   a reducer's when that target is outside the band. Those reads of two or more lanes hold a
   further 11.1%, 8.8% and 15.9% of the sparse arm with adjacent bands, which would take the
   three rows to 96.8%, 97.3% and 88.6%. They are not in the rule's figure: a banded cascade pass
   has to wait for the earlier target's final row, which a reducer read never does. A band's own
   rows are almost never each other's pivots: 0.0–0.1% of the sparse arm, any lanes.

With the abandoned batches left out of the reads and of the whole (`tables.md` §3c), Eco-13's
adjacent bands hold 95.2% and its worker bands 89.0–91.3% at 8 workers; the other rows move by
at most 0.1 point.

## 4. Claiming four against claiming one

`--cascade-census 4` makes a claim take four adjacent targets in both passes: a worker takes
ranks 4i to 4i + 3 with one `fetch_add(4)` and reduces them one after another, each exactly as
the cascade reduces it today. This is run, not modelled.

| Row | Workers | Claim | Counted products | Cascade products, all batches | Refusals | Abandoned batches |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 4, 8 | 1 | 5,326,690,695 | 5,286,210,767 | 317,410 | 9 |
| | | 4 | 5,326,690,695 | 5,286,210,767 | 317,410 | 9 |
| Katsura-13 | 4, 8 | 1 | 11,429,971,548 | 11,428,985,231 | 697 | 6 |
| | | 4 | 11,429,971,548 | 11,428,985,231 | 697 | 6 |
| Chandrasekhar-H 13 | 4, 8 | 1 | 8,094,607,283 | 8,094,607,283 | 0 | 0 |
| | | 4 | 8,094,607,283 | 8,094,607,283 | 0 | 0 |
| dense MQ-12 | 4, 8 | 1 | 12,269,906,657 | 12,269,906,657 | 0 | 0 |
| | | 4 | 12,269,906,657 | 12,269,906,657 | 0 | 0 |

**Claiming four changes no count.** The basis digest is the same in all 17 attempts of a row,
and the hash of every target's applications (pass, rank, refusals, then each application's
column, length, source and arm, batch after batch) is the same with claims of one and of four at
each worker count. So it is not only the totals that agree: each target does the same row
operations in the same order.

That is what the cascade's design says should happen. A target's row in the cascade pass equals
the one-worker pass's whatever the schedule (`claim.rs`, Theorem 1 of
[`m31-parallel-signature-elimination.md`](m31-parallel-signature-elimination.md)), and a claim's
width is a schedule. The count confirms it on these rows and gives P's equality tests their
expectation: a banded cascade that gives each row the operations it takes alone must reproduce
these products, these 317,410 and 697 refusals and these 9 and 6 abandoned batches exactly.

Against one worker the cascade's counted products are 1.233× on Eco-13 and 1.00003× on
Katsura-13, and equal on the other two rows, at any claim width. That is M39's block-first
overhead (§4 there) and #1637's "separate deficit"; a band neither adds to it nor removes it.

What claiming four does move is waiting, which the engine counts and which depends on the
schedule (`tables.md` §4). At 8 workers a target waited for an earlier target's final row
3,068–3,077 times on Eco-13 with claims of one and 871–881 times with claims of four;
Katsura-13 2,477–2,529 and 982–999; Chandrasekhar-H 13 14,544–14,642 and 6,847–6,890. Dense
MQ-12 goes the other way at 4 workers (2,196–2,588 to 4,067–4,076). These are counts of waits,
not of time waited, from a census build on a loaded machine.

## 5. What depends on timing

| What | Depends on the run? | How it was handled |
|---|---|---|
| The basis, every engine counter but the two wait counts | no | asserted equal over every run of an attempt and against the uncounted attempt |
| Each target's pivot applications | no | one hash over the 7 counted attempts of a row at a worker count; with the arm left out, one over all 14 |
| Products by pass, source and arm; refusals; abandoned batches | no | asserted equal over runs and claim widths |
| Adjacent bands | no | asserted equal over runs and claim widths |
| Worker bands with claims of one | **yes** | five runs; every figure is given as their least and greatest |
| Worker bands with claims of four | no | equal to the adjacent bands, asserted |
| Wait counts | **yes** | reported as a range, decide nothing |

Between 4 and 8 workers the eliminations are also the same, and the arm a batch is on is not
(§2, reading 3), so the two counts have different sparse arms on Eco-13 and Chandrasekhar-H 13.

The spread of the worker bands is small. Over five runs the rule's share moves by 0.7 points on
Eco-13, 0.8 on Katsura-13 and 0.6 on Chandrasekhar-H 13 at 8 workers, and by 1.6 on dense MQ-12.
Five runs on one loaded machine do not bound what another schedule could give; the adjacent
bands are the figure that needs no such caveat, and the verdict does not rest on the worker
bands.

## 6. The go rule

> On two of Eco-13, Katsura-13 and Chandrasekhar-H 13 at 8 workers, claims that two or more
> lanes of a band share hold at least 50% of the cascade's sparse-arm products. (Plan §6)

Reducer reads of two or more lanes, both passes, over the cascade's sparse-arm products, at 8
workers.

| Row | Bands | Every batch the cascade ran | Margin to 50% | Kept batches only | Passes |
|---|---|--:|--:|--:|---|
| Eco-13 | adjacent | 85.7% | +35.7 points | 95.2% | **yes** |
| Katsura-13 | adjacent | 88.5% | +38.5 | 88.5% | **yes** |
| Chandrasekhar-H 13 | adjacent | 72.7% | +22.7 | 72.7% | **yes** |
| Eco-13 | worker | 82.0–82.7% | +32.0 at the least | 89.0–91.3% | **yes** |
| Katsura-13 | worker | 83.2–84.1% | +33.2 | 83.3–84.1% | **yes** |
| Chandrasekhar-H 13 | worker | 61.2–61.8% | +11.2 | 61.2–61.8% | **yes** |

**Three of three rule rows pass; the rule needs two. Verdict: PASS.** It passes on the grouping
a banded cascade would use (four adjacent targets to a claim) and on the cascade's claims as it
makes them today, with the abandoned batches counted or left out, and on the least of the five
runs as on the greatest. No row is near the bar: the closest is Chandrasekhar-H 13's worker
bands, 11.2 points above it.

P's build (#1641) is entered. The count says nothing about its adoption gate, which is a time.

## 7. What the count leaves open for P's build

- **Time.** A read four lanes share is one pass over a reducer's columns in place of four. At
  one worker that gave 1.19–2.01× on the call (#1641); the kernel alone read 2.7–4.3× per
  product at 2.4–4.0 lanes a read ([`m39-b-band.md`](m39-b-band.md) §1). The cascade's adjacent
  bands have 3.40, 3.09 and 2.59 lanes a read on the rule rows.
- **How much of the 8-worker call this is.** Over every product the cascade makes, the dense arm
  and field rows included, shared sparse-arm reducer reads are 78.5% on Eco-13, 72.1% on
  Katsura-13 and 60.9% on Chandrasekhar-H 13 with adjacent bands (`tables.md` §6). The team's
  passes are in turn 17–38% of the 8-worker call
  ([`m39-t-scaling-attribution.md`](m39-t-scaling-attribution.md) §7, before the band). The
  adoption gate asks 1.10× on the call.
- **Eco's abandoned batches.** 82.0% of the cascade's products on Eco-13 are discarded and made
  again by the serial redo, which the band does not sweep: `Engine::bands` is off whenever
  `parallel_cascade` is on, the redo included. As the engine stands, a banded cascade on Eco-13
  shortens the attempt that is thrown away and leaves the 4,376,416,239 products of the redo,
  82.2% of the counted total, where they are. The plan orders P before E (#1649); on Eco the
  two are one gain, and P's read on Eco will mostly measure whichever of them it is taken
  without.
- **The lane rule at 8 workers.** Chandrasekhar-H 13 has two batches on field rows at 8 workers
  that the lane holds at 4, and 977,534,411 field-row products, 12.1% of the cascade's. A band
  over the lane does not reach them. Whether `min_reuse × workers` is still the right threshold
  once a lane batch is swept four rows at a time is a question the rule was not set against.
- **The cascade pass.** Phase A is the simple case: no row of a band is a pivot for another, and
  it holds 69.7–91.0% of the sparse arm. A band in the cascade pass has lanes that wait on
  different earlier targets; the count says its own rows are almost never among them (0.0–0.1%),
  and that sweeping phase A alone would already clear the bar on all three rows (67.1%, 88.5%
  and 72.7% of the whole sparse arm: phase A's share times its own 96.3%, 97.3% and 89.6%).
- **Granularity.** A claim of four hands out a batch in a quarter as many pieces. Eco-13's kept
  batches hold 473 targets in 18 batches, 26 a batch: fewer than the 32 that 8 workers take in
  one round of claims of four. Its abandoned batches hold 570 a batch, Katsura-13's kept 263,
  Chandrasekhar-H 13's 1,164.
- **Other widths and groupings.** Only bands of four were counted, by worker and by adjacency.

## 8. Limits

- One row a family, at 2³¹ − 1: the plan's kernel rows. Nothing here is read at BabyBear or
  KoalaBear, or at 16 workers.
- The forced signature arm (`--engine sig`), not the dispatcher's choice of route. On these rows
  above one worker the dispatcher takes this cascade (#1641).
- A census build: `research-lane-census` is on beneath the feature, which changes no count
  (the counters equal the uncounted attempt's, built the same way) and would change a time.
- The worker bands are five runs on one loaded machine (§5).
- The model of a band is M39's: a lane applies a reducer when its cell there is nonzero and its
  signature admits it, counted while the engine eliminates. What a sweep costs when one lane of
  a band is refused a reducer the others take is not in a count.

## Reproduce

See [`research/1654-cascade-band-census/README.md`](../../research/1654-cascade-band-census/README.md).

## Instrument retired

The research features this note names (`research-lane-census`, `research-abandon-census`,
`research-cascade-census`) left the tree in #1303. `6f22e1e7` is the last commit that carried them;
build from there to rerun a figure that needs one.
