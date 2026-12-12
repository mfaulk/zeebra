# M39 C: the band census (#1606)

**Verdict:** reference. Counts shared reducer reads and supplies the basis for the band build's go rule.

**Status:** counted 2026-12-04. **C's go rule passes, on Katsura-12 and Chandrasekhar-H 12.**
Eco-13 passes the sharing clause (82.0% against 50%) and fails the work clause: a reducer-block
pass first adds 23.3% to its one-worker products, against 5%. The band figure's two modes are
explained (§6): they are where the allocator puts the band's cells.

**Measured at:** `382e2810` (tag `measured/1606-band-census`: `main` at `7253659f` plus the
instrument). §2 to §5 and §7 are deterministic counts of `examples/m34_matrix` built with
`--release --features research-band-census,research-sigf4-split,m34-narrow-shapes` (Thin LTO, 16
codegen units, `-C target-cpu=x86-64-v3`), rustc 1.99.1, x86-64; binary SHA-256
`d9fc237a0b15ab4b…`. §6 is a timing of `examples/sparse_arm_screen` from the same build
(`ece3964f7637e010…`).

**Mode:** §6 is a diagnostic read and nothing else here is a timing. Threadripper PRO 5995WX,
one process at a time pinned to CPU 56 with `taskset`, outside the bench CPUs (8–23, 72–87), no
reservation, boost clock, other agents' benchmark jobs and builds running. Its ratios are paired
inside a process; its nanoseconds are not publication figures.

**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §2, §3 (B1), §6
("C's go rule"), §10.
**Data:** [`research/1606-band-census/`](../../research/1606-band-census/README.md).

## Outcome

| Question (#1606) | Answer |
|---|---|
| 1. How does the sparse arm split? | Reducer-block applications are 81–95% of its products on Eco-13, Katsura-12 and Chandrasekhar-H 12, and all of them on dense MQ-12. Target against earlier target is 5–19% (§2) |
| 2. How many lanes share a reducer read? | With targets four at a time in signature order, reads that two or more lanes share hold **82.0%** of the sparse arm's products on Eco-13, **91.3%** on Katsura-12, **71.7%** on Chandrasekhar-H 12 and 99.8% on dense MQ-12; a read is shared by 3.34, 2.97, 2.50 and 3.91 lanes in the mean (§3) |
| 3. What does a reducer-block pass first cost at one worker? | Nothing on Chandrasekhar-H 12 and dense MQ-12 (the same products to the unit), +0.01% on Katsura-12, and **+23.3% on Eco-13** (§4). It is exactly what two workers already make |
| The go rule | **Go**: two of the three rule rows pass both clauses (§5) |
| 4. Why is the band figure bimodal? | The band's 32-byte cells are read and written with one 256-bit move each. Where the allocator returns them 16 bytes past a 32-byte boundary, every second cell straddles a cache line, and the band reads 3.2–3.5× the shipped loop; on a boundary it reads 3.8–4.2×. Placing the cells shows both modes inside one process (§6) |
| 5. The traces | `census.py trace` writes them, deterministically; the format is `BandTrace` (§7) |

Two things the rule does not ask and B should know: Eco-13, M38's largest gap, is the row the
block pass costs work on; and Noon-9 has no sparse arm at all, so a band over the lane cannot
move it.

## 1. What was counted

Rows: Eco-13, Katsura-12, Chandrasekhar-H 12, dense MQ-12 and Noon-9 at 2³¹ − 1, from M37's panel
catalog, as [`m38-31bit-counts.md`](m38-31bit-counts.md) took them. Four attempts a row, each a
fresh process of `m34_matrix --engine sig`:

| Arm | Request | What it is |
|---|---|---|
| `plain` | one worker | the digest and product count the others are held to |
| `serial` | one worker, `--band-census serial --lane-census batches` | the engine's own pass, counted |
| `block-first` | one worker, `--band-census block-first` | every target against the reducer block first, then the serial finish |
| `team` | two workers | the products more than one worker already makes |

**The instrument** is `sigf4::band_census` (feature `research-band-census`), per thread and off
until started. With the feature off nothing of it is compiled: the hooks sit beside the lane
census's in `Engine::eliminate` and `PhaseA::reduce_one`. It records, at every nonzero column a
row consults, whether the pivot came from the reducer block or from an earlier target, and on
which arm of the lane.

**Checks** (`census.py table` refuses the records otherwise): all four arms of a row return the
same `reduced-basis-v1` digest; each census sums to its attempt's `coefficient_products`; the
serial census equals the lane census arm by arm (so the sparse-arm totals are #1438's and M38's:
4,043,525,367 on Eco-13, 886,567,409 on Katsura-12); and the block-first attempt makes the
two-worker attempt's products to the unit on every row.

**The model of the band.** A lane's multiplier at a pivot column is that row's cell there after
every pivot left of the column has been applied, so nothing is read off the rows as loaded: the
counts are taken while the engine eliminates. Two bands are counted.

- **Block-first** is the band the plan describes (§2, "How Zeebra uses workers today"; #1607's
  step 2). The engine is made to run design 2's first pass at one worker: every target is reduced
  against the reducer block alone, each pivot use checked against the target's signature, and the
  serial pass then finishes the rows in signature order. A batch's targets are grouped four at a
  time in signature order, the last band of a batch possibly short. A **read** is one reducer row
  in one band; its **lanes** are the band rows that applied it, which is the rows whose cell at
  its lead was nonzero when the row's own block pass reached it and whose signature admits it.
  In this pass a target's cells depend on no other target, so the lanes of a read are exactly the
  rows a four-row band over the reducer block would subtract that reducer from. A read's products
  are its length times its lanes. The serial finish is not banded.
- **Serial** bands the engine's one-worker pass as it runs today: the same groups of four, a read
  again one reducer row in one band. Here a row's cells also carry the earlier targets it has
  applied, among them rows of its own band. A band that shares these reads has to do what grobx's
  does (`m38-31bit-counts.md` §8.5): apply earlier targets inside the sweep and keep the relations
  among its own four rows. It adds no product.

A reducer row promoted to a target (#961) is no target of the batch as built: it is reduced in
the serial pass only, joins no band, and its reads are counted apart (0.7% of Eco-13's sparse
arm, 0.1% of Katsura-12's, none elsewhere).

**Prefix** is a third count on the serial pass: a row's reducer-block applications before the
first earlier target it applies. Up to there the serial pass has done what a block pass would, so
a band that stops each lane where an earlier target leads shares these reads and adds nothing.

## 2. The sparse arm by pivot source

Products of the serial pass, the engine as shipped at one worker.

| Row | Lane batches | Products | Sparse arm | Share | Sparse: reducer block | Sparse: earlier targets | Block share of the sparse arm |
|---|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 17 of 27 | 4,320,103,539 | 4,043,525,367 | 93.6% | 3,475,840,777 | 567,684,590 | **86.0%** |
| Katsura-12 | 9 of 12 | 1,460,142,845 | 886,567,409 | 60.7% | 839,344,692 | 47,222,717 | **94.7%** |
| Chandrasekhar-H 12 | 11 of 13 | 1,489,616,166 | 1,332,519,360 | 89.5% | 1,078,789,568 | 253,729,792 | **81.0%** |
| dense MQ-12 | 11 of 12 | 12,269,906,657 | 267,350,758 | 2.2% | 267,350,758 | 0 | 100.0% |
| Noon-9 | 0 of 17 | 17,448,049 | 0 | – | – | – | – |

The dense arm and the field rows are in
[`tables.md`](../../research/1606-band-census/tables.md) §1. On dense MQ-12 every sparse-arm
pivot is a reducer: the new elements' rows are stored dense. Noon-9 runs no lane batch (its
batches stay on field rows), so it has no sparse arm; 96.4% of its products
are reducer-block applications of field rows.

B1's risk was that the products are mostly target against earlier target (plan §3). They are
not: at most 19% of the sparse arm is.

## 3. Lanes per reducer read

Sparse arm only. Every share is of the serial pass's sparse-arm products (§2), so the three
bands of a row are on one footing.

| Row | Band | Reads | Mean lanes a read | 1 lane | 2 lanes | 3 lanes | 4 lanes | **2 or more** |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | block-first | 3,913,772 | 3.34 | 3.3% | 6.2% | 9.6% | 66.2% | **82.0%** |
| | serial | 3,912,986 | 3.34 | 3.3% | 6.2% | 9.7% | 66.1% | 82.0% |
| | prefix | 282,211 | 2.06 | 0.7% | 0.6% | 0.6% | 0.9% | 2.1% |
| Katsura-12 | block-first | 345,794 | 2.97 | 3.2% | 7.2% | 11.1% | 73.0% | **91.3%** |
| | serial | 345,802 | 2.97 | 3.2% | 7.2% | 11.1% | 73.0% | 91.3% |
| | prefix | 14,959 | 2.18 | 0.7% | 1.0% | 0.8% | 2.2% | 3.9% |
| Chandrasekhar-H 12 | block-first | 1,539,574 | 2.50 | 9.3% | 14.9% | 10.5% | 46.3% | **71.7%** |
| | serial | 1,539,574 | 2.50 | 9.3% | 14.9% | 10.5% | 46.3% | 71.7% |
| | prefix | 44,250 | 1.11 | 1.0% | 0.2% | 0.0% | 0.0% | 0.2% |
| dense MQ-12 | block-first | 95,654 | 3.91 | 0.2% | 0.5% | 1.1% | 98.1% | **99.8%** |
| | serial | 95,654 | 3.91 | 0.2% | 0.5% | 1.1% | 98.1% | 99.8% |
| | prefix | 20,044 | 3.86 | 0.1% | 0.1% | 0.5% | 29.2% | 29.8% |

Readings:

1. **Most sparse-arm products are in reads all four lanes share**: 66% on Eco-13, 73% on
   Katsura-12, 46% on Chandrasekhar-H 12. Counted by read and not by product, 67%, 50% and 34%
   of reads are four-lane and 11%, 19% and 30% are one-lane; on Katsura-12 a four-lane read is
   about twice as long as a one-lane read (942 against 436 products a lane), on the other rows
   they are the same length.
2. **The two bands agree.** Banding the block pass and banding the serial pass share the same
   products to the first decimal on every row, and are the same reads on Chandrasekhar-H 12 and
   dense MQ-12. Which pass a band lives in changes its cost in products (§4), not what it shares.
3. **Stopping a lane at its first earlier target shares almost nothing**: 0.2–3.9% on the three
   rule rows. A row meets an earlier target near its lead, and nearly all of its reducer
   applications come after. A band cannot be made free of §4's cost that way.
4. Chandrasekhar-H 12 is the weakest row, with 9.3% of the sparse arm in one-lane reads and 19.0%
   in target-against-target applications no reducer band reaches.

The signature rule refused a reducer at a nonzero column 132,489 times on Eco-13, 217 times on
Katsura-12 and never on Chandrasekhar-H 12 or dense MQ-12. Lanes lost to the rule are therefore
not what keeps a read from four lanes; a zero cell is.

## 4. A reducer-block pass first, at one worker

| Row | Serial products | Block-first products | Added | Block pass | Finish: reducer block | Finish: earlier targets | Sparse arm added |
|---|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 4,320,103,539 | 5,326,690,695 | **+23.30%** | 3,703,594,958 | 1,036,436,039 | 586,659,698 | +22.52% |
| Katsura-12 | 1,460,142,845 | 1,460,233,372 | **+0.01%** | 1,318,983,227 | 1,409,977 | 139,840,168 | +0.01% |
| Chandrasekhar-H 12 | 1,489,616,166 | 1,489,616,166 | **0** | 1,193,539,322 | 0 | 296,076,844 | 0 |
| dense MQ-12 | 12,269,906,657 | 12,269,906,657 | **0** | 10,922,138,261 | 0 | 1,347,768,396 | 0 |
| Noon-9 | 17,448,049 | 17,448,049 | **0** | 16,792,269 | 31,888 | 623,892 | – |

"Finish: reducer block" includes the promoted rows, which only the serial pass reduces; that is
all of Noon-9's 31,888.

**Why Eco pays and the others do not.** An earlier target's final row is zero at every reducer
column its own signature admits, and a reducer admitted to it is admitted to every later target.
Subtracting it from a row the block pass has already cleared can therefore refill a reducer
column only where the rule refused that reducer to the earlier row. With no refusal the finish
applies no reducer at all, and the two passes make the same products: that is Chandrasekhar-H 12
and dense MQ-12, to the unit. Where the rule refuses often, each refill is a reducer applied in
the finish, whose tail lands on columns the block pass had cleared, and those are cleared again.
The refusals are 132,489 on Eco-13 against 217 on Katsura-12, and the added products follow them.

**This is not a one-worker matter.** The block-first products are the two-worker attempt's
products on all five rows. Zeebra at any worker count above one already does 23.3% more
elimination products on Eco-13 than at one worker. Eco is the family with one of the largest
scaling deficits (plan §2: 1.71 on Eco-14); this is a count T (#1609) can set beside its stage
clocks.

## 5. The go rule

> B is entered only if, on two of Katsura, Eco and Chandrasekhar-H, reducer-block applications
> that two or more lanes of a band share hold at least 50% of the sparse arm's products, and the
> reducer-block pass adds at most 5% to one-worker products. (Plan §6)

Read on the block-first band, the one B's step 2 builds. The share is of the serial pass's sparse
arm; the last column divides by the block-first attempt's own, larger, sparse arm instead.

| Row | Shared by 2 or more lanes | Margin to 50% | Added products | Margin to 5% | Passes | Share of the block-first sparse arm |
|---|--:|--:|--:|--:|---|--:|
| Katsura-12 | 91.3% | +41.3 points | +0.01% | 4.99 points inside | **yes** | 91.3% |
| Chandrasekhar-H 12 | 71.7% | +21.7 points | 0 | 5.00 points inside | **yes** | 71.7% |
| Eco-13 | 82.0% | +32.0 points | +23.30% | 18.30 points outside | **no** | 66.9% |
| dense MQ-12 (not a rule row) | 99.8% | | 0 | | | 99.8% |
| Noon-9 (not a rule row) | no sparse arm | | 0 | | | |

**Two of three rule rows pass both clauses; the rule needs two. Verdict: go.** Neither passing
row is near a bar. Eco-13 is far outside the work clause and no reading of the denominator
brings it in; it clears the sharing clause on either denominator.

## 6. The band figure's two modes

[`m38-sparse-arm-screen.md`](m38-sparse-arm-screen.md) §7 read `grobx-band` at 3.1–3.8× the
shipped loop per product, "about 3.2 in some processes, 3.8 in others". Its saved attempts
(`research/1572-sparse-arm-screen/bench-host-*.jsonl`) show more than that sentence says: the
mode is chosen **per family inside a process**. Of the twenty attempts, twelve read both families
in one mode and eight read one family in each. So the cause is a property of one allocation, not
of the process, the session or the clock.

**The cause.** A band cell is `[i64; 4]`, 32 bytes, and at `x86-64-v3` the compiler turns the
four lanes into one 256-bit register: the step's loop loads and stores each cell with a single
`vmovdqu` (disassembly of `replay_band`). `Vec<[i64; 4]>` asks the allocator for 8-byte
alignment and glibc gives 16. If the cells start on a 32-byte boundary no cell crosses a 64-byte
cache line. If they start 16 bytes past one, every second cell straddles two lines, and its load
and its store are both line-split. The other variants are not exposed: their cells are single
`u64`s, which cannot straddle.

**The read.** `sparse_arm_screen --band-offsets 0,8,16,24` adds four variants that run the same
band step on cells placed 0, 8, 16 and 24 bytes past a 32-byte boundary, in the same rotation as
every other variant, and reports where the allocator put `grobx-band`'s own cells. Each line is
one fresh process on CPU 56 (15 rounds of 50 ms a variant; `modes.py`). Ratios are the shipped
loop's time over the variant's.

| Set | Family | Reads | Cells on a 32-byte boundary | shipped ÷ band there | Cells 16 past | shipped ÷ band there | ÷ band placed at 0 | ÷ band placed at 8, 16, 24 | shipped ns | band at 0 ns | band at 16 ns |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| capture, as M38 ran it | Eco-13 | 10 | 7 | 3.96–4.16 | 3 | 3.36–3.41 | 3.90–4.14 | 3.33–3.46 | 0.91–1.11 | 0.21–0.29 | 0.26–0.33 |
| | Katsura-12 | 10 | 5 | 3.83–4.03 | 5 | 3.28–3.34 | 3.81–4.16 | 3.29–3.36 | 0.85–1.02 | 0.20–0.27 | 0.24–0.31 |
| committed samples | Eco-13 | 10 | 0 | – | 10 | 3.17–3.26 | 3.91–4.03 | 3.18–3.29 | 0.74–0.82 | 0.19–0.21 | 0.23–0.26 |
| | Katsura-12 | 10 | 0 | – | 10 | 3.24–3.31 | 3.88–4.06 | 3.16–3.32 | 0.72–0.82 | 0.18–0.20 | 0.23–0.25 |
| capture, `setarch -R` | Eco-13 | 6 | 1 | 3.95 | 5 | 3.35–3.41 | 3.91–4.13 | 3.36–3.44 | 0.92–1.12 | 0.23–0.29 | 0.27–0.33 |
| | Katsura-12 | 6 | 3 | 3.92–4.02 | 3 | 3.30–3.36 | 3.87–4.02 | 3.23–3.38 | 0.83–1.03 | 0.21–0.26 | 0.26–0.31 |

Each range is the least and greatest over the set's processes; `modes.py table` prints every
process. The first ten processes, capturing, are the reproduction: seven of Eco-13's reads and
five of Katsura-12's are in the fast mode, and four processes read one family in each.

Three things follow.

1. **Both modes appear in one process, on demand.** In every process the band placed on a
   boundary reads 3.8–4.2× and the bands placed 8, 16 or 24 bytes past one read 3.2–3.5×: a
   factor of about 1.2, which is the factor between M38's two modes on the bench host (3.07–3.26
   and 3.71–3.86). The three off-boundary placements agree with each other, as line splitting
   predicts: each makes every second cell straddle.
2. **The unplaced band's mode is its address.** Every process whose allocator returned cells on a
   32-byte boundary reads in the fast mode and every one 16 past reads in the slow mode, with no
   exception in either set.
3. **The address varies only after an in-process capture.** Read from the committed samples
   (`--samples`), the cells are at 16 modulo 64 in every process: the request is past glibc's
   mmap threshold, and a mapped chunk starts 16 bytes into a page. That is the slow mode, every
   time. After the engine has run in the process (`--families`, as M38's screen ran) the cells
   come from the heap, at an address that depends on what the run left there, and that differs
   from process to process. It still differs with address-space randomization off
   (`setarch -R`: four of twelve reads on a boundary), so it is the run's allocation history and
   not the load address. Which allocation differs between two runs of one deterministic
   computation was not traced; the engine's hash maps are seeded per process, which is the likely
   source.

**Ruled out:** the clock (both placements run in one process, interleaved, and the ratio is
paired within a round); transparent huge pages (`madvise` on this host, and the placed bands
share a process's page state); the sample (the modes appear on both families and on the committed
samples); 4K aliasing between the cells and the pivots (the three offsets 8, 16 and 24 would
differ from each other, and they do not).

**What it means for B.** M38's "3.1–3.8×" is one kernel at two alignments, and the higher figure
is the one a build gets by asking for it: cells allocated at 32-byte alignment, which the lane's
workspace can do. B's step 1 should align its cells and its control's alike, and its "stable
across five processes" gate (plan §6) should be read with the cells' address printed.

## 7. The traces for #1607

`census.py trace` runs the block-first census with `--band-trace` and writes one file a row:
the banded pass's sparse-arm reducer reads, each with the lanes that applied it. It keeps the
first 64 of every *k* reads, counted as a band first makes each, with *k* set from the row's
record so that about 4,000,000 products are kept, spread over the whole run. The capture is
deterministic; the full files are not committed.

| Row | Kept: 64 of every | Bands | Pivots | Products | Cells | Bytes | SHA-256 |
|---|--:|--:|--:|--:|--:|--:|---|
| Eco-13 | 55,179 reads | 75 | 4,360 | 3,934,328 | 20,755 | 6,154,996 | `afc0b5170d7a0fe8…` |
| Katsura-12 | 13,417 | 28 | 1,591 | 3,855,590 | 10,779 | 5,449,453 | `7ed7b33a1e744bdb…` |
| Chandrasekhar-H 12 | 17,260 | 107 | 5,141 | 3,413,228 | 14,017 | 6,507,874 | `87cd03d73514382d…` |
| dense MQ-12 | 4,277 | 27 | 1,245 | 3,984,402 | 7,356 | 4,235,863 | `e4e046cb5e8d0629…` |

The full digests are in `research/1606-band-census/traces.sha256`; a second process wrote the same
bytes. Smaller traces of the same four rows (`--products 60000 --window 8`, 50 to 124 KB) are
committed under `research/1606-band-census/traces-small/` for #1607's tests.

The format is `BandTrace` (`src/grobner/sigf4/band_census.rs`, and the harness README): pivots
as lead, columns and raw values, and bands as their rows and reads, a read being a pivot index
and a lane mask. Noon-9 has no trace: it has no sparse arm.

What a replay of these is not, as for M38's sample: the multipliers and the target rows are not
stored, so a kernel draws multipliers; dense-arm applications are not in it, so its cells are
warmer than the engine's; and a window is a subset of a band's reads, not the whole band.

## 8. What the counts leave open

- **Time.** A read four lanes share is one pass over the reducer's columns in place of four. What
  that is worth per product is B's step 1, and #715 is the caution: 2.47× fewer pivot reads
  bought 2% ([`multirow-reuse.md`](multirow-reuse.md)).
- **Eco.** The block-first band costs Eco-13 23.3% more products before it saves a nanosecond,
  on 66.9% of a larger sparse arm. The serial band shares the same 82.0% and adds nothing, and
  needs earlier targets applied inside the sweep. The prefix band is free and shares 2.1%. B's
  adoption rule reads Eco among "two families" and as a row that must not slow (plan §6); the
  count says which design each of those needs.
- **The dense arm.** On dense MQ-12 97.8% of products are dense-arm, and 98.7% of the block
  pass's dense-arm products are in reads all four lanes share (`records.jsonl.gz`,
  `band_dense_products_*`). The rule and #1607's kernel are about the sparse arm; #1196 is the
  open issue on dense batches.
- **Bands of other widths, and other groupings.** Only four adjacent targets in signature order
  were counted.

## 9. Limits

- One row a family, at 2³¹ − 1. The plan's kernel rows; nothing here is read at BabyBear.
- The counts are of the serial cascade and of design 2's pass at one worker. The parallel
  cascade (`claim.rs`) is not instrumented; its products are checked equal through the
  two-worker attempt only.
- §6 is one core of a loaded machine, dev conditions. The two modes are separated by more than
  the spread inside either, but the ratios read a few percent above M38's bench-host figures and
  are not to be quoted as the band's speed.

## Reproduce

See [`research/1606-band-census/README.md`](../../research/1606-band-census/README.md).

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-band-census`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
