# M38 A, laptop stage: the 31-bit call counted against grobx, and grobx's 31-bit row update (#1567)

**Verdict:** reference. Counts work at matched primes and provides inputs to the bench-host attribution.

**Status:** counts and source read done, 2026-12-03. The bench-host half, every figure in
seconds, is #1568.
**Measured at:** `22b05fe1` (`main` at `a70aa22a` plus the per-batch fields this note adds to the
`research-sigf4-split` log; the binaries were built from the working tree before `cargo fmt` and
the new unit test, neither of which changes code that runs). `m34_matrix` and `m33_qualify` built with `--release` and
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (the shipped profile is fat
LTO; counts do not depend on it), `--features research-sigf4-split,research-lane-census`, rustc
1.95.0. grobx 0.202.1 (`0ac297af`) through `tools/external/grobx-driver` at `a70aa22a`, built with
`cargo build --release --locked` under its pinned rustc 1.99.1.
**Mode:** counts. Every figure is a deterministic count, taken on an Apple M4 Pro laptop (aarch64).
No time or memory figure is read or published here; the record files have them stripped. Zeebra's
totals on Eco-12 and Katsura-12 equal #1414's x86-64 records at `942bd421` (585,565,039 and
1,460,142,845 products, the same sparse and dense applications), so the counts do not depend on
the machine.
**Data:** [`research/1567-m38-counts/`](../../research/1567-m38-counts/README.md); every table
below is in its generated [`tables.md`](../../research/1567-m38-counts/tables.md).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §2c, §3 (B3), §4 (package A),
§6. **Model:** [`m33-grobx-attribution.md`](m33-grobx-attribution.md) §3, at a 64-bit prime.

## Outcome

| Question | Answer |
|---|---|
| Does `tools/external/grobx-driver` build on macOS? | Yes, from its own directory (§1). |
| Does grobx do less elimination work at 2³¹ − 1? | **Not on three of the four families.** Against `exact_reduction`, Zeebra's products (on grobx's footing, §1) are 1.00 of grobx's charges on Chandrasekhar-H and dense MQ, 0.84–0.92 on Katsura, and **1.13–1.14 on Eco** (§2). On Chandrasekhar-H the two engines build the same matrices, degree by degree, to the row |
| Then where is the gap? | Not a work gap, except about 13% of Eco's elimination. B3's alternative ("grobx simply does fewer products") is refuted for Chandrasekhar-H, Katsura and dense MQ. What is left is time per product and time outside elimination, which only the bench host can price (§9) |
| Symbolic preprocessing | Same matrix entries on Chandrasekhar-H, Katsura-13 and Noon-9; Zeebra builds 1.25–1.34× grobx's on Eco and 0.87× on MQ. **grobx takes 21–69% of its matrix rows from the previous round's matrix instead of building them** (`kept`); Zeebra builds every row (§4) |
| Pair bookkeeping | The same volume: Zeebra creates 0.99–1.01 of the pairs grobx considers on every row but Noon-10, where grobx is on its plain route (§4) |
| Final interreduction | The same matrix on Chandrasekhar-H, Katsura (within ten rows), MQ and Noon-9. On Eco grobx's is about four times larger (§5) |
| grobx's 31-bit row update | One `i64` accumulator a column, **no dense-pivot arm**. Every pivot is a scatter of a sparse row: `cell −= c·v`, then `p²` added back if negative, branchless; one remainder per column when the scan reads it. **On these rows 99.7–100% of grobx's charges are in rounds that reduce four target rows at once** (bands), whose step does two 32×32→64 multiplies per pivot entry for four rows (§8) |
| For package S | Two variants are "grobx's step": the one-row scalar step (10 instructions an entry at x86-64-v3, unrolled by four, no bounds check) and the four-row band step (22 instructions a pivot entry for four products). The second changes what a pivot read buys, not only the instruction count (§8.6) |

## 1. What was counted

Rows: the eleven development rows of [`grobx-0202-read.md`](grobx-0202-read.md) at 2³¹ − 1, from
M37's panel catalog (rebuilt with `research/1333-m36-panel/catalog.py`; `catalog-digests.json`
unchanged). One attempt an arm, one worker or thread, fresh process:

- `zeebra-sig`: the signature engine's serial cascade with shipping options, `m34_matrix --engine
  sig --stages --lane-census arms`. `research-sigf4-split` gives each batch's degree, rows, columns,
  entries, products, zero rows and new elements; the lane census the kernel's work by arm.
- `zeebra-adaptive`: the scored dispatcher. It takes the signature route on all eleven rows.
- `grobx-exact`, `grobx-default`: grobx 0.202.1 with and without `exact_reduction`. Its counts
  are its call report: a `round` line per round (degree, rows, columns, entries, rows reduced,
  zeros, `subtracted`, bands), an `inter` line, a `ran` line with pair counts.

All four arms return the same `reduced-basis-v1` digest on every row, and the per-batch log sums
to the engine's own totals (`counts.py table` refuses the records otherwise).

**Footing.** A grobx charge (`subtracted`) is a pivot row's whole length, lead included, once per
target row it is subtracted from (`sweep::cancel_at`; in a band, once per band row with a nonzero
multiplier). A Zeebra product is one tail entry. Zeebra's products plus its pivot applications
are therefore on grobx's footing; #713 found grobx's charges within 2% of executed products at its
0.73.3 pin.

**The driver on macOS.** It builds (`cargo build --release --locked`) when cargo is run from `tools/external/grobx-driver`, whose `rust-toolchain.toml` pins 1.99.1. From the
repository root cargo takes the default toolchain and grobx 0.202.1 refuses it (it requires rustc
1.97.1 or later). The provisioner's `x86-64-v3` flag does not apply on aarch64, the reply's `isa`
reads `other` and `call_peak_rss_bytes` is null (it reads Linux's `/proc`). None of that affects a
count.

## 2. Elimination: products against charges

Millions. "Z" is Zeebra's signature engine, "g" grobx with `exact_reduction`. Rows reduced are
targets for Zeebra and grobx's `reductions`; elements are Zeebra's new signature-basis elements
and grobx's pivots made.

| Row | Z rows reduced | g | Z zero rows | g | Z products + applications | g charges | Z ÷ g | Z largest matrix | g largest |
|---|--:|--:|--:|--:|--:|--:|--:|---|---|
| Chandrasekhar-H 11 | 4,028 | 4,017 | 1,981 | 1,981 | 275.7 | 275.2 | **1.00** | 5,188 × 6,894 | 5,188 × 6,894 |
| Chandrasekhar-H 12 | 8,112 | 8,100 | 4,017 | 4,017 | 1,493.9 | 1,492.2 | **1.00** | 10,625 × 13,850 | 10,625 × 13,850 |
| Chandrasekhar-H 13 | 16,291 | 16,278 | 8,100 | 8,100 | 8,109.2 | 8,102.5 | **1.00** | 21,521 × 28,334 | 21,521 × 28,334 |
| Katsura-12 | 1,351 | 1,559 | 273 | 493 | 1,461.7 | 1,740.1 | **0.84** | 8,770 × 10,779 | 11,015 × 13,004 |
| Katsura-13 | 2,695 | 2,904 | 552 | 788 | 11,436.6 | 12,416.6 | **0.92** | 22,518 × 26,562 | 28,711 × 32,741 |
| Eco-12 | 2,897 | 3,051 | 1,013 | 1,179 | 589.0 | 522.4 | **1.13** | 7,488 × 8,510 | 7,307 × 8,312 |
| Eco-13 | 5,756 | 6,041 | 2,036 | 2,334 | 4,334.5 | 3,801.9 | **1.14** | 18,722 × 20,755 | 17,912 × 19,967 |
| MQ-11 | 1,307 | 1,318 | 540 | 562 | 1,746.2 | 1,763.0 | **0.99** | 2,130 × 3,836 | 2,130 × 3,836 |
| MQ-12 | 2,492 | 2,500 | 1,029 | 1,049 | 12,274.5 | 12,309.7 | **1.00** | 3,783 × 7,382 | 3,783 × 7,382 |
| Noon-9 | 4,419 | 4,483 | 683 | 756 | 18.3 | 19.5 | 0.94 | 110,547 × 123,343 | 110,562 × 123,358 |
| Noon-10 | 11,966 | 91,960 | 1,623 | 81,660 | 133.5 | 4,624.7 | 0.03 | 526,074 × 563,373 | 1,058,493 × 1,107,015 |

Four readings:

1. **Chandrasekhar-H is the same computation in both engines.** The same rows reduced (Zeebra's
   extra 11–13 are its degree-2 batch, which grobx does in its input echelon), the same zero rows,
   the same matrix in every degree to the row and column, and products within 0.2% on grobx's
   footing (`tables.md` §6).
2. **Dense MQ is too.** From degree 7 on the matrices are identical and the products equal; grobx
   runs one more round at the last degree, which reduces one row to zero. At M33's 64-bit read,
   Zeebra did 1.95× grobx's work on MQ-11. That was grobx's *default*, whose zero tests rule 562
   rows zero (§7). Against the exact arm the work is equal.
3. **On Katsura Zeebra does less.** grobx's exact arm reduces 208–209 more rows and 220–236 more
   zero rows (so it also makes 12–27 fewer elements), and builds taller matrices from degree 4 to
   10: 1.2–1.5× in most degrees, 3.2× at Katsura-12's degree 6.
4. **On Eco Zeebra does 13–14% more.** The excess is all in degrees 9–12 (Eco-13: 3,688.6 M
   products against 3,112.9 M charges there; from degree 4 every other degree is 0.86–0.96 of
   grobx). Zeebra runs degrees 6–12 as two batches each where grobx runs one round, and its largest
   matrices in degrees 9–11 are 1.14–1.21× taller and wider than grobx's. Which of the two causes
   the excess is not established here.

Noon is outside the scored regimes here (plan §2, consequence 3), and Noon-10's grobx exact arm
hands over to its plain route after one round; the two rows are reported, not read.

## 3. By degree

`tables.md` §6 has every row by degree: Zeebra's batches and grobx's rounds summed per degree,
with rows reduced, zero rows, products or charges, and the largest matrix. The per-degree ratio
there sets Zeebra's tail products against grobx's charges, which include the lead, so it is low by
Zeebra's applications (under 1% from degree 6 on). Where products sit:

| Row | Fewest degrees holding 80% of Zeebra's products | Largest degree's share |
|---|---|--:|
| Chandrasekhar-H 11 / 12 / 13 | 8–11 / 9–12 / 9–12 | 27–28% |
| Katsura-12 / 13 | 7–10 / 7–10 | 29% |
| Eco-12 / 13 | 8–11 / 9–12 | 29–30% |
| MQ-11 / 12 | 7–10 / 7–11 | 25–26% |
| Noon-9 / 10 | 13–18 / 14–19 | 18% |

Four or five consecutive degrees in the middle of the run carry the elimination on every scored
row; that is where a per-round comparison of seconds will find the elimination stage.

## 4. Symbolic preprocessing and pair bookkeeping: volumes

grobx's report gives each round's rows, entries and `kept` rows: reducer rows taken from the
previous round's matrix, not rebuilt. It gives no count of terms multiplied or monomials looked up,
so symbolic preprocessing compares by its output only. Pairs: Zeebra's `pairs_created` against
grobx's `considered`; the criteria differ, so these are volumes.

| Row | Z matrix rows | g matrix rows | g kept | g kept ÷ g rows | Z ÷ g entries | Z pairs created | g pairs considered |
|---|--:|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | 35,917 | 35,906 | 20,182 | 56% | 1.00 | 2,085,004 | 2,094,081 |
| Chandrasekhar-H 12 | 78,113 | 78,101 | 32,568 | 42% | 1.00 | 8,350,711 | 8,382,465 |
| Chandrasekhar-H 13 | 168,853 | 168,840 | 35,213 | 21% | 1.00 | 33,428,689 | 33,542,145 |
| Katsura-12 | 36,920 | 49,776 | 28,126 | 57% | 0.97 | 577,860 | 580,503 |
| Katsura-13 | 110,089 | 136,168 | 50,271 | 37% | 1.00 | 2,286,984 | 2,265,256 |
| Eco-12 | 70,256 | 56,807 | 39,054 | 69% | 1.25 | 1,773,677 | 1,773,786 |
| Eco-13 | 166,386 | 125,015 | 73,155 | 59% | 1.34 | 6,917,203 | 6,917,340 |
| MQ-11 | 12,820 | 14,425 | 7,926 | 55% | 0.87 | 293,761 | 293,761 |
| MQ-12 | 25,164 | 28,315 | 9,846 | 35% | 0.87 | 1,069,453 | 1,069,453 |
| Noon-9 | 375,001 | 374,981 | 162,608 | 43% | 1.00 | 6,974,796 | 6,976,980 |

- **grobx takes a fifth to two thirds of its matrix rows from the previous round's matrix** rather
  than building them again; Zeebra's shipping path builds every row. The idea is not new here:
  #1075 counted the same repeat inside Zeebra (41–67% of reducer rows repeat from the batch before,
  [`adjacent-round-reuse-census.md`](adjacent-round-reuse-census.md)), and its flat buffer is an
  opt-in bench-host candidate, not a default. This count says grobx ships the mechanism; whether it
  pays at 2³¹ − 1 is N's question for the bench host.
- **The pair volume is equal.** Bookkeeping's gap, if the bench host finds one, is cost per pair,
  not pairs.

## 5. Final interreduction

| Row | Z rows × columns | Z products (M) | g rows × columns | g charges (M) |
|---|---|--:|---|--:|
| Chandrasekhar-H 12 | 4,095 × 8,191 | 8.5 | 4,095 × 8,191 | 8.5 |
| Katsura-12 | 1,050 × 3,098 | 6.4 | 1,059 × 3,107 | 6.4 |
| Eco-12 | 2,229 × 3,253 | 23.1 | 8,543 × 9,567 | 68.7 |
| Eco-13 | 5,141 × 7,189 | 106.4 | 20,710 × 22,758 | 391.3 |
| MQ-12 | 1,463 × 5,559 | 556.4 | 1,463 × 5,559 | 556.5 |

The same size and products on Chandrasekhar-H, MQ and Noon-9, and within ten rows on Katsura
(`tables.md` §4). On Eco grobx interreduces its minimal elements together with the reducer rows
its symbolic preprocessing builds for them, a matrix about four times Zeebra's. (Noon-10's grobx
arm is on its plain route.) The stage is not a work gap for Zeebra on any row.

## 6. Zeebra's lane by arm, re-taken at `22b05fe1`

| Row | Sparse applications | Dense applications | Sparse share of products | Products a pivot application |
|---|--:|--:|--:|--:|
| Chandrasekhar-H 12 | 4,201,218 | 77,964 | 89.5% | 347.7 |
| Chandrasekhar-H 13 | 14,420,862 | 146,015 | 92.7% | 555.3 |
| Katsura-12 | 1,061,907 | 537,637 | 60.7% | 910.1 |
| Katsura-13 | 5,717,974 | 1,176,920 | 81.5% | 1,654.7 |
| Eco-12 | 3,153,033 | 184,186 | 88.5% | 172.5 |
| Eco-13 | 13,845,001 | 484,233 | 93.6% | 299.7 |
| MQ-11 | 114,975 | 1,184,962 | 2.7% | 1,342.2 |
| MQ-12 | 374,122 | 4,241,737 | 2.2% | 2,658.2 |

The counts on the rows #1414 counted are unchanged by #1407, #1434 and #1415. Noon runs no lane
batch. These are the products by arm; the arm's share *of the call* is a time share and is
#1568's to re-take.

## 7. grobx's default arm (reported; D31 is not scored)

| Row | Rows reduced, default | Zero rows ruled by tests | Default ÷ exact charges |
|---|--:|--:|--:|
| Chandrasekhar-H 12 | 8,191 | 62 | 0.99 |
| Katsura-12 | 1,345 | 229 | 0.75 |
| Katsura-13 | 2,553 | 371 | 0.78 |
| Eco-12 | 1,256 | 0 (combinations) | 1.04 |
| Eco-13 | 2,276 | 0 (combinations) | 0.88 |
| MQ-11 | 798 | 520 | 0.52 |
| MQ-12 | 1,503 | 997 | 0.52 |

"Ruled by tests" is grobx's `zero-rows` less its `zero`. On Eco the default hands over to its plain
route after two signature rounds and reduces random combinations, which name no zero rows. The
default's saving is half the elimination on dense MQ and a quarter on Katsura, nothing on
Chandrasekhar-H. That is the size of what #1496 (decision 3) would chase.

## 8. grobx's 31-bit row update

Read from grobx 0.202.1 at `0ac297af` (`src/field.rs`, `src/sweep.rs`, `src/share.rs`,
`src/matrix.rs`, `src/columns.rs`), for attribution only; no code is copied. The instruction
counts are from the assembly of the `grobx` crate compiled alone for `x86_64-unknown-linux-gnu`
with `-C target-cpu=x86-64-v3`, rustc 1.99.1 (`cargo rustc --release -p grobx -- --emit asm`). The
driver's thin-LTO build may inline differently; the loop bodies are the field's own and should
not change.

### 8.1 Field, cell and invariant

`Gf31` serves every prime below 2³¹. A coefficient is a `u32` in `[0, p)`. The accumulator is a
dense row of `i64`, one cell per column of the matrix, the full width. For `p ≥ 2¹⁶` a cell is
kept in `[0, p²)`. (Below 2¹⁶ the cells take products unreduced and uncorrected, which does not
apply at 2³¹ − 1.)

### 8.2 The per-entry step, one target row

For a pivot tail entry `(col, v)` and the multiplier `c` (the target's reduced value at the
pivot's column):

1. `cell[col] −= c · v`, a signed 64-bit multiply of two values below 2³¹ (the product is below
   2⁶²), so the difference lies in `(−p², p²)`;
2. if the cell is now negative, add `p²`.

Compiled at x86-64-v3 it is ten instructions an entry, branchless: load the column, load the
coefficient, `imul` by `c`, load the cell, `sub`, copy, `sar 63`, `and p²`, `add`, store. The loop
takes four entries a turn (then up to three one by one) for three loop-control instructions, so
about 10.75 an entry. There is no bounds check: the column indexes a pointer pre-offset by the
slice's start. `c` and `p²` stay in registers. The same body serves 2-byte columns with a
zero-extending load. In the crate-only build the function is out of line, one call per pivot
application.

**Prefetch** only when the call uses more than one thread: a `prefetcht0` 512 bytes ahead on the
column and on the coefficient stream at every 16 entries. At one thread there is none.

### 8.3 Where it reduces

Once per column, when the scan reaches it (`Field::take`): a zero cell returns 0 with no
division; otherwise the cell's signed remainder mod `p` is taken (`rem_euclid`) and the cell is
zeroed. If the column has a pivot and the value is nonzero, the pivot's tail is subtracted with
that value as `c` (the pivot is monic, so the column itself is not written). If it has none, the
value joins the output row. So: one remainder per nonzero column read, none per product.

### 8.4 Pivot-row layout

Structure of arrays: column indices in one vector, coefficients (`u32`) in another, the lead
first. Columns are 2 bytes where the round's matrix has at most 65,536 columns (the report's
`index=2`; on these rows only Noon's widest rounds are not) and 4 bytes above. A reducer row
shares its coefficients with the basis element it multiplies (no copy per row); a row the
reduction makes, a new pivot, keeps its own vectors with 4-byte columns. **There is no dense pivot
storage:** every pivot application is a scatter of a sparse row, whatever its density.

### 8.5 Bands: four target rows per pivot read

Where a round's matrix holds 64 entries a row or more in the mean (`BAND_ENTRIES`) and no
cofactors are tracked, grobx reduces its targets four at a time (`BAND = 4`):

- The accumulator is `[i64; 4]` per column, 32 bytes, the four rows' cells adjacent.
- The band is swept once over the columns from its least lead (a dense scan of the band). At each
  column all four cells are taken and reduced. A column without a pivot settles leads among the
  band rows (`BandState` keeps the relations, so a later band row is reduced by the earlier ones as
  the one-row cascade would).
- At a column with a pivot, with multipliers `a[0..4]`: if exactly one is nonzero the one-row step
  runs on that row's lane of the band (no unrolling, 32-byte stride, 13–14 instructions an entry);
  otherwise the band step runs.
- The band step on x86-64 is SSE2, 128-bit. Per pivot entry: load the column and the coefficient,
  spread the coefficient, two `pmuludq` (rows 0 and 1 in one register, 2 and 3 in the other), two
  loads, two `psubq`, the sign correction twice (`pshufd`, `psrad 31`, `pand p²`, `paddq`), two
  stores, and loop control: 22 instructions for four products, about 5.5 a product. Not unrolled;
  AVX2's 256-bit registers are not used. Off x86-64 it is a scalar loop over the four rows.
- A band charges the pivot's length once per band row with a nonzero multiplier, so its charges
  equal the one-row reduction's.

**On these rows bands are nearly everything:** 99.7–100% of grobx's exact-arm charges are in band
rounds on every Chandrasekhar-H, Katsura, Eco and MQ row (`tables.md` §2). Noon-9 never bands. How
many band-round applications took the one-row step is not counted by grobx's report.

### 8.6 What to build as "grobx's step" (package S)

Against the shipped loop, which the CPU review read at twelve instructions an entry with one bounds
check and `bound` reloaded from the stack (`cpu-performance-review.md` §5.2, at `3176a60e`):

| | Zeebra sparse arm | grobx one-row | grobx band |
|---|---|---|---|
| Cell | `u64`, below `bound` | `i64`, in `[0, p²)` | `[i64; 4]` per column |
| Step | `cell + v·(p − f)`, then `min(sum, sum − bound)` | `cell − c·v`, then `+ p²` if negative (sign mask) | the same, two lanes per register, two registers |
| Instructions | 12 an entry | 10 an entry, unrolled by four | 22 a pivot entry, for four rows |
| Bounds check | one an entry | none | none |
| Reduction | once per column read | once per nonzero column read | once per column, four cells |
| Dense pivots | at 25% span density | none | none |

Two standalone variants follow from this:

- **grobx-row**: the one-row step on the shipped `Pivot::Sparse` layout. It differs from B0's
  "tightened scalar" mainly in its correction (a sign test against zero instead of a compare with
  `bound`) and in the signed cell. Its overflow argument is §8.2's: a cell below `p²` less a
  product below `p²` stays above `−2⁶³`.
- **grobx-band**: four targets against one pivot read, cells interleaved four to a column. It
  costs fewer instructions a product, but it is a change to the cascade, not to `apply`: Zeebra
  reduces targets one at a time in signature order, and a band needs grobx's relations between
  band rows (§8.5). A standalone read can price the step per product; it cannot say how many of
  Zeebra's applications would find four rows to share them.

## 9. What the counts leave for the bench host (#1568)

| Stage | What the counts settle | What only seconds can settle |
|---|---|---|
| Elimination | The work: Zeebra ÷ grobx is 1.00 on Chandrasekhar-H and MQ, 0.84–0.92 on Katsura, 1.13–1.14 on Eco (§2) | Time per product against grobx's time per charge (its report's `reduce` + `backsub` per round), and the lane kernel's share of the call by arm (§6) |
| Symbolic preprocessing | Rows and entries built (§4); grobx's reused rows | Everything else: grobx exposes no term or lookup count, so the stage compares in seconds and per entry built |
| Pair bookkeeping | The volume is equal (§4) | Cost per pair: seconds only |
| Final interreduction | The same matrix and products on nine rows; Eco's is smaller in Zeebra (§5) | Construction and conversion around it, as M33 §6 found at 64 bits |
| Conversion to and from the lane | Zeebra's entries converted (lane census); grobx has no conversion | Seconds only |
| Encode, decode, basis output, glue | Nothing: neither engine counts them | Seconds only (grobx's `encode`, `decode`, `record` stage clocks; Zeebra's split clocks) |
| Bands against one row | Bands carry all of grobx's charges on the kernel rows (§8.5) | Whether the band is why grobx's time per charge is lower, if it is. grobx's report does not split a band round's charges between the band and one-row steps |

Two consequences for §6 of the plan:

- **N's rule needs seconds on every stage**, since no stage outside elimination has a work gap
  except Eco's symbolic entries (1.25–1.34×) and its 13% elimination excess.
- **S's screen should carry both grobx variants.** If grobx's time per charge at 2³¹ − 1 comes out
  lower than Zeebra's time per product on Chandrasekhar-H or MQ, where the work is identical, the
  difference is the kernel and its surroundings (band, scan, layout), not the work.

## 10. Limits

- One field, 2³¹ − 1. BabyBear and KoalaBear take Zeebra's Montgomery path and grobx's same `Gf31`
  code; their counts were not taken.
- One worker and one thread. grobx's multi-threaded rounds share sweeps and fan out jobs, which
  changes neither its charges nor its step except for the prefetch.
- grobx's charges count the lead; the comparison adds Zeebra's applications to put it on that
  footing. grobx's own application count is not exposed.
- The instruction counts are from a crate-only build without the driver's LTO.
- The cause of Eco's excess (two batches a degree, or wider batches) is not separated.

## Reproduce

See [`research/1567-m38-counts/README.md`](../../research/1567-m38-counts/README.md).

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-lane-census`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
