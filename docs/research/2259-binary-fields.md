# Gröbner bases over GF(2) and GF(256) against msolve 0.12.0: what runs, the counts, and where the call goes (#2259)

**Verdict:** pending. The issue's rule fires on the laptop, and it fires at GF(256), not at GF(2): on dense MQ in 10–13 variables Zeebra is 3.3–4.0× behind msolve 0.12.0 at one worker with elimination at 86–92% of the call, so the work goes to a build issue (a table-driven byte lane, the candidate #1848 already holds), and the pinned reads that score it are the bench host's. Over GF(2) the rule does not fire: Zeebra's signature engine is 0.86–1.31× of msolve on dense MQ, and on the boolean rows it is 5.7–6.8× behind with elimination at 18–33% of the call.

**Status:** laptop stage done, 2026-12-24. Items 1–3 are answered as development figures, item 4
is §7. No pinned read and no x86-64 read exists.

**Measured at:** Zeebra `d610d884` (local tag `measured/2259-binary-fields`: `main` `8c3652bd`
plus this issue's msolve adapter change and the instruments), with
[`rows.rs`](../../research/2259-binary-fields/rows.rs) copied into `examples/`. msolve 0.12.0
installed by Homebrew (`/opt/homebrew/Cellar/msolve/0.12.0`). Apple M4 Pro laptop (10 performance
and 4 efficiency cores, 48 GiB, macOS 15 arm64), rustc 1.95.0, `--release --features
research-sigf4`, 2026-12-24. **Every time and memory figure below is a development figure:
unpinned, on a laptop another session was timing and building on** (one-minute load 2.3–9.7 at
an attempt's start, median 5.4). The machine has NEON and `PMULL`; the bench host has AVX2,
`pshufb` and `PCLMULQDQ`, and both engines' characteristic-two kernels are written against those
instructions, so no ratio here transfers. The counts and the basis digests are
machine-independent. Publication-mode validation rejects Homebrew's msolve as a checkout at
another commit; nothing here was validated in that mode. Records:
[`research/2259-binary-fields/`](../../research/2259-binary-fields/README.md), every table in
full in [`tables.md`](../../research/2259-binary-fields/tables.md).

**Related:** [`1791-binary-extension-fields.md`](1791-binary-extension-fields.md) (GF(16) and
GF(256) at Singular's modulus, before `PMULL`; #1848 came from it),
[`characteristic-two-linear-algebra.md`](characteristic-two-linear-algebra.md) and
[`gf2-residual-packing.md`](gf2-residual-packing.md) (the packed GF(2) kernel),
[`boolean-solving.md`](boolean-solving.md), [`2007-boolean-solvers.md`](2007-boolean-solvers.md),
[`msolve-012-work.md`](msolve-012-work.md) (#2257, 0.12.0 at prime fields).

## Summary

| Question | Answer |
|---|---|
| What runs today? | Every route accepts every characteristic-two element type and returns one basis (§1). Coefficients all one: the dispatcher takes conventional F4 and the bit-packed kernel. Anything else: the signature engine on plain field arithmetic, with no lane. `Zp2` given to the signature engine directly gets the small prime lane. |
| Can the adapter pose these fields to msolve? | Yes, since this issue: `2`, `2^4`, `2^8` and `boolean`, for the reduced basis only (§2). Zeebra's `Gf16` and `Gf256` are msolve's presentations, so bases compare byte for byte. |
| Do the bases agree? | All 360 completed attempts on 11 rows: one digest per row across Zeebra's three arms and msolve's (§3). |
| GF(2), dense MQ, one worker | Signature engine 0.86–1.31× of msolve. The default route, conventional F4 on the packed kernel, is 2.2–2.6× slower than the signature engine (§4). |
| GF(256), dense MQ, one worker | 3.3–4.0× behind; elimination 86–92% of the call at 1.2 ns per product (§4, §5). |
| Boolean rows, one worker | 5.7–6.8× behind. 56–70% of Zeebra's call is pair handling outside every stage clock; elimination is 18–33% (§5). |
| Eight workers | GF(2) dense: 0.46–0.91×. GF(256): 1.0–2.7× behind. Boolean: 20–35× behind, because Zeebra's conventional route does not speed up at all there (§4). |
| The rule | Fires: four GF(256) rows count. No GF(2) row counts (§6). |

## 1. What runs today

`rows.rs --routes` puts eight dense quadratics in eight variables through conventional F4
(`F4Options::conventional()`), the dispatcher (`F4Options::default()`) and the signature engine
(`sig_f4_reported`), at one worker and at four, and asserts that the three return one basis. The
last line adds fourteen field equations to fourteen squarefree quadratics. The counters are the
engines' own; `tables.md` §8 has every run.

| Element type | Conventional F4 | Dispatcher | Signature engine |
|---|---|---|---|
| `Zp2` (GF(2)) | packed GF(2) kernel, 5 of 10 batches | conventional F4, `Shipping(Packed)`: the same run | small prime lane, 5 of 9 batches |
| `BinaryFieldElement<0b11>` (GF(2) as a binary field) | packed, 5 of 10 | `Shipping(Packed)` | field arithmetic, no lane |
| `Gf16` (0x13) | field arithmetic; the packed kernel is offered and declines 7 batches | signature engine | field arithmetic, no lane |
| `Gf256` (0x11B) | as `Gf16` | signature engine | field arithmetic, no lane |
| `Gf256Mq` (0x11D) | as `Gf16` | signature engine | field arithmetic, no lane |
| `BinaryTower8` | as `Gf16` | signature engine | field arithmetic, no lane |
| `Gf256` or `BinaryTower8`, every coefficient one | packed, 5 of 10 | `Shipping(Packed)` | field arithmetic, no lane |
| `Zp2` with field equations | packed, 6 of 8 | `Shipping(Packed)` | small prime lane, 3 of 4 |

There is no boolean-ring type: a boolean system is a GF(2) system with `x^2 + x` among its
generators, and it takes the `Zp2` line. There is no GF(4) or GF(16) kernel distinct from
GF(256)'s; `BinaryFieldElement<P>` is one implementation for every modulus.

Where each choice is made:

- `src/linalg/dispatch.rs`, `select`: `Kernel::Packed` when the caller offers it and the field
  has characteristic two, before any lane. `Lane` comes from `F::word_representation()`, which
  only prime fields implement (`src/fields/finite_field.rs`, default `None`;
  `src/fields/prime_field_32.rs` for `Zp2`).
- `src/grobner/f4/reduction.rs`, `packed_eligible`: a structured batch, reduced row form,
  characteristic two, and `Gf2Elimination::selects_packed` (at least 128 columns, 16 pair rows
  and a density floor). The kernel is `src/grobner/f4/packed_residual.rs` over
  `src/linalg/gf2.rs`'s `BitMatrix` with Four Russians tables. It declines a batch that holds a
  coefficient other than one, which is how one test covers every element type.
- `src/grobner/sigf4/dispatch.rs`: `unit_characteristic_two` sends an input whose coefficients
  are all one to conventional F4 (`ShippingReason::Packed`, #1674). Every other
  characteristic-two input goes to the signature engine.
- Above one worker conventional F4 gives field-arithmetic batches to the worker kernel
  (`run_concurrent` in `src/fields/binary_field.rs` and `binary_tower.rs`): 5–6 of 9 batches at
  four workers. A packed batch is not split across workers: one batch of ten went to the team.

## 2. msolve's field lines in the adapter

`MsolveSolver` (`src/grobner/external/msolve.rs`) now answers `Supported` for
`Task::ReducedGrobnerBasis` over GF(16) and GF(256), and over the boolean ring through
`MsolveSolver::in_boolean_ring()`. The guide page is
[`external-engines.md`](../guide/external-engines.md). What reading msolve's documentation and
running 0.12.0 established:

| | msolve 0.12.0 | Zeebra | Consequence |
|---|---|---|---|
| GF(16) | `2^4`, GF(2)[t]/(t⁴ + t + 1) | `Gf16`, 0x13 | the same element for the same bits |
| GF(256) | `2^8`, GF(2)[t]/(t⁸ + t⁴ + t³ + t + 1) | `Gf256`, 0x11B | the same; `Gf256Mq` (0x11D) is refused by name |
| Coefficient text | hexadecimal bytes, `0x1b` | decimal of the bit pattern | the adapter writes hexadecimal. **A decimal integer is read modulo two and the run exits 0**: `2*x` is zero, `15*x` is `x` |
| Answer header | `2^8 -> GF(256), coefficient byte encoding via: @^8 + …` | | the adapter checks the polynomial against the instance's and fails the run as self-inconsistent otherwise |
| Tasks | `-g 1`, `-g 2` only over an extension or the boolean ring | | every other task is `Unsupported::Task` |
| Boolean ring | `boolean`: field equations in the file are dropped, and the answer is the reduced basis of the ideal with them, printed without them | generators | the adapter requires every `x^2 + x` in the instance, leaves them out of the file, and restores the ones no basis element's lead divides |
| Subfield coefficients | computed over GF(2), printed over the named field | | `gf2in256` row below |

A probed msolve older than 0.12.0 refuses the three lines by version. The five
`test_a_real_msolve_*` tests that failed before the 0.12.0 install pass at `main` with it
(12 of 12 under that filter).

## 3. Rows, arms and agreement

Dense MQ: `n` quadratics in `n` variables, every monomial of degree at most two with a uniform
coefficient, no field equations, n = 10–13, over GF(2) and GF(256). Boolean: `n` squarefree
quadratics with a planted root plus the `n` field equations, n = 20 and 22. One control: the
GF(2) row at n = 12 posed over GF(256). Arms: Zeebra's dispatcher (`adaptive`), conventional F4
(`f4`) and signature engine (`sig`); msolve's default, msolve with `--signature-f4 0`
(`msolve-f4`), and on the boolean rows msolve's `boolean` line. One and eight workers. Three
repetitions where an attempt is under a minute and one above, the arm order rotated; each attempt
one process, bounded at 1200 s and 24 GiB.

Exact against exact: a SHA-256 over the reduced basis, computed the same way from Zeebra's
polynomials and from the adapter's parse of msolve's answer. Every row has one digest over all
its completed attempts (`tables.md` §1): 360 attempts, 11 rows. One attempt did not finish:
conventional F4 over GF(256) at n = 13 and one worker passed 1200 s. No attempt passed 7 GiB.

## 4. Times (development figures)

Seconds, medians. Zeebra's clock is the engine call; msolve's is the wall of its process, which
includes reading the input and writing the basis. Its own F4 clock is in `tables.md` §2 and
raises the one-worker ratios by 2–21%.

| Row | Workers | `adaptive` | `f4` | `sig` | msolve | `msolve-f4` | Best Zeebra / best msolve |
|---|--:|--:|--:|--:|--:|--:|--:|
| GF(2) MQ-10 | 1 | 0.14 | 0.13 | 0.057 | 0.066 | 0.060 | 0.94 |
| GF(2) MQ-11 | 1 | 0.57 | 0.58 | 0.26 | 0.22 | 0.21 | 1.24 |
| GF(2) MQ-12 | 1 | 3.47 | 3.54 | 1.53 | 1.19 | 1.17 | 1.31 |
| GF(2) MQ-13 | 1 | 28.5 | 28.5 | 10.8 | 12.5 | 12.5 | 0.86 |
| GF(2) MQ-13 | 8 | 18.5 | 18.5 | 2.30 | 5.04 | 5.05 | 0.46 |
| GF(256) MQ-10 | 1 | 0.38 | 3.85 | 0.38 | 0.15 | 0.12 | 3.28 |
| GF(256) MQ-11 | 1 | 2.35 | 27.8 | 2.35 | 0.82 | 0.59 | 4.00 |
| GF(256) MQ-12 | 1 | 16.1 | 224 | 16.1 | 5.53 | 4.16 | 3.88 |
| GF(256) MQ-13 | 1 | 107 | not finished | 104 | 31.9 | 28.5 | 3.63 |
| GF(256) MQ-13 | 8 | 14.2 | 212 | 22.9 | 6.38 | 5.35 | 2.66 |
| GF(2) coefficients over GF(256), MQ-12 | 1 | 3.30 | | | 1.12 | | 2.95 |
| Boolean 20 | 1 | 3.48 | 3.48 | 9.70 | 0.75 | 0.61 (`boolean`) | 5.74 |
| Boolean 22 | 1 | 23.5 | 23.5 | 115 | 3.64 | 3.45 (`boolean`) | 6.81 |
| Boolean 22 | 8 | 22.5 | 22.5 | 23.0 | 0.74 | 0.64 (`boolean`) | 35.0 |

Four things the table says.

**Over GF(2) the dispatcher picks the slower engine on dense MQ.** #1674 sends an all-ones
characteristic-two input to conventional F4 for the packed kernel. On these rows the signature
engine is 2.2–2.6× faster at one worker and 4–8× faster at eight, and it is the arm that stands at
0.86–1.31× of msolve. On the boolean rows the order reverses: conventional F4 is 2.8–4.9× faster
than the signature engine at one worker. The dispatcher's rule cannot tell the two apart; the
field equations can.

**Over GF(256) msolve's own default is not its fastest arm.** Its signature-based F4 is
1.1–1.4× slower than its plain F4 on these rows. The ratio column takes the faster.

**The control behaves as documented.** GF(2) coefficients posed over GF(256) cost msolve what
the GF(2) row costs (1.12 s against 1.19 s) and cost Zeebra's dispatcher what `Zp2` costs
(3.30 s against 3.47 s), since the packed kernel takes any element type.

**Eight workers.** At n = 13 Zeebra's signature engine scales 4.7× over GF(2) and 4.5× over
GF(256), and 7.5× over GF(256) under the dispatcher's options, which is why `adaptive` and `sig`
part there. Conventional F4 on the packed kernel scales 1.0–1.5×: the packed kernel is one
thread. msolve scales 2.5× over GF(2) and 5.0–5.3× over GF(256) at n = 13, and 5.4× on the
boolean rows.

Peak resident memory (`tables.md` §6), n = 13, one worker: over GF(2), signature engine 1.13 GiB,
conventional F4 5.66 GiB, msolve 3.99 GiB; over GF(256), signature engine 2.32 GiB, msolve
1.41 GiB. Zeebra's figure is the driver process and msolve's is the msolve process.

## 5. Counts, and where the call goes

One worker. Zeebra's shares are from one `--stages` read per arm; msolve's are its own `TIMINGS`
lines over its F4's `overall(elapsed)`.

| Row | Arm | Largest matrix | Work | Symbolic | Elimination | Pairs and the rest |
|---|---|--:|--:|--:|--:|--:|
| GF(2) MQ-13 | `sig` | 18,054 × 26,232 | 21.3 × 10⁹ products | 16% | 65% | 18% |
| GF(2) MQ-13 | `f4` | 122,656 × 130,830 | 326 × 10⁶ row XORs, 44.0 × 10⁹ words | 43% | 40% | 17% |
| GF(2) MQ-13 | msolve | 791,451 × 799,625 | 63,995 rows reduced | 58% | 30% | 13% |
| GF(256) MQ-13 | `sig` | 7,067 × 14,594 | 82.4 × 10⁹ products | 1% | 92% | 7% |
| GF(256) MQ-13 | `msolve-f4` | 38,493 × 40,925 | 63,970 rows reduced | 2% | 93% | 5% |
| GF(256) MQ-12 | `f4` | 18,622 × 19,834 | 7.81 × 10⁹ products | 1% | 99% | 1% |
| Boolean 22 | `f4` | 81,394 × 47,220 | 76.6 × 10⁶ row XORs, 12.6 × 10⁹ words | 8% | 33% | 59%, of which pairs 56% |
| Boolean 22 | `sig` | 66,967 × 33,948 | 273 × 10⁹ products | 1% | 94% | 5% |
| Boolean 22 | msolve `boolean` | 63,621 × 25,487 | 137,731 rows reduced | 4% | 64% | 32% |
| Boolean 22 | msolve | 79,260 × 44,805 | 126,557 rows reduced | 6% | 76% | 19% |

Neither side reports the other's unit: msolve prints rows and matrix shapes, not products.
Zeebra's conventional F4 and msolve's F4 build matrices of the same shape where both are plain
F4 (GF(256) MQ-12: 18,622 × 19,834 on both; the same zero reductions, 13,577).

Elimination's share of Zeebra's best arm, which is what the rule reads:

| Rows | Best arm | Elimination | Per unit of work |
|---|---|--:|---|
| GF(2) MQ 10–13 | `sig` | 49%, 53%, 58%, 65% | 0.30–0.42 ns per product on the small lane |
| GF(256) MQ 10–13 | `sig` | 86%, 89%, 91%, 92% | 1.18–1.23 ns per product, `PMULL` field multiply |
| Boolean 20, 22 | `f4` | 18%, 33% | 0.50–0.62 ns per packed word |

The GF(256) product was 70–107 ns in #1791, before #1847's `PMULL` path. It is now 3.5–4× the
GF(2) small-lane product, and the product counts at the two fields differ by 3.9× at n = 13
because the GF(2) system has fewer nonzero terms.

On the boolean rows 70% and 56% of conventional F4's call is the clock #1935 put around setup,
selection, criteria, pair update and basis insert: 2.4 s of 3.5 s at n = 20, 13.2 s of 23.8 s at
n = 22. Elimination alone is also behind, 7.8 s against msolve's 2.2–2.4 s of linear algebra at
n = 22, but removing all of it would leave the row 4.6× behind.

## 6. The rule

*Go to a build issue when Zeebra is more than 3× behind at one worker on two rows and elimination
holds over half of the call.*

| Rows | Ratio at one worker | Elimination share | Counts |
|---|--:|--:|---|
| GF(256) MQ 10, 11, 12, 13 | 3.28, 4.00, 3.88, 3.63 | 86–92% | yes, all four |
| GF(2) MQ 10, 11, 12, 13 | 0.94, 1.24, 1.31, 0.86 | 49–65% | no: not behind |
| Boolean 20, 22 | 5.74, 6.81 | 18%, 33% | no: the time is not elimination |
| GF(2) over GF(256), MQ-12 | 2.95 | 29% | no |

**The rule fires, on development figures, and only at GF(256).** The ratios are against msolve's
process wall; against its F4 clock they are 3.7–4.4. They sit close enough to 3 that an unpinned
laptop does not settle them: the bench host decides, with `PCLMULQDQ` on one side and `pshufb`
on the other.

The issue expected the gap at GF(2) and asked for a bit-sliced GF(2) lane. At one worker the
counts do not ask for one: where Zeebra is at parity elimination is half the call, and where it
is 6–7× behind elimination is a third of it or less.

## 7. Design: the lanes characteristic two is missing

Design only. Nothing here is built.

### 7.1 What GF(256) needs: a table lane (the build the rule calls for)

This is #1848's candidate, and this note does not duplicate it. What #2259 adds is that the gap
is now measured against an engine with such a kernel, after `PMULL`.

**What it replaces.** In the signature engine a GF(16) or GF(256) batch runs in the field
workspace: each multiply-accumulate is one `BinaryFieldElement::mul`, a carry-less multiply and
a reduction, 1.2 ns here. `word_representation()` is `None` for binary fields, so
`dispatch::select` falls through to `Kernel::Field`.

**Layout.** One byte per coefficient. A pivot row is a `u8` slice over its span, dense from its
lead once its density passes the lane's threshold and `(column, u8)` pairs below it, as the prime
lanes do. The accumulator is a dense `u8` row over the batch's columns: 14,594 bytes at n = 13,
inside L1. A row operation `target ^= c · pivot` over a dense span uses two 16-entry tables for
`c`, low and high nibble, built once per multiplier from a 256 × 16 table of the field: on
aarch64 two `tbl` and two `eor` per 16 bytes, on x86-64 two `pshufb` and two `pxor` per 32.
Sparse spans use the scalar 256-entry row of `c`. There is no reduction and no bound to track:
the cell is the element.

**Where it plugs in.** A `Kernel::Bytes(ByteLane<F>)` beside `Kernel::Lane` in
`src/linalg/dispatch.rs`, chosen in `select` when the field reports a new
`WordRepresentation::Binary { degree, modulus, raw, element }` with degree at most 8 and
`LaneOptions` permits it; the kernel in `src/linalg/lane/`, sharing `LaneRow`'s dense-or-sparse
pivot storage and `LaneWorkspace`. The signature engine's site is the lane choice in
`src/grobner/sigf4/engine.rs` that sets `lane_batches`. The modulus is data, so `Gf16`, `Gf256`
and `Gf256Mq` share the kernel; `BinaryTower8` needs its own 256 × 16 table and nothing else.
#1792's byte lane for primes under 256 shares the storage and none of the arithmetic.

**Estimate from the counts.** At n = 13, 82.4 × 10⁹ products take 96.8 s of the 104 s call.
#1848 measured a scalar 256-entry table at 0.47–0.52 ns per product on this machine: 39–43 s of
elimination, a call near 47–50 s, 1.7× of msolve's 28.5 s. The nibble form does 16 products in
four instructions on dense spans; if half the products fall on dense spans at 0.1 ns and half
stay scalar, elimination is near 25 s and the call near 32 s, parity. The dense fraction is the
unknown, and it is a count, so the first step of a build is to count it: products on spans the
lane would store dense, per batch, on the four rows here. msolve's plain F4 spends 26.1 s of
linear algebra on the same row with a larger matrix, so parity is the plausible end, not a lead.

### 7.2 A bit lane for GF(2) in the signature engine (the rule does not call for it)

**What it would replace.** Not the packed kernel: that is conventional F4's
(`packed_residual.rs`), it is already one bit per coefficient, and it is what the dispatcher
uses today. The signature engine has no bit kernel. `Zp2` there runs on the small prime lane,
which stores a machine cell per coefficient and multiplies by a pivot value that is always one;
a binary field with unit coefficients gets no lane at all (§1).

**Layout.** A row is `u64` words over the batch's columns, column `j` at bit `j mod 64` of word
`j / 64`. A dense pivot stores words from the word of its lead to the word of its tail; a sparse
pivot stores sorted `u32` columns. A row operation is a word XOR over the pivot's span, or one
bit flip per sparse entry. The next lead is a `trailing_zeros` scan. There is no multiplier
array. Four Russians grouping of pivots, as in `linalg/gf2.rs`, is a second step: the signature
engine reduces targets one at a time against signature-admissible pivots, so the table's key is
not the contiguous pivot block `BitMatrix` assumes.

**Where it plugs in.** `Kernel::Bits` in `dispatch::select`, when the field has two elements, or
has characteristic two and the engine has already established that every coefficient is one
(`DispatchFeatures::unit_characteristic_two`), and `LaneOptions` gains `bits`. It has to carry
what the word lanes carry for the signature engine or switch it off: the banded sweep
(`lane/band.rs`), row reuse, and the worker team.

**Estimate from the counts.** At n = 13 the signature engine does 21.3 × 10⁹ products in 7.3 s
of an 11.1 s call. If every product sat on a dense span the lane would do 0.33 × 10⁹ word XORs,
under 0.2 s at the packed kernel's 0.26 ns per word, and the call would be near 4 s: 0.3× of
msolve where it is 0.86× now. The other 35% of the call, symbolic work and bookkeeping, bounds
the gain at 2.9×. That is a lead being extended, not a gap being closed, which is why §6 does
not send it to a build.

### 7.3 What the boolean rows need (not a kernel)

Two things, neither in `linalg`:

- **Pair handling.** 56–70% of conventional F4's call is outside the stage clocks on these rows.
  msolve's boolean mode drops the field equations and works on squarefree monomials; its plain
  GF(2) run with the field equations left in is as fast (3.64 s against 3.45 s at n = 22), so
  the mode is not what makes it fast. The first step is #1935's split of that clock on these two
  rows.
- **Routing.** §4: the signature engine on dense MQ, conventional F4 when the field equations
  are present. A rule keyed on the field equations, measured on the bench host, replaces
  #1674's for characteristic two.

## 8. What was not done

- No pinned read, no bench-host read, no x86-64 read. Every ratio is a development figure.
- GF(16) was not timed. It runs (§1) and the adapter poses it (§2).
- One seed per row. The boolean rows have a planted root, so their bases are small (21 and 23
  elements) and they are one shape of boolean system, not a survey.
- msolve's products were not counted. #2257's counting copy does that at prime fields and was
  not extended to the characteristic-two kernels.
- The instrument `rows.rs` stays under `research/2259-binary-fields/`; it adds no feature and
  no file under `examples/`.
