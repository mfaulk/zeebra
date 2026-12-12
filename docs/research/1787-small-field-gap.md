# The small-field gap to grobx: work, throughput or scaling (#1787)

**Verdict:** reference — the gap is not work. At one worker it is elimination throughput: the default path leaves GF(31) and GF(32003) out of every lane, and forcing the small lane (`--lane16`) takes the bench-host ratios to grobx from 7.0 to 1.5 on planted MQ-20 at GF(31) and from 6.0 to 1.3 on MinRank q = 8. With the lane on, planted MQ becomes a scaling row at 8–32 workers (a serial remainder, #1898), and MinRank leads grobx at 32 workers.

**Status:** both stages done. The laptop stage (2026-12-10, §1–§7) answers items 1–3 of the issue
in full and items 4–5 as development figures. The bench-host stage (2026-12-12, §8) gives item 5
and the deciding ratios, pinned and paired, and where it differs from §4–§6 it holds.

**Measured at:** §8 at Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025` (`main`, 0.8.0) on the
bench host (AMD Threadripper PRO 5995WX, `--release`, pinned in a CCD reservation). §1–§7 at
Zeebra `610eb940653049ab18733665eb39364f039de07e` (`main`), grobx 0.202.1
`0ac297af`. Apple M4 Pro laptop (10 performance cores, 48 GiB, macOS arm64), rustc 1.99.1 release
builds, unpinned, with other agents compiling on the machine. Every time in §1–§7 is a
**development figure**. Every count is machine-independent. Records, recipe and generated tables:
[`research/1787-small-field-gap/`](../../research/1787-small-field-gap/README.md),
[`tables.md`](../../research/1787-small-field-gap/tables.md).

## Summary

| Question | Answer |
|---|---|
| **Is it work?** | **No.** On all five rows Zeebra's batch products are 0.989–1.002 of grobx's subtraction charges. The degrees, targets, zero rows and final interreduction rows match (§1) |
| **Which kernel ran?** | **None, at GF(31) and GF(32003).** `small_prime_lane` is off at every preset, so 0% of the forward products take a lane and each product is a Montgomery multiply in the field. At 2³¹ − 1 the 31-bit lane takes 100%. With `--lane16`, 100% at both small fields, basis and counters unchanged (§2) |
| **What does grobx use?** | At p < 2⁸ it uses `Gf8`, which has `u8` coefficients, `u32` accumulators, a fold in place of a reduction, and four-row bands. At p < 2³¹ it uses `Gf31`, which has `u32` coefficients, `i64` accumulators, and no reduction until the row is read out below 2¹⁶. GF(31) and GF(32003) take different paths. The only explicit SIMD is SSE2, and aarch64 runs scalar loops (§3) |
| **Throughput, one worker** | Elimination products per second, in G/s. Zeebra's default 1.2–1.6, Zeebra with `--lane16` 5.3–7.8. grobx at GF(31) 10.1–10.2, grobx at GF(32003) 4.7–5.0 (§4) |
| **Scaling?** | **No.** From 1 to 8 workers, Zeebra with the lane speeds up 4.2× on MQ-20 at GF(31) and 6.3× on MinRank q = 8, against grobx's 4.8× and 5.8×. #1784's fix is in place: MinRank's team is 8 at 8 workers and 10 at 10 (§5) |
| **Planted MQ at GF(31)** | **Throughput, twice over.** The lane being off costs 3.3×. With the lane on, a 1.8× kernel gap to grobx's byte path remains, and it is 95% of what is left at one worker |
| **MinRank at GF(32003)** | **Throughput, once.** The lane being off costs 3.1×. With the lane, the row is 1.02× grobx at one worker and 0.92–0.95× at 8–10 workers. What remains is final interreduction, which runs in the field at these primes (#1840) |

## 1. Work, counted

Each engine's one-worker run on the same input, with the reduced-basis digests equal. Zeebra's
figures come from the forced signature route with the split log (`m34_matrix --engine sig
--stages`, census features). grobx's come from its round report. grobx's `subtracted` charges the
whole pivot row per application, leading entry included (`sweep.rs:166–178` at `0ac297af`), so it
runs about one product per application above a product count. No grobx counter is exactly a
product count.

| Row | Zeebra targets / zeros | grobx given / zeros | Zeebra batch products | grobx subtraction charges | Ratio |
|---|--:|--:|--:|--:|--:|
| planted MQ-18, GF(31) | 12,204 / 9,611 | 12,239 / 9,682 | 36.71 G | 37.12 G | 0.989 |
| planted MQ-20, GF(31) | 29,618 / 24,443 | 29,712 / 24,577 | 308.09 G | 307.62 G | 1.002 |
| planted MQ-20, 2³¹ − 1 (control) | 29,618 / 24,443 | 29,846 / 24,711 | 328.96 G | 331.24 G | 0.993 |
| MinRank d=3 q=7, GF(32003) | 1,791 / 579 | 1,796 / 605 | 9.95 G | 10.06 G | 0.989 |
| MinRank d=3 q=8, GF(32003) | 5,605 / 1,720 | 5,616 / 1,759 | 338.33 G | 339.14 G | 0.998 |

- **Per degree the matrices agree.** The tables give targets, reducers, widest batch, density
  and zero rows by degree. On the heavy degrees, targets, zero rows and products agree within 1%
  (MQ-20 degrees 5–6). From degree 12 on, MinRank's targets, zero rows and widest batch are
  identical.
- **Final interreduction is the same matrix.** MinRank q = 8 has 3,885 rows in both engines, with
  15.623 G Zeebra products against 15.624 G grobx charges. On planted MQ the reduced basis is linear
  (18 or 20 rows), so this stage is empty.
- **The field does not change the work.** MQ-20 at GF(31) and at 2³¹ − 1 select the same targets
  and the same zero rows. They differ by 7% in products, because the coefficient patterns differ.
- **Both engines do work the answer does not need.** On planted MQ-20 the last degree (6) is
  20,900 targets that all reduce to zero, 56% of the run's products, in both engines. This is
  #946's coprime-leads case (`sigf4-early-stop-census.md` §5, 56.3% at 20×40). #1538 has since
  built an opt-in stop for it.

## 2. Which kernel ran

`F4Lanes::small_prime_lane` and `SigF4Options::small_prime_lane` are off at every preset. #1123
froze the per-batch rule and kept the lane off after its held-out read failed on Noon-8
(`research/1123-m35-lane-dispatch/`). The signature engine's 31-bit lane is on by default, but
it only takes primes from 46,337 up (`PrimeFieldElement32::prime31_lane`). So at GF(31) and
GF(32003) the batches reduce in the field workspace, with one Montgomery product per
multiply-accumulate.

| Row | Lane share of forward products, default | With `--lane16` |
|---|--:|--:|
| planted MQ-18, MQ-20 at GF(31) | 0% | 100% (all batches with a reducer) |
| MinRank q = 7, q = 8 at GF(32003) | 0% | 100% |
| planted MQ-20 at 2³¹ − 1 | 100% (the 31-bit lane) | 100% |

With `--lane16` the basis digest and all five work counters are unchanged on every row (checked by
`run.py --lane-check`). The only batches outside the lane are the first, which have no reducer
and hold under 0.1% of the products. In the lane, 40–78% of planted MQ's reducer nonzeros are in
rows stored sparse at degrees 3–5 and 0–14% at its last degree. MinRank's are mostly dense-stored
(0–12%). Matrix density over the widest batch of a degree is 7–20% on MQ and 31–61% on MinRank.
Span density, as #1033 measured it, was not read here.

## 3. grobx's representation at small primes

Read from grobx's source at `0ac297af`. Paths are in grobx's tree.

- **The field type follows p** (`src/text.rs:308–311`): `Gf8` below 2⁸, `Gf31` below 2³¹,
  `Gf64` above. The report names it: `field=gf8` at GF(31), `field=gf31` at GF(32003) and 2³¹ − 1.
- **`Gf8`** (`src/field.rs:866–1000`): `u8` coefficients and `u32` accumulators. A product is
  added as `(p − c)·v`. When the sum reaches the largest multiple of p at or below 2³⁰, a
  branchless fold subtracts that multiple. The true `% p` happens once, when the row is read out.
  It has its own band kernel. On x86-64 that kernel is SSE2 `pmullw`.
- **`Gf31`** (`field.rs:503–677`): `u32` coefficients and `i64` accumulators. Below 2¹⁶ it
  subtracts with no reduction at all until read-out, assuming fewer than 2³¹ subtractions. At
  2¹⁶ and above, each entry stays in [0, p²) by a conditional add.
- **Bands:** four rows are swept against one read of each pivot row, for the fields that band
  (`Gf31`, `Gf8`, `Gf2`) and rows averaging at least 64 entries (`matrix.rs:2212–2267`). With
  `exact_reduction`, the plain run reduces each row alone, sparse into a dense accumulator
  (`matrix.rs:4330`). The round report says `bands=yes` on every round of these rows. Those are
  signature rounds.
- **SIMD:** SSE2 intrinsics on x86-64 only. There is no NEON code, so on this laptop grobx's
  kernels are scalar or auto-vectorized loops.

Zeebra's small lane is the same idea at one width up: `u16` pivot values in `u32` cells for every
prime up to 46,337 (`src/linalg/lane.rs`). It has no byte form and does not band. The band
(#1607) is the 31-bit lane's.

## 4. Throughput and stage shares

Elimination clocks come from `m34_matrix --engine adaptive --stages` (the signature route's stage
clocks, #1680) and grobx's round report, one repetition each, under the same load as the timings.
Products per second divide §1's products (Zeebra) or charges (grobx) by the elimination clock.
Read the throughput column as a ratio between columns, not as a pinned figure.

**One worker:**

| Row | Arm | Call (s) | Symbolic | Elimination | Interreduction | Other | Elimination G/s |
|---|---|--:|--:|--:|--:|--:|--:|
| MQ-20, GF(31) | Zeebra | 205.5 | 0.9 | 199.9 | 0 | 4.7 | 1.54 |
| | Zeebra `--lane16` | 60.9 | 0.9 | 55.4 | 0 | 4.7 | 5.56 |
| | grobx | 33.3 | 0.3 | 30.5 | 0 | 2.5 | 10.08 |
| MQ-18, GF(31) | Zeebra / lane / grobx | 24.7 / 7.4 / 4.0 | | 24.2 / 6.9 / 3.6 | | | 1.52 / 5.29 / 10.20 |
| MQ-20, 2³¹ − 1 | Zeebra | 114.5 | 0.8 | 108.9 | 0 | 4.8 | 3.02 |
| | grobx | 77.4 | 0.3 | 74.7 | 0 | 2.4 | 4.44 |
| MinRank q = 8, GF(32003) | Zeebra | 310.1 | 5.7 | 275.0 | 29.1 | 0.4 | 1.23 |
| | Zeebra `--lane16` | 94.9 | 6.4 | 51.0 | 37.1 | 0.3 | 6.63 |
| | grobx | 78.5 | 1.7 | 72.2 | 3.5 | 1.1 | 4.70 |
| MinRank q = 7, GF(32003) | Zeebra / lane / grobx | 7.4 / 2.6 / 2.3 | 0.3 / 0.3 / 0.1 | 6.1 / 1.3 / 2.0 | 0.9 / 0.9 / 0.1 | | 1.63 / 7.77 / 5.03 |

- **The default field path runs at 1.2–1.6 G products/s** at both small primes. That is half of
  Zeebra's own 31-bit lane at 2³¹ − 1 (3.0 G/s), and a sixth of grobx's byte path.
- **With the lane, Zeebra's elimination beats grobx's at GF(32003)** (6.6–7.8 against 4.7–5.0 G/s,
  `u32` cells against `i64`). **At GF(31) it trails by 1.8×** (5.3–5.6 against 10.1–10.2), where
  grobx works on bytes.
- **"Other"** is bookkeeping on planted MQ (the census puts 4.8 s there). It is serial: 4.7 s at
  1 and at 8 workers, 37% of the lane call at 8. grobx's corresponding `update` stage is 2.2 s.
- **MinRank's final interreduction runs in the field** at 0.4–0.5 G products/s. It holds 29–37 s
  against grobx's 3.5 s, because `interreduction_lane` (#1571) is 31-bit only.
- The MinRank lane row reads 94.9 s here against the 78.3 s timing in §5. The machine was loaded
  during the stage pass, so the shares are the reading, not the call.

**Eight workers (Zeebra; elimination G/s summed over the team):** MQ-20 at GF(31): 9.0 default,
39.8 lane. MinRank q = 8: 12.1 default, 40.3 lane. MQ-20 at 2³¹ − 1: 20.0. grobx's 8-worker stage
pass ran during a burst of other agents' builds (load average 22): its calls read 1.5–12× its
timing medians, so its 8-worker stages are kept in the records and not used.

## 5. Development timings

Median library call, `m34_matrix --engine adaptive --memory-ceiling 24G` (the scored command
line), the same with `--lane16`, and grobx `exact_reduction`. Arms are rotated, one repetition at
one worker and three at 8 and 10. Every attempt returned the census digest. Ratios are Zeebra's
time over grobx's.

| Row | Workers | Zeebra | `--lane16` | grobx | Zeebra ÷ grobx | `--lane16` ÷ grobx |
|---|--:|--:|--:|--:|--:|--:|
| MQ-18, GF(31) | 1 | 23.3 | 7.0 | 3.9 | 5.94 | 1.77 |
| | 8 | 3.52 | 1.31 | 0.84 | 4.20 | 1.57 |
| | 10 | 2.96 | 1.09 | 0.82 | 3.60 | 1.32 |
| MQ-20, GF(31) | 1 | 198.6 | 59.8 | 33.5 | 5.92 | 1.78 |
| | 8 | 34.5 | 14.2 | 7.0 | 4.96 | 2.03 |
| | 10 | 28.2 | 11.0 | 5.6 | 5.08 | 1.98 |
| MQ-20, 2³¹ − 1 | 1 | 99.7 | 100.5 | 76.9 | 1.30 | 1.31 |
| | 8 | 18.4 | 18.7 | 14.1 | 1.31 | 1.32 |
| | 10 | 16.5 | 16.6 | 11.2 | 1.47 | 1.48 |
| MinRank q = 7 | 1 | 7.07 | 2.44 | 2.28 | 3.10 | 1.07 |
| | 8 | 1.06 | 0.59 | 0.64 | 1.65 | 0.93 |
| | 10 | 0.87 | 0.56 | 0.65 | 1.34 | 0.87 |
| MinRank q = 8 | 1 | 243.0 | 78.3 | 77.1 | 3.15 | 1.02 |
| | 8 | 35.4 | 12.5 | 13.2 | 2.69 | 0.95 |
| | 10 | 28.9 | 11.1 | 12.1 | 2.39 | 0.92 |

- **The laptop reproduces the bench host's standing.** The one-worker ratios are 5.9 on planted
  MQ-20 at GF(31) (M41: 7.20) and 1.30 at 2³¹ − 1 (M41: 1.32). On MinRank they are 3.15, against
  M41's 5.98 on the bench host's longer one-worker read.
- **#1784 holds.** MinRank's reply reports a team of 10 at 10 workers, and the default call keeps
  falling past 8 (35.4 → 28.9 s). The row's fastest-count ratio on the laptop is 2.39, down from
  M41's 4.19. The 1.26 that M41 expected from the forced route would need the bench host's
  32 workers.
- **The lane changes nothing at 2³¹ − 1** (0.99), as it should: that field is already in the
  31-bit lane.

## 6. Mechanisms, ranked by measured ceiling

A ceiling is what the row would gain if the mechanism's whole target vanished at no cost. These
are laptop development figures at one worker unless stated, and none is a predicted speedup.

| # | Mechanism | Ceiling | What exists | Issue |
|--:|---|---|---|---|
| 1 | **The small lane is off at defaults** | Measured, not a ceiling. MQ-20 at GF(31): 198.6 → 59.8 s (5.92 → 1.78 of grobx). MinRank q = 8: 243.0 → 78.3 s (3.15 → 1.02). At 8–10 workers, 2.4–2.8× on both. This is 84% of the MQ-20 gap and 99% of MinRank's at one worker | `--lane16`, exact. Off since #1123's held-out read failed on Noon-8 (1.08×). Not changed here: M42 holds defaults until package A's baseline is frozen | the default-engine inventory's item 2 (`default-engine-inventory.md` §4) |
| 2 | **Planted MQ's zero tail** (both engines) | 56% of MQ-20's products are in degree 6, all zero. On top of the lane, the elimination would go 55.4 → about 24 s and the call to about 30 s, 0.9 of grobx | `SignatureTuning::coprime_stop`, off by default. It landed after the measured commit (#1831), so it was not read here | #1538 |
| 3 | **Byte-wide coefficients at p < 2⁸** | Elimination at 5.56 against grobx's 10.08 G/s on MQ-20 at GF(31). At parity: 55.4 → 30.5 s, and the call 60.9 → about 36 s, 1.08 of grobx. This is 95% of the gap left at GF(31) once the lane is on. **It does not apply at GF(32003)**, where the lane already beats grobx | The small lane (`u16`/`u32`), no byte form, no band | #1792, #1196 |
| 4 | **Final interreduction at small primes** | MinRank q = 8: 29–37 s against grobx's 3.5 s, 0.4–0.5 G/s in the field. At grobx's: the lane call 78 → about 45–50 s, 0.6 of grobx | `interreduction_lane` is 31-bit only | #1840 (new) |
| 5 | **Serial bookkeeping on planted MQ** | 4.7 s against grobx's 2.2–2.5 s at every count. At 8 workers it is 37% of the lane call (12.6 s), and grobx's equivalent would cut that call to about 10.3 s | Package B (#1734) rejected bookkeeping on its rows. This row was not among them | #1898, from §8 |
| 6 | **Symbolic preprocessing on MinRank** | 5.7–6.4 s against 1.7 s at one worker, about 1.1 s at 8 | — | none filed |

**For the issue's named items:**

- **#1792 (byte-wide lane): has evidence at GF(31), and only there.** After mechanism 1, its
  target is 95% of what remains at one worker on MQ-20. Its go rule ("elimination throughput,
  not work, at a stated share of the GF(31) gap") is met by these development figures. The
  pinned share is the bench host's. It
  cannot help GF(32003). The matrix-level ratio on x86-64-v3 is the bench host's.
- **#1196 (bands and SIMD in the small lane): the same 1.8×.** grobx bands at both fields, and
  its byte path has the only GF(31)-specific kernel. This read cannot separate band from width;
  #1792 and #1196 share their captures for that reason.
- **#1193 (blocked dense elimination): no evidence here.** Planted MQ's reducer blocks are
  largely sparse-stored, and its matrices are at most 20% dense. MinRank's elimination already beats grobx's in
  the lane.
- **#1030 (M4GB/M5GB): no evidence from this read.** The gap is not work. The one work term that
  is large, planted MQ's zero tail, is paid by grobx too and is #1538's.

## 7. What the laptop could not settle (bench host)

The first two items are answered in §8. The last two are still open.

- **Item 5 as the issue asks it:** products per second, pinned, `--release` both sides, paired,
  at 1, 8 and 32 workers. The ratios above are unpaired single or triple reads on a shared laptop.
- **Whether mechanism 1's gain holds at 32 and 64 workers**, where M41's MinRank row needs
  them, and whether grobx's SSE2 band kernel widens #1792's 1.8× on x86-64.
- **Planted MQ-22 at GF(31)** (M41's held rung) and **MinRank q = 9** are left out: both take
  minutes at one worker only with the lane.
- **Captures of the dominant batches for kernel work** were not written. MQ-20's degree-5 and
  degree-6 batches (131 G and 174 G products) are the targets. #1033's captures of the same
  family exist.

## 8. Bench-host read (2026-12-12)

Item 5 and the deciding ratios, at `6f22e1e7` on the Threadripper PRO 5995WX: `--release` on both
sides, pinned on reserved cores under `tools/bench-reserve.sh run`, arms rotated, five repetitions
a cell. A ratio is taken inside each repetition, and the table gives the median with the range.
All 225 attempts returned the census digest of their row. Other sessions were using the rest of
the machine, so the 32-worker cells, which span four CCDs, are the noisy ones. Records and full
tables: [`research/1787-small-field-gap/bench-host/`](../../research/1787-small-field-gap/bench-host/README.md).

**Zeebra's call over grobx's:**

| Row | Workers | Zeebra (s) | `--lane16` (s) | grobx (s) | Zeebra ÷ grobx | `--lane16` ÷ grobx |
|---|--:|--:|--:|--:|--:|--:|
| MQ-18, GF(31) | 1 | 44.7 | 8.25 | 6.41 | 6.88 (6.48–7.00) | 1.29 (1.23–1.31) |
| | 8 | 6.41 | 1.73 | 1.19 | 5.41 (5.34–5.43) | 1.43 (1.36–1.45) |
| | 32 | 2.08 | 0.93 | 1.19 | 1.69 (1.34–2.56) | 0.78 (0.57–1.15) |
| MQ-20, GF(31) | 1 | 385.3 | 83.6 | 55.1 | 6.96 (6.62–7.14) | 1.54 (1.45–1.56) |
| | 8 | 57.5 | 19.8 | 9.01 | 6.41 (6.38–6.56) | 2.19 (2.02–2.40) |
| | 32 | 19.4 | 10.2 | 5.41 | 3.88 (2.70–4.52) | 1.96 (1.44–2.30) |
| MQ-20, 2³¹ − 1 | 1 | 123.5 | 123.1 | 94.4 | 1.31 (1.27–1.33) | 1.29 (1.27–1.32) |
| | 8 | 28.3 | 28.3 | 15.4 | 1.84 (1.67–2.08) | 1.85 (1.71–2.11) |
| | 32 | 12.6 | 12.6 | 7.77 | 1.62 (1.48–1.92) | 1.63 (1.50–1.95) |
| MinRank q = 7 | 1 | 13.6 | 3.10 | 2.47 | 5.56 (5.46–6.05) | 1.26 (1.24–1.34) |
| | 8 | 2.08 | 0.80 | 0.74 | 2.79 (2.72–2.81) | 1.08 (1.05–1.10) |
| | 32 | 0.84 | 0.68 | 1.44 | 0.58 (0.39–0.65) | 0.48 (0.32–0.52) |
| MinRank q = 8 | 1 | 453.1 | 95.3 | 76.0 | 5.97 (5.91–6.20) | 1.27 (1.18–1.28) |
| | 8 | 63.5 | 21.1 | 14.9 | 4.21 (4.05–4.31) | 1.36 (1.24–1.50) |
| | 32 | 18.6 | 9.77 | 15.4 | 1.21 (1.19–1.35) | 0.63 (0.63–0.70) |

**Elimination throughput** (G per second: Zeebra's coefficient products, grobx's subtraction
charges, each over its own elimination clock; one repetition with `--stages`):

| Row | Workers | Zeebra | `--lane16` | grobx | `--lane16` share of call | grobx share |
|---|--:|--:|--:|--:|--:|--:|
| MQ-20, GF(31) | 1 | 0.83 | 4.03 | 6.24 | 89% | 93% |
| | 8 | 6.14 | 27.5 | 42.3 | 64% | 84% |
| | 32 | 23.4 | 74.7 | 96.2 | 41% | 71% |
| MQ-20, 2³¹ − 1 | 1 | 2.81 | 2.85 | 3.69 | 94% | 96% |
| | 8 | 17.6 | 17.6 | 24.6 | 76% | 91% |
| | 32 | 42.1 | 49.2 | 63.6 | 52% | 74% |
| MinRank q = 8 | 1 | 0.82 | 5.93 | 5.34 | 61% | 88% |
| | 8 | 6.01 | 27.1 | 28.8 | 66% | 80% |
| | 32 | 22.2 | 42.2 | 38.9 | 70% | 62% |

What the bench host changes in the laptop's reading:

- **The standing reproduces.** Default Zeebra is 6.9–7.0 behind on planted MQ at GF(31) and
  5.6–6.0 on MinRank at one worker (M41: 7.20 and 5.98), and 1.31 at 2³¹ − 1 (M41: 1.32).
- **The field path is slower here than on the laptop:** 0.83 G products per second against
  1.2–1.6. The lane's gain is therefore larger, 4.4–5.3× at one worker against the laptop's 3.1–3.3×.
- **Planted MQ at GF(31): still throughput at one worker, but the kernel gap is 1.5×, not 1.8×.**
  With the lane, elimination runs at 4.03 against grobx's 6.24 G/s on MQ-20 (1.55×; 1.35× on
  MQ-18). grobx's SSE2 band path does not widen the gap on x86-64; it is narrower than on
  aarch64. Elimination is 27.1 s of the 33.3 s that separate the two calls (81%), so that is
  #1792's pinned share at one worker.
- **Planted MQ at GF(31) becomes a scaling row as workers are added.** With the lane, the call
  speeds up 4.2× at 8 workers and 8.2× at 32, against grobx's 6.1× and 10.2×. The cause is the
  serial remainder (mechanism 5): everything outside symbolic preprocessing, elimination and
  interreduction is 8.1 s at one worker and 5.7 s at 32, where it is 57% of the 10.1 s call.
  grobx's equivalent is 1.1 s. At 32 workers that remainder is 4.7 s of the 5.6 s gap, and the
  elimination kernel is 0.9 s of it. A byte-wide lane alone would leave this row about 2×
  behind at 32 workers.
- **MinRank at GF(32003) with the lane is not at parity on x86-64 at one worker (1.27), and the
  elimination kernel is not why.** The lane eliminates faster than grobx (5.93 against
  5.34 G/s). The gap is the final interreduction, 26.9 s against 3.3 s, and symbolic
  preprocessing, 9.9 s against 3.5 s. This read did not turn on `--interreduction-lane`, which
  landed in #1840 behind an off switch; its laptop read took the same stage from 27.9 to 2.0 s.
  Its bench-host verdict is still open.
- **At 32 workers Zeebra with the lane leads on MinRank** (0.63 at q = 8, 0.48 at q = 7), and
  default Zeebra is at 1.21. grobx does not speed up past 8 workers on these rows (14.9 s at 8,
  15.4 s at 32), while Zeebra goes from 21.1 to 9.8 s. M41's fastest-count figure of 4.19 on
  this row is now 1.21 at defaults.
- **The control at 2³¹ − 1 has a scaling gap of its own:** 1.31 at one worker, 1.84 at 8 and
  1.62 at 32. Zeebra speeds up 4.4× at 8 workers against grobx's 6.2×, with elimination falling
  from 94% of the call to 76%. This is not specific to small fields.

**Verdict for each row on the bench host:**

| Row | One worker | 8–32 workers |
|---|---|---|
| Planted MQ, GF(31), defaults | throughput: the lane is off (4.6–5.3×) | the same |
| Planted MQ, GF(31), lane on | throughput: a 1.35–1.55× kernel gap, 81% of what is left | scaling: the serial remainder, 83% of what is left at 32 |
| MinRank, GF(32003), defaults | throughput: the lane is off (4.4–4.8×) | the same, shrinking to 1.2 at 32 |
| MinRank, GF(32003), lane on | neither kernel nor scaling: final interreduction and symbolic preprocessing | ahead of grobx at 32 |

**For the issue's named items, on pinned figures:**

- **#1792 (byte-wide lane): the go rule is met at GF(31) at one worker.** Elimination throughput,
  not work, is 81% of the MQ-20 gap once the lane is on, and the kernel ratio to close is 1.55×.
  The rule is not met at 32 workers, where the kernel is 16% of the gap. It does not apply at
  GF(32003).
- **#1196 (bands and SIMD in the small lane):** the same 1.35–1.55× at GF(31), and nothing at
  GF(32003), where the lane's kernel is already ahead.
- **#1193 and #1030:** no evidence, as on the laptop.
- **Not on the issue's list, and larger than either at 8 workers and up:** the serial remainder
  on planted MQ (mechanism 5, filed as #1898) and the lane being off at defaults (mechanism 1).

## Reproduce

See [`research/1787-small-field-gap/README.md`](../../research/1787-small-field-gap/README.md).
