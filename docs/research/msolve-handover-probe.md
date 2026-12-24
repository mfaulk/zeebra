# msolve's pair-count hand-over probe, scored offline against `LeadFall`, a fixed degree and an oracle (#2258)

**Verdict:** rejected. On 24 rows the pending-signatures-against-F4-pairs rule takes 2.05× the better pure route on the geometric mean, 2.34× the per-row oracle, and more than 72× on its worst row; no floor or ratio fitted to these rows comes within 2× of the oracle. No `Boundary::PairProbe` arm is built.

**Status:** M45 workstream M, offline stage. Steps 1, 2 and 4 of #2258 are done here; step 3
(the engine arm) was conditional on the gate, which is missed.
**Measured at:** Zeebra `cd6609ccc35d41289e9164aaac854d78a62c0af7` (tag
`measured/2258-handover-probe`), `cargo build --release --locked --features research-sigf4
--example sig_f4_study` into an empty target directory with `RUSTC_WRAPPER=""
CARGO_INCREMENTAL=0` (thin LTO, 16 codegen units, rustc 1.99.1), binary SHA-256
`aba092b5…1cf1`. Bench host (Threadripper PRO 5995WX), 2026-12-24, one worker, one exclusive
`tools/benchlock.sh` hold with no compiler beside it, no CCD reserved; the rows with `m` set and
the 14- and 18-variable pencils ran on a second core beside the first pass. **Every time is a
one-worker development figure**: it compares arms within a row and nothing more. The counts
(pending signatures, leads, pairs, batches, elements) are deterministic.
**Data:** [`research/2258-handover-probe/`](../../research/2258-handover-probe/README.md); every
table in full, with each row's per-degree trace, is its
[`tables.md`](../../research/2258-handover-probe/tables.md).
**Related:** the rule is read in [`msolve-implementation.md`](msolve-implementation.md) §7.6 and
its product counts in [`msolve-012-work.md`](msolve-012-work.md) §5. Zeebra's own boundaries are
#1076's (`src/grobner/sigf4/carry.rs`); the Monte Carlo hand-over is
[`m36-handover.md`](m36-handover.md).

## 1. What was traced

`sig_f4_study --engine handover-trace` runs one row at 2^31 − 1 on one worker:

- the signature engine (`SigF4Options::default()`), conventional F4
  (`F4Options::conventional()`, serial) and the dispatcher, the first two twice (minimum used);
- a staged signature run, for the **pending signatures** after the last batch of each degree;
- at every finished signature degree with work left, a prefix stopped there
  (`sigf4::carry::prefix_seed`). Its seed is what `CarryMode::Continue` hands over: the elements
  at minimal leads, then the inputs. On the seed: the **probe**, which is `PairQueue`'s
  Gebauer–Möller update over the leading monomials alone, less coprime pairs, split into pairs
  above the finished degree and pairs at or below it; and a **conventional leg**, timed, with its
  batches.

A boundary's time is its prefix plus its leg. A rule picks a boundary or none, and is scored as
its time over min(signature, conventional F4). Of the 308 legs, 280 completed and each returned
the signature run's basis (SHA-256 of the sorted text); the other 28 are Noon-9's, where
conventional F4 does not finish in 60 s from the inputs or from any seed.

| Rule | Hands over at |
|---|---|
| Never | nowhere: the signature run to its end |
| `LeadFall` | the first finished degree whose minimal-lead count is below its running maximum (`Boundary::LeadFall`, replayed on the trace with a conventional leg) |
| Fixed degree *d* | the first finished degree ≥ *d*, one *d* for every row |
| Ratio rule | msolve's: from 30,000 pending signatures on, the first finished degree with pending ≥ pairs above it; every probe it runs is charged |
| Oracle | the cheapest boundary of the row, or none |

Rows: Cyclic-7/8, Noon-8/9, Katsura-10/11, Eco-11/12; dense planted MQ at 2n equations
(n = 10, 11, 12) and at (n, m) = (8, 9), (10, 11), (10, 12), (11, 12), (11, 13), (12, 14); seven
planted MinRank pencils (`tools/minrank_corpus.py`), six Kipnis–Shamir and one support-minors.
Katsura-12 and Eco-13 did not finish their 480 s and are not scored.

## 2. Result

Time over the better pure route, and where the rule hands over. `>` is a leg stopped at its
60 s wall, counted at the wall. *Probe* is the pair update at the degree with the most leads,
with that lead count.

| Row | Signature, s | F4, s | Never | `LeadFall` | Ratio rule | Oracle | Probe, ms (leads) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cyclic-7 | 0.042 | 0.180 | 1.00 | 1.78 (@12) | 1.00 (never) | 1.00 (never) | 3.4 (216) |
| Cyclic-8 | 1.299 | 4.245 | 1.00 | 0.77 (@13) | 3.44 (@11) | 0.77 (@13) | 19.3 (464) |
| Noon-8 | 0.118 | 0.855 | 1.00 | 1.00 (never) | 1.00 (never) | 1.00 (never) | 184.6 (1,346) |
| Noon-9 | 0.831 | >60 | 1.00 | 1.00 (never) | >72.60 (@11) | 1.00 (never) | 1,618.9 (3,691) |
| Katsura-10 | 0.041 | 0.744 | 1.00 | 1.00 (never) | 1.00 (never) | 1.00 (never) | 3.5 (282) |
| Katsura-11 | 0.190 | 6.617 | 1.00 | 1.00 (never) | 1.00 (never) | 1.00 (never) | 14.5 (548) |
| Eco-11 | 0.121 | 1.162 | 1.00 | 10.19 (@13) | 1.00 (never) | 1.00 (never) | 20.7 (400) |
| Eco-12 | 0.599 | 9.156 | 1.00 | 1.00 (never) | 12.86 (@6) | 1.00 (never) | 78.8 (755) |
| MQ 10, m = 20 | 0.006 | 0.022 | 1.00 | 0.86 (@4) | 1.00 (never) | 0.86 (@4) | 1.0 (105) |
| MQ 11, m = 22 | 0.013 | 0.050 | 1.00 | 0.67 (@4) | 1.00 (never) | 0.67 (@4) | 0.6 (120) |
| MQ 12, m = 24 | 0.036 | 0.122 | 1.00 | 0.47 (@4) | 1.00 (never) | 0.47 (@4) | 1.6 (136) |
| MQ 8, m = 9 | 0.005 | 0.046 | 1.00 | 3.31 (@7) | 1.00 (never) | 1.00 (never) | 1.1 (106) |
| MQ 10, m = 11 | 0.090 | 2.052 | 1.00 | 8.99 (@8) | 1.00 (never) | 1.00 (never) | 12.9 (316) |
| MQ 10, m = 12 | 0.054 | 0.525 | 1.00 | 1.79 (@6) | 1.00 (never) | 0.99 (@7) | 6.2 (232) |
| MQ 11, m = 12 | 0.465 | 12.818 | 1.00 | 22.60 (@8) | 1.00 (never) | 0.99 (@13) | 54.5 (551) |
| MQ 11, m = 13 | 0.234 | 3.049 | 1.00 | 0.93 (@7) | 1.00 (never) | 0.93 (@7) | 29.5 (433) |
| MQ 12, m = 14 | 1.060 | 22.919 | 1.00 | 5.52 (@7) | 5.56 (@7) | 0.98 (@8) | 94.6 (723) |
| MinRank KS m5-n5-k4-r2 | 0.003 | 0.001 | 4.76 | 0.80 (@3) | 4.76 (never) | 0.80 (@3) | 0.0 (30) |
| MinRank KS m5-n5-k4-r3 | 0.021 | 0.029 | 1.00 | 1.00 (never) | 1.00 (never) | 1.00 (never) | 0.8 (132) |
| MinRank KS m6-n6-k4-r3 | 0.045 | 0.005 | 8.21 | 0.92 (@4) | 8.21 (never) | 0.92 (@4) | 0.2 (59) |
| MinRank KS m6-n6-k5-r3 | 0.181 | 0.015 | 12.37 | 3.17 (@5) | 12.37 (never) | 1.00 (@3) | 0.3 (84) |
| MinRank KS m7-n7-k4-r2 | 0.004 | 0.002 | 1.86 | 0.60 (@3) | 1.86 (never) | 0.60 (@3) | 0.2 (70) |
| MinRank KS m7-n7-k6-r3 | 4.871 | 0.081 | 60.23 | 0.44 (@4) | 0.45 (@4) | 0.44 (@4) | 1.0 (112) |
| MinRank SM m5-n5-k4-r2 | 0.002 | 0.000 | 4.31 | 4.31 (never) | 4.31 (never) | 1.20 (@2) | 0.1 (63) |
| **Geometric mean** | | | 1.67 | 1.58 | 2.05 | 0.88 | |
| **Arithmetic mean** | | | 4.57 | 3.09 | 5.85 | 0.90 | |
| **Worst row** | | | 60.23 | 22.60 | >72.60 | 1.20 | |

Without the seven MinRank rows, where conventional F4 is the better pure route, the geometric
means over 17 rows are 1.00 (never), 1.81 (`LeadFall`), 1.78 (ratio rule) and 0.90 (oracle).

**The best fixed degree is 34**, at 1.69 (worst row 60.23): a degree only Cyclic-8 reaches, so
it is *never* on 23 of 24 rows. Of the degrees a row commonly reaches the best is 16,
at 2.76; degrees 2 to 8 score 4.97 to 6.89.

## 3. The gate

#2258's go rule: the probe within 10% of the oracle on the mean, and no row more than 10% worse
than under its current boundary.

| | Measured | Gate |
|---|---:|---:|
| Ratio rule ÷ oracle, geometric means | 2.34 | ≤ 1.10 |
| Ratio rule ÷ oracle, arithmetic means | 6.50 | ≤ 1.10 |
| Rows more than 1.10× the signature run, which is what ships | 4 of 24: Eco-12 (12.86×), Noon-9 (>72.60×), Cyclic-8 (3.44×), MQ 12 m = 14 (5.56×) | 0 |
| Rows more than 1.10× their `LeadFall` time | 10 of 24 | 0 |

**No-go.** The rule reaches its 30,000 floor on 5 rows and hands over on all 5; on 4 of them
that is the loss above, and the fifth is MinRank KS m7-n7-k6-r3 (0.45, the oracle's 0.44).

**No setting of the same rule passes.** With the floor in {0, 100, 1,000, 10,000, 30,000} and
the test pending ≥ *c* × pairs above for *c* in {¼, ½, 1, 2, 4, 8, 16, 64}, the best of the 40,
fitted to these rows, is floor 30,000 with *c* = 16: 1.82 on the geometric mean, worst row
12.9×, which is 2.08× the oracle. Without a floor the rule fires at the first or second degree of
every row (5.81, worst >72×).

This agrees with msolve's own comment that over odd characteristic the gate "hands over 8.5x
before the signature-based run would have finished" on Katsura, which is why it is live only
over GF(16) and GF(256) there.

## 4. Why the count does not separate

The pairs above the finished degree fall to zero on every row, usually near the degree where
pending signatures peak, so "pending ≥ pairs" is true from early on and stays true. What decides
whether handing over pays is the leg, and the count says nothing about it. Two rows, at the
first degree with no pair above:

| Row | Degree | Pending | Pairs above | Prefix, s | Leg, s | Signature rest, s | Boundary ÷ better |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cyclic-8 | 14 | 180,730 | 0 | 0.528 | 0.520 | 0.771 | 0.81 |
| Eco-12 | 10 | 59,498 | 0 | 0.397 | 6.488 | 0.202 | 11.49 |

A rule that hands over exactly there ("no pair above", charged its probes) scores 3.90 on the
geometric mean and >83× on Noon-9.

On Katsura, Eco, Noon and dense MQ with m ≤ n + 3 a conventional leg from any seed costs about
what conventional F4 costs from the inputs: Katsura-11's leg is 6.55 to 6.93 s at each of its 15
boundaries against 6.62 s from the inputs and 0.19 s for the whole signature run. The oracle's
answer on those rows is *never*, and so is the right rule.

The oracle hands over on 14 rows. On 9 of them the seed is already a Gröbner basis or within
two degrees of one: dense MQ at 2n equations and six MinRank pencils, complete at degree 2 to 5.
Four are tight MQ shapes at 0.93 to 0.99, a hand-over at or just before the degree where the
basis is complete. The last is Cyclic-8, whose leg takes 0.4 to 0.7 s from degree 13 on. `LeadFall` picks the oracle's degree on
9 of the 14, and it also fires on Cyclic-7 (1.78×), Eco-11 (10.19×) and five tight MQ shapes
(1.79× to 22.60×).

## 5. What the probe costs

Zeebra's pair update over leads is not msolve's 0.05 s for 2,900 elements: 79 ms at 755 leads
(Eco-12), 185 ms at 1,346 (Noon-8) and 1.62 s at 3,691 (Noon-9). Run only from the 30,000
floor, the probes alone are 0.41× of Eco-12's signature run and 3.24× of Noon-9's; run at every
finished degree they are 1.53× and 34×. On the other rows the floored probes cost at most 0.07×
of the signature run. A rule built on this update would need the bulk
update #1955 asks about before it could be afforded on Noon.

## 6. Pairs the prefix settled (step 4)

**The conventional leg skips nothing.** `conclude` in `sigf4/recorder.rs` passes the seed to F4
as fresh generators, and `carry.rs` says so: "every ordinary pair obligation is rebuilt by F4".
msolve passes a bitmap of the pairs still to do (`sg_keep_pairs`).

Counted from the leg's batches: the pairs it reduces at an lcm degree at or below the finished
signature degree, and the basis elements those batches add.

| Row, boundary | Leg's pairs at or below | Share of the leg's pairs | Elements they add |
|---|---:|---:|---:|
| Katsura-11 @6 | 1,117 | 0.25 | 0 |
| Katsura-11 @9 | 4,057 | 0.91 | 0 |
| Katsura-11 @11 | 4,461 | 1.00 | 0 |
| MQ 12, m = 14 @4 | 1,035 | 0.10 | 0 |
| MQ 12, m = 14 @5 | 4,451 | 0.41 | 428 |
| Eco-12 @6 | 2,906 | 0.41 | 388 |
| Eco-12 @10 | 6,787 | 1.00 | ≥ 135 |
| Cyclic-8 @13 | 2,693 | 0.87 | 473 |
| Cyclic-8 @14 | 2,891 | 1.00 | 342 |

- On Katsura they are settled: at every boundary of both rows those batches add no element,
  and from degree 10 or 11 they are the whole leg. Katsura-11's 6.8 s leg is repeated work.
- On Eco, Cyclic and the tight MQ shapes they are **not** all settled: the same batches add
  elements. The finished signature degree bounds a signature, not an lcm, so a pair whose
  elements' leads fell below their signatures can sit at a low lcm degree with its signature
  still pending. A skip by degree would be unsound there; a sound one needs each pair's
  signature status, which is what msolve's bitmap carries.
- A skip would not rescue the hand-over either. §7 of
  [`tables.md`](../../research/2258-handover-probe/tables.md) lists the first degree at which a
  seed is already a Gröbner basis (its leg adds nothing). The share of the signature run after
  that degree, which is the most a free leg could save, is 0.00 to 0.11 on Cyclic, Noon,
  Katsura, Eco and the tight MQ shapes. It is 0.18 to 0.54 on dense MQ at 2n equations (runs of
  6 to 36 ms) and 0.45 to 0.99 on the MinRank pencils.

## 7. Found on the way

- **The carry route's leg is not always conventional F4** (#2308). `conventional_options` starts
  from `F4Options::default()`, whose graded engine is `Adaptive`, so the leg passes the
  dispatcher, which would send 122 of the 308 seeds back to the signature engine. `LeadFall` as
  built (last column of `tables.md` §2) scores 1.53 on the geometric mean against 1.58 with a
  conventional leg, and differs most on MQ 8, m = 9 (1.58× against 3.31×).
- **Kipnis–Shamir MinRank** is #1850's row family: the dispatcher sends all seven pencils to the
  signature engine, which is 1.9× to 60× slower than conventional F4 on six of them. On the five
  Kipnis–Shamir ones a signature prefix to degree 3 or 4 and a leg takes 0.44 to 1.00 of
  conventional F4, because the basis is complete or nearly so there and the signature run goes
  on to degree 5 to 14 confirming it (KS m7-n7-k6-r3: complete at 0.036 s, finished at 4.87 s).
  Recorded on #1850.
- **Cyclic-8** goes to conventional F4 (`Shipping(DegreeSpread)`, 4.24 s) where the signature
  engine takes 1.30 s and a hand-over at degree 13 takes 1.00 s. The dispatch is #1249's.

## 8. The instrument, and what is not answered

- `sig_f4_study --engine handover-trace` and `sigf4::carry::prefix_seed` stay, under the
  existing `research-sigf4` feature: no feature was added, no engine path changed, and #2308's
  fix and #1850's question can both be checked with them.
- **Scale.** The largest signature run here is 4.9 s and the largest scored conventional run
  23 s. msolve's evidence is on rows where its hand-over tests fire after seconds of work; a row
  that runs for minutes may behave differently. Katsura-12 and Eco-13 would be the next rungs.
- **Workers.** One worker throughout. Conventional F4's elimination parallelises better than
  the signature engine's symbolic stage, so the oracle may hand over earlier at 16 or 32.
- **Pinned times.** None: every time is a development figure, and the verdict rests on ratios
  of 2× and more and on counts.
- **Other characteristics.** msolve keeps the gate on over GF(16) and GF(256) only. Zeebra's
  signature engine was not traced over a small-characteristic extension field.
