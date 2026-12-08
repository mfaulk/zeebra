# A run test that crosses reducer signatures: counted, and rejected (#1319)

**Verdict:** rejected. Cross-reducer run counting failed the prototype gate.

**Status:** M36 package C, the count. The #1296 rule is not met, so the signature Monte Carlo
prototype (#1323) is not built.
**Measured at:** `695f82a1` (tag `measured/1319-cross-reducer`). Deterministic counts only, no
timing or memory figure; thin-LTO release build, one worker.
**Records:** [`research/1319-cross-reducer/`](../../research/1319-cross-reducer/README.md).
**Follows:** [`run-test-census.md`](run-test-census.md) (#1296) §4 and §6, which define the
instrument, the rows and the rule.

## 1. Findings

1. **The rule is met on Katsura only, as before.** The rule asks for half of the zero-row
   products on two families. The cross-reducer test skips 62–68% on Katsura-11/12 (46–59% net of
   its own products), 9–19% on Chandrasekhar-H 11–13, 26% on MQ11 and nothing on Eco.
2. **On Eco no cross-reducer test passes.** 242 to 517 tests a row, none passing. The in-run
   test of #1296 skipped 1–6% there; the longer group loses even that.
3. **MQ11 is the one family it helps**, from 9–13% skipped to 26% (13–16% net), still half the
   rule. On Chandrasekhar-H at the 64-bit prime it skips less than the in-run test
   (9–19% against 20–25%).
4. **No divergence occurred.** A passing cross-reducer test ruled 81 to 936 rows a row of the
   table. The exact engine found every one of them zero: none became an element and none was
   singular. The question of whether a divergence is safe (#1319 item 3) is therefore not reached,
   and not answered.

| Row (31-bit / 64-bit prime) | In-run skipped | Cross skipped | Cross net | Cross tests passed |
|---|---:|---:|---:|---:|
| Eco-12 | 0.8% / 4.4% | 0.0% / 0.0% | −0.6% / −0.6% | 0 of 242 / 0 of 253 |
| Eco-13 | 1.3% / 5.6% | 0.0% / 0.0% | −0.3% / −0.3% | 0 of 504 / 0 of 517 |
| Katsura-11 | 57.5% / 60.8% | 62.3% / 65.6% | 45.9% / 55.2% | 9 of 27 / 12 of 30 |
| Katsura-12 | 65.2% / 66.5% | 66.2% / 67.5% | 50.9% / 58.7% | 16 of 50 / 18 of 52 |
| Chandrasekhar-H 11 | 7.7% / 19.8% | 9.2% / 9.2% | −0.7% / 1.4% | 17 of 686 / 17 of 694 |
| Chandrasekhar-H 12 | 13.1% / 22.4% | 14.0% / 14.0% | 3.7% / 6.6% | 47 of 1,406 / 47 of 1,415 |
| Chandrasekhar-H 13 | 17.6% / 24.9% | 18.8% / 18.8% | 7.8% / 11.6% | 117 of 2,854 / 117 of 2,864 |
| MQ11 (`mq-random-11-s11`) | 9.0% / 13.0% | 25.8% / 26.1% | 12.8% / 16.3% | 16 of 178 / 17 of 180 |

Shares are of each row's zero-row products. The in-run columns reproduce #1296's.

## 2. What was counted

`SigF4Options::run_test` (feature `research-run-test`) now keeps a second census,
`SigF4Statistics::run_test_cross`, beside #1296's. It differs in one thing: a batch's targets, in
signature order, are **one run**. The trigger and the group sizes are unchanged (grobx's
`test_groups`: a test after two zero targets in a row, over the rest of the run; after a failure,
blocks of 8 doubling to 64 while they pass). A test's combinations are reduced against the pivots
the engine would offer the group's **first** target at that moment: the reducer rows admissible for
that signature, and the final rows of earlier targets. No speculative test is made.

- **Skipped** counts ruled rows the engine found zero. A ruled row the engine made an element of,
  or found singular, is a divergence and is counted apart (`ruled_elements`, `ruled_singular`).
- **Test cost** is as in #1296: every entry added to a combination, plus its reduction, with a
  failing combination charged to its first column without a pivot.
- The census still reduces every row as the engine does. The basis and the engine's counts are
  unchanged with it on.

## 3. Why a longer group does not help

The streak that starts a test is two zero targets in a row. In #1296 the test then covers the rest
of a run that often ends zero. Here it covers the rest of the batch, which nearly always holds an
element, so the first test fails. Later tests take blocks of 8 and need another streak first.

- **Eco.** Zero rows and elements alternate in signature order. Half the zero products sit in
  runs of one target ([`run-test-census.md`](run-test-census.md) §3), and the targets on either
  side of them are elements. No block of 8 consecutive targets is all zero.
- **Chandrasekhar-H at the 64-bit prime.** `s` = 1 lets the in-run test take a group of two
  rows. The cross-reducer test's first group is the rest of the batch, it fails, and what follows
  needs a block; the two-row tails the in-run test caught are lost.
- **MQ11.** Its zero rows do come in stretches that reducer signatures cut. This is the case
  #1296 §4 described, and the gain is real, but 26% is where it stops.

A group test cannot rule a zero row that stands alone between elements for less than reducing it:
a combination of one row is that row. On Eco, where 56% of the signature engine's products are on
zero rows ([`m35-gap-profile.md`](m35-gap-profile.md) §1), those rows are out of reach of any test
that keeps the engine's signature order and its batches.

## 4. Decision

- **#1319: not met.** One family of four, as in #1296.
- **#1323 is closed as rejected**, by its own condition. The signature engine gets no Monte Carlo
  mode in M36.
- **What that leaves the probabilistic quadrants.** Monte Carlo conventional F4 is 1.6× to 4.6×
  slower than the exact signature route on the development rows, and the handover does not close
  that ([`m36-handover.md`](m36-handover.md)). On rows the dispatcher sends to the signature
  engine, Zeebra's best probabilistic answer is today its exact one. Package A's read reports both
  arms on every row.

## 5. What this does not show

- **Other schedules.** grobx reorders rows inside a round and cuts runs only at a reducer that
  sets a new pivot; this count keeps Zeebra's signature order and batch composition. A test over
  rows chosen by predicted outcome, or a batch built differently, is a different engine and is not
  counted here.
- **Soundness of a divergence.** None occurred, so nothing here says a divergence would be safe.
- **No timing.** Products stand in for time.

## Reproduce

As [`run-test-census.md`](run-test-census.md), then
`python3 research/1319-cross-reducer/summarize.py > research/1319-cross-reducer/tables.md`.
`runs.jsonl.gz` keeps each row's totals for both censuses; the per-batch records are dropped.
