# M39 T: the worker-scaling deficit against grobx, by stage (#1609)

**Verdict:** reference. Attributes the M39 scaling gap across serial and team stages.

**Status:** done, 2026-12-05. A read, not a build. **B4 holds:** on Eco and dense MQ two stages
hold 62–68% and 83–85% of the 8-worker call's serial seconds. The deficit is not in the team's
passes. At 8 workers 62–83% of Zeebra's call runs on one thread, and those serial seconds alone
are 1.5–2.4× grobx's whole 8-thread call.
**Measured at:** Zeebra `33d3a80a` (tag `measured/1609-clocks`: M39's Z0 `6cf14a21` plus the
clocks of PR #1614, merged as `cd9020dc` with the same tree), two `m34_matrix` binaries built from
one `git archive` of that commit with `--release`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`); M39's Z0 binary at `6cf14a21` and
grobx 0.202.1 `0ac297af` through `tools/external/grobx-driver`, both package A's `--release`
builds (#1605).
**Mode:** `tools/bench-job` in **publication mode** under the exclusive reservation, Threadripper
PRO 5995WX, 2026-12-05, 5 repetitions, arm order rotated. Job `88a6d46ee1f1`: 450 attempts, 3
flagged (all by the clock rule) and excluded, session not void. A corrective job, `825019a1ff8c`
(40 attempts, 1 flagged, not void), re-read the off-arm control alone (§8).
**CPU context:** one worker on CPU 8, four on 8–11, eight on 8–15: physical cores of one CCD (one
L3 domain), SMT siblings idle. Boost on. Median effective clock by cell, from cycle counts:
4.23–4.26 GHz at one worker or thread, 3.97–3.99 GHz for Zeebra at 4 workers, 3.61–3.65 GHz for
Zeebra at 8 and 3.96 GHz for grobx at 8. Load at attempt start at most 3.9. Process wall is not
corrected for clock (§5).
**Data:** [`research/1609-m39-t/`](../../research/1609-m39-t/README.md); every figure is in its
generated [`tables.md`](../../research/1609-m39-t/tables.md).
**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §2, §3 (B4), §4
(package T). **Stage mapping:** [`m38-stage-attribution.md`](m38-stage-attribution.md), reused.
**Counts:** [`m39-band-census.md`](m39-band-census.md) §4 (#1606), whose block-first products §4
prices.

## Outcome

| Question | Answer |
|---|---|
| Were stage clocks missing above one worker? | Yes, three. PR #1614 added `elimination_setup`, `elimination_settle` and `elimination_prereduce`; the off-arm control is §8 |
| What does more than one worker run? | The parallel cascade (`parallel_cascade: workers > 1`), not the serial finish the plan's §2 describes. Both of its passes are on the team. A batch it abandons at a promotion is redone with a serial finish (§1) |
| The two factors, re-read in one session | One-worker gap 1.47–2.14; 8-worker gap 1.95–3.42; deficit 1.13–1.85. Largest on dense MQ (1.82–1.85) and Eco-13 (1.76), smallest on Katsura-13 (1.14) (§2) |
| How much of the 8-worker call is serial? | 62–83% on nine rows, 96% on Noon-9. CPU ÷ wall at 8 workers is 2.0–3.6 on those nine (§3) |
| Do the team's passes scale? | Yes where the work is equal: 3.5–6.3× from 1 to 8 on dense MQ, Katsura and Chandrasekhar-H, with the team 88–97% occupied. Their scaling loss is 7–11% of the 8-worker call. Eco is the exception (§4) |
| Eco | 9 of Eco-13's 27 batches are abandoned and redone; their serial finish is 1.27 s, 26% of the 8-worker call and its largest serial part. The row also makes 23.3% more products above one worker (§4) |
| Which stages hold the serial seconds? | Symbolic preprocessing is first or second on all ten rows. With it: final interreduction on dense MQ, bookkeeping on Chandrasekhar-H, the redone batches' serial pass on Eco (§3) |
| What does grobx do with the same stages? | It runs them on its threads. From 1 to 8: symbolic 1.7–3.9×, final interreduction 1.1–5.0×, bookkeeping 1.0–2.4×. Zeebra's are 0.85–1.04× (§6) |
| **B4** | **Holds.** Eco-13: elimination's serial parts and symbolic, 68% of serial seconds. Dense MQ-12: interreduction and symbolic, 85%. The pair differs by family; symbolic is in every pair (§7) |

## 1. What runs above one worker, and the clocks

The plan's §2 says that above one worker every target is reduced against the reducer block in
parallel and a serial pass then finishes each in signature order. That is design 2, and it is not
what the dispatcher runs. `sigf4/dispatch.rs` sets `parallel_cascade: workers > 1`, so a batch
above one worker is #904's schedule (`sigf4/claim.rs`,
[`m31-sigf4-parallel.md`](m31-sigf4-parallel.md)):

1. **Setup**, calling thread: the batch's rows, pivot map and lane block.
2. **Phase A**, team: every target against the reducer block.
3. **Cascade**, team: targets in signature order against earlier targets' final rows, waiting on
   announcements where the order requires it.
4. **Settle**, calling thread: outcomes into the syzygy and basis stores in signature order.

A batch in which a new element's lead displaces a reducer row of larger signature (#961's
promotion) cannot keep the cascade's fixed target set. It is abandoned after steps 2 and 3 and
redone by design 2: a parallel pass against the reducer block, then **the serial pass**. Symbolic
preprocessing, bookkeeping and final interreduction run on the calling thread at every count.

Before #1614 only steps 2 and 3 had clocks. The rest of the elimination clock mixed the calling
thread's seconds with team wall, on exactly the batches Eco redoes. #1614 added three always-on
clocks (`docs/guide/benchmarking.md`, *Stage clocks above one worker*), and `m34_matrix` now
reports `call_cpu_ns`. The elimination clock less the five is the serial pass.

## 2. The two factors in one session

Zeebra's exact arm (`--engine adaptive`) and grobx `exact_reduction`, seconds, medians of five.

| Row | Z@1 | Z@4 | Z@8 | Z 1→8 | G@1 | G@8 | G 1→8 | gap@1 | gap@8 | deficit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 0.96 | 0.92 | 0.84 | 1.15 | 0.53 | 0.36 | 1.45 | 1.82 | 2.31 | 1.26 |
| Eco-13 | 6.11 | 5.64 | 4.90 | 1.25 | 3.14 | 1.43 | 2.19 | 1.95 | 3.42 | 1.76 |
| dense MQ-11 | 0.90 | 0.56 | 0.52 | 1.74 | 0.61 | 0.19 | 3.22 | 1.47 | 2.72 | 1.85 |
| dense MQ-12 | 6.22 | 3.12 | 2.65 | 2.34 | 3.92 | 0.92 | 4.27 | 1.59 | 2.89 | 1.82 |
| Chandrasekhar-H 11 | 0.66 | 0.50 | 0.47 | 1.40 | 0.38 | 0.24 | 1.57 | 1.73 | 1.95 | 1.13 |
| Chandrasekhar-H 12 | 3.09 | 2.21 | 2.05 | 1.51 | 1.79 | 0.92 | 1.94 | 1.73 | 2.22 | 1.28 |
| Chandrasekhar-H 13 | 15.74 | 10.46 | 9.78 | 1.61 | 9.61 | 4.07 | 2.36 | 1.64 | 2.41 | 1.47 |
| Katsura-12 | 1.50 | 0.79 | 0.70 | 2.12 | 0.82 | 0.31 | 2.66 | 1.83 | 2.29 | 1.25 |
| Katsura-13 | 11.81 | 5.02 | 4.04 | 2.92 | 5.52 | 1.66 | 3.33 | 2.14 | 2.44 | 1.14 |
| Noon-9 | 0.90 | 0.89 | 0.91 | 0.99 | 0.54 | 0.39 | 1.39 | 1.66 | 2.34 | 1.41 |

These agree with M38's two-session figures at BabyBear (plan §2): the deficit is real, it is
largest on dense MQ and Eco, and Katsura-13 nearly scales as grobx does. The dispatcher takes the
signature route with a team of 8 on every row, and the forced signature engine whose clocks the
rest of this note reads is within 0.98–1.03 of the exact arm at every count (`tables.md` §2).
Every arm returns one basis digest per row.

## 3. Zeebra at 8 workers: serial seconds and team wall

Serial is every part but the three team passes. Team occupancy is (call CPU − serial seconds) ÷
(8 × team wall); it counts a spinning wait as busy. Amdahl 8 is the 1→8 speedup the call would
have if the one-worker reduction scaled 8× and every serial part kept its 8-worker seconds.

| Row | call@8 | serial | share | team wall | CPU ÷ wall | team occupancy | call 1→8 | Amdahl 8 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 0.858 | 0.631 | 74% | 0.227 | 2.72 | 94% | 1.14 | 1.39 |
| Eco-13 | 4.874 | 3.366 | 69% | 1.506 | 3.09 | 97% | 1.27 | 1.60 |
| dense MQ-11 | 0.522 | 0.423 | 81% | 0.099 | 2.24 | 95% | 1.75 | 1.88 |
| dense MQ-12 | 2.718 | 1.988 | 73% | 0.726 | 2.81 | 97% | 2.29 | 2.45 |
| Chandrasekhar-H 11 | 0.472 | 0.393 | 83% | 0.079 | 2.01 | 88% | 1.42 | 1.57 |
| Chandrasekhar-H 12 | 2.075 | 1.721 | 83% | 0.354 | 2.08 | 92% | 1.52 | 1.66 |
| Chandrasekhar-H 13 | 9.698 | 8.031 | 83% | 1.663 | 2.12 | 94% | 1.64 | 1.76 |
| Katsura-12 | 0.712 | 0.520 | 73% | 0.192 | 2.77 | 94% | 2.14 | 2.32 |
| Katsura-13 | 3.995 | 2.459 | 62% | 1.528 | 3.58 | 97% | 3.01 | 3.28 |
| Noon-9 | 0.907 | 0.870 | 96% | 0.037 | 1.18 | 68% | 1.00 | 1.03 |

The call is within 0.03–0.33 of its Amdahl ceiling on every row: with the serial parts as they
are, perfect scaling of the team's passes would buy 3–26%. Idle and dispatch are not where the
seconds are. The team is 88–97% occupied during its passes on nine rows.

**Serial parts ranked by seconds at 8 workers**, with each part's share of the serial seconds:

| Row | 1st | 2nd | 3rd | 4th |
|---|---|---|---|---|
| Eco-12 | symbolic 0.176 (28%) | bookkeeping 0.173 (27%) | serial pass 0.173 (27%) | interreduction 0.061 (10%) |
| Eco-13 | serial pass 1.267 (38%) | symbolic 0.846 (25%) | bookkeeping 0.795 (24%) | interreduction 0.254 (8%) |
| dense MQ-11 | symbolic 0.177 (42%) | interreduction 0.175 (41%) | setup 0.044 (10%) | bookkeeping 0.014 (3%) |
| dense MQ-12 | interreduction 0.962 (48%) | symbolic 0.730 (37%) | setup 0.177 (9%) | bookkeeping 0.069 (3%) |
| Chandrasekhar-H 11 | bookkeeping 0.169 (43%) | symbolic 0.145 (37%) | interreduction 0.055 (14%) | settle 0.010 (3%) |
| Chandrasekhar-H 12 | bookkeeping 0.892 (52%) | symbolic 0.534 (31%) | interreduction 0.175 (10%) | settle 0.057 (3%) |
| Chandrasekhar-H 13 | bookkeeping 4.458 (56%) | symbolic 2.264 (28%) | interreduction 0.631 (8%) | setup 0.350 (4%) |
| Katsura-12 | symbolic 0.276 (53%) | interreduction 0.091 (18%) | setup 0.069 (13%) | bookkeeping 0.043 (8%) |
| Katsura-13 | symbolic 1.535 (63%) | interreduction 0.354 (14%) | setup 0.284 (12%) | bookkeeping 0.182 (7%) |
| Noon-9 | symbolic 0.427 (49%) | bookkeeping 0.234 (27%) | interreduction 0.139 (16%) | serial pass 0.028 (3%) |

Setup and settle, the two parts #1614 clocked, are 1–7% and 1–3% of the 8-worker call. They are
serial by construction and small. `tables.md` §3 has every part at 1, 4 and 8 workers with its
speedup and its unshrunk seconds.

**By construction or by failure to scale.** Symbolic preprocessing, bookkeeping, final
interreduction, setup, settle and the serial pass run on one thread by construction: none has a
team. The two cascade passes and the redo pass are parallel, and §4 reads how far they fall short.

## 4. The team's passes: extra work apart from scaling loss

Above one worker every target meets the reducer block first. C counted what that does to the
work ([`m39-band-census.md`](m39-band-census.md) §4): nothing on Chandrasekhar-H 12 and dense
MQ-12, +0.01% on Katsura-12, **+23.3% on Eco-13**. This job's product counters agree: products at
8 workers ÷ at one are 1.233 on Eco-13 and 1.219 on Eco-12, and 1.000 on the eight other rows.
So the reduction's speedup is read twice, as clocked and on equal work (one-worker seconds scaled
by the product ratio).

Reduction is phase A, cascade, redo pass and serial pass together. Seconds.

| Row | products @8 ÷ @1 | reduction@1 | reduction@8 | 1→8 clocked | 1→8 on equal work | scaling loss | loss, of the 8-worker call | redone batches |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 1.219 | 0.558 | 0.399 | 1.40 | 1.70 | 0.314 | 37% | 8 of 25 |
| Eco-13 | 1.233 | 4.121 | 2.773 | 1.49 | 1.83 | 2.138 | 44% | 9 of 27 |
| dense MQ-11 | 1.000 | 0.514 | 0.099 | 5.19 | 5.19 | 0.035 | 7% | 0 of 11 |
| dense MQ-12 | 1.000 | 4.337 | 0.726 | 5.97 | 5.97 | 0.184 | 7% | 0 of 12 |
| Chandrasekhar-H 11 | 1.000 | 0.280 | 0.080 | 3.51 | 3.51 | 0.045 | 9% | 0 of 12 |
| Chandrasekhar-H 12 | 1.000 | 1.431 | 0.355 | 4.04 | 4.04 | 0.176 | 8% | 0 of 13 |
| Chandrasekhar-H 13 | 1.000 | 7.835 | 1.665 | 4.71 | 4.71 | 0.685 | 7% | 0 of 14 |
| Katsura-12 | 1.000 | 1.071 | 0.213 | 5.02 | 5.02 | 0.079 | 11% | 5 of 12 |
| Katsura-13 | 1.000 | 9.669 | 1.542 | 6.27 | 6.27 | 0.333 | 8% | 6 of 15 |
| Noon-9 | 1.000 | 0.094 | 0.065 | 1.46 | 1.46 | 0.053 | 6% | 6 of 17 |

Scaling loss is reduction@8 less what perfect scaling of the 8-worker work would leave
(reduction@1 × ratio ÷ 8). On the eight rows with equal work it is 6–11% of the 8-worker call.

**Eco is three things, and the extra products are the smallest.**

| Eco-13 at 8 workers | Seconds | Of the call |
|---|--:|--:|
| Phase A and cascade, the abandoned attempts' wall included | 1.115 | 23% |
| Redone batches: parallel pass | 0.391 | 8% |
| Redone batches: **serial pass, one thread** | **1.267** | **26%** |
| Reduction | 2.773 | 57% |
| of which the 23.3% extra products, at perfect scaling (4.121 × 0.233 ÷ 8) | 0.120 | 2% |
| of which the 23.3% extra products, at the rate the team achieved (2.773 × (1 − 1 ÷ 1.233)) | 0.524 | 11% |

- **The serial pass of the redone batches** is the row's largest serial part. Nine of 27 batches
  are abandoned at a promotion, and their finish against earlier targets runs on one thread. It is
  31% of the whole one-worker reduction's seconds done serially at 8 workers. Katsura and Noon also
  redo batches (5–6 each), small ones: their serial pass is 0.014–0.028 s.
- **The abandoned attempts' wall.** A redone batch has already spent phase A and the cascade. That
  wall is inside the 1.115 s and no clock separates it; nor are an abandoned attempt's products
  counted. It is part of the loss above.
- **The extra products.** At perfect scaling they cost 0.12 s; priced at the team's achieved rate,
  0.52 s. Either way they do not explain the row: with them removed the reduction's speedup on
  equal work is still 1.83×, against 5–6× on dense MQ and Katsura.

So on Eco the reduction does not scale because a third of its batches fall back to a serial
finish, not because eight workers cannot share the work.

## 5. The serial stages beside the team

Symbolic preprocessing, bookkeeping and final interreduction do the same work at every count. At
8 workers they take 0.96–1.18× their one-worker seconds: 1.02–1.18 for symbolic, 1.01–1.12 for
bookkeeping, 0.96–1.14 for interreduction. The larger factors are on the small rows, whose
batches are short. This is the all-core clock persisting after a team's burst
(`docs/guide/benchmarking.md`, *Recording the CPU context of a multicore timing*): the process's
effective clock is 4.24 GHz at one worker and 3.61–3.65 GHz at 8. The figures of §3 and §6 are
process wall and include it. It adds at most 0.11 s to symbolic on dense MQ-12 and 0.12 s on
Katsura-13, and it is the same order as the team's own scaling loss. It moves no ranking.

## 6. grobx at 1 and 8 threads, and both engines by stage

grobx's report gives each round's clocks; they are mapped onto Zeebra's stages as M38's
attribution did. `tables.md` §5 has every clock. grobx fans three loops across its threads: the
reduction (on 7–13 of 11–18 rounds), the pair update (8–16 rounds) and the final interreduction.

Each engine's 1→8 speedup by stage:

| Row | bookkeeping Z | G | symbolic Z | G | elimination Z | G | interreduction Z | G | call Z | G |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-12 | 0.91 | 1.33 | 0.86 | 1.93 | 1.37 | 1.37 | 0.89 | 4.08 | 1.14 | 1.45 |
| Eco-13 | 0.96 | 1.51 | 0.95 | 2.72 | 1.47 | 2.26 | 0.98 | 4.44 | 1.27 | 2.19 |
| dense MQ-11 | 0.90 | 1.00 | 0.89 | 2.62 | 3.68 | 4.00 | 0.90 | 4.38 | 1.75 | 3.22 |
| dense MQ-12 | 0.90 | 1.25 | 0.85 | 3.91 | 4.80 | 5.02 | 0.98 | 5.03 | 2.29 | 4.27 |
| Chandrasekhar-H 11 | 0.97 | 1.47 | 0.90 | 2.36 | 3.33 | 1.67 | 0.87 | 1.80 | 1.42 | 1.57 |
| Chandrasekhar-H 12 | 0.94 | 1.80 | 0.93 | 3.07 | 3.51 | 2.10 | 0.98 | 1.98 | 1.52 | 1.94 |
| Chandrasekhar-H 13 | 0.99 | 2.35 | 0.98 | 3.49 | 3.75 | 2.45 | 1.04 | 2.07 | 1.64 | 2.36 |
| Katsura-12 | 0.90 | 1.08 | 0.87 | 2.44 | 3.88 | 3.17 | 0.92 | 2.16 | 2.14 | 2.66 |
| Katsura-13 | 0.89 | 1.25 | 0.93 | 3.21 | 5.33 | 3.74 | 1.04 | 2.36 | 3.01 | 3.33 |
| Noon-9 | 0.96 | 1.34 | 0.98 | 1.68 | 1.33 | 1.78 | 1.01 | 1.14 | 1.00 | 1.39 |

**Zeebra's elimination scales better than grobx's on Chandrasekhar-H and Katsura**, and within
8% of it on dense MQ. grobx's reduce clock is 72–74% of its 8-thread call on Eco-13 and dense
MQ-12 and holds most of its own unshrunk seconds (0.76 of 1.04 s and 0.25 of 0.43 s). Zeebra loses
the scaling comparison in the three stages grobx parallelizes and Zeebra does not, and in
elimination only on Eco.

**The 8-worker gap in seconds, by stage** (Zeebra − grobx at 8, as a share of the row's gap):

| Row | gap, s | bookkeeping | symbolic | elimination | interreduction | other |
|---|--:|--:|--:|--:|--:|--:|
| Eco-12 | 0.496 | 23% | 31% | 37% | 11% | −1% |
| Eco-13 | 3.443 | 17% | 23% | 55% | 6% | −1% |
| dense MQ-11 | 0.331 | 1% | 48% | 10% | 51% | −9% |
| dense MQ-12 | 1.800 | 2% | 37% | 16% | 51% | −6% |
| Chandrasekhar-H 11 | 0.230 | 33% | 54% | −1% | 21% | −8% |
| Chandrasekhar-H 12 | 1.151 | 46% | 41% | 6% | 13% | −6% |
| Chandrasekhar-H 13 | 5.632 | 50% | 36% | 7% | 10% | −4% |
| Katsura-12 | 0.405 | 6% | 60% | 21% | 21% | −8% |
| Katsura-13 | 2.338 | 5% | 60% | 26% | 14% | −6% |
| Noon-9 | 0.518 | 21% | 63% | 5% | 19% | −9% |

**Where Zeebra's 8-worker serial seconds sit.** They are 1.48–2.35× grobx's whole 8-thread call
(Katsura-13 1.48, Eco-13 2.35, dense MQ-12 2.17). With Zeebra's team wall at zero the 8-worker
gap would still be 1.49–2.35, against 1.95–3.41 measured. No change to the team's passes reaches
grobx at 8 threads on any row.

## 7. B4, and what a multicore milestone would build against

> B4: on Eco and dense MQ one or two stages hold most of the 8-worker call's serial seconds.

| Row | serial@8, of the call | largest stage | two largest |
|---|--:|---|---|
| Eco-12 | 74% | elimination's serial parts 34% | with symbolic, 62% |
| **Eco-13** | 69% | elimination's serial parts 43% (the serial pass alone 38%) | with symbolic, **68%** |
| dense MQ-11 | 81% | symbolic 42% | with interreduction, 83% |
| **dense MQ-12** | 73% | interreduction 48% | with symbolic, **85%** |

**B4 holds.** Two stages hold most of the serial seconds on both families, and the serial seconds
are 69–81% of the 8-worker call. The deficit is not spread thin. Two qualifications: the pair is
not the same pair on the two families, and no one stage holds most on either (the largest is
34–48%). On all ten rows the two largest stages hold 62–85% (`tables.md` §7).

Ranked, by seconds of the 8-worker gap to grobx and by how many families each reaches:

1. **Symbolic preprocessing.** First or second serial part on all ten rows; 23–63% of the gap on
   every row, 60% on Katsura. Serial in Zeebra at every count, 1.7–3.9× faster on grobx's 8
   threads. It is also 2.4–4.3× grobx's at one worker here, so the one-thread and the scaling
   remedies are the same stage. #1040 holds the retained parallel symbolic stage.
2. **Final interreduction.** 51% of the gap on dense MQ, 6–21% elsewhere. grobx's is 4.1–5.0×
   faster on 8 threads on Eco and dense MQ. #1187 item 2 (K-IR against the column-space
   interreduction) is the open question.
3. **Bookkeeping.** 33–50% of the gap on Chandrasekhar-H, 17–23% on Eco and Noon, under 7% on
   dense MQ and Katsura. grobx fans its pair update (1.5–2.4× on Chandrasekhar-H 11–13 and Eco-13).
4. **Eco's redone batches.** 26% of Eco-13's 8-worker call is the serial finish of nine batches the
   cascade abandoned. This is one family, but it is the whole of Eco's elimination deficit, and it
   needs no new parallel stage: a cascade that survives a promotion, or one that redoes only the
   targets after it.
5. **The team's passes themselves**: 6–11% of the call. Not a target.

A band (package B) lives in the team's passes. Whatever it gains at one worker, at 8 workers it
acts on 17–38% of the call (the team wall of §3; 4% on Noon-9).

## 8. Controls, the session, and what this does not show

**The clocks cost nothing (off-arm).** The measured commit's no-feature build ÷ Z0 at one worker,
paired by repetition:

| Row | measured ÷ Z0 | 95% | pairs |
|---|--:|---|--:|
| Eco-12 | 0.984 | 0.983–1.003 | 5 |
| Eco-13 | 1.006 | 0.957–1.014 | 5 |
| dense MQ-11 | 1.001 | 0.980–1.015 | 5 |
| dense MQ-12 | 1.000 | 0.939–1.010 | 5 |
| Chandrasekhar-H 11 | 1.001 | 0.991–1.015 | 5 |
| Chandrasekhar-H 12 | 0.990 | 0.984–0.998 | 5 |
| Chandrasekhar-H 13 | 1.007 | 0.972–1.013 | 5 |
| Katsura-12 | 0.996 | 0.953–1.003 | 5 |
| Katsura-13 | 1.004 | 1.000–1.009 | 15 |
| Noon-9 | 1.005 | 0.980–1.018 | 5 |
| Noon-10 | 1.005 | 0.998–1.015 | 9 |

No row's interval lies wholly above 1.01, which is the off-arm rule (plan §6), and the eleven rows
include the rule's six. The first job left Katsura-13 at 1.003
(1.000–1.011), its interval's lower end on 1.00. The corrective job re-read that row and Noon-10,
the rule's sixth row, with ten more pairs each: Katsura-13 is 1.004 (1.000–1.009). So the clocks
may cost Katsura-13 up to 0.9% at one worker and the read cannot tell that from nothing; on the
ten other rows the interval holds 1.00. The clocks stay.

**Session.** Job `88a6d46ee1f1` ran 53.6 minutes (06:05:54–06:59:27 UTC), 450 attempts, 283 s
of them waiting on start conditions. Three attempts were flagged, all by the clock rule
(`zeebra-sig` Eco-12 at 4, `zeebra-exact` dense MQ-11 at 4, `grobx-exact-t1` Katsura-12): 0.7%,
against the 20% that voids a session. It queued for 7.1 hours: behind package A's and U's jobs,
and held while other sessions compiled.
The corrective job `825019a1ff8c` ran 10.5 minutes (07:24:21–07:34:49 UTC), 40 attempts, one
flagged by the clock rule. It reads into the off-arm table only.
Bench time used: 64 minutes of T's 2.5 hours.

**Limits.**

- One session of five repetitions at one field. The stage figures are medians without intervals;
  the call ratios of §2 agree with M38's at BabyBear to within 0.1 on the shared rows.
- 8 workers on one CCD. At 16 the team spans two L3 domains and the serial stages read rows
  written on the other; this job does not read it. The plan gives T a second session at 16
  workers and at 2⁶⁴ − 59 only if C's rule fails, and it did not.
- The abandoned cascade attempts on Eco have no clock of their own, and their products are not
  counted (§4).
- Team occupancy counts a worker spinning in a cascade wait as busy. The cascade's waits are
  counted (`tables.md` §4: 482–16,858 announcement waits a call) and not timed.
- `call_cpu_ns` resolves 10 ms; on the rows under a second the occupancy is good to a few points.
- grobx was read at 1 and 8 threads. G found its exact arm fastest at 4 on Eco-12
  ([`m38-g-reads.md`](m38-g-reads.md)).
- grobx's report gives wall per clock, not which rounds ran serially inside a fanned loop.
