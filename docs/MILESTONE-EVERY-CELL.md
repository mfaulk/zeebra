# M49 — Every Cell

**Status:** planned 2027-01-01. Tracker [#2760](https://github.com/mfaulk/zeebra/issues/2760).

**Measured at:** `f68e790b` (M48's final tree, released as 0.13.0 from `8e34a8d0`) beside Z0
`8c8b6836` (`v0.12.0`) for the [M48 integration read](MILESTONE-PRODUCT-RATE.md#6-integration-report-2631)
and the [standing panel on the final tree](research/m48-i-integration.md#6-the-standing-panel-on-the-final-tree)
(`research/2631-integration/panel-tables.md`); `8c8b6836` for the
[census](research/m48-s-census.md); `d048561f` for the
[AIR chain attribution](research/1909-air-chain-attribution.md) (laptop, development figures).
grobx 0.202.2 `4062aef6`, msolve 0.12.0 `ee8e27aa`. Every measurement quoted below comes from
those documents, and the M49 figures here are targets and budgets.

## 1. Objective

**No lost cell to grobx.** On 0.13.0 Zeebra is ahead of grobx on every workstation row of the
standing panel at 32 workers, in both sessions. What grobx still wins is narrow and named, and M49
closes it in order of reach: the Poseidon2 AIR chain's basis at every height and worker count,
then dense MQ-14 at 1 and 8 workers. This is the exact half of the owner's four-quadrant goal
(exact and probabilistic, one worker and many), and strict dominance over grobx on the panel is
the top of the scale. The secondary package is the serial fraction of held-out bilinear 4×12, the
one panel row msolve as it ships still leads at 32 workers.

M48 left these observations:

| M48 observation | Decision for M49 |
|---|---|
| grobx wins four cells at 32 workers, the AIR chain at heights 1–4: 1.43, 1.89, 2.20 and 2.31 in session 1, 1.41, 1.93, 2.21 and 2.30 in session 2. At 8 workers, nine pairs: 1.61, 2.11, 2.34 and 2.41. At one worker: 2.02, 2.35, 2.40 and 2.30. The gap grows with the height. | Headline. A count first, then one build a hypothesis (C). |
| #1909 found that at height 1 conventional F4 and grobx's plain F4 run the same algorithm at the same size: 49 batches, about 1,200 pairs, the same 4,416 × 6,547 largest matrix, elimination 1% of the call. The gap was the cost per monomial around the matrix: the reducer search, the pair update and the term sorts on full-width exponent vectors. #2522 and #2642 have acted on part of it since. | C does not re-ask whether the gap is algorithmic. It prices what is left per monomial by stage, at heights 1–4, on the pinned host. |
| Outside the AIR chain, grobx wins dense MQ-14 at BabyBear at one worker (1.35, one pair) and at 8 workers (1.38, three pairs). It was behind there at M45 and M48 A too. | A count, with a build only at a projection that reaches grobx (D). |
| MinRank at one worker read 0.39 of grobx on Z0 and 0.95 on the final tree, while Zeebra's time held (68.6 s and 67.5 s) and grobx's single run went from 173.0 s to 72.4 s. The comparand moved, not Zeebra. It is still a win. | No package. Every grobx cell at 1 and 8 workers is read on at least three pairs, so each ranks (A, I). |
| Held-out bilinear 4×12 at 32 workers reads 0.887 and 0.881 of 0.12.0; msolve as it ships leads it 1.12× (8.98 s against 7.97 s). The census's third site (#2725, projected 0.824 of 0.12.0) has merged on `main` with no bench-host read. The next ceiling is a column-local guard in the ranked pass. | #2725's read, then at most one more build (S). |
| P's kernel build was rejected (#2626). #2723 found Zeebra's loops running at 1.9–2.3 times their static bound against msolve's 1.1; #2724 built a fused band step behind a feature, and #2735 carries its second stage. | Stays on the laptop track as M50's candidate headline. Not scored here. |
| M48 used about 23.2 of its 60 P620 hours; every development package used 0.56–1.18 h against 2–12 planned, and I used 12.95 of 14. | A ceiling of 40 (§2). |

## 2. Work and budget

**Phase 0.** The guard gate is #2590's protocol as fixed by #2662, which keeps a cell `due` when
its layout read holds fewer than nine full repetitions (the #2658 class); it is not changed after
Z0's floor is read. Every timing in M49, development figures included, goes through
`tools/bench-job`: an agent takes no timing with a bare `taskset`, and checks
`tools/bench-job quiet-needed` before each compile. Laptop work in C, D and S starts immediately.

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Z0 at 0.13.0, the floor, baseline cells, the panel's short cells | P0 | 5 | — | [#2752](https://github.com/mfaulk/zeebra/issues/2752) |
| C · The AIR chain per monomial against grobx | P0 | 9 | [#2749](https://github.com/mfaulk/zeebra/issues/2749), [#2750](https://github.com/mfaulk/zeebra/issues/2750), [#2751](https://github.com/mfaulk/zeebra/issues/2751), [#1431](https://github.com/mfaulk/zeebra/issues/1431) | [#2753](https://github.com/mfaulk/zeebra/issues/2753), then [#2754](https://github.com/mfaulk/zeebra/issues/2754), [#2755](https://github.com/mfaulk/zeebra/issues/2755) |
| D · Dense MQ-14 at 1 and 8 workers | P2 | 3 | [#2756](https://github.com/mfaulk/zeebra/issues/2756) | [#2756](https://github.com/mfaulk/zeebra/issues/2756) |
| S · The serial fraction of bilinear 4×12, second round | P1 | 4 | [#2758](https://github.com/mfaulk/zeebra/issues/2758) | [#2757](https://github.com/mfaulk/zeebra/issues/2757), then [#2758](https://github.com/mfaulk/zeebra/issues/2758) |
| I · Pre-freeze check, integration, release 0.14.0 | P0 | 13 | — | [#2759](https://github.com/mfaulk/zeebra/issues/2759) |

The packages sum to 34 hours under a ceiling of **40** P620 child-wall hours across all solvers
(`tools/bench-job hours`, #2729); six are held in reserve, and a third C build draws on them
(§3 C). Return unused time to C. The ceiling is M48's ledger, not M48's plan: M48 spent 23.2 hours,
of which the development packages took 3.8 and I 12.95, and M49's I drops bilinear 8×8 at
Goldilocks (3.88 of M48 I's hours) and its panel on Z0 (3.73 of M48 A's, §3 A). C carries three
development reads and a count where W carried two; I carries AIR cells at three worker counts and
MQ-14 beside grobx, which M48 I did not. Builds under `build-lock` are reported beside the ledger
and not counted in it.

A is first. C's count waits on A and on #2749's laptop split; each C build waits on the count, and
the second on the first, because both change `src/grobner/f4/`. D's laptop stage and S's
soundness argument start now; D's pinned read waits on A, S's read waits on A, and S's build gate
is read on top of that read. I closes the measured tree.

## 3. Experiments and decisions

### A · Z0 at 0.13.0, the floor, the baseline cells and the panel's short cells

Z0 is tag `v0.13.0`, commit `8e34a8d0` on `release/0.13.0`: the measured tree `f68e790b` plus the
version bump and M48's documents. Its `m34_matrix` has not been built from the tag, so
[#2752](https://github.com/mfaulk/zeebra/issues/2752) builds its three links once with
`tools/guard_protocol.py build --tree z0`, pins them, and records whether the release link
reproduces `f68e790b`'s pinned `07956ecf…f083`. The comparand pins stay at grobx 0.202.2 and
msolve 0.12.0 unless a stable release has moved; a bump is recorded before any cell is allocated.

- **The floor.** Z0's layout floor on the 24 guard rows at 1, 8 and 32 workers, protocol §7.6
  rule 1. It is the floor every M49 guard read is decided against.
- **Baseline cells.** The AIR chain at heights 1–4 at 1, 8 and 32 workers; held-out bilinear 4×12
  at 8 and 32 (nine attempts); MQ-14 at BabyBear at 1 and 8; bilinear 8×8 at BabyBear at 32 (two
  attempts).
- **`main` as this plan merges**, one development read on the same cells. It already carries
  #2642 (the feature scan), #2647 (the coprime stop before the pair update), #2498 (counters in
  the pair update) and #2725, none read on the bench host against 0.13.0, so C and S start from
  what is merged.
- **The panel.** M48 I read the standing panel on the final tree's source in two sessions, on the
  comparand binaries M49 keeps. A adopts it as the panel on Z0 and does not read it again. It
  re-reads only the grobx cells at 1 and 8 workers that hold fewer than three pairs (one-worker
  planted MQ-20 at both fields, MQ-14, MQ-13, MinRank and bilinear 4×12; AIR heights 3 and 4 at 1,
  8 and 32 workers), so that every cell the upper tiers name ranks with an interval.
- **The hour model** for C, D, S and I against the ceiling.

### C · The AIR chain per monomial against grobx

**Inputs, on the laptop.** [#2749](https://github.com/mfaulk/zeebra/issues/2749) refreshes
#1909's attribution on 0.13.0 at heights 1–4: the stage split with counts and per-monomial costs,
and the route the dispatcher takes at each height.
[#2750](https://github.com/mfaulk/zeebra/issues/2750) reads grobx 0.202.2's monomial
representation, reducer lookup, pair storage and row handling against Zeebra's, with file and
line on both sides. [#1431](https://github.com/mfaulk/zeebra/issues/1431) is linear-generator
substitution, resumed for this row: every element of the chain's reduced basis is linear, but
#1909 measured grobx's own substitution (`echelon`) making grobx slower here, so it is priced like
any other candidate. [#2751](https://github.com/mfaulk/zeebra/issues/2751) models heights 5 and
above.

**The count ([#2753](https://github.com/mfaulk/zeebra/issues/2753)).** On Z0 at heights 1–4 at 1,
8 and 32 workers, pinned: the call by stage (setup and the dispatcher's scan, symbolic
preprocessing and its reducer search, the pair update, matrix construction, elimination,
extraction, the basis insert, interreduction, output), with counts and nanoseconds a monomial for
each stage, beside grobx's per-round figures and its peak (0.27 GiB against Zeebra's 28.3 GiB at
height 4). The always-on work counters (#2727) confirm #1909's parity holds at heights 3 and 4
after #2522; that is a check, not the question. Each candidate (from #2750, the open wide-N issues
[#1936](https://github.com/mfaulk/zeebra/issues/1936),
[#1938](https://github.com/mfaulk/zeebra/issues/1938) and
[#1939](https://github.com/mfaulk/zeebra/issues/1939) under
[#1925](https://github.com/mfaulk/zeebra/issues/1925), and #1431) gets a projected saving on the
call at each height at 8 and 32 workers and the share of the gap to grobx it closes. The note
states which tier the ranked set can reach at most, before anything is built.

What the tiers need, from the final tree's cells:

| AIR chain, Zeebra ÷ grobx | Height 1 | Height 2 | Height 3 | Height 4 |
|---|--:|--:|--:|--:|
| 8 workers, nine pairs (M48 I §4) | 1.612 | 2.106 | 2.339 | 2.407 |
| 32 workers, sessions 1 / 2 (panel §4) | 1.432 / 1.411 | 1.887 / 1.930 | 2.199 / 2.210 | 2.308 / 2.304 |
| 1 worker (panel §2) | 2.018 | 2.348 | 2.402¹ | 2.302¹ |
| Speed-up for the 2× line at 8 and 32 workers | — | 1.05× | 1.17× | 1.20× |
| Speed-up to draw level at 8 and 32 workers | 1.61× | 2.11× | 2.34× | 2.41× |

`¹` one pair. For scale, M48's W took the chain 1.43–1.64× at 8 workers with one build.

**Builds ([#2754](https://github.com/mfaulk/zeebra/issues/2754), then
[#2755](https://github.com/mfaulk/zeebra/issues/2755)), one hypothesis each, in the count's
order.** A build proceeds only at a projection of 1.15× or more on the AIR call at 8 workers at
some height from 2 to 4, with no height projected slower. The second is re-projected on `main`
after the first. A third is drawn from the reserve only if the count names it and the first two
leave a tier clause inside its projection. Bases are identical by digest. Narrow rings must not
pay: the guards stay inside the gate, and #1411's vectorized division is why the current form wins
at small N. #1909's no-go on a different engine for this family stands.

### D · Dense MQ-14 at 1 and 8 workers

[#2756](https://github.com/mfaulk/zeebra/issues/2756): Zeebra's route on
`mq-full-14-s0@babybear` at 1 and 8 workers, its stage clocks and work counters beside grobx's,
and the split by stage and per product if the work is within 1.2× on every count. One candidate
with a projection. A build is filed only if the count projects the 8-worker cell at or below
grobx (1.38× from 39.9 s against 28.9 s), and it draws on D's hours. Otherwise the note is the
result and Exceptional's clause on this row is reported out of reach with the reason.

### S · The serial fraction of bilinear 4×12, second round

**#2725's read ([#2757](https://github.com/mfaulk/zeebra/issues/2757)).** The serial pass's
per-row conversions and frees on the worker team merged in PR #2733 with its laptop stage done
and no bench-host read. The census projected it at 0.824 of 0.12.0, which is 0.932 of Z0. The A/B
against Z0 on held-out 4×12 at 8 and 32 workers, the panel's seed, bilinear 8×8 at BabyBear for
its clock and peak, the guard screen, and the tail-alone wall left at 32 workers as the ceiling
for the next build.

**One more build ([#2758](https://github.com/mfaulk/zeebra/issues/2758)).** A column-local guard
for the ranked pass's second lane ([census](research/m48-s-census.md) §3): refuse a head only at a
column where the head's row reduced by a batch row and a reducer's signature lies between it and
the waiting row. The soundness argument is written first, then a count of the thread-seconds it
releases on top of #2725. Build only if the count projects held-out 4×12 at 32 workers at or below
0.85 of Z0. The census put its ceiling at the 1.30 s of tail-alone wall on the 0.12.0 call.
Bilinear 8×8 at BabyBear must not regress.

### I · Pre-freeze check, integration and release

[#2759](https://github.com/mfaulk/zeebra/issues/2759): M48 I's procedure. The candidate passes the
guard gate and the peak bounds before it is frozen, and is frozen once. The scored cells are in
§4. The panel on the final tree is M48 A's jobs with the final tree's arm, every 32-worker cell in
two sessions and every grobx cell at 1 and 8 workers on at least three pairs. Bilinear 8×8 is read
at BabyBear only, three pairs a session. 0.14.0 is released from the measured tree whatever the
tier.

### Scope decisions

- **One build a hypothesis, each behind a count.** C's count is published before C builds; D and S
  build only at their gates.
- **Exact quadrants only.** The probabilistic quadrants (M36) are not read or scored here.
- **32 workers stays the primary count**, and a 32-worker ranking is published only from two
  sessions on different days (protocol §7.5). Cells at 1 and 8 workers rank on one session with an
  interval; a cell with one pair does not rank.
- **Heights 5 and above are descriptive.** #2751's model says which heights fit the bench host. A
  height that fits is read beside grobx in I and named in the report; it is not added to a tier.
- **Freeze once.** The final tree passes I's pre-freeze check before it is frozen.
- **No four-hour attempt.** Bilinear 9×9 stays at M48 N's no-go
  ([#2137](https://github.com/mfaulk/zeebra/issues/2137)), and Poseidon2 R_P = 4
  ([#2136](https://github.com/mfaulk/zeebra/issues/2136)) stays unscheduled.
- **The kernel product rate** ([#2735](https://github.com/mfaulk/zeebra/issues/2735), after
  #2723 and #2724) continues on the laptop track as M50's candidate headline. It is not merged as a
  default in M49 unless it passes the guard gate without moving a scored cell.
- The dispatch question of [#2530](https://github.com/mfaulk/zeebra/issues/2530), the resultant
  route (M47) and the algebra API ([#2345](https://github.com/mfaulk/zeebra/issues/2345)) continue
  on the laptop track and are not scored here.
- Deferred: GF(2) and GF(256) kernels (#2259, #2363), block Wiedemann (#1964), off-shape
  conversion (#1967), the workspace split (#1302), moving the records (#1301).

## 4. Adoption and scoring

Carry forward [M48 §4](MILESTONE-PRODUCT-RATE.md#4-adoption-and-scoring): no completed rung
regressing to a stop, median paired peak ratio ≤ 1.10 with every attempt ≤ 1.25, one basis digest
a row, verified points only, nine clean pairs on a held-out row for a speed claim, a target stated
as a time against Z0 at the same worker count, the guard gate decided by `tools/guard_protocol.py
gate` and fixed before Z0's floor is read, and a tree frozen once. Three additions:

- **A Zeebra ÷ grobx cell is paired in one job** and is *behind* when its interval lies wholly
  above 1 at 1 or 8 workers, or when it is behind in both sessions at 32 workers by protocol §7.5
  rule 3. *Not behind* is everything else: ahead, level or unstable.
- **The 4×12 targets are restated against Z0 = 0.13.0.** The owner set 0.85 and 0.75 of the call
  M48 measured against; 0.13.0 reads 0.884 of 0.12.0 (the mean of 0.887 and 0.881), so they are
  **0.96** and **0.85** of Z0 here.
- **A guard session reports a `due` cell as due**, never passed on its default links (#2658,
  #2662).

Targets are reported independently, and a package can close with a measured rejection.

| Tier | Required evidence, on the no-flag final tree with the guard gate passing |
|---|---|
| Minimum | C's count is published with each candidate's projection, and D's and S's notes with theirs. No scored read was taken beside a compile or another timing. The AIR chain's basis is within 2× of grobx at every height at 8 workers (nine pairs) and at 32 (two sessions). |
| Successful | AIR heights 1 and 2 not behind grobx at 8 or 32 workers. Held-out bilinear 4×12 at 32 workers ≤ 0.96 of Z0, nine pairs in each of two sessions. |
| Strong | No AIR cell behind grobx at 8 or 32 workers. Held-out 4×12 at 32 workers ≤ 0.85 of Z0, or ahead of msolve as it ships in both sessions (§7.5). |
| Exceptional | No cell of the standing panel behind grobx at 1, 8 or 32 workers, every grobx cell at 1 and 8 workers on at least three pairs: the AIR chain at one worker and MQ-14 at 1 and 8 included. |

## 5. Integration report

[#2759](https://github.com/mfaulk/zeebra/issues/2759) will append the frozen revisions and pins,
C's count and what was built from it, D's count, S's reads and what was built, the guards and
memory results, both sessions of every 32-worker ranking, the panel on the final tree beside
M48 I's, each tier clause, the budget ledger and the deviations. It rewrites the standing
paragraph of the [status page](guide/status.md), regenerates the research index, tags the measured
commits and releases 0.14.0.

## 6. Open owner decisions

Each has a default, which the plan follows unless the owner changes it before A allocates a cell.

1. **MQ-14 is in scope (D, P2).** The brief named the AIR chain and a MinRank cell. MinRank is not
   a lost cell (§1); MQ-14 at 1 and 8 workers is, and the plan adds it. Default: D runs on 3 hours
   and Exceptional names the row. Dropping D takes MQ-14 out of Exceptional.
2. **One-worker grobx cells are read to three pairs** rather than the Exceptional clause dropped.
   Default: keep the clause and read them (inside A's and I's hours).
3. **The panel on Z0 is M48 I's final-tree panel**, not a new read. Default: adopt it and read only
   the short cells, which saves about 3.7 hours. The alternative is a full re-read on the `v0.13.0`
   binary.
4. **The 4×12 targets are against Z0 = 0.13.0** (0.96 and 0.85, §4), which keeps the owner's 0.85
   and 0.75 of 0.12.0.
5. **The ceiling is 40 hours**, not M48's 60 (§2).
6. **Bilinear 8×8 at Goldilocks is not read in I.** Default: BabyBear only, since S's must-not
   clause is stated there; Goldilocks costs about 3.9 hours.
7. **#1431 carries `owner-action`.** Default: C prices linear-generator substitution on the AIR
   chain as a candidate in the count; building it waits on the owner's go.
8. **Heights 5 and above are descriptive** (§3, scope). Adding one to a tier is the owner's call
   after #2751 reports.
