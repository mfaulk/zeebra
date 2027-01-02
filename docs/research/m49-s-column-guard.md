# M49 S: a column-local guard for the ranked pass's second lane, the soundness argument (#2758)

**Verdict:** adopted. The column-local guard is sound and passes the build gate. A head may serve every later row unless a reducer row's signature lies between the head's row and the waiting row **at a column after the head's lead that an earlier batch row leads**. Under that guard every row of the ranked pass ends with the serial pass's row, lead, kind and promotion, as under the block-wide guard it replaces (§2), and every read returns one basis digest per row. Against Z0 (`v0.13.0`), held-out bilinear 4×12 at BabyBear reads **0.730 [0.724, 0.743] at 32 workers** (4 clean pairs) and 0.877 [0.866, 0.902] at 8 (5 pairs); the panel's seed reads 0.735 [0.726, 0.740] at 32 (5 pairs). Those are inside M49's 0.85 and 0.96 targets, from a development read on the pinned Z0 binary; the scored read is package I's. The gain is larger than the census's tail-alone wall, so that wall was not a ceiling (§5). The plan's wording, "a column where the head's row reduced by a batch row", cannot be read when the head is published; the guard checks every column after the lead that an earlier row leads, a superset known at publication (§3). Built test-first as the ranked pass's default (§4).
**Status:** M49 package S, #2758, 2027-01-02.
**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`, `research/2752-baseline/build-z0.json`, `m34_matrix` `59cf4c56…`); `guard` `31e043a967fbceedc4b13e0dc05b9bc24235bc73` (the guard on `main` after #2757, tag `measured/2758-column-guard`, `research/2758-column-guard/build-guard.json`, `8c719159…`); the development A/B's `base` `70e1ff98` and `cand` (`build-base.json`, `build-cand.json`). Every binary is a `--release --locked` build, with `CARGO_INCREMENTAL=0`, from a `git archive` of its commit into an empty target directory. Bench host (Threadripper PRO 5995WX), `tools/bench-job` on CPUs 8–39, 2027-01-01 15:22Z (the development A/B) and 2027-01-02 00:29Z–04:27Z (the gate read and the guard screen).
**Issue:** #2758. Plan: [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 S. Evidence: [`m48-s-census.md`](m48-s-census.md) §3. The guard's origin: [`m46-c-census.md`](m46-c-census.md) §4a. Records, manifests and tables: [`research/2758-column-guard/`](../../research/2758-column-guard/README.md).

## 1. The current guard

The ranked pass (`src/grobner/sigf4/claim/ranked.rs`) takes rows in signature order, targets and promoted reducer rows alike. A row *t* resolves each column *c* it reaches with a nonzero entry (`ranked_finish`, the `resolve` closure, `ranked.rs:284`–`360` on `main` at `70e1ff98`):

1. the reducer row at *c* if its signature is below *t*'s (`ReducerBlock::admissible_pivot`, `engine.rs:3043`);
2. else the row of an earlier batch row *j* that leads at *c* (`owner[c]`, with `sig(j) < sig(t)`), after waiting until every row below *t* has announced if the owner slot is empty;
3. else *t* leads at *c* if it has not led yet; later such columns stay in the row.

Since #2457 (M46 C §4b) a row *j* that announces its lead *L_j* publishes its **head** *H_j*: its row reduced up to *L_j*, monic there, the tail not yet reduced (`ranked.rs:372`–`391`). A later row that needs *j* at *L_j* before *j*'s final row *F_j* is published takes the head (`Shared::pivot_of`, `claim.rs:197`–`211`), but only if the head's bound is not below *t*'s signature. The bound is the least reducer signature not below *j*'s, anywhere in the block (`Shared::reducer_from`, `claim.rs:214`–`219`, set at `ranked.rs:390`). The census found that this refuses the head in 98.7% of the finished-row waiting at 32 workers on held-out 4×12, because 501,603 reducer rows interleave with the targets and the next reducer signature is nearly always closer than the next waiting row.

## 2. The argument

Write *P_t(c)* for the pivot rule 1–2 gives row *t* at column *c*, and *D_t* for the columns where it gives one. *P_t* does not depend on the schedule: rule 1 reads the fixed block, and the owner of a column among rows below *t* is fixed once they have announced, which rule 2 waits for. Every pivot is monic at its column and has entries only after it.

**Uniqueness.** For a row *v*, there is exactly one vector *r* with *r* − *v* in the span of {*P_t(c)* : *c* ∈ *D_t*} and *r* zero on *D_t*. Two such differ by a combination of the pivots that is zero on *D_t*; the least column with a nonzero coefficient is in *D_t*, and there the combination is that coefficient. So *t*'s serial row is that *r*, and any sweep that applies, at each column of *D_t* it reaches with a nonzero entry, a monic pivot lying in *P_t(c)* + span{*P_t(c′)* : *c′* ∈ *D_t*, *c′* > *c*} ends with the same *r*. The sweep zeroes every column of *D_t* (a pivot touches only columns after its own), and at a column outside *D_t* the entry is final once the sweep passes it, so the lead, the kind (`ReducerBlock::classify`) and the promotion test, which read only the lead and *t*, are the serial pass's too.

**What a head adds.** *j*'s tail sweep starts from *H_j* and applies a pivot *Q_c* at each column *c* > *L_j* of *D_j* where its row is nonzero, with *Q_c* ∈ *P_j(c)* + span{*P_j(c′)* : *c′* > *c*} by induction on signature order. So *H_j* − *F_j* (up to *j*'s scale) lies in *S_j* = span{*P_j(c)* : *c* ∈ *D_j*, *c* > *L_j*}. When *t* takes *H_j* at *L_j*, where its own pivot is *F_j*, the sweep stays correct if *S_j* ⊆ span{*P_t(c)* : *c* ∈ *D_t*, *c* > *L_j*}, and it is enough that *P_t(c)* = *P_j(c)* at each *c* ∈ *D_j* after *L_j*. With sig(*j*) < sig(*t*), by the kind of column:

| Column *c* > *L_j*, in *D_j* | *P_j(c)* | *P_t(c)* | Same |
|---|---|---|---|
| reducer *b* at *c* with sig(*b*) < sig(*j*) | *b* | *b* (sig(*b*) < sig(*t*)) | yes |
| no reducer at *c*; an earlier row *k* leads there | *F_k* | *F_k* (sig(*k*) < sig(*j*) < sig(*t*)) | yes |
| reducer *b* at *c* with sig(*b*) ≥ sig(*t*); *k* leads there | *F_k* | *F_k* | yes |
| reducer *b* at *c* with sig(*j*) ≤ sig(*b*) < sig(*t*); *k* leads there, sig(*k*) < sig(*j*) | *F_k* | ***b*** | **no** |

A column where *b* is not admissible to *j* and no earlier row leads is not in *D_j*: *j* leaves it, and *t* reduces it by whatever it owns there, as it would from *F_j*.

**The guard.** The fourth row is §4a's case, and the only one. So a head *H_j* serves *t* if no column after *L_j* that an earlier batch row leads holds a reducer of signature in [sig(*j*), sig(*t*)). The head's bound is the least such reducer signature, and it serves rows up to and including it, as the current bound does (`claim.rs:205`: refuse when the bound is below *t*). A reducer at a column no batch row leads, or before the lead, no longer bounds the head. The current guard refuses whenever any reducer signature lies in that interval, so the new one refuses a subset of what it refuses, and everything it serves is covered by the argument. Heads chain: the pivot *Q_c* *j* takes at a column *k* leads may itself be *H_k*, served by the same rule, which is what the induction covers.

**Where it is exact, and where not.** The guard is sufficient, not necessary. It still refuses where the fourth row's column is one *j*'s tail never reaches with a nonzero entry, and where *b* − *F_k* happens to lie in the span of *t*'s other pivots. The first is the plan's wording, "a column where the head's row reduced by a batch row", and it is exact for the pivots actually applied, but it is known only when *j*'s tail is done, which is when *F_j* is published and the head is no longer needed.

**What does not change.** Every final row, lead, kind and promotion is the serial pass's, so the batches, the basis and its digest are. What a row reduced by a head spends is still schedule-dependent, as since #2457 (M46 C §4b): `coefficient_products` on ranked batches above one worker.

## 3. What the guard reads, and when

At *j*'s announcement every row below sig(*j*) has announced: a row leads only after rule 2's wait has seen every smaller row announce, so leads are announced in signature order. The columns earlier rows lead are then all set. The pass keeps, under the lock it already takes to announce (`ranked_announce`), each announced lead's column with the signature of the reducer row at it, if there is one, sorted by signature (`Behind`). A reducer there is never admissible to the row that leads, so its signature is at least that row's. *j*'s bound is the first entry, from sig(*j*) up, whose column lies after *L_j*: a binary search and a scan that stops at the first hit. A lead a later row records before *j* reads the list only lowers the bound, which refuses more, never less.

Entries are as many as leads with a reducer behind them, which is where #961 promotes, not the block's 501,603 reducer rows. The per-batch sort of every reducer signature that the current bound needed (`claim.rs:292`–`299`) goes.

## 4. The build

In `src/grobner/sigf4/claim/ranked.rs`: `Behind` records leads and computes the bound, `ranked_announce` returns the announcing row's bound, and the head stores it in place of `reducer_from`'s. `Shared::reducer_sigs` and `Shared::reducer_from` are removed. The guard is the pass's default, behind no option: every row is the serial pass's by §2, and the tests below hold it to that.

Tests first (`src/grobner/sigf4/ranked_tests.rs`):

- `test_head_bound_reads_only_reducers_at_columns_earlier_rows_lead_after_the_head`: the bound over recorded leads, including a reducer before the lead, one below the head's signature and one equal to the waiting row's.
- `test_heads_serve_past_reducer_signatures_at_columns_no_batch_row_leads`: a synthetic batch with a reducer signature between every two targets, at columns no target leads. Red on `main`: the block-wide bound refuses every head (no reduction by a head in 16 adverse schedules). Green with the guard, with every row the independent serial pass's.
- `test_synthetic_ranked_claims_match_the_serial_pass_with_promotions` now also holds a row's tail back after its head is published (`Adversary::slow_tail`), so later rows meet heads across §4a's case, where the unguarded head of M46 C failed at its first promoting batch.

## 5. The gate read

The plan asked for a count of the thread-seconds the guard releases before building. The one-thread instrument that counted them was retired with the M48 census (`04571a22`), and the guard was small enough to build and read directly, so this section reads the call instead, the only figure the gate is on.

**Development A/B.** `cand` ÷ `base` (`main` at `70e1ff98`, #2725 in), dev job `feadd35e4c1d`: held-out 4×12 at 8 workers 13.40 against 15.05 s, 0.891 over 4 clean pairs. Every 32-worker attempt was flagged, and that read is not used.

**Against Z0.** `guard` ÷ Z0, paired per repetition with the arms rotated, dev jobs `8451efae6be1`, `23739db59d3e`, `e582bead7996` and `2bfa155ccb58`. Seconds are medians of the engine's `call_ns`.

| Row | Workers | Pairs | Z0 (s) | `guard` (s) | `guard` ÷ Z0 [95%] | Peak ratio (median / worst) |
|---|--:|--:|--:|--:|--:|--:|
| held-out 4×12 (`bilinear-4x12-s8014`) | 8 | 5 | 15.209 | 13.388 | 0.877 [0.866, 0.902] | 1.045 / 1.061 |
| held-out 4×12 | 32 | 4 | 9.060 | 6.598 | **0.730** [0.724, 0.743] | 1.003 / 1.010 |
| the panel's seed (`bilinear-4x12-s1`) | 32 | 5 | 9.083 | 6.683 | 0.735 [0.726, 0.740] | 1.011 / 1.027 |
| bilinear 8×8 (`bilinear-8x8-s1`) | 32 | 2† | 458.7 | 444.0† | ≤ 0.963 and ≤ 0.973† | 1.023 / 1.036 |

† No 8×8 attempt of `guard` was clean: all four, in `23739db59d3e` and its re-read `2bfa155ccb58`, were flagged for busy SMT siblings (up to 24%). The two pairs listed are the ones whose Z0 attempt was clean. Busy siblings only slow an arm, so a flagged numerator over a clean denominator bounds the ratio from above: 8×8 does not regress. All four pairs put `guard` below Z0 (0.957–0.973, and 0.792 where Z0's own attempt was flagged at 614 s), and its peak stays within 1.04 of Z0's.

Every row returned one basis digest across both arms. The first 32-worker job (`8451efae6be1`) had all ten of its 32-worker attempts flagged for busy SMT siblings: the tmux scope that agent sessions build in was outside the reservation's fence (#2780, fixed in #2781, not yet live in the drain). Pairing those flagged attempts anyway reads 0.77 on held-out 4×12; the re-read (`e582bead7996`) had 19 of its 20 attempts clean and gives the 0.730 above.

**Against #2725.** #2757 read #2725 at 0.986 of Z0 on held-out 4×12 at 32 workers and 0.998 at 8, so the guard accounts for nearly all of this: about 0.74 and 0.88 of #2725. The 2.46 s it saves at 32 workers is more than the 1.43 s of tail-alone wall #2757 measured on top of #2725. That wall counts only the stretches where one row computes alone. A refused head also makes rows wait while several tails are computing, and those waits go too, so the census's figure was not a ceiling (#2757's note says so).

**The guard screen.** `guard` ÷ Z0 over the 72 cells by the M49 protocol (`tools/guard_protocol.py gate`, floor `research/2752-baseline/floor.json`), publication jobs `0eb18e25bd52`, `fa5a2b086071`, `3015781056e4` and `c20b1cc03f6a`, and the layout read `44fd05fbb9c0`. All 72 cells pass, with geometric means 0.9912, 0.9899 and 0.9962 at 1, 8 and 32 workers against the limit of 1.01. Busy siblings kept eco-13 at 32 workers short of clean pairs through two re-reads; the third (`c20b1cc03f6a`, 8 repetitions) completed it at 1.005 [0.993, 1.010] over 9 pairs. The two cells the screen sent to a layout read pass there: eco-13 at 1 worker at 1.007 [1.004, 1.012] layout-averaged (9 repetitions, limit 1.029) and mq-full-12-s0 at 32 at 1.012 [1.009, 1.023] (limit 1.039). The table is [`research/2758-column-guard/gate.md`](../../research/2758-column-guard/gate.md).

**Gate.** Held-out 4×12 at 32 workers is at or below 0.85 of Z0, with the guard and #2725 together. Bilinear 8×8 does not regress (above). The guard is adopted as the ranked pass's default; it has no option to turn it off, because by §2 it changes no row.

## Limits

- The argument covers the one-row ranked pass, the only one that publishes heads. The band code reaches no head.
- The guard is sufficient; §2 names the two cases where it still refuses a head that would have served.
