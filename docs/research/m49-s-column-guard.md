# M49 S: a column-local guard for the ranked pass's second lane, the soundness argument (#2758)

**Verdict:** pending: the argument holds, and the guard is built; the build gate waits on #2757. A head may serve every later row unless a reducer row's signature lies between the head's row and the waiting row **at a column after the head's lead that an earlier batch row leads**. Under that guard every row of the ranked pass ends with the serial pass's row, lead, kind and promotion, as under the current block-wide guard: a head and its final row differ by a combination of the pivots the head's own tail meets, and the waiting row meets each of them at the same column except at the columns the guard checks (§2). The plan's wording, "a column where the head's row reduced by a batch row", cannot be read when the head is published, before its row has reduced its tail; the guard checks every column after the lead that an earlier row leads, a superset known at publication (§3). Built test-first as the ranked pass's default (§4). The 0.85-of-Z0 build gate is read on top of #2757 (§5).

**Status:** the argument and the build are done on a development host; the count and the gate wait on #2757's pinned read.

**Issue:** #2758. Plan: [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 S. Evidence: [`m48-s-census.md`](m48-s-census.md) §3. The guard's origin: [`m46-c-census.md`](m46-c-census.md) §4a.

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

## 5. The count and the gate

Not read yet. A development A/B of the guard against `main` at `70e1ff98` (#2725 in), held-out 4×12 at 8 and 32 workers plus a staged arm at 32, is declared in [`research/2758-column-guard/`](../../research/2758-column-guard/) and submitted as `tools/bench-job` dev job `feadd35e4c1d`. When this note was written it was queued behind another session's publication work and had no attempts. Without the retired one-thread instrument (M48 S census, `04571a22`) it reads the call and elimination walls, not thread-seconds directly. The census's figure is the ceiling: 33.77 of the 34.21 thread-s of finished-row waiting beside the one computing tail sit behind a refused head, and the tail-alone wall is 1.30 s of the 0.12.0 call, 0.87 of Z0 if all of it went. How much of that the column-local guard returns, and whether held-out 4×12 at 32 workers then reads at or below 0.85 of Z0 (`v0.13.0`) together with #2725, is read on top of #2757's pinned A/B. The build gate is not decided on development figures.

## Limits

- The argument covers the one-row ranked pass, the only one that publishes heads. The band code reaches no head.
- The guard is sufficient; §2 names the two cases where it still refuses a head that would have served.
