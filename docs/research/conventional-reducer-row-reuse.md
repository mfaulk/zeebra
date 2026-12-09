# Run-persistent column identities for conventional F4: the reducer-row reuse census (#1419)

**Verdict:** superseded by [the pinned handover read](m37-handover-64-bit.md) for the gated prototype. The count of reusable rows still stands.

**Status:** count and design note done. The count half of the prototype gate is met on all four
families. The prototype is **deferred, not built**: the issue's other condition, #1417, is still
open, and even a free symbolic stage would not make the conventional leg competitive on these rows (§5).
**Measured at:** `a7c50bba` (on `0760db62`; the same example is `0713b5a8` after a rebase onto `4b7e7fc8`), `cargo build --release --example reducer_row_reuse_census` with thin
LTO and 16 codegen units (binary sha256 prefix `438f75bd0dc8f7c8`), rustc 1.95.0, Apple M4 Pro
laptop, one worker, one process at a time. The row and term counts are deterministic and do not
depend on the machine or the field (`laptop-dev`). Every time in §4 is an **unpinned development
figure**, taken while other sessions were building.
**Data:** [`research/1419-reducer-row-reuse/`](../../research/1419-reducer-row-reuse/README.md).
**Related:** #1075 ([`adjacent-round-reuse-census.md`](adjacent-round-reuse-census.md), the same
reuse on the signature engine), [`m30-symbolic-cost-model.md`](m30-symbolic-cost-model.md) (#859),
`docs/MILESTONE-F4-OPTIMIZATION.md` §7.2.3.

## 1. Answer

- **Most of conventional F4's reducer rows were already built by the batch immediately before**:
  77–86% of them, under the same `(element, multiplier)`, on Eco-12, Chandrasekhar-H 11, Katsura-12
  and MQ-11 (`mq-full-11-s0`). On Eco-12 that is 117,440 of 149,040 (78.8%). grobx's own count on
  its own trajectory is 121,375 of 161,666 (75.1%).
- **Those rows hold 42–63% of all the terms symbolic preprocessing builds.** Pair rows almost never
  repeat (0–195 per run), and they carry 18–39% of all terms.
- **A run-wide table with a one-batch buffer would save 4–25% of the symbolic stage.** That figure
  comes from an observer-side model of the term loop, timed on the laptop (§4). The signature engine's
  flat buffer, which is the same mechanism, measured 0.64–0.86× of its stage (#1075 §6).
- **§7.2.3's older count still holds, and is higher at panel size**: 76–86% of reducer rows had been
  built in *some* earlier batch, against 29–95% on the small corpus. Its rejection does not carry
  over, because it rejected a different mechanism (§3).
- **Verdict: no prototype now.** See §5.

## 2. Census

Exact conventional F4, default options, one worker, serial closure, grevlex, at 2³¹ − 1. The same
run at Goldilocks gives identical counts on every row. Every matrix row is keyed by
`(basis_index, multiplier)` from the batch observer, before elimination. The census checks its
"any earlier batch" column against the run's own `CacheMode::Count` counter (`reducer_rows_reused`)
and asserts that no basis element changes between batches. Since the basis is append-only, a repeated
key is the same polynomial.

| Row | Batches | Reducer rows | Built in the batch before | … as a reducer there | In any earlier batch (`Count`) | Reducer terms reusable | All row terms reusable | Median batch |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 23 | 149,040 | 117,440 (78.8%) | 77.8% | 84.0% | 77.1% | 63.0% | 71.6% |
| Chandrasekhar-H 11 | 11 | 118,268 | 91,583 (77.4%) | 75.8% | 75.8% | 69.9% | 42.3% | 67.2% |
| Katsura-12 | 12 | 186,786 | 153,177 (82.0%) | 80.5% | 80.6% | 80.7% | 53.9% | 68.4% |
| MQ-11 | 12 | 49,833 | 42,757 (85.8%) | 85.5% | 85.5% | 83.5% | 51.7% | 78.8% |

"Built in the batch before" counts any row of batch *k* − 1, which is what grobx reuses (its
`MANUAL.md`, *Rows from the basis alone*). Up to 1.6 points of it are rows that were pair rows in
batch *k* − 1. On Chandrasekhar-H that is why the adjacent count exceeds `Count`'s reducer-only
count. The median is taken over the per-batch shares.

| Row | Pair rows | Pair rows built the batch before | Columns (all batches) | Columns that were columns of the batch before | Peak one-batch buffer (ids) | Peak live entries | Run-wide monomials |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eco-12 | 12,990 | 195 | 172,510 | 78.2% | 3,824,489 | 4,136,928 | 25,612 |
| Chandrasekhar-H 11 | 31,668 | 0 | 150,866 | 72.2% | 5,063,082 | 5,072,099 | 36,767 |
| Katsura-12 | 16,211 | 0 | 211,571 | 81.1% | 10,449,583 | 13,194,834 | 39,602 |
| MQ-11 | 10,365 | 0 | 71,300 | 82.6% | 6,739,349 | 7,021,912 | 12,411 |

**Where the reuse is.** It comes in two shapes, and both are a property of batching:

- **Katsura-12 and MQ-11 run one batch per degree.** The share climbs with the degree, from 0–34% at
  degrees 2–5 to 92–100% at degrees 10–13. A degree-*d* closure needs reducers for the same tail
  monomials the degree-(*d* − 1) closure needed, plus a new layer on top.
- **Eco-12 runs several batches per degree.** The small follow-up batches at a degree (10–175 pairs)
  repeat 88–100% of their reducers. The first batch of each new degree repeats 21–55%. Batch 22
  (degree 9, 151 pairs) builds 23,766 reducers, and 11,120 of them come from batch 21.

So the count depends on the batch policy. Splitting a degree into more batches raises it, and
merging batches lowers it. #1420 (pair selection and batch policy) moves this number.

## 3. Does §7.2.3's count still hold?

`docs/MILESTONE-F4-OPTIMIZATION.md` §7.2.3 is the older count. The issue cites §7.1.5, but §7.1.5 is
the reducer-block interreduction and §7.2.3 is the reuse count. It measured `CacheMode::Count`'s
repetition rate, meaning built in *any* earlier batch, at 29–95% on the ten-system corpus. On the panel rows the same counter reads 75.8–85.5%, so the
recurrence is real and larger at this size. Restricting it to the batch immediately before loses
little: the adjacent count is 94–102% of the any-earlier count. A one-batch buffer therefore
captures nearly everything a run-long store would.

Its *conclusion* does not carry over, because it measured a different mechanism. §7.2.3 stored a
multiple's shifted terms under a hash of `(basis_index, multiplier)` and served them back. Every
served term was then interned in the batch's table as before. It saved only the shift, about 9% of
the closure (#859 §3), and paid a hash and a pointer chase to do so. A run-persistent table stores
the row as **run-wide monomial ids**. That skips the shift, the hash *and* the probe-and-insert,
which together are 87–94% of the closure (#859 §3: probe and insert 74–81%, hash 4–5%, shift 8–9%).
This is the gap #1075 measured on the signature engine: a flat buffer of run-wide ids made its
symbolic stage 0.64–0.86×.

## 4. The share of symbolic time spent building them

Two estimates. Neither is a bench-host read.

**From the counts.** The reusable rows hold 42.3–63.0% of all row terms. #859 puts per-term work at
87–94% of the closure on Eco-12, MQ-11 and Katsura-11. That gives **about 37–59% of the symbolic stage**
spent building rows the batch before had built.

**From the model** (`--model`). For every batch, the observer replays the row-building term loop
twice over the same rows in the same order, alternating which goes first:

- **build**: shift each term and intern it in a batch-local table, which is the shipping inner loop;
- **reuse**: a row the batch before built under the same key is read back from a flat buffer of
  run-wide ids. Every other row is shifted and interned in a run-wide table. Columns are marked in a
  bitmap over the ids, and the buffer is rewritten for the next batch.

| Row | Field | Symbolic stage ms | Model build ms | Model reuse ms | Saving ÷ stage | Stage, if the saving held |
|---|---|---:|---:|---:|---:|---:|
| Eco-12 | 2³¹ − 1 | 304 | 143 | 89 | 0.177 | 0.82× |
| Eco-12 | Goldilocks | 312 | 147 | 94 | 0.167 | 0.83× |
| Chandrasekhar-H 11 | 2³¹ − 1 | 288 | 136 | 120 | 0.056 | 0.94× |
| Chandrasekhar-H 11 | Goldilocks | 299 | 141 | 128 | 0.044 | 0.96× |
| Katsura-12 | 2³¹ − 1 | 504 | 319 | 216 | 0.205 | 0.79× |
| Katsura-12 | Goldilocks | 565 | 355 | 248 | 0.189 | 0.81× |
| MQ-11 | 2³¹ − 1 | 253 | 180 | 118 | 0.245 | 0.75× |
| MQ-11 | Goldilocks | 287 | 190 | 134 | 0.197 | 0.80× |

The model's build loop is 47–71% of the measured stage. It leaves out the divisor search, the queue,
the covered checks and the handle record. Weighted by term share, the reusable rows account for
about 20–37% of the stage on this laptop. That is lower than the count-based estimate. The model's loop is
leaner than the shipping closure's per-term work, and this laptop is not the machine #859 measured. The **saving** is smaller
again, 4–25%: a served term still costs a buffer read, a bitmap test and a write into the next
buffer. Chandrasekhar-H saves least. Its reusable rows hold only 42% of the terms, and its many long
pair rows are built either way. In batches 4–6 of Katsura-12 and MQ-11, where pair rows dominate
the terms, the reuse loop is no faster than the build loop, and sometimes slower.

## 5. Gate and verdict

The issue's gate has two conditions: at least half the reducer rows reusable on two families, and
#1417 not having ruled out a conventional leg.

- **The count condition is met on all four families**, at 77–86%.
- **#1417 has not reported.** It is open and claimed. The issue says plainly that a prototype should
  wait for it.

There is also a ceiling that no reuse mechanism can lift. On the M36 development rows, Monte Carlo
conventional F4 is 2.5–4.6× slower than the exact signature engine (`m36-handover.md` §1, bench
host, 2³¹ − 1, one worker). Its symbolic stage is 26–45% of its wall (`m36-z0-scores.md` §4). Even
an **instant** symbolic stage leaves the leg behind:

| Row | Signature, exact | Monte Carlo F4 | Symbolic share | Leg with an instant stage | Leg with the model's saving |
|---|---:|---:|---:|---:|---:|
| Eco-12 | 1.48 s | 3.66 s | 34–38% | ≥ 2.27 s (1.53×) | −6.7% at most |
| Chandrasekhar-H 11 | 0.93 s | 3.38 s | 39–45% | ≥ 1.86 s (2.00×) | −2.5% at most |
| Katsura-12 | 2.14 s | 9.85 s | 26–28% | ≥ 7.09 s (3.31×) | −5.7% at most |
| MQ-11 | 1.70 s | 5.36 s | 21–27% | ≥ 3.91 s (2.30×) | −6.6% at most |

These are derived figures. They combine bench-host walls with the bench-host stage shares, read at
the 64-bit primes, where the 2³¹ − 1 shares "barely move" (`m36-z0-scores.md` §4), and with the
laptop model's saving. They bound the effect. They are not a prediction of it.

**No-go now, with the counts on record.** Build the prototype when one of these holds:

1. #1417, or a later handover read, reopens a conventional leg on a family; or
2. the dispatcher keeps a family on conventional F4 (wide degree spread, small systems, graded-lex)
   whose symbolic share is above about 30% and whose adjacent count is above 50%. This census can
   check the second figure on any catalog row in about a minute.

## 6. Design note: what a run-persistent column identity costs here

The barrier is the one `src/grobner/f4/symbolic.rs` records on `ReducerCache`: a built sparse row's
column indices are relative to its batch's column set. A run-persistent identity removes that
barrier by numbering **monomials** for the run. A kept row is then a list of monomial ids, never a
list of columns.

**The table that outlives the batch.** The signature engine already has one: `sigf4::table::MonomialTable`
(#971). It uses an additive hash, so a product's hash is two words added and is never recomputed.
Each entry carries the batch it was last seen in (`stamp`) and its first-occurrence index in that
batch (`local`). Ported to conventional F4, it replaces the batch-local interner in
`symbolic_seeded`'s serial closure and in `symbolic_intern`'s step merge. With the stamp, each batch
still hands out first-occurrence handles, so `Preprocessed::monomials` and `term_handles` keep their
meaning. Matrix construction does not change, and a prototype can be checked with `==` on
`Preprocessed`, as the `symbolic_intern` tests already do. Size: 12k–40k monomials over the whole
run on these rows, so 0.6–2.5 MiB at 48–64 bytes per entry. The batch-local interner it replaces is
0.7–1.7 MiB per batch (#859 §3).

**The remap per batch.** Columns are sorted by monomial in `MacaulayMatrix::build_measured`
regardless, and the handle-to-column map is an array either way. Nothing changes there. The new
work per batch is a stamp bump in place of a cleared table, and per kept term one buffer read and
one stamp test in place of a shift, a hash and a probe. Kept rows still walk the closure, because a
column a kept row brings in still needs its reducer found. Divisor results could also be cached per
run-wide id, as the signature engine does, but 72–83% of columns repeat and divisor search is
1–8% of the closure (#859), so that is a second-order gain.

**The live-entry charge for kept rows.** A one-batch buffer of every row peaks at 3.8–10.4 M ids:
0.79–1.0× the run's peak live entries in count, but 4 bytes against 16 per entry, so 15–40 MiB. A
reducer-only buffer is a little smaller, since pair rows are reused 0–195 times per run. It is live
through the next batch's elimination, so it must be charged against `max_live_bytes` like the step
scratch `symbolic_intern` already charges (#872). It must also be bounded: a row past the cap is
built and not kept, exactly as #1075's flat buffer does with its 2²⁶-id cap. The M36 probabilistic
arm already stops on the shipping budget on 15 of 36 rows, so this charge can turn a completion into
a refusal and is not free.

**"The result is a function of the input and the options."** This is kept, for the same reasons
#1075 gives. A kept row is the same polynomial, because basis elements are append-only and never
change: the census asserts this on every batch, and #1075's `FlatCount` checked it term by term. A
miss is always recoverable by rebuilding, so a cap or a cleared buffer cannot change a result.
Column order comes from the monomial sort, so the matrix is identical and the basis digest with it.
The cross-batch state has to be an explicit argument, and `ReducerCache` is already that argument
(it carries `InternScratch` from batch to batch). Two risks need tests and not just argument. First,
the parallel symbolic merge must give the same first-occurrence handles when some rows arrive as
ids and not as terms. Second, any path that rebuilds `MonicBasis` mid-run must invalidate the buffer.
A mid-run interreduction such as #1422's (measured and rejected) would be such a path, and so would grobx's degree-1 inter-reduction
(its `MANUAL.md`, *The basis inter-reduced*).

**What a prototype would be.** Port `MonomialTable` and #1075's flat buffer (lookup by lead id,
validated by batch and element) into the serial closure, behind an off-by-default research option.
Its test is the basis digest unchanged and `Preprocessed` identical to shipping, batch by batch, on
Katsura-6, Cyclic-5 and one of these rows. The same test with the element check removed must fail.

## 7. Limits

- **The exact route, not the Monte Carlo leg.** The observer entry point refuses Monte Carlo
  options. Symbolic preprocessing is the same code on both routes, and reducer keys depend on the
  pairs and the leads, which the two routes share. The tails can differ, because the routes reach
  different echelon forms (`MILESTONE-F4-OPTIMIZATION.md` §7.1.6), so the term counts are the exact
  route's.
- **One worker, serial closure, default batching.** The keys do not depend on the worker count. The
  batch policy changes them (§2).
- **The model is not a prototype.** It times the term loop alone, in the observer, with warm basis
  terms. #1075 is the evidence that the real mechanism behaves like it.
