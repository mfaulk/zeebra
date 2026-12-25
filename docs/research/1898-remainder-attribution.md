# The signature call's remainder on planted MQ, by stage: one mechanism holds it, and the pair loop's team already takes it (#1898)

**Verdict:** reference: a census or count, not a switch ([`m45-a-baseline.md`](m45-a-baseline.md) §4). the 32-worker read is the bench host's. On planted MQ-20 at 8 workers the remainder is 6.6 s at GF(31) and 7.1 s at 2³¹ − 1, and 86% of it is one clock, `criteria`: the syzygy store's inserts in the pair loop, whose whole-bucket compaction (`SyzygyStore::admit`) is serial by omission. `SignatureTuning::pairs_team` (package K, #1874) takes the remainder to 1.4 s at both fields. No stage K does not touch reaches 10% of the 32-worker call, before K or after it, so package N has no first build under the go rule. The two calling-thread ends of elimination together project to 11–16% after K, and their team form is designed here in case they are entered as one term.

**Status:** M43 package N, laptop stage (attribution only), 2026-12-12. No engine code changed.

**Measured at:** Zeebra `b96e1d2e` (`main` after #1919), `m34_matrix` built `--release --locked`
with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and no feature in an empty target directory, rustc
1.99.1. Threadripper PRO 5995WX. **Development figures:** `taskset`-pinned (one worker on cpu 44,
eight on cpus 56–63), no reservation, beside other sessions' compiles and an unpinned comparand
(load average 22–47). A share is a ratio inside one attempt. Three repetitions a cell, medians.
Records, commands and generated tables:
[`research/1898-remainder-attribution/`](../../research/1898-remainder-attribution/README.md).

**Issue:** #1898. Plan: [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §4
package N, §6 *N's go rule*. Follows [`1787-small-field-gap.md`](1787-small-field-gap.md) §8 and
[`m42-t-team-idle-count.md`](m42-t-team-idle-count.md).

## Summary

| Question | Answer |
|---|---|
| **Where is the remainder?** | In `criteria`: 5.6 s of 6.6 s at GF(31) and 6.1 s of 7.1 s at 2³¹ − 1 on MQ-20 at 8 workers. `pairs` is 0.6 s, `selection` 0.3 s, and `extraction`, `update` and `other` are under 0.1 s together (§2) |
| **What is `criteria`?** | Two symbols of the calling thread: `SyzygyStore::admit`, about 4.1 s, and `first_hit`, about 1.8 s. `admit` compacts a whole bucket for every insert that drops an entry (§4) |
| **Serial by nature?** | No. The store's reads commute, its drops can wait, and its writes are ordered only inside one index's bucket. Only the ratio ranks (7 ms) and the order of queue pushes are by nature (§4) |
| **What does K's team take?** | 86% and 88% of `criteria`, 55% and 59% of `pairs`: the remainder goes from 6.57 to 1.37 s and from 7.07 to 1.37 s, and the unstaged call to 0.79 and 0.78 of itself (§2) |
| **Do the seconds move with workers?** | No: every calling-thread stage reads the same at 1 and 8 workers, within 13% (§3) |
| **MQ-20 at 32 workers** | `criteria` projects to 55% and 48% of today's call. After K the call projects to 5.6–6.0 s and 6.1–6.4 s, with no single stage at 10% on both rows (§5) |
| **Go or no-go** | `criteria`: go, and it is K's build. Every stage K does not touch: no-go. Conditional: elimination's two ends as one term after K, and the pair loop's settling after K (§6) |

## 1. What was read

- **Rows.** Planted dense MQ, m = 2n: `mq-dense-{16,18,20}-s{16,18,20}` at GF(31) and at 2³¹ − 1.
- **The route.** `m34_matrix --engine adaptive`, which takes the signature route on all six rows
  with the full team.
- **The lane at GF(31) is forced on**, as `--lane16 --lane16-min-reuse 4`: the small-prime lane
  under #1843's rule, which package L is expected to adopt. It is off by default today, and
  without it elimination is several times longer and every share below is smaller. The row at
  2³¹ − 1 runs at defaults.
- **Arms.** `--stages` without and with `--pairs-team`, and the same two unstaged. `--stages`
  reads a clock per store query, so a staged attempt attributes time and the unstaged call beside
  it is the timing. At 1 and 8 workers on MQ-16 and MQ-18, at 8 on MQ-20, and one staged attempt
  at one worker on MQ-20.
- **A profile.** `perf record -e cycles:u` of one unstaged MQ-20 attempt at 8 workers in each
  field, without and with `--pairs-team`, read for the calling thread's symbols. It is flat: the
  build has no frame pointers and call chains did not unwind.

Every attempt of a row returned one basis digest. The 8-worker calls here, 19.5 s and 28.2 s,
are the bench host's pinned ones at `6f22e1e7` (19.8 s and 28.3 s,
[`1787-small-field-gap.md`](1787-small-field-gap.md) §8).

## 2. The split

**MQ-20 at 8 workers, as a share of the call** (seconds in brackets). `setup` and `settle` are
inside elimination and run on the calling thread at every worker count; the rest add up to the
remainder.

| Stage | GF(31), serial | GF(31), `--pairs-team` | 2³¹ − 1, serial | 2³¹ − 1, `--pairs-team` |
|---|--:|--:|--:|--:|
| `criteria` | 28.2% (5.643) | 5.3% (0.787) | 22.2% (6.089) | 3.5% (0.740) |
| `pairs` | 2.8% (0.561) | 1.7% (0.250) | 2.1% (0.580) | 1.1% (0.237) |
| `selection` | 1.7% (0.332) | 1.9% (0.306) | 1.1% (0.316) | 1.4% (0.305) |
| `extraction` | 0.1% (0.018) | 0.1% (0.018) | 0.2% (0.063) | 0.3% (0.066) |
| `update` | 0.0% (0.006) | 0.0% (0.004) | 0.0% (0.007) | 0.0% (0.004) |
| `other` | 0.1% (0.013) | 0.1% (0.010) | 0.1% (0.016) | 0.1% (0.021) |
| **Remainder** | **32.8% (6.570)** | **9.2% (1.366)** | **25.7% (7.071)** | **6.4% (1.369)** |
| of `pairs + criteria`, on the team | — | 3.4% (0.517) | — | 2.1% (0.460) |
| `setup` | 1.5% (0.299) | 2.1% (0.293) | 2.0% (0.549) | 2.6% (0.562) |
| `settle` | 1.9% (0.390) | 2.7% (0.387) | 1.4% (0.399) | 1.8% (0.393) |
| Symbolic preprocessing | 1.8% (0.359) | 2.9% (0.454) | 1.2% (0.343) | 1.5% (0.330) |
| Elimination | 65.4% (13.10) | 87.9% (13.60) | 73.0% (20.58) | 92.0% (19.81) |
| Staged call, s | 20.04 | 15.42 | 27.85 | 21.52 |
| **Unstaged call, s** | **19.49** | **15.32** | **28.23** | **22.06** |

- **The unstaged call with the team is 0.786 of the serial one at GF(31) and 0.781 at 2³¹ − 1**,
  1.27× and 1.28× at 8 workers. That is K's switch as it stands on `main`, read here only to
  say what is left under it.
- **`--stages` costs 3% on the GF(31) row** (20.04 against 19.49 s) and nothing visible at
  2³¹ − 1; on MQ-16 and MQ-18 at 8 workers it costs 3–22% of a call of 0.4–3.3 s. Its per-query
  clock is inside `criteria`, so that stage's seconds are an upper reading. The team's saving is
  therefore taken from the unstaged calls: 4.17 s and 6.17 s.
- The other cells, MQ-16 and MQ-18 at 1 and 8 workers, are in
  [`tables.md`](../../research/1898-remainder-attribution/tables.md). At 8 workers on MQ-18 the
  remainder is 24.5% of the call at GF(31) and 13.9% at 2³¹ − 1, and 11.5% and 6.1% with the
  team.

## 3. How the shares move

**With workers, the seconds do not.** Each calling-thread stage on one thread and on eight:

| Row | `criteria` | `pairs` | `selection` | `setup` | `settle` |
|---|--:|--:|--:|--:|--:|
| MQ-18, GF(31) | 0.276 → 0.296 | 0.114 → 0.125 | 0.048 → 0.052 | 0.062 → 0.064 | 0.038 → 0.040 |
| MQ-18, 2³¹ − 1 | 0.291 → 0.285 | 0.121 → 0.122 | 0.052 → 0.050 | 0.122 → 0.112 | 0.047 → 0.050 |
| MQ-20, GF(31) | 5.948 → 5.643 | 0.602 → 0.561 | 0.304 → 0.332 | 0.321 → 0.299 | 0.405 → 0.390 |
| MQ-20, 2³¹ − 1 | 6.664 → 6.089 | 0.638 → 0.580 | 0.304 → 0.316 | 0.633 → 0.549 | 0.359 → 0.399 |

The largest move is 13%, on MQ-20, whose one-worker cells are one attempt each under load.
So a stage's share grows as the team shortens the rest: the remainder on MQ-18 at GF(31) is
4.5% of the one-worker call and 24.5% of the 8-worker one. M42 read the same at 32 workers
(bookkeeping 6.29 s at 8 and 5.99 s at 32,
[`m42-t-team-idle-count.md`](m42-t-team-idle-count.md) §2).

**With the size, `criteria` outgrows everything else.** Seconds at 8 workers, GF(31):

| Stage | MQ-16 | MQ-18 | MQ-20 | 16 → 18 | 18 → 20 |
|---|--:|--:|--:|--:|--:|
| `criteria` | 0.063 | 0.296 | 5.643 | 4.7× | 19.1× |
| `pairs` | 0.029 | 0.125 | 0.561 | 4.3× | 4.5× |
| `selection` | 0.015 | 0.052 | 0.332 | 3.5× | 6.4× |
| `setup` | 0.021 | 0.064 | 0.299 | 3.0× | 4.7× |
| `settle` | 0.011 | 0.040 | 0.390 | 3.6× | 9.8× |
| Elimination | 0.294 | 1.359 | 13.10 | 4.6× | 9.6× |
| Elements added / zero rows | 1,271 / 4,539 | 2,593 / 9,611 | 5,175 / 24,443 | | |

Pairs grow with the square of the basis, 4× a step, and `pairs` follows. `criteria` grows 19×
from MQ-18 to MQ-20, twice elimination's rate: the compaction's cost is a bucket's length times
the inserts that drop from it. MQ-18 understates MQ-20, which is why MQ-20 was read at 8 workers
here and not extrapolated from MQ-18.

## 4. Each stage: its functions, and whether signature order forces it

Seconds of a symbol are its share of the calling thread's samples times the unstaged call, an
upper reading where that thread waits; all four profiles are in the record directory.

| Stage | Functions | Serial by nature? | What K's team takes |
|---|---|---|---|
| `criteria` | `Engine::pairs` → `reject_by_syzygy`, `insert_koszul` → `SyzygyStore::insert_counted` → `covering_masked` (`first_hit`), `admit`; and at selection `reject_by_syzygy` and `Engine::rewriter`, under 0.06 s by the profile | **No.** A query the store covered when a block began stays covered; a drop can be a mark until the block ends; a write touches one index's bucket. Only the order of writes inside one bucket is the engine's | 86% and 88%: `pairs_team::read` on the team, `settle_pairs` and `SyzygyStore::end_round` on the calling thread |
| `pairs` | `Engine::pairs`: `gcd_is_one`, `quotient_by_gcd`, `Signature::new`, `Engine::push` | **The arithmetic, no**: a pair is a function of two elements. **The queue's pushes, yes**: ties are broken by arrival order, which `sort_pending`'s stable sort and the duplicate counts read | 55% and 59% |
| `selection` | `Engine::batch`: `sort_pending` (`MonomialOrder::cmp`), the walk over equal signatures, the targets assembled | **No**: a stable sort, and groups that write nothing ([`1638-serial-stage-census.md`](1638-serial-stage-census.md) §4) | Nothing |
| `extraction` | `finish_batch`, and the batch's matrix dropped | No | Nothing |
| `update` | `Engine::rank`, `Engine::enroll` | **`rank`, yes**: an element's rank is its place among all earlier ones. 7 ms | Nothing |
| `other` | the run loop, `drop(engine)`, certification | — | Nothing |
| `setup` | the head of `Engine::eliminate`: `View::entries` for each target, `LaneRow::from_monic` or `from_shared` for each reducer, `reducer_at` | **No**: a row is a function of its source and its handles | Nothing |
| `settle` | the tail of `Engine::claim` and of `Engine::eliminate`: `ReducerBlock::field_row` → `LaneRow::to_field`, then `Engine::settle` → `SyzygyStore::insert_counted` for each zero row | **The conversion, no. The zero-row inserts, only in their order inside a bucket**: they are the same store calls as the pair loop's | Nothing: another call site of the same store |

**`criteria` is the store's compaction.** In the serial profiles `SyzygyStore::admit` is 22.1%
of the calling thread's samples at GF(31) and 16.0% at 2³¹ − 1, about 4.1 s of either call,
and `first_hit` 9.6% and 6.8%, about 1.8 s. Together, 5.8–5.9 s, they are most of `criteria`
and `settle`, whose clocks read 6.0 s and 6.5 s with the per-query clock in them. `admit` is what #1806 found (`m42-t-team-idle-count.md` §7): an insert
that divides a stored signature sweeps and compacts its whole bucket, three swaps an entry.
#1874 made those drops marks inside a team block. With `--pairs-team`, `admit` falls to 3.3%
and 2.0% of the calling thread, about 0.43 s, and `first_hit` to about 0.3 s.

**What is left of `admit` under the team is probably `settle`.** `settle` reads 0.39 s with the
team on or off and at both fields, though the two fields convert rows from different lanes,
and the row conversion's own symbols (`Vec::from_iter`, `memmove`, the fields'
`word_representation`) are about 0.2 s at most, shared with `setup`. MQ-20 has 24,443 zero rows, each a `SyzygyStore::insert_counted` through the
serial `admit`. A flat profile cannot divide `admit` between its two callers, so this is an
inference, and the first step of any build on `settle` is a clock around that one call.

**grobx.** Its remainder on this row is 1.2 s at 8 workers and 1.1 s at 32 (#1898's table).
Zeebra's with the team is 1.37 s at 8 workers. What grobx does inside its 1.1 s was not read.

## 5. MQ-20 at 32 workers, extrapolated

**Assumptions.** (1) A calling-thread stage keeps its 8-worker seconds at 32: §3, and M42's read
at 32. (2) The 32-worker call with the pair loop serial is the bench host's pinned read at
`6f22e1e7`, 10.2 s at GF(31) with the lane and 12.6 s at 2³¹ − 1, whose 8-worker calls agree
with this read's. (3) With the team, the call is that less what the team saved of the unstaged
8-worker call here (4.17 s and 6.17 s), and the team's step is between a quarter of its 8-worker
wall and all of it. The 32-worker read replaces all three.

| Stage | GF(31), today | GF(31), after K | 2³¹ − 1, today | 2³¹ − 1, after K |
|---|--:|--:|--:|--:|
| Projected call, s | 10.2 | 5.64–6.03 | 12.6 | 6.08–6.43 |
| `criteria` | 55% | in the pair loop's rows | 48% | in the pair loop's rows |
| `pairs` | 5.5% | in the pair loop's rows | 4.6% | in the pair loop's rows |
| `selection` | 3.3% | 5.1–5.4% | 2.5% | 4.7–5.0% |
| `setup` | 2.9% | 4.9–5.2% | 4.4% | 8.7–9.2% |
| `settle` | 3.8% | 6.4–6.9% | 3.2% | 6.1–6.5% |
| `setup` + `settle` | 6.8% | 11.3–12.0% | 7.5% | 14.9–15.7% |
| The pair loop on the calling thread | 61% | 8.6–9.2% | 53% | 8.0–8.5% |
| The pair loop with its team step | 61% | 10.8–18.4% | 53% | 9.8–16.1% |
| `extraction`, `update`, `other` | 0.4% | 0.6% | 0.7% | 1.4% |
| Remainder | 64% | 16–24% | 56% | 16–23% |

Read against the plan's tiers, as projections: the remainder after K is 0.15–0.21 of today's on
both rows (*remainder halved* asks for a half), and the call after K is 1.04–1.11 of grobx's
5.41 s at GF(31) and 0.78–0.83 of its 7.77 s at 2³¹ − 1 (*level at 32* asks for 1.25). M42 read
K's first build at 1.09× and 1.15× at 32 workers before #1874's marks; these projections are
1.69–1.81× and 1.96–2.07× and rest on the 8-worker saving holding at 32.

## 6. Go or no-go, per term

The rule (plan §6): a named term holds at least 10% of the 32-worker call on planted MQ-20 at
both fields and is not serial by nature. At most two builds, the first from the terms K does not
touch.

| Term | 32-worker share, GF(31) and 2³¹ − 1 | By nature? | Verdict |
|---|---|---|---|
| `criteria`, the store's inserts in the pair loop | 55% and 48% | No | **Go, and it is package K's build.** `pairs_team` takes 86–88% of it. N enters nothing here |
| `settle` | 3.8% and 3.2%; after K 6.4–6.9% and 6.1–6.5% | No | **No-go** |
| `setup` | 2.9% and 4.4%; after K 4.9–5.2% and 8.7–9.2% | No | **No-go** |
| `selection` | 3.3% and 2.5%; after K 5.1–5.4% and 4.7–5.0% | No | **No-go** |
| `pairs` | 5.5% and 4.6% | The pushes | **No-go**, and K's |
| `extraction`, `update`, `other` | under 1% together | `rank` | **No-go** |

**No term K does not touch meets the rule, on today's call or on the call K leaves.** Bet B1
said two named terms hold most of the remainder and each has a team form. One mechanism holds
86% of it, it has a team form, and that form is K's switch.

Two conditional entries, both to be decided on the 32-worker read with `--pairs-team`:

1. **Elimination's two ends as one term (not K's).** Package 0 lists matrix build and row
   extraction as two terms, and each fails. The issue lists "matrix construction and row
   extraction" as one item; read that way, `setup` + `settle` project to 11–12% and 15–16%
   after K and pass. A build that removes three quarters of a share *s* gives 1 ÷ (1 − 0.75 *s*),
   which is the adoption bar of 1.10× at *s* = 12%. So: **enter it only if K is adopted and the
   32-worker read puts the pair at 12% or more on both rows.** The projection has GF(31) at the
   edge. §7.1 is its design.
2. **The pair loop's settling, after K (K's files).** The calling thread's part is 0.52 s at
   both fields, 8.6–9.2% and 8.0–8.5% projected; with the team's step it is 10.8–18.4% and
   9.8–16.1%, depending on how the step's wall falls from 8 workers to 32. **Enter it only if
   `pairs + criteria` under `--pairs-team` reads 10% or more at 32 workers on both rows.** §7.2.

If neither condition holds, N ends as this attribution, which the plan's first risk allows for.

## 7. The designs, if entered

Both return the serial engine's store, queue, batches and basis. Neither is built.

### 7.1 Elimination's ends on the team

**Switch:** `SignatureTuning::batch_ends_team`, off; `m34_matrix --batch-ends-team`; ignored at
one worker and under a floor of matrix entries, so a small batch pays no spawn.

**Setup**, `Engine::eliminate` (`src/grobner/sigf4/engine.rs`, the block that ends at
`self.stats.elimination_setup += clock.elapsed()`):

- The targets' rows, `rows.iter().zip(handles).map(|(row, handles)| self.terms_of(row.source).entries(handles, …))`,
  and the lane rows, the three `LaneRow::from_monic` / `LaneRow::from_shared` maps, become one
  claimed loop on `crate::util::team::run`: an `AtomicUsize` hands out row indices and each
  result is placed at its index, as `pairs_team::pairs_of` does for elements.
- The closure borrows `&self.basis`, `&self.inputs` and `&self.input_hashes` (through
  `source_view`), not `self`. `View::entries` and `LaneRow::from_shared` consume their
  columns, so each gains a form that reads a slice.
- **Invariant:** row *k* is a function of `rows[k].source` and `handles[k]` and lands at index
  *k*. No signature is compared; `reducer_at` is filled afterwards on the calling thread.

**Settle**, the loops at the end of `Engine::claim` and of `Engine::eliminate` (the two that
add to `elimination_settle`):

1. On the team, `ReducerBlock::field_row` for every outcome, placed by index.
2. The batch's zero-row signatures are listed in settle order, promoted rows at their `before`
   positions included.
3. `SyzygyStore::begin_round`. On the team, each signature *z* is read against the store as it
   stands: `covering_counted(z)`, and if nothing covers it `dividing_positions(z)`. This is
   `pairs_team`'s `Open` with `pair: None` and the source `ZeroRow`.
4. The calling thread runs today's loop in today's order. For a zero row it counts a refused
   insert as `settle_pairs` does, or calls `insert_in_round(z, ZeroRow, &drops, …)`.
5. `SyzygyStore::end_round`: one compaction a bucket a batch.

**Invariant that keeps signature order:** step 4 is the serial loop, in target order. The round
is sound for the reason K's is: a stored signature is dropped only for a divisor of it, so a
cover found in step 3 is final, and `insert_in_round` reads the round's own entries for the
rest. Nothing queries the store between a batch's settle inserts, since the loop only inserts,
and the pair loop's own round opens after this one has closed. `end_round` keeps each bucket's
order, so the store is the serial inserts' entry for entry.

**Tests:**

- `assert_batch_ends_team_matches_serial`, modelled on `assert_pairs_team_matches_serial`
  (`sigf4/tests.rs`), on its eight systems at 2 to 8 workers, alone and with `pairs_team`: the
  basis, `batch_trace`, `pair_trace`, the store entry for entry with sources, and every counter
  except the scan lengths of `pair_work.zero_row`.
- A store test beside `test_syzygy_store_round_marks_drops_and_matches_serial_inserts`: a
  round of `ZeroRow` inserts in which one is covered by an earlier one of the round and two drop
  the same stored entry.
- An arm of `sigf4::equality_corpus` with the switch on: every digest unchanged.

**Depends on** K's round API as it lands (`begin_round`, `dividing_positions`,
`insert_in_round`, `end_round`); it changes `engine.rs` outside the pair loop.

### 7.2 The pair loop's settling by signature index

**The fact it uses:** a pair's signature and its Koszul signature both carry the winner's index
(`Engine::pairs`; `pairs_team::read`), so one open pair reads and writes one bucket, and so
does a covered pair's re-ask (`Engine::attribute`). #1638 §4 counted the same independence.

**Switch:** `SignatureTuning::pairs_settle_by_index`, off, under `pairs_team`.

1. After a block's read, its `Open` and `Covered` items are listed per index in the serial
   loop's order: element, then position.
2. `SyzygyStore::round_buckets(&mut self)` hands out one `&mut` bucket an index. A team member
   claims whole indices and runs each bucket's items in order (`covering_in_round`,
   `insert_in_round`, `covering_live`), records each item's outcome, and compacts its bucket.
3. The calling thread walks the elements in order and applies the outcomes: the counters, and
   `Engine::push` for each surviving pair.

**Invariant:** the items of one bucket run in the serial loop's order and no item touches a
second bucket, so each bucket's history is the serial loop's. The queue receives its pushes on
the calling thread in the serial order.

**Functions:** `pairs_team::pairs_of`, `settle_pairs`, `Engine::attribute`; in
`sigf4/signature.rs` the per-bucket forms of `covering_in_round`, `insert_in_round`,
`covering_live`, `dropped_in_round` and `end_round`.

**Tests:** `assert_pairs_team_matches_serial` as it stands, with the switch on.

**Count first:** the block's items per index on MQ-20. Planted MQ-20 has 40 indices; if one
holds a quarter of the items the step cannot gain 4×. #1638 read the largest of 12 at 12.6% on
dense MQ-12.

## 8. The bench host's stage

The attribution at 32 workers on MQ-20, with the binaries of this read
(`/buildcache/cargo-target/zeebra-1898`, or rebuilt as the record's README says):

```sh
B=/buildcache/cargo-target/zeebra-1898
P=$B/plain/release/examples/m34_matrix G=$B/gen/release/examples/sig_f4_study
R=research/1898-remainder-attribution
tools/bench-job quiet-needed          # exit 1: nothing to wait for
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-reserve.sh run zb-1898 8-39 python3 $R/run.py $P $G $B/work $B/t/w32.jsonl \
  --workers 32 --cpus 8-39 --repetitions 3 \
  --row mq-dense-20-s20@gf31 --row mq-dense-20-s20@m31
tools/bench-reserve.sh run zb-1898 24-31 python3 $R/run.py $P $G $B/work $B/t/w8-pinned.jsonl \
  --workers 8 --cpus 24-31 --repetitions 3 \
  --row mq-dense-20-s20@gf31 --row mq-dense-20-s20@m31
tools/bench-reserve.sh run zb-1898 16 python3 $R/run.py $P $G $B/work $B/t/w1-pinned.jsonl \
  --workers 1 --cpus 16 --repetitions 1 --arm staged \
  --row mq-dense-20-s20@gf31 --row mq-dense-20-s20@m31
tools/bench-reserve.sh release
python3 $R/tables.py $B/t/w32.jsonl $B/t/w8-pinned.jsonl $B/t/w1-pinned.jsonl
```

The 32-worker session is 24 attempts, about five minutes; the one-worker session about five
more. What it decides: whether `pairs + criteria` under `--pairs-team` is 10% of the call on
both rows (§6, entry 2), whether `setup` + `settle` is 12% (entry 1), and K's own ratio on the
unstaged arms.

## 9. Not settled here

- **Everything at 32 workers** is a projection from 8.
- **`settle` as the store's zero-row inserts** is an inference from a flat profile (§4).
- **The lane.** The GF(31) figures are with the lane under #1843's rule. If L is rejected, N is
  read with the lane forced on both sides (plan §10) and these shares stand; at defaults the
  remainder is the same seconds in a call about three times longer at 8 workers.
- **Symbolic preprocessing** is 0.33–0.45 s on these rows at 8 workers, the size of each stage
  in §6. It is outside the remainder and is #1040's.
- **Other families.** Bilinear's bookkeeping was not K's compaction
  ([`1874-pairs-team-marks.md`](1874-pairs-team-marks.md) §3); nothing here says where its
  remainder is.
- **The guards.** Either design pays a team's spawns on small batches; its floor is a number
  the build has to read.
