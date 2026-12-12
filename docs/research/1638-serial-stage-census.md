# Final interreduction and bookkeeping: what waits on what (#1638)

**Verdict:** reference. The census bounds parallel interreduction and bookkeeping.

**Status:** counted 2026-12-05. A count, not a build. Both stages have independent units, and
neither has a dependency chain. Final interreduction's sweep is independent seed by seed, and on
dense MQ-12 the stage bounds at 0.14 of its one-thread time on 8 workers. Bookkeeping's pair
loop reads and writes one shared structure, the syzygy store, and 86–96% of its queries are
answered by the store as it stood before the batch's insertion began; on Chandrasekhar-H 13 the
stage bounds at 0.31–0.39. Applied to M39's 8-worker seconds, each is about 1.4× on its family's
call.

**Measured at:** `0bf2ea14` (tag `measured/1638-stage-census`: `main` at `4851f729` plus the
instrument). `examples/m34_matrix` built `--release --locked --features research-stage-census`
(Thin LTO, 16 codegen units), rustc 1.95.0, aarch64-apple-darwin, `CARGO_INCREMENTAL=0`; binary
SHA-256 `ad410ce761597101…`. The counts of §2 to §5 are deterministic.

**Mode:** every clock is a development read. An Apple M4 Pro laptop, unpinned, one process at a
time, not idle, the least of three one-worker reads, from a build that logs every syzygy-store
call. The clocks give each part's **share** of its stage and no seconds that are quoted. The
seconds in §6 are the bench host's from
[`m39-t-scaling-attribution.md`](m39-t-scaling-attribution.md) §3 (`measured/1609-clocks`, job
`88a6d46ee1f1`), multiplied by a laptop share: an estimate across two machines, not a read.

**Origin:** M39 package T found final interreduction second among the serial stages at 8 workers
on dense MQ and bookkeeping first on Chandrasekhar-H. M40's package N
([`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §4, §6) takes this count as its
go rule.
**Data:** [`research/1638-serial-stage-census/`](../../research/1638-serial-stage-census/README.md);
every figure is in its generated
[`tables.md`](../../research/1638-serial-stage-census/tables.md).

## Outcome

| Question | Answer |
|---|---|
| Does one basis element's final reduction wait on another's? | No. Every seed is swept against rows fixed before the sweep starts. The chain is one deep by construction (§2) |
| How uneven are the seeds? | The largest is 0.2–0.9% of the sweep's products, the largest eight 1.7–7.0%. Eight workers are not held by one seed (§2) |
| Interreduction's bound at 8 workers | 0.138 of the stage on dense MQ-12, 0.170 on Eco-13, 0.236 on Katsura-13, 0.275 on Chandrasekhar-H 13 (§3) |
| What is bookkeeping made of? | The syzygy store's calls in the pair loop: 71% of the stage on Chandrasekhar-H 13 and 63% on Eco-13. The pair arithmetic is 21–27% there, the sort of the pending pairs 7–8% (§4) |
| Do the store's calls wait on each other? | 85.7–96.3% of the queries and 69.1–96.5% of the inserts are settled by the store as the round began. 0.0–4.8% of the queries need an insert of the same round (§4) |
| Bookkeeping's bound at 8 workers | 0.306–0.389 on Chandrasekhar-H 13, 0.219–0.355 on Eco-13 (§5) |
| On the 8-worker call | Interreduction on dense MQ-12: 1.44×. Bookkeeping on Chandrasekhar-H 13: 1.39–1.47×, and 1.12–1.15× on Eco-13. Everything else is 1.02–1.07× (§6) |
| Something already built | With `interreduction_lane` (#1571, off by default) dense MQ-12's interreduction is 0.17 of itself at one worker, which is most of what the team's bound gives it (§3, §7) |

## 1. Rows and method

Dense MQ-12, Chandrasekhar-H 13 and Katsura-13 at 2³¹ − 1, as the issue asks, and Eco-13, the
fourth of M40's kernel rows. Each is read three times at one worker and once at eight. Every
count is the same in all four, and the basis is: `census.py table` asserts it. Neither stage
runs on the team today, so that is what should be seen.

`sigf4::stage_census` puts a clock around each part of the two stages and counts each part's
units. For the pair loop it logs every call on the syzygy store and, when the batch's insertion
ends, replays the log against a copy of the store taken when it began. A replay is clocked as a
block, so no clock sits inside the pair loop.

A **bound** is a stage's time with the units that wait on nothing run on 8 workers, over its
one-thread time. It counts order. It does not count memory: eight workers share one memory
system, and a bound here is not a prediction of a build.

## 2. Final interreduction: nothing waits

`Engine::interreduce_in_columns` builds a closure (each minimal element's row, and a reducer
multiple for each column a lead divides), orders the columns, and sweeps each minimal element's
tail. The sweep's pivots are the closure's rows as built. A seed's own row is taken out of the
matrix when it is swept, and the only rows that could have read it are seeds of larger lead,
which are swept before it. So no sweep reads another sweep's result, and the seeds can be swept
in any order or at once. The order the engine takes is there to free dead rows early.

| Row | Seeds | Reducer rows | Columns | Closure rounds | Sweep's products | Largest seed | Largest 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| dense MQ-12 | 1,463 | 0 | 5,559 | 1 | 556,355,256 | 0.2% | 1.7% |
| Chandrasekhar-H 13 | 8,191 | 0 | 16,383 | 1 | 32,842,314 | 0.4% | 2.8% |
| Katsura-13 | 2,091 | 0 | 6,187 | 1 | 28,584,285 | 0.8% | 5.8% |
| Eco-13 | 1,465 | 3,676 | 7,189 | 6 | 106,391,145 | 0.9% | 7.0% |

On three rows the closure adds no reducer row at all: no lead divides a column of a seed's
tail, the columns that are themselves seeds' leads aside. The matrix is the minimal elements and
nothing else, and the closure is one pass over their terms. Eco-13 is the exception, with 3,676 reducer rows found
over six rounds.

## 3. Final interreduction: parts and bound

| Row | Closure | Order | Sweep | Build | Bound A | Bound B |
|---|---:|---:|---:|---:|---:|---:|
| dense MQ-12 | 1.2% | 0.4% | 93.7% | 4.8% | 0.138 (7.2×) | 0.128 (7.8×) |
| Chandrasekhar-H 13 | 13.4% | 3.7% | 37.2% | 45.7% | 0.275 (3.6×) | 0.157 (6.4×) |
| Katsura-13 | 9.8% | 2.8% | 44.7% | 42.6% | 0.236 (4.2×) | 0.150 (6.7×) |
| Eco-13 | 3.9% | 1.2% | 85.4% | 9.5% | 0.170 (5.9×) | 0.136 (7.4×) |

*Build* is making each reduced row's polynomial. It is per seed and reads only that seed's row.

- **A:** the sweep and the build on the team; the closure and the column order on one thread.
- **B:** A, with the closure's table lookups that do not insert on the team too. 0.1–0.4% of
  them insert. The closure's clock also holds the minimal-basis selection, which B treats as
  the lookups' and should not: B is the loose one, and §6 uses A.

**The lane switch.** `SigF4Options::interreduction_lane` (#1571) sweeps in the 31-bit lane. M38
read it at one worker and left it off: it paid on one family. The same matrix and the same
products, with the switch on:

| Row | Stage, of the field sweep's | Sweep | Build | Bound A |
|---|---:|---:|---:|---:|
| dense MQ-12 | 0.17 | 60.4% | 26.8% | 0.206 (4.9×) |
| Chandrasekhar-H 13 | 0.98 | 30.6% | 46.0% | 0.278 (3.6×) |
| Katsura-13 | 0.77 | 20.7% | 56.1% | 0.268 (3.7×) |
| Eco-13 | 0.44 | 64.8% | 20.6% | 0.226 (4.4×) |

On dense MQ-12 the switch alone takes the stage to 0.17 of itself, on one thread. Bound A takes
it to 0.138 with eight. The two compose: 0.17 × 0.206 is 0.035.

## 4. Bookkeeping: its parts and the store

Bookkeeping is two things a batch. **Selection** sorts the pending pairs of the batch's degree,
and for each distinct signature asks the syzygy store and the rewriter. **Insertion** takes each
new element in turn: places it among the ratio ranks, then visits every older element, and for
each pair that passes the product criterion asks the store whether the pair's signature is
covered and inserts the pair's Koszul signature.

| Row | Sort | Criteria | Rank | Pair arithmetic | Store calls | Stage, laptop ms |
|---|---:|---:|---:|---:|---:|---:|
| dense MQ-12 | 4.7% | 1.6% | 0.4% | 60.0% | 32.2% | 49.9 |
| Chandrasekhar-H 13 | 7.2% | 0.8% | 0.1% | 20.5% | 71.4% | 4,851.5 |
| Katsura-13 | 7.3% | 1.8% | 0.4% | 49.6% | 40.2% | 137.8 |
| Eco-13 | 8.1% | 1.9% | 0.2% | 26.9% | 62.8% | 780.3 |

*Pair arithmetic* is the pair loop less its store calls replayed alone, so it also holds the
census's own logging; the stage's clock in this build reads 3–11% above a build without the
census (`2b69e5e2e46572b5…`, built at `3c2dab93` with `--features research-sigf4`, three reads;
the stage's code is the same at both commits).

**Selection waits on nothing.** Nothing writes the store or the basis while a batch is
selected, so the criteria on each of the 6,496 to 110,232 distinct signatures are independent.
They are 0.8–1.9% of the stage. The sort before them is 4.7–8.1%.

**The pair loop's arithmetic waits on nothing** once the new elements' ranks are known: a
pair's signatures are a function of two elements.

**The store is the only shared thing**, and most calls do not see the round at all:

| Row | Queries | Covered before | Covered in the round | Pushed | Inserts | Covered before | Kept |
|---|---:|---:|---:|---:|---:|---:|---:|
| dense MQ-12 | 933,876 | 96.3% | 0.0% | 3.7% | 170,586 | 96.5% | 3.2% |
| Chandrasekhar-H 13 | 29,908,337 | 85.7% | 4.8% | 9.6% | 6,377,788 | 69.1% | 1.9% |
| Katsura-13 | 2,040,014 | 94.4% | 0.7% | 4.8% | 345,384 | 94.7% | 1.3% |
| Eco-13 | 5,748,708 | 89.7% | 1.1% | 9.2% | 1,698,010 | 81.3% | 1.7% |

*Before* is the store when the batch's insertion began. A stored signature is never uncovered
later, so a query the store before covers has its final answer without reading anything the
round writes, and an insert it covers is refused by a read. What is left is small in count: the
queries only a same-round insert covers, and the 1.3–3.2% of inserts that are kept.

There is no chain here either. An insert does not depend on a query: the engine skips a Koszul
insert when the pair's signature is covered, but then the insert would have been refused. A
query depends on the inserts before it only for which of them, if any, covers it. Asked against
every insert of the round, 5.4% of Chandrasekhar-H 13's pushed pairs (17.0% on Katsura-13) would
be rejected at creation and are today rejected at selection, which asks again. So a round
is three steps: the reads against the store before, the inserts, and the survivors read again.

Two things a build has to keep that a count does not show. The store answers with its
earliest-inserted covering entry, so the order of inserts inside a bucket fixes the rejection
counts by mechanism. And a miss is the expensive call: it scans its bucket. On Chandrasekhar-H
13 reading the 14.4% of queries that pass again costs more than all the queries against the
store before (2,221 ms against 1,876 ms on the laptop).

**By signature index.** The store is one bucket an index, and a call touches its own bucket
only. Each index's calls could keep the engine's order on a worker of their own.

| Row | Indices | Largest index's share of the store's time | Largest two |
|---|---:|---:|---:|
| dense MQ-12 | 12 | 12.6% | 25.0% |
| Chandrasekhar-H 13 | 13 | 27.9% | 53.8% |
| Katsura-13 | 13 | 52.8% | 75.0% |
| Eco-13 | 13 | 78.5% | 94.3% |

That is exact, order and counters included, and it is uneven: one index holds half the store's
time on Katsura-13 and four fifths on Eco-13.

## 5. Bookkeeping: the bound

- **A:** the criteria, the pair arithmetic and the store's reads on the team; the sort, the
  ranks and the store's inserts in order on one thread.
- **B:** A, with an insert the store before covers refused on the team.
- **C:** B, with the sort on the team.
- **D:** the criteria and the pair arithmetic on the team, and each index's store calls in the
  engine's order on one worker. The sort and the ranks on one thread.

| Row | A | B | C | D |
|---|---:|---:|---:|---:|
| dense MQ-12 | 0.238 (4.2×) | 0.187 (5.3×) | 0.145 (6.9×) | 0.180 (5.6×) |
| Chandrasekhar-H 13 | 0.389 (2.6×) | 0.369 (2.7×) | 0.306 (3.3×) | 0.299 (3.3×) |
| Katsura-13 | 0.253 (3.9×) | 0.210 (4.8×) | 0.147 (6.8×) | 0.360 (2.8×) |
| Eco-13 | 0.355 (2.8×) | 0.290 (3.5×) | 0.219 (4.6×) | 0.613 (1.6×) |

On Chandrasekhar-H 13 bound A's serial remainder is the inserts in order (18.3% of the stage)
and the sort (7.2%). B moves little there because the inserts that pass the read are nearly all
of the inserts' time: 715 of 890 ms. D reaches the same 0.30 a different way and keeps the
engine's order, but it is the weakest bound on Eco-13 and Katsura-13.

## 6. On the 8-worker call

The bench host's 8-worker seconds from M39 package T, each stage multiplied by its laptop bound,
nothing else moved.

| Row | Call, s | Interreduction, s | at A | Call gains | Bookkeeping, s | at A | at C | Call gains at A | at C |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| dense MQ-12 | 2.718 | 0.962 | 0.133 | 1.44× | 0.069 | 0.016 | 0.010 | 1.02× | 1.02× |
| Chandrasekhar-H 13 | 9.698 | 0.631 | 0.173 | 1.05× | 4.458 | 1.734 | 1.364 | 1.39× | 1.47× |
| Katsura-13 | 3.995 | 0.354 | 0.083 | 1.07× | 0.182 | 0.046 | 0.027 | 1.04× | 1.04× |
| Eco-13 | 4.874 | 0.254 | 0.043 | 1.05× | 0.795 | 0.282 | 0.174 | 1.12× | 1.15× |

T's table is of M39's Z0, before the band. M40's package A re-reads it, and N's go rule reads
A's table with these bounds.

## 7. What it decides

- **Both stages are targets, each on one family.** Interreduction on dense MQ (1.44× on the
  call at bound A) and bookkeeping on Chandrasekhar-H (1.39× at A, 1.47× at C). Either clears
  N's go rule of 1.10× on T's table.
- **They are level on the call, and differ in what a build is.** Interreduction's is small: the
  seeds are independent as the stage stands, and the sweep and the build are 98% of the stage
  on dense MQ-12 and 95% on Eco-13. Bookkeeping's is a new schedule for the syzygy store, with order
  and counters to keep.
- **Dense MQ's interreduction has a second lever that needs no worker.** The lane switch reads
  0.17 of the stage on dense MQ-12 at one worker on this laptop. By the same arithmetic as §6
  that alone is about 1.4× on the 8-worker call, an estimate from a laptop ratio. It was left off
  under a one-worker, two-family rule; N's rule is the 8-worker call on one family.
- **Bookkeeping also pays on Eco** (1.12–1.15×), where interreduction is 1.05×.
- **Neither moves Katsura** past 1.07×.

*My reading, not a count:* with one build to enter, bookkeeping on Chandrasekhar-H is the one
the count favours, because dense MQ's interreduction can be tried first by reading the switch
that exists at 8 workers.

Not counted here: memory under eight workers; the ratio ranks as a parallel step (0.1–0.4% of
the stage); the pending queue's pushes, which are inside *pair arithmetic*; other primes; and
whether the picture holds on larger rows.

## Instrument retired

The research features this note names (`research-stage-census`) left the tree in #1303. `6f22e1e7`
is the last commit that carried it; build from there to rerun a figure that needs one.
