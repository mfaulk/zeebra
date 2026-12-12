# A monomial table many workers read and one thread writes (#1653)

**Verdict:** adopted. Deferred round lookups qualified for the [team symbolic build](1652-parallel-symbolic.md), with the shipped lookup path at one worker.

**Status:** built and tested 2026-12-05. **The gate was read twice. It FAILED as first built
(§8) and PASSES after the one corrective iteration plan §8 allows (§9), and the two reads do not
measure the same thing in the reader clause.** First read: the 8-worker replay is 2.9× to 4.7×
the one-thread replay on all four gate rows, and one deferring reader alone is 1.048× the shipped
table on Eco-13 and 1.039× on dense MQ-12 against a rule of 1.03. Second read, with one worker
dispatched to the shipped lookups: 2.67× to 5.39× at 8 workers, and the one-worker arm is 0.994×
to 1.000× of the shipped table, because it is the shipped table. The table, its tests, the lookup traces and the replay harness are in the
tree behind two research features. The engine does not use any of it: the shipped one-worker path
is the shipped table, unchanged. M40's gate for this step ("S's step 1",
`docs/MILESTONE-SERIAL-STAGES.md` §6) is a bench-host read; §7 is its recipe and §8 and §9 the
reads.

**Measured at:** `af100566` (tag `measured/1653-round-table`: `main` at `4851f729` plus this
work). `examples/table_screen` built `--release --locked --features research-table-rounds` (Thin
LTO, 16 codegen units, x86-64-v3), `CARGO_INCREMENTAL=0`, from a `git archive` in an empty target
directory; binary SHA-256 `a01c81e4d81927b1…`. §2 and §4 are counts, deterministic but for §4's
last column. The traces were captured by `examples/m34_matrix` built at the same
commit with `--features research-table-trace,m34-narrow-shapes`.

§8 is the same commit rebuilt by the same recipe for #1652, to the same binary SHA-256; `bench-job`
`b2b3c5c65cc3`.

§9 is measured at `3fed41c7` (tag `measured/1652-round-table-dispatch`: `main` at `5ff38a3e` plus
the dispatch and its test), `examples/table_screen` built by the same recipe from a `git archive`
in an empty target directory; binary SHA-256 `63f81a0a748af8f6…`; `bench-job` `d796206fcdd4`. The
traces are §8's files: the trace format and the recorder did not change, and the job checks each
against `traces.sha256`.

**Mode:** §8 and §9 are the gate reads: each a dev-mode `bench-job` on the bench host, CPUs 8-15
under a CCD-scoped reservation, five processes, none flagged as contaminated. §5 is a development read and
no gate's. The shared 64-core host under other sessions'
load (load average 10 to 30), `taskset -c 40-47`, one process, not reserved, not queued. Its
ratios are indicative; a ratio within 0.05 of a threshold says nothing either way.

**Origin:** M40 package S, step 1's laptop half. The census
([`1636-symbolic-census.md`](1636-symbolic-census.md)) found the stage is 99% lookups of
monomials the table already holds.
**Data:** [`research/1653-table-rounds/`](../../research/1653-table-rounds/README.md).

## 1. The decision: readers defer, one thread merges

The two designs #1653 names are a short exclusive section at each insert, and no insert at all
while a round is read with the inserts merged afterwards. This is the second.

- **The counts allow it.** On the four gate rows 0.02% to 0.05% of lookups insert and 0.09% to
  0.35% are a batch's first sighting of a column. Those are the only lookups that change the
  table, so the merge is on that share and the readers hold the rest.
- **An exclusive section does not give serial ids.** Run-wide ids are handed out in lookup order
  and a batch's local ids in first-sighting order. Workers that insert as they go hand them out
  in arrival order, so every id would need renumbering afterwards, and the table's slots would
  differ from the serial table's in any case. The merge makes the same inserts in the same order
  as one thread, so there is nothing to renumber.
- **It needs no primitive.** A reader takes `&self`. The table has no atomic, no lock per lookup
  and no `unsafe`; the borrow checker is the proof that no reader sees a write. The shared state
  of the replay's team is one `RwLock` taken once a piece by each worker.

## 2. What the census could not see: a round's own columns

A reader cannot answer a lookup of a column the batch first holds in the round being read: the
first sighting is a write. The census counted first sightings. It did not count the later lookups
of the same column in the same round, and they are a tenth to a third of all lookups:

| Trace | Lookups | Inserts | First sightings | Repeats of a round's own columns |
|---|--:|--:|--:|--:|
| Eco-13 | 60,655,021 | 27,899 | 209,669 | 16.57% |
| Katsura-13 | 109,164,655 | 30,890 | 144,608 | 9.77% |
| Chandrasekhar-H 13 | 153,352,030 | 45,593 | 238,562 | 19.63% |
| dense MQ-12 | 64,204,629 | 12,845 | 56,889 | 34.13% |
| Noon-9 | 11,921,953 | 161,785 | 514,238 | 21.25% |

Lookups, inserts and first sightings equal the census's on every row. A reader of a whole round
defers all of the last column, each one a probe of the table and then of the worker's own list,
and the first build read 1.08× (Eco-13) and 1.42× (MQ-12) of the shipped table on one worker.

**A round is therefore read in pieces.** The first piece is 16,384 terms and each later one four
times the one before; each is read and merged before the next, so a later piece finds the
earlier ones' columns held. §4 has what that leaves deferred.

## 3. How the ids stay the serial table's

The serial stage changes the table at the first lookup of a monomial the table or the batch does
not hold, and nowhere else. The merge makes exactly those lookups in the serial order:

1. A piece's rows are dealt in contiguous chunks. A worker lists a monomial at its first lookup
   of it in the chunk, and gives the term a placeholder.
2. One thread walks the chunks in row order, and each chunk's list in listed order, and makes
   each lookup with the shipped `intern` and `local`. The first entry met for a monomial is its
   first lookup in the serial order; a later entry for it, from another chunk, finds it held and
   changes nothing.
3. The workers put the answers in their placeholders.

Any cut into contiguous pieces and chunks keeps that order, so the ids do not depend on the
worker count, the piece sizes or the schedule. Run-wide ids, local ids, the slot array and the
batch's column list come out equal, and the tests compare all four.

One rule is assumed and checked: a symbolic batch multiplies only polynomials whose terms the
table held when the batch began. Every recorded stream obeys it and `Plan::new` rejects one that
does not.

## 4. What one reader defers

`table_screen --counts-only`, default pieces; the full output is
[`counts.md`](../../research/1653-table-rounds/counts.md).

| Trace | Deferred, round whole | Deferred, in pieces | Pieces read | Merge lookups at 8 workers |
|---|--:|--:|--:|--:|
| Eco-13 | 16.86% | 3.61% | 321 | 508,742 |
| Katsura-13 | 9.86% | 1.06% | 172 | 292,751 |
| Chandrasekhar-H 13 | 19.77% | 3.11% | 147 | 735,769 |
| dense MQ-12 | 34.21% | 10.35% | 102 | 105,256 |
| Noon-9 | 25.10% | 19.12% | 168 | 663,037 |

The last column is one run's and depends on the schedule: each worker lists a monomial once, so
how many lists hold it depends on which chunks a worker took. It moved by 1% between runs. The
other columns, and every id, do not depend on it.

A piece of fewer than 16,384 terms is not worth a wake-up, so a round below that is built by
the shipped lookups on the calling thread.

## 5. An indicative read (not the gate)

Whole replay (rows, merge, column sort), median over five rotated rounds of one process.

| Trace | shipped | rounds@1 | rounds@8 | rounds@1 / rounds@8 | shipped / rounds@8 | rounds@1 / shipped |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 886 ms | 991 ms | 219 ms | 4.51 | 4.03 | 1.119 |
| Katsura-13 | 1628 ms | 1741 ms | 364 ms | 4.82 | 4.52 | 1.067 |
| Chandrasekhar-H 13 | 2475 ms | 2673 ms | 531 ms | 5.01 | 4.65 | 1.078 |
| dense MQ-12 | 710 ms | 745 ms | 245 ms | 3.07 | 2.89 | 1.035 |
| Noon-9 | 258 ms | 298 ms | 182 ms | 1.63 | 1.42 | 1.191 |

- Eco-13, Katsura-13 and Chandrasekhar-H 13 read between 3.1× and 5.4× against either
  one-thread arm in every process run. Dense MQ-12 read between 2.5× and 3.2×: this machine
  cannot say which side of 2.5 it is on.
- `rounds@1` over `shipped` is not readable here. One binary read Eco-13 at 0.97 and then at
  1.11 in consecutive processes, and the gate rows ranged from 0.94 to 1.13 over the session.
  The table above is one process and its last column carries no verdict. The 1.03 rule needs
  the bench host. If it fails there, the engine's one-worker path is unaffected: at one worker
  the stage would keep the shipped lookups, which is what `--min-terms` already does for a
  narrow round.
- The merge is 1 to 8 ms of a replay. The serial part that remains at 8 workers is the column
  sort (12% to 52% of the 8-worker replay), which is not the table's and is #1652's to place.
- Noon-9 is not a gate row. Its rounds are narrow (19 a batch, 32 terms a row) and 4% of its
  lookups are first sightings; it gains least.

## 6. What the replay does not cover

- **The reducer searches.** A reducer row begins with a search of the engine's basis for the
  column's divisor. The trace records that a search happened and not what it cost; the replay
  skips it. The census counted one search a first sighting. A pass of this screen is therefore
  the table's and the rows' alone, where #1652 asks for the searches too. #1669 is the work to
  replay them; until then #1652 step 2 times them in the engine.
- **Adjacent target rows with one multiplier** are one row in the trace, so the replay has
  slightly fewer rows than the census. Terms and lookups are equal.
- **Interreduction batches** use the table's bare `local` and are replayed on the shipped
  lookups, outside every clock.
- **ThreadSanitizer was not run.** The installed nightly has no `rust-src` for `-Zbuild-std`.
  The table has no `unsafe` and no atomic; the team's shared state is safe Rust (`RwLock`,
  `Mutex`, `Condvar`, atomics for the phase counter), and the contention test runs 16 workers
  over twelve replays.

## 7. The bench-host screen

Build from a `git archive` of the commit above into an empty target directory, then:

```sh
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=<private target>
E=$CARGO_TARGET_DIR/release/examples
cargo build --release --locked -j24 --features research-table-trace,m34-narrow-shapes \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify $E/m33_qualify --out catalog.json
cp $E/m34_matrix m34_trace
python3 research/1653-table-rounds/screen.py capture --matrix ./m34_trace --catalog catalog.json \
  --out traces --check
cargo build --release --locked -j24 --features research-table-rounds --example table_screen
python3 research/1653-table-rounds/screen.py manifest --binary $E/table_screen \
  --commit af100566 --agent "$(scripts/agent/zb-claim.sh id)" --traces traces > manifest.json
tools/bench-job submit --unattended manifest.json
python3 research/1653-table-rounds/screen.py verdict <job directory> --save screen.jsonl
```

The capture is about a minute and is deterministic (`traces.sha256`). The job is five processes
of about 100 s each on eight CPUs: under ten minutes of host time. `verdict` reads the gate as
`screen.py`'s header states it and prints `VERDICT: pass` or `fail`.

The second cargo build replaces the first's library in the target directory; the capture binary
is copied out first for that reason, and the screen binary carries no recorder.

## 8. The gate read (#1652 step 1): FAIL on the reader clause

`bench-job` `b2b3c5c65cc3` (dev mode, CPUs 8-15, CCD-scoped reservation), §7's recipe with nothing
changed: the traces matched `traces.sha256`, the binary matched the header's SHA-256. Five
processes of 94 s, 7.8 minutes of the host; five clean, none flagged. The verdict is `screen.py
verdict`'s, under the reading of the gate in its header. Data:
[`screen.jsonl`](../../research/1653-table-rounds/screen.jsonl), one reply line a process.

| Clause (plan §6) | Read | |
|---|---|---|
| 8 workers at least 2.5× the one-thread replay on two of the four rows | 2.75× to 4.83× on four of four, against either one-thread arm | **pass** |
| Stable across five processes | every process at 2.5× or more on all four rows; the least is dense MQ-12's 2.537 | **pass** |
| One-thread replay of the new table within 1.03× of the shipped table's | Eco-13 1.048, dense MQ-12 1.039; Katsura-13 1.017, Chandrasekhar-H 13 1.014 | **FAIL** |
| **S's step 1** | | **FAIL** |

Medians over the five processes of each process's median over five rounds; `[least, most]` is
over processes.

| Trace | rounds@1 / rounds@8 | [least, most] | shipped / rounds@8 | [least, most] | rounds@1 / shipped | [least, most] |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 3.851 | [3.720, 4.001] | 3.814 | [3.457, 4.016] | **1.048** | [0.960, 1.119] |
| Katsura-13 | 4.708 | [4.438, 4.886] | 4.831 | [4.151, 5.191] | 1.017 | [0.934, 1.060] |
| Chandrasekhar-H 13 | 4.367 | [4.173, 4.606] | 4.613 | [3.977, 4.656] | 1.014 | [0.920, 1.051] |
| dense MQ-12 | 2.858 | [2.597, 2.937] | 2.749 | [2.537, 2.772] | **1.039** | [1.019, 1.087] |
| Noon-9 (not a gate row) | 1.562 | [1.506, 1.674] | 1.388 | [1.361, 1.450] | 1.138 | [1.109, 1.150] |

The reader ratio in each process, in the order they ran:

| Trace | 1 | 2 | 3 | 4 | 5 |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 0.961 | 1.119 | 1.048 | 0.960 | 1.063 |
| Katsura-13 | 0.934 | 1.060 | 1.017 | 0.943 | 1.030 |
| Chandrasekhar-H 13 | 0.951 | 1.051 | 1.019 | 0.920 | 1.014 |
| dense MQ-12 | 1.039 | 1.024 | 1.087 | 1.019 | 1.081 |

- **The fail is the gate's as declared, by 0.018 and 0.009.** It is reported as it reads and
  nothing was re-run or re-cut.
- **Five processes do not resolve the reader to 0.03 on three rows.** Processes 1 and 4 read the
  new table 4% to 8% *faster* than the shipped one on Eco-13, Katsura-13 and Chandrasekhar-H 13
  at once, and processes 2, 3 and 5 read it 1% to 12% slower: the ratio moves with the process,
  across a range four to five times the tolerance. Dense MQ-12 does not share that: all five of
  its processes read slower, 1.019 to 1.087. So MQ-12's miss is the better established of the
  two, and it is the row that defers most (10.35% of lookups, §4).
- **§5 foresaw this arm's fail and what it would mean for the engine**: at one worker the stage
  can keep the shipped lookups, as `--min-terms` does for a narrow round, and the reader's cost
  would then be paid only above one worker, where the first two clauses read it. That is an
  argument about step 2's design. It is not what the gate reads, and the gate is not re-read
  here under it. Whether the reader clause should gate a path one worker would not take is the
  owner's decision (plan §8: a failed go rule returns the package's hours).

**What is left serial at 8 workers.** Medians of the process medians, in milliseconds; the merge
is inside the rows clock.

| Trace | rows@1 | rows@8 | rows alone | merge@8 | sort and renumbering@8 | its share of the 8-worker replay |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 802 | 153 | 5.3× | 5.6 | 63 | 29% |
| Katsura-13 | 1,438 | 233 | 6.2× | 3.7 | 81 | 26% |
| Chandrasekhar-H 13 | 2,244 | 406 | 5.5× | 7.5 | 119 | 23% |
| dense MQ-12 | 666 | 214 | 3.1× | 1.3 | 30 | 12% |
| Noon-9 | 204 | 87 | 2.3× | 11.1 | 96 | 52% |

The sort with its renumbering is the serial remainder on three gate rows. On dense MQ-12 it is
not: the rows themselves stop at 3.1× on eight workers, where the census's bound for them is 8.
That is the memory effect plan §10 named, on the row with the longest rows (1,129 terms a
column).

**What the screen does not cover, and whether it could change the verdict (#1669).** The screen
replays products, lookups, the merge, the sort and the renumbering. It does not replay the
reducer searches, which #1652's text asks for. The census clocked the searches at 3.7% of the
one-thread stage on Eco-13, 2.1% on Katsura-13, 2.8% on Chandrasekhar-H 13 and 1.0% on dense
MQ-12 ([`1636-symbolic-census.md`](1636-symbolic-census.md) §6; a laptop's split build, shares
only).

- **It cannot turn the fail into a pass.** At one thread both arms would run the same searches,
  which adds the same time to both sides of the reader ratio: 1.048 becomes 1.046 on Eco-13 and
  1.039 stays 1.039 on dense MQ-12.
- **It could not have turned the speedup clause into a fail at those shares.** With the searches
  added and given no speedup at all, the medians become 3.45× (Eco-13), 4.37× (Katsura-13),
  3.99× (Chandrasekhar-H 13) and 2.70× (dense MQ-12), and the least process on MQ-12 is 2.50×.
  For fewer than two rows to hold 2.5×, the searches would have to be 19% of the stage or more
  on three rows, five to nine times the census's shares.
- So #1669 is not needed to read this gate. It stays open for what it says: whether a round's
  searches scale on the team is unmeasured.

## 9. The corrective iteration (#1652): one worker takes the shipped lookups, and the gate PASSES

The owner took the one corrective iteration plan §8 allows a package. The gate, its thresholds,
the rows, the five processes and `screen.py`'s rules are §8's, unchanged.

**The change.** `Arm::Rounds` at one worker builds every round on the shipped `intern` and
`local`, as it already built a round below `--min-terms`; two or more workers are as they were.
This is what §5 said the engine build would do at one worker. The lone deferring reader is kept
as `Arm::Reader`, which no worker count takes, so that it stays under test. A test written first
(`test_one_worker_takes_the_shipped_lookups`) holds the one-worker arm to zero reader pieces,
zero deferred and merged lookups, and the shipped arm's work, probe lengths and digest; it failed
at `ae60c9c3` and passes at `3fed41c7`. The shipped table and the engine are not touched.

**What the reader clause measures now, and what it no longer does.** With the dispatch,
`rounds@1` is the shipped path plus one branch a round: the same rows, the same lookups, the
same code. The clause "the one-thread replay of the new table within 1.03× of the shipped
table's" therefore reads that **the design costs one worker nothing**, which is the risk plan
§10 names ("a concurrent table may cost one worker"). It **no longer measures the deferring
reader at one thread**. That figure is §8's and stands: a lone reader is 1.048× the shipped table
on Eco-13 and 1.039× on dense MQ-12. A pass here does not withdraw it; it says the engine build
must not run a lone reader, and the test above is what holds the replay to that.

`bench-job` `d796206fcdd4`, five processes of 87 s, 7.2 minutes of the host; five clean, none
flagged. Data: [`screen-dispatch.jsonl`](../../research/1653-table-rounds/screen-dispatch.jsonl).

| Clause (plan §6) | Read | |
|---|---|---|
| 8 workers at least 2.5× the one-thread replay on two of the four rows | 2.67× to 5.39× on four of four | **pass** |
| Stable across five processes | every process at 2.5× or more on all four rows, against both one-thread arms; the least is dense MQ-12's 2.649 | **pass** |
| One-thread replay of the new table within 1.03× of the shipped table's | 0.994 to 1.000 on the four rows; no process above 1.013 | **pass**, read as above |
| **S's step 1** | | **PASS** |

The gate's speedup clause as written is the first column, the 8-worker arm over the new
one-thread arm. The third column is the same 8-worker arm over the shipped table on one thread,
so that the speedup is not read against a slower baseline; the two agree within 0.07.

| Trace | rounds@1 / rounds@8 | [least, most] | shipped / rounds@8 | [least, most] | rounds@1 / shipped | [least, most] | §8: lone reader / shipped |
|---|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 4.148 | [4.095, 4.391] | 4.144 | [4.068, 4.381] | 0.994 | [0.985, 1.002] | 1.048 |
| Katsura-13 | 5.389 | [5.312, 5.737] | 5.456 | [5.333, 5.712] | 1.000 | [0.991, 1.001] | 1.017 |
| Chandrasekhar-H 13 | 4.834 | [4.620, 4.968] | 4.834 | [4.610, 4.911] | 1.000 | [0.997, 1.013] | 1.014 |
| dense MQ-12 | 2.667 | [2.649, 2.795] | 2.695 | [2.666, 2.757] | 0.996 | [0.986, 1.009] | 1.039 |
| Noon-9 (not a gate row) | 1.488 | [1.399, 1.491] | 1.486 | [1.433, 1.492] | 1.002 | [0.998, 1.003] | 1.138 |

- **Dense MQ-12 is the thin row.** It passes at 2.67× against a bar of 2.5 and its least process
  is 2.649. §8 read the same arm over the shipped table at 2.749, least 2.537. The gate needs
  two rows and has three at 4.1× or more, so the pass does not rest on it; but the build should
  not expect dense MQ's stage to scale as the others do. Its rows alone are 3.0× on eight workers
  here (5.6× to 7.3× on the other three gate rows), the memory effect of plan §10.
- **Two identical arms read within 0.985 to 1.013 of each other in every process.** So the
  instrument does resolve 1.03, and §8's reader ratios, which swung from 0.92 to 1.12 by process
  on three rows, were the lone reader's own behaviour and not the clock's.
- **The 8-worker arm is the code §8 read** and the two sessions put it at 3.81 and 4.14 (Eco-13),
  4.83 and 5.46 (Katsura-13), 4.61 and 4.83 (Chandrasekhar-H 13) and 2.75 and 2.70 (dense MQ-12)
  over the shipped table: a session-to-session spread of up to 13% on a ratio that clears its
  bar by half or more on three rows and by 7% to 10% on MQ-12.
- **Serial remainder at 8 workers**, as §8: the sort with its renumbering is 63, 81, 120 and
  31 ms, which is 33%, 29%, 25% and 14% of the 8-worker replay; the merge is 1.3 to 7.5 ms.
- **`screen.py verdict` prints "Deferred by one reader" as 0.00% for this job.** That column
  reads the `rounds@1` arm, which now defers nothing; §4 has the lone reader's shares.
- **The reducer searches are still not replayed (#1669)**, and §8's bound carries over: at the
  census's 1.0% to 3.7% of the stage, searches given no speedup at all leave the medians at
  3.7×, 4.9×, 4.4× and 2.6×, and add equal time to both sides of the reader ratio.

**Disposition.** S's step 1 passes after one corrective iteration. No further iteration is
available to the package. Step 2 inherits two conditions from this read: at one worker
`Engine::symbolic` keeps the shipped lookups (the one-worker guard and the off-arm rule of plan
§6 will read that in the engine), and the searches are timed there.

## Instrument retired

The research features this note names (`research-table-rounds`, `research-table-trace`) left the
tree in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure
that needs one.
