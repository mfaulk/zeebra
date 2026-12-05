# A monomial table many workers read and one thread writes (#1653)

**Status:** built and tested 2026-12-05; the gate is not read. The table, its tests, the lookup
traces and the replay harness are in the tree behind two research features. The engine does not
use any of it: the shipped one-worker path is the shipped table, unchanged. M40's gate for this
step ("S's step 1", `docs/MILESTONE-SERIAL-STAGES.md` §6) is a bench-host read and is #1652's to
take; §7 is its recipe.

**Measured at:** `af100566` (tag `measured/1653-round-table`: `main` at `4851f729` plus this
work). `examples/table_screen` built `--release --locked --features research-table-rounds` (Thin
LTO, 16 codegen units, x86-64-v3), `CARGO_INCREMENTAL=0`, from a `git archive` in an empty target
directory; binary SHA-256 `a01c81e4d81927b1…`. §2 and §4 are counts, deterministic but for §4's
last column. The traces were captured by `examples/m34_matrix` built at the same
commit with `--features research-table-trace,m34-narrow-shapes`.

**Mode:** §5 is a development read and no gate's. The shared 64-core host under other sessions'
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
