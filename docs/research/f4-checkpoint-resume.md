# Checkpoint and resume for F4, the signature engine, the Wiedemann conversion and the resultant route (#1228)

**Verdict:** pending. The conventional F4, signature-engine, conversion and resultant implementations are recorded. The overhead measurement remains open.

**Measured at:** `4a1de08b`, 2026-11-29, on a 14-core macOS/arm64 laptop (M4 Pro). One worker,
unpinned, one process at a time; load average 4.3–10.7 from other agents' builds. Default release
profile (`profile=release; opt-level=3; lto=fat; codegen-units=1`), binary sha256 prefix
`d793690520460847`. Peak RSS from `/usr/bin/time -l`. Evidence:
[`research/1228-f4-checkpoint/`](../../research/1228-f4-checkpoint/README.md).

These are development figures. They size the format. They are not a performance claim.

## 1. What was built

`grobner::f4_resumable(generators, order, options, resume)` is conventional F4 with two additions:

- **Capture.** A stop on `max_batches`, `max_wall_time`, a matrix or live-entry budget, an
  observer stop or `max_basis_elements` returns `ResumableError::Stopped { error, checkpoint }`.
  A stop in interreduction also leaves a checkpoint, with no pairs pending.
- **Resume.** Passing that checkpoint back continues the run. The result is the reduced basis of
  the uninterrupted run, element for element.

Nothing changes on any other entry point. `f4_run` takes `Option<&mut Session>`, and every
existing caller passes `None`. With `None`, the added code is a branch at each stop and one
`Option` test before interreduction. The default path takes no snapshot and makes no copy.

### Why the resumed basis is exact

The loop's invariant is that every pair not in the pending set has a standard representation
modulo the current basis. A pair leaves the pending set when it is reduced in a batch whose
candidates have all been appended, or when a criterion proves it redundant. A checkpoint stores
the basis and the pending set and preserves that invariant:

- **Between batches** (`max_batches`, `max_wall_time`, a matrix refusal, an observer stop). The
  batch had been selected and filtered but not reduced. Its pairs go back to the pending set and
  leave the chain criterion's handled set. Pairs the criteria discarded at selection stay
  discarded, because they were proved redundant. The resumed queue then holds exactly the pairs
  it held before selection, and it selects identically, since the heap order is a function of the
  pairs and the schedule (`ScheduledPair::cmp`). So the trajectory is the same as well. The tests
  assert equal `batches`, `step_degrees`, pair, criterion, row-operation, zero-row and reducer-row
  counts.
- **Partway through a batch's appends** (`max_basis_elements`). The candidates already appended
  are in the ideal, and their pairs are pending. The batch's own pairs are represented only once
  every candidate is in, so they go back to the pending set. The resumed run redoes the batch and
  re-derives the dropped candidates as normal forms, which are already reduced, so the trajectory
  differs. The basis does not, because a reduced Gröbner basis is unique.
- **After the loop.** No pairs are left, so the resumed run goes straight to interreduction. This
  state needs a second copy of the basis, made only under `max_wall_time`, the one limit that stops
  interreduction.

### Identity and refusals

A checkpoint records the crate version, the commit when the build was stamped with
`ZEEBRA_GIT_COMMIT`, the field's type name and its −1 (since format version 2, #1532), `N`, the monomial order, the pair criteria and
schedule, and SHA-256 over the generators. Resume compares all of them and refuses the first that
differs with `CheckpointError::Mismatch { what, expected, found }`. It also checks that the stored
basis starts with the call's normalized generators and that every element is monic.

Limits, worker counts and instrumentation are deliberately left out of the identity. None of them
can change the reduced basis, and raising a limit is the main reason to resume.

`hilbert` (any mode other than `Off`) and `monte_carlo` are refused as `Unsupported`. They carry
state the format does not record: selection limits, the count route's certified degrees, deferred
pairs and per-batch seeds. The signature engine is not covered either, because
`f4_resumable` is conventional F4 whatever `graded_engine` says.

### The format

The format is little-endian binary:

1. The magic `ZBF4CKPT` and `CHECKPOINT_FORMAT_VERSION` (2).
2. The identity strings, `N` and the input digest.
3. Thirteen carried counters and the per-batch degree sequence.
4. The basis, with terms in descending exponent order. Each term is `N` u32 exponents followed by
   the coefficient as length-prefixed `Display` text.
5. The pending and handled pair keys, sorted.
6. A flag, then SHA-256 over everything before it.

Coefficients go through `Display` / `FiniteField::from_str` because that round trip is a documented
contract for every field in the crate, extension fields included (`Gf13Pow4` is tested). A binary
coefficient encoding would need a new trait method on every field. `from_bytes` checks the field
and `N` before it parses any coefficient. It bounds every length prefix by the bytes left, so a
corrupt count cannot allocate, and it rejects zero coefficients, unsorted terms, out-of-range or
unsorted pair keys and trailing bytes. `write_atomic` creates `path.tmp-<pid>` exclusively,
retrying with a numeric suffix if the name is taken. It fsyncs the file, renames it over
`path` and, on Unix, fsyncs the parent directory even for a bare filename.

The crate has `serde` but no serde format. The hand-written format adds no dependency. The whole
module, entry point and reader checks included, is about 800 lines.

## 2. Answers to the issue's design questions

**Where the hook lives.** It is a parameter of the main loop. It is not an observer, and it is not
an `F4Options` field:

- `BatchObserver::batch` sees the matrix inputs, not the pair queue or the handled set, so it
  cannot capture resumable state.
- An options field would put a non-`Copy`, non-`Default` resume input on a struct that is cloned
  per batch on the Monte Carlo path, and every existing caller would carry it.
- The separate entry point keeps the shipping path's signature, and `None` makes the capture code
  unreachable.

**What is cheap to serialize.** The basis is almost the whole file. It takes 65–69 bytes per term at
`N` = 12–13 over GF(2³¹−1): 48–52 bytes of exponents and about 17 of coefficient text and prefix.
The pair keys are 16 bytes each and come to under 0.3% of the file on the Katsura-12 and Eco-13
rows (0.9% on Cyclic-7's first stop). Nothing else needs saving. Between batches, `f4_run` holds
the basis, its leading monomials and term counts, the pair queue and the reducer cache. The first
three are rebuilt from the basis. The cache is off by default and only affects speed, so a resumed
run starts it empty.

**Interaction with limits.** Every limit that stops the batch loop leaves a checkpoint, and so
does a stop in interreduction. The one-batch rule for time budgets now counts batches **in the
call**, not cumulatively. Without that, a resumed call under a budget smaller than one batch would
stop before doing anything, and a chain of such calls would never finish. The test
`test_a_time_stop_resumes_and_every_resumed_call_makes_progress` runs that chain under a zero
budget.

**Serialization dependency.** In-crate (see §1). A compact encoding is a stage-3 question. Varint
exponents would take Katsura-12's 48 exponent bytes per term to about 12, and binary coefficients
would save about 9 more. Together that is roughly 3× smaller.

## 3. Sizes on three systems

The checkpoint was taken at ¼, ½ and ¾ of the uninterrupted run's batch count, over GF(2³¹−1)
under grevlex. Each was resumed under the default options, and every resume returned the
uninterrupted basis (`exact` = true in [`sizes.tsv`](../../research/1228-f4-checkpoint/sizes.tsv)).
*Atomic write* is `write_atomic`: serialize, write, fsync, rename and fsync the directory. *Resume*
is the resumed call alone; *Parse* is `from_bytes`, timed separately.

| System | Full run | Peak RSS | Stop | Basis terms | Pending | Checkpoint | of peak RSS | Atomic write | Parse | Resume |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Katsura-12 | 5.10 s | 1013 MB | 3/12 | 22,578 | 407 | 1.5 MB | 0.1% | 16 ms | 11 ms | 5.08 s |
| | | | 6/12 | 745,914 | 2,436 | 48.9 MB | 4.8% | 211 ms | 349 ms | 4.49 s |
| | | | 9/12 | 1,458,571 | 449 | 95.7 MB | 9.4% | 401 ms | 681 ms | 0.95 s |
| Eco-13 | 7.67 s | 1434 MB | 6/26 | 18,560 | 720 | 1.2 MB | 0.1% | 16 ms | 7 ms | 7.77 s |
| | | | 13/26 | 972,984 | 3,383 | 66.9 MB | 4.7% | 276 ms | 443 ms | 6.68 s |
| | | | 19/26 | 1,501,787 | 2,588 | 103.7 MB | 7.2% | 423 ms | 693 ms | 3.81 s |
| Cyclic-7 | 0.07 s | 44 MB | 6/26 | 3,494 | 47 | 0.15 MB | 0.3% | 10 ms | 1 ms | 0.067 s |
| | | | 13/26 | 51,327 | 375 | 2.3 MB | 5.3% | 19 ms | 22 ms | 0.053 s |
| | | | 19/26 | 94,456 | 513 | 4.3 MB | 9.8% | 25 ms | 39 ms | 0.028 s |

What the table shows:

- **A full dump is affordable.** At its largest, the checkpoint is under 10% of peak RSS, because
  the matrices, not the basis, set the peak. An append-only log of batch results would be smaller
  per write, but it would make resume a replay. At these sizes the full dump is simpler and is
  enough.
- **A dump of this size takes about 0.4 s to write atomically.** That is 8% of a 5-second run if
  it is taken once. The cost follows the basis size, not the run time. The issue's bound is under
  2% on runs over ten minutes. At the measured rate of about 240 MB/s, one dump every five minutes
  stays inside that bound up to a checkpoint of about 1.4 GB, roughly 14× Eco-13's largest. Whether
  long rows stay under that is stage 3's bench-host measurement. A per-batch default would not
  meet the bound on rows with many short batches like Eco-13. Stage 3's default should therefore
  be time-based, with a batch count as an opt-in.
- **Resume costs about what is left of the run, plus the parse.** A stop at batch 9 of Katsura-12
  resumes in 0.95 s, against 5.10 s for the whole run. The early quarter points save little because both rows put most
  of their work in the later batches.

## 4. Tests (`src/grobner/f4/checkpoint_tests.rs`)

- **Every batch boundary.** Katsura-4, Cyclic-4 and Eco-5, under grevlex and lex, with
  product-only and all criteria. Each run is stopped at every k from 0 to `batches − 1`, sent
  through the byte format and resumed. The test asserts the same basis as `f4` and the same
  trajectory counters.
- **Chains.** One batch per call on Katsura-5 until the run finishes. A zero time budget on
  Cyclic-5, which passes through an interreduction stop.
- **Partway through a batch.** `max_basis_elements` stops on Katsura-4, under both orders and both
  criteria settings.
- **An extension field.** A `Gf13Pow4` round trip.
- **Refusals.** Another input, order, pair configuration or crate version. A file truncated at
  five points, bytes flipped at three, and a version bump. Another field or variable count,
  refused before any coefficient is parsed. Hilbert and Monte Carlo options.
- **File handling.** An atomic write over an existing file leaves only the new file, and reading
  it back resumes exactly.

## 5. Stage 3: periodic checkpoints and crash resume

`grobner::f4_checkpointed(generators, order, options, schedule)` keeps the checkpoint at
`schedule.path`:

- **Where the write is taken.** A periodic write is taken at the point where a `max_batches`
  stop is taken: after a batch is selected and filtered, before it is reduced. It is the same
  `capture_before_batch` state, written with `write_atomic`, so it needs no new correctness
  argument, and the run continues on its trajectory.
- **When it is due.** At least one batch since the last write, and either `every` elapsed
  (default `CheckpointSchedule::DEFAULT_INTERVAL`, five minutes) or `every_batches` reduced. The
  default is time-based, as §3 recommends. Reading the clock is the only cost per batch.
- **Restart.** On start, an existing file is read and resumed, or refused and left in place.
  At a limit stop the stop's checkpoint is written before returning. A finished run removes the
  file.
- **Failed writes.** A write that fails stops the run with `ResumableError::Write`, which carries
  the checkpoint it could not write. A run that asked for crash protection does not continue
  without it.

**Tests** (`checkpoint_tests.rs`):

- Katsura-5 under both orders with `every_batches` = 1, 2 and 3. An observer reads the file
  before each batch and finds the expected batch count. Every file it sees resumes to the
  uninterrupted basis and trajectory.
- A zero interval writes before every batch but the first.
- Limit-stop round trips, refusal of another computation's file, a failed write, and the stateful
  options refused.
- **The SIGKILL test.** `test_a_killed_process_resumes_from_its_last_checkpoint` re-runs the test
  binary as a child on Katsura-5, which sleeps in each batch so the parent can act between writes.
  The parent kills it with SIGKILL after the first batch's write, at the midpoint and before the
  last batch. It asserts that the file has lost at most one interval, and that the resumed basis
  and counters equal the uninterrupted run's. It is an ordinary unit test, so it runs in PR CI
  and nightly.

**Not measured.** The overhead A/B on a long row (the issue's target is under 2% at the default
interval) needs the bench host.

## 6. Stage 4: the resultant route and the Wiedemann conversion

Nothing in this section was measured. §3's figures are stage 1's.

Both checkpoints count **steps** and share `StepCheckpointSchedule` (a time interval, a step count,
or both), an identity and a file head (`src/grobner/step_checkpoint.rs`). The byte helpers and the
atomic write are §1's. The magics are `ZBRSCKPT` and `ZBWDCKPT`, under
`STEP_CHECKPOINT_FORMAT_VERSION` 1. The identity's field is the type name **and the value of −1**:
`RuntimePrimeField` has one type name for every modulus. F4 checkpoints of format version 1 held
the type name alone and were accepted under another runtime modulus. Version 2 records −1 too
(#1532).

### The resultant route

**State.** The determinants at the abscissae 0, 1, …, k − 1. Each is a function of the input and its
abscissa, so the resumed run interpolates the sequence the uninterrupted one does. The predicted
route needs no phase marker. A falsified prediction's samples are a prefix of the proven route's, so
a run resumed past them repeats only the interpolation and the off-domain check, which are
deterministic, and goes on. The fallback keeps those samples; `bivariate_resultant_predicted` takes
them again.

**Where the write is taken.** Between chunks of samples. A chunk starts at one sample a worker and
doubles until it lasts over a quarter of the interval. A short fixed chunk would undo #598, because
each chunk rebuilds the difference tables. A long fixed one would put hours between writes on the
dense kernel, where one determinant at order 1 458 is 2.3 s
([`structured-sylvester.md`](structured-sylvester.md) §5.5). The chunk lengths come from the clock,
and no value depends on them.

**Not covered.** The subgroup route, whose samples are at other points, and the interpolation.

### The Wiedemann conversion

**State.** At the top of Krylov step k: the attempt's index, the vector `u T^k`, the first k sequence
terms, the moments of the other N − 1 variables, the last prefix recurrence whose closure test
failed, and the two work counters. That is at most `(N + 3) D` elements. The operator is not saved:
the source basis determines it, and rebuilding it is the conversion's existing first stage.
Projections come from a fixed seed, so a run resumed in a later attempt redraws the earlier ones.

**Where it is taken.** On the schedule at the top of any step, at a control stop, on entry to a step
that runs an early-stop closure test, and when the sequence is complete. The newest state is kept
through a rejected attempt, the certificate and the classical fallback, so an error in any of them
returns `Stopped` with the sequence. The resumed run repeats the interrupted stage.

**Why the statistics match too.** Everything after the captured point is a function of the state and
the operator. Operator storage is in the identity because it sets the cell count that decides
adaptive selection and the early-stop budget.

**Why the classical walk is left out.** Its state is the accepted vectors and the span, about
`2 D²` elements: 34 million at the default cap of D = 4 096, or some 600 MB in this text encoding.

### Tests

Both suites (`src/grobner/fglm/checkpoint_tests.rs`, `src/grobner/resultant/checkpoint_tests.rs`)
capture a checkpoint at every step of small runs, send each through the byte format and resume it.
The conversion's compare the basis and the whole `FglmStatistics`, over shape, derogatory and retried
(GF(2)) inputs and an extension field, and stop at every safe point. The resultant's compare the
polynomial and assert that no held determinant is taken again, for two kernels, two concurrencies
and held and falsified predictions. Files cut at every length or with any byte flipped are refused.
Each suite kills a child process with SIGKILL and resumes from its file.

## 7. Stage 4: the signature engine

Nothing in this section was measured. The code is `src/grobner/sigf4/checkpoint.rs`; the engine
itself gains only hooks.

**API.** `sig_f4_resumable(generators, order, options, max_batches, resume)` and
`sig_f4_checkpointed(generators, order, options, &CheckpointSchedule)`, with
`SigF4Checkpoint` and `SigF4ResumableError`. `max_batches` is a parameter, not a `SigF4Options`
field, so the dispatcher's mirror of the options is untouched. With no session the engine pays one
branch per selection round.

**State.** What the main loop carries between rounds: each element's signature and terms, the
queued signatures in queue order with their sources, the syzygy store's signatures by index in
insertion order, the lead-ideal and coprime stop rules' counters, the 31-bit lane's reuse figures,
the matrix entries that pick the team, and 75 cumulative counters. The basis indexes (ratio ranks,
the rewriter's buckets, the lead index) are rebuilt by enrolling the elements in id order, the
sequence that built them. The store is rebuilt by inserting its signatures in order; they are an
antichain per index, so each is kept and none dropped, and the earliest-dividing answer is unchanged.
The monomial table is not saved. Under id-backed terms the elements re-intern their monomials, and
the cached reducer searches start empty; a fresh search finds the same least-ratio element, so only
the lead index's query count differs.

**Where it is taken.** At the top of each round the session records the state as lengths: the
basis's, each queued degree's, plus the round's own entries, the store's signatures and the
counters. A round only appends elements and pairs and removes its own entries, so any stop inside
it (a wall check between elements, the basis limit, live bytes, the observer) is captured as that
round's start and resumes exactly. A batch-limit stop and a periodic write are taken there too.
Under a wall budget or a memory ceiling the state after the last batch is held through the
interreduction, so a stop there resumes with an empty queue; without one nothing is held.

**Identity.** The step checkpoints' head under magic `ZBSGCKPT`, a body version, and the order.
The configuration is `SigF4Options`'s `Debug` text with the limits, the worker count,
certification and stage measurement cleared: those change no batch. The Monte Carlo zero test is
refused. The wall budget's one-batch rule counts the call's batches, as F4's does.

**Tests** (`src/grobner/sigf4/checkpoint_tests.rs`). Katsura-4, Cyclic-4 and Eco-5 over GF(13) and
GF(2³¹ − 1), under grevlex and graded-lex, with the defaults, full terms, and two workers: a stop at
every batch boundary, through the byte format, resumes to the uninterrupted basis with every carried
counter equal and every batch's rows equal. Also: a chain of one-batch calls, a zero wall budget, a
basis-size stop inside a batch, refusals by input, order, configuration, crate version and commit,
files cut or flipped at every byte, periodic writes, a failed write, and a SIGKILLed child process
resumed from its file.

## 8. Not done

- **The overhead measurement** of §5 on the bench host, and of §7's per-round record.
- **The overhead of §6's checkpoints** on a long row, also on the bench host.
- **The modulus in the F4 checkpoint's identity**, for `RuntimePrimeField` (§6, #1532).
- **A compact encoding** (§2) if stage 3's overhead measurement calls for one.
- **Resumable Hilbert-driven selection.** It needs the deferred set and the count route's state in
  the format.
