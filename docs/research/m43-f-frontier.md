# M43 F: the frontier campaign, with grobx and msolve on the same rungs (#1910)

**Verdict:** reference. Zeebra was attempted on all eleven rungs at 32 workers under the selected tier:
nine completed and two stopped at the 4-hour wall (Poseidon2 R_P = 4 at Goldilocks, bilinear
9×9 at BabyBear). On the seven rungs that have a comparand's outcome, **no comparand completed
a rung Zeebra stopped on, and Zeebra stopped on no rung a comparand completed**: both walls are
walls for grobx and msolve too. The comparands' 10 hours ended at rung 7, so rungs 8 to 11
(bilinear 8×8 and dense MQ-16 at Goldilocks, dense MQ-16 at 2³¹ − 1, Feistel-MiMC r10), all
completed by Zeebra, have no grobx outcome and count toward no tier. Every attempt is single;
no time below is a speed claim.
**Status:** M43 package F, finished 2026-12-14. 10.53 of 14 Zeebra hours and 9.93 of 10
comparand hours used; §1 is the declaration as committed before any attempt.
**Measured at:** Zeebra `b49e7e85375617c9de6159e689ab5a7091d96d53` (`main` after the L, K and R
flips; tag `measured/1910-f`), `--release`, `m34_matrix` SHA-256 `0d91743f…`; grobx 0.202.1
`0ac297af`, msolve 0.11.0.
Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39). The mode of each job
is in the records' job table.
**Records:** [`research/1910-frontier/`](../../research/1910-frontier/README.md).
**Issue:** #1910. Plan: [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §1,
§5–§8, §11.4, §11.6. The rung list is package A's ([`m43-a-z0.md`](m43-a-z0.md) §7) with the
two rungs [`m43-rung-inputs.md`](m43-rung-inputs.md) made enterable.

## 1. Declared before any attempt

### 1.1 The tree, the binaries and the routes

- **The tree** is `origin/main` at `b49e7e85`. It holds every route verdict the plan makes F
  wait for: L's small-prime lane on (#2059, [`m43-l-adoption.md`](m43-l-adoption.md)), K's
  `pairs_team` on (#2061, [`m43-k-adoption.md`](m43-k-adoption.md)) and R's
  `sparse_cubic_linear` on (#2078, [`m43-r-adoption.md`](m43-r-adoption.md)). V was rejected
  and changes no default ([`m43-v-adoption.md`](m43-v-adoption.md)). N and M are not waited
  for (plan §9).
- **Build.** `examples/m34_matrix` and `examples/comparand_arm` from a `git archive` of that
  commit in an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build
  --release --locked -j24`. The generators (`sig_f4_study`, `m33_qualify`, `air_chain`) are the
  same archive with `--features research-sigf4` in a second empty directory; they write inputs
  and are timed nowhere.
- **Inputs.** Every row is rebuilt by `tools/campaign_manifest.py`'s `build` and checked
  against its frozen identity in `research/1442-campaign/manifest.json` before it is used: the
  generated rows from the commit's generators, the MinRank row from the pinned gamba fixture
  (`f18c2db3`, SHA-256 `3e39a003…`), the AIR chain from the pinned Plonky3 export
  (`poseidon2_chain.json` `eaf18443…`, the one `m43-rung-inputs.md` §2 rebuilt).
- **Comparands** are M42's pins, as package A ran them: grobx 0.202.1 (`0ac297af`, M40 package
  A's driver build, SHA-256 `9d23bd71…`) with `order: grevlex`, `mode: raw`,
  `exact_reduction: true`, and msolve 0.11.0 (`557470de…`) with `-g 2 -l 2`, both through this
  tree's `comparand_arm` (`comparand-arm-v1`). Guarantee is matched to guarantee: all three
  return an exact basis.

### 1.2 The rungs, the order and the arms

The order is plan §11.6's, which the plan's owner fixed, with package A's and the complement's
corrections: AIR chain height 2 is not a rung (it completes in 12 s at Z0), so the chain's rungs
are heights 3 and 4; MinRank d=3 q=10 has no verified input and is **not attempted**; bilinear
9×9 at BabyBear is entered where the plan has it, before 8×8 at Goldilocks. Zeebra runs every
rung at 32 workers. A comparand's count is the one it was fastest at on the rung below, or on
the nearest row package A read (`m43-a-z0.md` §7); for the two rungs A did not list, the chain's
height 3 takes height 4's counts and bilinear 9×9 takes bilinear 4×12's (grobx 16, msolve 32).

| # | Row | Family | Zeebra at | grobx at | msolve at | Zeebra h | Comparands h |
|--:|---|---|--:|---|---|--:|--:|
| 1 | `poseidon2-rf2-rp4-s0@goldilocks` | Poseidon2 R_F=2, Goldilocks | 32 | 16 | refusal recorded | 4 | 4 |
| 2 | `poseidon2-air-chain-3@babybear` | Poseidon2 AIR chain, BabyBear | 32 | 16 | 32 | 0.1 | 1 |
| 3 | `poseidon2-air-chain-4@babybear` | Poseidon2 AIR chain, BabyBear | 32 | 16 | 32 | 0.2 | 1 |
| 4 | `mq-dense-22-s22@m31` | planted MQ, 2³¹ − 1 | 32 | 32 | 16 | 0.1 | 0.3 |
| 5 | `mq-dense-24-s24@gf31` | planted MQ, GF(31) | 32 | 32 | 32 | 0.5 | 0.7 |
| 6 | `gamba-minrank_d_2_p_2_q_11_r_2-15` | MinRank d=2, GF(32003) | 32 | 8 | 32 | 0.05 | 0.1 |
| 7 | `bilinear-9x9-s1@babybear` | bilinear, 31-bit | 32 | 16 | 32 | 4 | 2 |
| 8 | `bilinear-8x8-s1@goldilocks` | bilinear, 64-bit | 32 | 16 | refusal recorded | 1 | 0.5 |
| 9 | `mq-full-16-s0@m31` | dense MQ, 2³¹ − 1 | 32 | 16 | 32 | 1.5 | 0.3 |
| 10 | `mq-full-16-s0@goldilocks` | dense MQ, Goldilocks | 32 | 16 | refusal recorded | 2 | 0.1 |
| 11 | `feistel-mimc-r10@w59` | Feistel-MiMC, 2⁶⁴ − 59 | 32 | 8 | not entered | 0.1 | 0 |
| | **sum of the estimates** | | | | | 13.55 | 10 |

- **The Zeebra arm** is the default route, `m34_matrix --task gb --engine adaptive` (`--task
  lex` on rung 11, a `T-GB-conv` row), with the selected tier's explicit limits
  (`campaign_manifest.py flags --tier selected`: 4 hours, 256 GiB), `--memory-ceiling`, and
  `--stages --heartbeat`. The staged call costs 1.00–1.04 of the unstaged one
  (`m43-a-z0.md` §4); a frontier row is a completion claim, and the split of a stopped attempt
  is what the issue asks for, so every attempt is staged and its time is labelled so.
- **The comparand arms** are `comparand_arm --arm grobx|msolve --tier selected` at the same
  wall and ceiling, each keeping its directory (`--work-dir`). *Refusal recorded* means the arm
  is run and types the refusal before anything is spawned (msolve at a characteristic of 2³¹
  or more). The pinned grobx driver refused AIR chain heights 1 and 2 at Z0 (`invalid ordered
  variables`); its arm is run on heights 3 and 4 to record what it says there.
- **Rung 11** is a converting row. Its grobx attempt is the driver's lex route, as M42 package A
  read `T-GB-conv` rows, under this tier's limits. msolve is not entered: its bound refuses the
  field and `comparand_arm` reads `T-GB` rows only.
- **Clocks.** Zeebra's `call_ns`. A comparand's is its engine's own (grobx's `solve_ns`,
  msolve's F4 `overall(elapsed)`), read from the attempt's kept directory: the arm's `call_ns`
  is the comparand's process wall and its record's msolve `version` is empty (#2027). The
  supervisor's wall is on the process, so a grobx solve that returns late in the tier can be
  typed `timeout` while its digest runs; such a record is read from the directory and said so.
- **An attempt is single** and labelled so. A time ratio from one enters no speed claim
  (plan §6).
- **A completion is checked** by the runner's own status and, where grobx also completes, by
  one `reduced-basis-v1` digest from both. msolve reports its basis size and no digest.

### 1.3 Jobs, mode and placement

Every job is a `tools/bench-job` job on CCDs 1–4 (`tools/bench-reserve.sh reserve 1,2,3,4`,
CPUs 8–39), an attempt on the first *w* of them with the SMT siblings idle; none is whole-box.
The plan as code is [`research/1910-frontier/plan.py`](../../research/1910-frontier/plan.py).
Zeebra's job on a rung is followed by the comparands' job on it, so the campaign can stop
after any job with whole rungs behind it:

| Job | Rungs | Side | Estimate (h) |
|---|---|---|--:|
| Z1, C1 | 1, 2 | Zeebra; grobx and msolve | 4.1; 5 |
| Z2, C2 | 3 | Zeebra; grobx and msolve | 0.2; 1 |
| Z3, C3 | 4, 5, 6 | Zeebra; grobx and msolve | 0.65; 1.1 |
| Z4, C4 | 7 | Zeebra; grobx and msolve | 4; 2 |
| Z5, C5 | 8 | Zeebra; grobx and msolve | 1; 0.5 |
| Z6, C6 | 9 | Zeebra; grobx and msolve | 1.5; 0.3 |
| Z7, C7 | 10 | Zeebra; grobx and msolve | 2; 0.1 |
| Z8, C8 | 11 | Zeebra; grobx | 0.1; 0 |

- **A job is one to four attempts.** A selected attempt is capped at four hours, so a job that
  holds one cannot be shorter than its attempt; the jobs of short rungs are grouped.
- **The estimates are not bounds.** Zeebra's come from the rung below (`m43-a-z0.md` §7) and
  are a full wall where nothing bounds the rung (1 and 7). On the comparands' side seven
  attempts have no bound under the wall (grobx on 1, 7 and 8, msolve on 2, 3, 7 and 9); at the
  wall they are 28 hours against 10. The estimates assume most of them stop or finish early,
  and §1.4 says what happens when they do not.
- **Mode.** A job is submitted in publication mode with a ten-minute wait for its start
  conditions; if it is refused it is resubmitted in dev mode, *pinned beside other sessions*.
  Z1 is the first 32-worker job since #2066 made the load check discount a job's own workers,
  and its second attempt is that check's first real exercise: the note reports whether it
  held. The job table records each job's mode and every flagged attempt.
- **Smoke first.** Rungs 2 and 7 are shapes no release runner has run. Each is run once
  through this tree's `m34_matrix`, unpinned, 8 workers, `--wall-s 20`, before Z1. The only
  thing read is that the runner accepts the row (a status other than `refused`); no figure is
  kept, and whatever the smoke returns the rung's attempt is still the record.

### 1.4 Budget, stops and what gives way first

- **24 hours of child wall, hard: 14 on Zeebra's attempts, 10 on the comparands'.** The two
  ledgers are separate and kept in the records' README, updated after every job.
- **The cap is enforced by the job.** Each job's aggregate cap is what its side has left, and
  `bench-job` charges it ahead by one attempt's cap, so no job can pass its side's budget.
- **A typed stop.** An attempt ends as a completion, a time stop at the tier's wall, or a
  memory stop at its ceiling. A Zeebra attempt that stops carries its stage split from the
  last heartbeat.
- **A budget stop is not a tier outcome.** When a side has less than four hours left, an
  attempt's wall is what is left. If it stops there it is recorded as *stopped by the
  campaign's budget at N s*, and the rung does not count as stopped under the tier. No attempt
  is entered on less than ten minutes.
- **A ladder ends at its first stop.** The chain's height 4 (rung 3) is entered by Zeebra only
  if height 3 completes, and by a comparand only if that comparand completed height 3.
- **At 14 hours Zeebra's attempts stop** and the rungs not reached are reported as
  unattempted. A comparand is entered only on a rung Zeebra attempted, and its side stops at
  10 hours the same way: a rung whose comparand was not reached is reported with *not
  attempted* in that column and counts toward no tier (plan §1).
- **What gives way first** is the tail of the order (plan §10: the tier *every ladder
  attempted* is the first to go): rung 11, then 10, then 9. Nothing is reordered to save it,
  and no rung's outcome is estimated.
- **No retries.** An attempt that fails for the harness's reason and not the solver's (a
  refused start, a binary or input mismatch, a crash of the runner) is re-run once after the
  cause is fixed and an amendment is committed; both attempts are kept and both are charged.
- **Not read by F:** S32, W, P, C and the guards. They are integration's (package I), on the
  panel. F supplies plan §12's frontier table with its comparand column.

### 1.5 Amendments

An amendment is committed before the job, or the act, it governs.

- **A1, during Z1 (2026-12-13 20:10 UTC): a stack sample of a batch that does not end.** The
  heartbeat publishes a batch's stage clocks when the batch ends. Rung 1's attempt has had one
  batch open on one thread since its 95th second, so a stop there would say only "in `batch`".
  An attempt whose heartbeat shows one batch open for more than 30 minutes has its threads'
  stacks read with `eu-stack -p` (a ptrace stop of milliseconds), at most three times an
  attempt, to name the function the calling thread is in. The samples are kept with the
  records and the attempt is labelled *sampled*. Nothing else about the attempt changes.
- **A2, before C4 (2026-12-14 08:15 UTC): msolve before grobx on rung 7.** §1 fixes the order
  of rungs and not of the two comparands inside one. The comparands have 5.51 hours left, which
  is one wall-length attempt and part of a second. On the rung-below panel row (bilinear 4×12,
  `m43-a-z0.md` §3) msolve is the comparand that leads Zeebra (18.5 s against 29.7 s at 32
  workers) and grobx trails it sevenfold, so msolve's is the attempt that can say whether a
  comparand gets further than Zeebra on 9×9. It is entered first under the tier's full wall;
  grobx is entered after it with what the budget has left, under §1.4's budget-stop rule.
- **A3, after C4 (2026-12-14 13:45 UTC): the comparands' side is closed, and the refusals that
  cost nothing are still recorded.** The comparands have 252 s left, under §1.4's ten minutes,
  so no comparand attempt is entered on rungs 8 to 11. msolve's refusal of a 64-bit field is
  typed by `comparand_arm` before anything is spawned and takes no child wall, but a
  `bench-job` job cannot be submitted with a budget under one attempt's cap. On each of rungs
  8 and 10 that Zeebra attempts, the msolve arm is therefore run once directly, with the
  job's own command line and outside `bench-job`, and its reply is kept in
  `research/1910-frontier/refusals.jsonl`. grobx on rungs 8 to 11 is *not attempted*.

## 2. The frontier table

Zeebra at 32 workers, staged (`--stages`); a comparand at the count §1.2 declares. Times are
Zeebra's `call_ns` and the comparand's engine clock; peaks are the attempt cgroup's for Zeebra
and the comparand's own process for a comparand. All under the selected tier (4 h, 256 GiB)
unless the cell says otherwise. The generated form, with every heartbeat count, is
`records.py table`.

| # | Family | Rung | Zeebra | grobx | msolve |
|--:|---|---|---|---|---|
| 1 | Poseidon2 R_F=2, Goldilocks | `poseidon2-rf2-rp4-s0` | **time stop** at the wall, 53.4 GiB (sampled) | at 16: **time stop** at the wall, 16.5 GiB | refuses the field |
| 2 | Poseidon2 AIR chain, BabyBear | height 3 | **completed**, 23.5 s, 14.8 GiB, 910 elements | at 16: driver error, `input exceeds the 8 MiB driver limit` | at 32: **completed**, 52.9 s, 13.2 GiB, 910 elements |
| 3 | | height 4 | **completed**, 54.1 s, 33.5 GiB, 1,208 elements | not entered (§1.4's ladder rule) | at 32: **completed**, 114.9 s, 30.1 GiB, 1,208 elements |
| 4 | planted MQ, 2³¹ − 1 | `mq-dense-22-s22` | **completed**, 74.2 s, 6.4 GiB | at 32: **completed**, 77.1 s, 1.2 GiB | at 16: **completed**, 208.0 s, 1.6 GiB |
| 5 | planted MQ, GF(31) | `mq-dense-24-s24` | **completed**, 265.6 s, 12.5 GiB | at 32: **completed**, 193.4 s, 5.1 GiB | at 32: **completed**, 1,332.2 s, 10.8 GiB |
| 6 | MinRank d=2, GF(32003) | gamba q=11 | **completed**, 7.2 s, 3.8 GiB, 4,146 elements | at 8: **completed**, 11.9 s, 2.6 GiB | at 32: **completed**, 114.9 s, 1.0 GiB, 4,146 elements |
| 7 | bilinear, 31-bit | `bilinear-9x9-s1@babybear` | **time stop** at the wall, 104.8 GiB (sampled, flagged) | at 16: stopped by the campaign's budget at 5,655 s, 31.6 GiB; **not a tier outcome** | at 32: **time stop** at the wall, 131.1 GiB |
| 8 | bilinear, 64-bit | `bilinear-8x8-s1@goldilocks` | **completed**, 4,929.0 s, 32.3 GiB, 11,845 elements (sampled) | not attempted | refuses the field (A3) |
| 9 | dense MQ, 2³¹ − 1 | `mq-full-16-s0@m31` | **completed**, 904.8 s, 174.9 GiB, 18,771 elements | not attempted | not attempted |
| 10 | dense MQ, Goldilocks | `mq-full-16-s0@goldilocks` | **completed**, 2,168.3 s, 184.0 GiB, 18,771 elements | not attempted | refuses the field (A3) |
| 11 | Feistel-MiMC, 2⁶⁴ − 59 | `feistel-mimc-r10` (lex) | **completed**, 69.2 s, 0.1 GiB, 10 elements | not attempted | not entered (§1.2) |

- **Checked.** On rungs 4, 5 and 6 Zeebra's and grobx's `reduced-basis-v1` digests are equal.
  msolve reports no digest; its basis sizes equal Zeebra's on rungs 2, 3, 4, 5 and 6.
- **MinRank d=3 q=10 is unattempted** (no verified input, §1.2).
- **grobx on the AIR chain** is a limit of the pinned driver's input reader, typed `error` by
  the arm and not `refused`. It says nothing about the engine.
- **Rungs 9 and 10 spend 663 s and 711 s of process wall after the call returns**, and the
  process's peak is reached there (150.4 and 150.3 GiB inside the call; 174.5 and 183.6 GiB
  for the process). The ledger charges it; the table's time does not include it. What the
  runner does in that interval was not read.

### 2.1 Where the two stops were

| Rung | Route | Published at the stop | Open at the stop |
|---|---|---|---|
| 1, Poseidon2 R_P = 4 | conventional F4 | 29 batches, 2,583 elements, largest matrix 243,285 rows; elimination 12,261 s of 12,316 s staged | batch 30, open 1,572 s on one thread |
| 7, bilinear 9×9 | signature | 9 batches to degree 10, 46,997 elements; elimination 4,207 s | batch 10's elimination, open 9,440 s, 32 threads busy |

- **Rung 1** (three samples, `stacks/z1-rp4-*.txt`): the calling thread alone, each time in
  `linalg::dense::accumulator::eliminate_rows`, under
  `echelon::reduce_rows_against_pivots_tuned` and `f4::structured::eliminate_to`. The stop is
  one thread in the dense accumulator's reduction, on every batch from the 95th second.
- **Rung 7** (two samples, `stacks/z4-bil9-*.txt`): batch 9 held one thread for about an hour
  in `linalg::lane::LaneWorkspace::reduce` under `sigf4::engine::Workspace::reduce_pivots`;
  batch 10, open at the stop, had the workers in `sigf4::claim::band::band_worker`.
- **Rung 8**, which completed, spent 35 minutes of its batch 9 on one thread in
  `sigf4::engine::subtract_field` under `Engine::eliminate` (`stacks/z5-bil8-*.txt`):
  4,811 s of its 4,929 s are elimination.

## 3. Jobs, modes and #2066

All twelve jobs were submitted in **publication mode** and every one started in it; none was
refused, so no job ran in dev mode. One attempt is flagged: Z4's (rung 7), whose snapshot saw
four compiler processes and a CI runner worker on the box.

| Job | Rungs | Mode | Attempts (flagged) | Child wall (h) |
|---|---|---|--:|--:|
| Z1 `ce7e3fae89e3` | 1, 2 | publication | 2 (0) | 3.88 |
| C1 `9ed056b65e50` | 1, 2 | publication | 4 (0) | 3.89 |
| Z2 `4cdb22928a50`, C2 `87daf8cafa81` | 3 | publication | 1 (0), 1 (0) | 0.02, 0.04 |
| Z3 `03cb38e4ec1d`, C3 `14249e034531` | 4, 5, 6 | publication | 3 (0), 6 (0) | 0.10, 0.55 |
| Z4 `e6af6e268f73` | 7 | publication | 1 (1) | 3.87 |
| C4 msolve `f566f7279ce1`, C4 grobx `3a1d1dab3e32` | 7 | publication | 1 (0), 1 (0) | 3.87, 1.57 |
| Z5 `1a2e8a2d75b0` | 8 | publication | 1 (0) | 1.39 |
| Z6 `022eaf819dce` | 9 | publication | 1 (0) | 0.44 |
| Z7 `7c22a159e1ef` | 10 | publication | 1 (0) | 0.80 |
| Z8 `33283314d84b` | 11 | publication | 1 (0) | 0.02 |

**Zeebra 10.53 h of 14, comparands 9.93 h of 10.** The ledger is in the records' README.

**#2066's check held.** Inside a job the load probe ran before each later attempt with the
previous attempt's load still on the box (load1 between 12 and 25 against 16 or 32 own
workers) and let every one start. Its limit: a *new* job starts with no workers of its own to
discount, so its first attempt waits for the previous job's load1 to decay under 4. Seven jobs
waited that way, 61 to 183 s, inside the ten-minute wait; none was refused.

## 4. Deviations from the declaration

- **Amendments A1, A2, A3** (§1.5), each committed before what it governs: stack samples of a
  batch that does not end (rungs 1, 7 and 8 are *sampled*); msolve before grobx on rung 7; the
  comparands' side closed after rung 7, with msolve's refusals on rungs 8 and 10 recorded by
  running the arm directly, outside `bench-job`.
- **The comparands' estimate was 10 hours and the side ran out at rung 7**, as §1.3 warned:
  three attempts ran to the wall (grobx on rung 1, msolve on rung 7) or to the budget (grobx
  on rung 7). grobx has no outcome on rungs 8 to 11 and msolve none on rung 9.
- **msolve's refusal on rungs 8 and 10 was run at 8 workers**, the planner's default for a
  refusal, not a declared count; nothing is spawned.
- **Jobs holding one wall-length attempt ran past two hours** (Z1, C1, Z4, C4), as §1.3 says
  they must.
- **Rung 11's attempt was submitted with 3.49 h left**, so under a shortened wall; it
  completed in 69 s and the shortening did not bind.

## 5. Limits

- One attempt a cell. grobx leading on rung 5 and Zeebra on rungs 2, 3, 4 and 6 are single
  attempts and enter no speed claim (plan §6).
- A comparand's time is its engine's clock; the arm's `call_ns` is process wall and msolve's
  `version` field is empty (#2027).
- Rung 7's Zeebra attempt is flagged, and it is a stop: the compilers beside it cannot have
  turned a completion into a stop four hours wide, but its stage clocks are not clean.
- The pinned grobx driver cannot read the AIR chain's input, so that family has no grobx
  engine outcome.
