# #2274: M45 S, the pinned adoption read of conventional F4's switches

The note is [`docs/research/m45-s-conventional.md`](../../docs/research/m45-s-conventional.md). The
rule is `docs/MILESTONE-DEFAULTS-AND-LEADS.md` §3 S and §4; the slice (F1–F5, in read order) is
[`m45-a-baseline.md`](../../docs/research/m45-a-baseline.md) §3.2, with the decisions on #2271.

**Measured at:** `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (the S tree) against Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922`, both `--release`, bench host, publication mode.

- **S tree:** `dc6cdf88` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5ef…2b2c`. Every
  arm but `z0` is this one binary under other flags.
- **Z0:** `7c194615` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c65…aa5a`.
- Both are `--release` builds by `research/2161-integration/build.sh`'s recipe (an archive of the
  commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`), taken from the pinned
  store (`tools/pinned_store.py get <sha256>`). Nothing was built for this read.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs
  1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, attended. An attempt runs on the
  first *w* of those CPUs with the SMT siblings idle.

## Declared before the attempts

**Arms.** `z0`; `off` (the S tree, no flag); and one on arm a switch:

| Arm | Flags | Reads |
|---|---|---|
| `f1` | `--support-term-sort` | F1, `F4Reduction::support_term_sort` (#2262) |
| `f2` | `--dense-quadratic-fewest-fl` | F2, `F4Reduction::dense_quadratic_fewest_fl` (#997) |
| `f3` | `--promote-first` | F3, `F4Reduction::promote_first` (#1423) |
| `f4` | `--uncounted-forward` | F4, `F4Reduction::uncounted_forward` (#1818) |
| `f5` | `--lane31 --f4-lane64` | F5, `F4Lanes::prime31_lane` and `prime64_lane` under `forward_lane_min_reuse = 40` (#1308, #1409) |
| `all` | the six flags together | the shared all-on arm |

`--lane31` also names the signature engine's 31-bit lane, which is on by default, so `f5` and `all`
change nothing on that engine. `off` passes no `--no-` form: `--no-lane31` would turn that
shipped lane off.

**Jobs,** in read order (`bisect` and the cut to `serial` were declared on 2026-12-24, after `poseidon` and before either ran). `plan.py --list` prints them; `jobs/` holds each manifest as staged.

| Job | Rows | Engine | Workers | Arms | Repetitions | Allowed (s) |
|---|---|---|---|---|--:|--:|
| `named` | #2018's four conventional guards at 2³¹ − 1: Katsura-7, Katsura-11, Cyclic-5, Cyclic-7 | `f4` | 1, 8 | `z0`, `off`, `f1`–`f5` | 9 | 800 |
| `m40` | M40's 24 guard rows (M44 I's records) | `adaptive` | 1, 8 | `z0`, `off`, `all` | 3 | 4,060 |
| `poseidon` | Poseidon2 R_P = 3 s0 at Goldilocks, the shipped-route guard | `adaptive` | 8 | `z0`, `off`, `all` | 3 | 3,170 |
| `wide` | F1: AIR chain heights 1–4 at BabyBear. F2: MQ10 (`mq-random-10-s1`) and `mq-random-10-s3` at 2³¹ − 1 | `adaptive` (AIR), `f4` (MQ) | 8, 32 | `air-z0`, `air-off`, `air-f1`; `mq-z0`, `mq-off`, `mq-f2` | 3 | 2,100 |
| `bisect` | Poseidon2 R_P = 3 s0 at Goldilocks again, one arm a switch; declared after `poseidon` read | `adaptive` | 8 | `z0`, `off`, `f1`, `f3`, `f4`, `f5` | 2 | 3,800 |
| `serial` | Katsura-12, Eco-11, Eco-12, Noon-7, MQ10, `mq-random-10-s3` at 2³¹ − 1; Katsura-11, Noon-9, `mq-random-10-s0` at Goldilocks | `f4` | 1 | `z0`, `off`, `f3`, `f4`, `f5`; `f2` on the three MQ rows | 3 (declared 4) | 1,800 (declared 2,400) |

- **Guards.** All 24 of M40's guard rows take the signature route, where none of F1–F5 runs
  (#2271's decision), so each switch is held to the 1.02 bound on #2018's four conventional guards
  with its own arm, nine pairs a cell. `m40` and `poseidon` read one shared `all` arm. Poseidon2
  takes conventional F4 by the dispatcher (`SparseHighDegree`), so `all` is a real read there; it
  is bisected only if it fails. It failed (1.022 on ÷ off, 1.033 on ÷ Z0), so `bisect` reads the
  row again with one arm a switch, two repetitions. F2 has no arm there:
  `F4Reduction::admits_dense_quadratic` refuses any input with a generator whose degree is not
  two, so the option changes nothing on Poseidon2, the AIR chain or #2018's four rows.
- **Claimed rows.** F1's are the AIR chain's, on the dispatcher's own route (`SparseCubic`), at 8
  and 32 workers. F2's claim was read at 1 and 4 workers, so its two rows are read at 1 (`serial`),
  8 and 32. F3–F5 are serial-pass or count claims, read at one worker; Katsura-11 at 2³¹ − 1 at
  one worker is in `named`. Noon-7 and Noon-9 are the rows #1273 and the lane-rule note name as
  F5's loss.
- F5 is one arm for both lanes. The lane threshold has no flag and stays at 40.

**Budget.** 14,400 s (4.0 h) of child wall over the jobs, retries included. The five first
allowances summed to 12,530 s against an expected spend of about 10,600 s (`plan.py`, the comment
above `JOBS`). `bisect` (3,720 s expected) was paid for by the 1,870 s that left and by one
repetition of `serial`: a claimed-row repetition cut before a guard, as the rule says. Each
job's `aggregate_wall_seconds` is its allowance plus one attempt's cap. The guards run first. If
the budget runs short, `serial` and `wide` lose repetitions before any guard job does, and the cut
is recorded in the ledger below.

**Gates** (plan §4), applied by `tables.py`:

- A guard cell passes when the median paired `call_ns` ratio is at most 1.02 both on ÷ `off` and
  on ÷ `z0`, the median paired peak-RSS ratio is at most 1.10 and no pair's is above 1.25.
- One basis digest a row across every arm and clean attempt.
- A claimed row *gains* when on ÷ off is at most 1/1.05 = 0.952 on the call clock.
- **default:** every guard cell passes and a claimed row gains. **kept opt-in:** a row gains and a
  named cell blocks. **removed:** no row inside the gates gains 1.05×.
- A timeout is not a time. Two or three pairs are descriptive; a speed claim needs nine.

## Files

| File | What |
|---|---|
| `records.py` | the `serial` and MQ rows' records, generated by Z0's `sig_f4_study` (`eef1148f…`, in the pinned store) and checked against each row's earlier frozen record |
| `plan.py` | the six jobs as declared; every input is named by SHA-256 in the pinned store |
| `job-<id>.json` | each job's manifest as submitted |
| `jobs/` | the manifests as staged; `serial-4-reps-cancelled.json` is the four-repetition `serial` (job `09320200e840`), cancelled before any attempt |
| `run.sh` | the attended chain with the budget check |
| `tables.py` | `extract`, `ledger`, `tables` |
| `records.jsonl.gz`, `tables.md` | the read: one line an attempt, and the tables generated from it |

## Reproduce

```sh
python3 research/2274-f4-switches/records.py "$(tools/pinned_store.py get eef1148f31fc)" \
    7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922 DIR     # then `pinned_store.py put` each record
python3 research/2274-f4-switches/plan.py named --agent "$(scripts/agent/zb-claim.sh id)" > named.json
tools/bench-job submit named.json              # prints the job id; likewise the others
tools/bench-job quiet-needed                   # exit 1 = no job to wait for
tools/bench-reserve.sh reserve 1,2,3,4
research/2274-f4-switches/run.sh named=<id>=800 m40=<id>=4060 poseidon=<id>=3170 wide=<id>=2100
LEDGER_ALSO="<the four ids>" research/2274-f4-switches/run.sh bisect=<id>=3800 serial=<id>=1800
tools/bench-reserve.sh release
python3 research/2274-f4-switches/tables.py extract /buildcache/bench-jobs/<id>... \
    --out research/2274-f4-switches/records.jsonl.gz
python3 research/2274-f4-switches/tables.py tables research/2274-f4-switches/records.jsonl.gz \
    > research/2274-f4-switches/tables.md
```

## Ledger

Read 2026-12-24 under one reservation of CCDs 1–4, shared with #2273, #2275 and #2276's chains.

| Job | Id | Attempts | Complete | Flagged, not timed | Child wall (s) | Allowance (s) |
|---|---|--:|--:|--:|--:|--:|
| `named` | `94449597d7c8` | 504 | 504 | 7 | 475 | 800 |
| `m40` | `3acde7f3a1fa` | 432 | 432 | 1 | 3,520 | 4,060 |
| `poseidon` | `44efe129a2be` | 9 | 9 | 0 | 2,793 | 3,170 |
| `wide` | `dfc0addc0ed7` | 108 | 108 | 1 | 1,459 | 2,100 |
| `bisect` | `b7c0919f8437` | 12 | 12 | 0 | 3,703 | 3,800 |
| `serial` | `f6dfe4f5a593` | 144 | 144 | 0 | 1,418 | 1,800 |
| | | 1,209 | 1,209 | 9 | **13,367 (3.71 h)** | 14,400 |

- No attempt failed, stopped or was retried, and no job was interrupted.
- **Cut:** `serial` from four repetitions to three, to pay for `bisect`. The four-repetition job
  `09320200e840` was cancelled before any attempt and spent nothing. The first chain later queued
  it for the machine lock all the same (`run.sh` does not check a job's state); the waiter was
  stopped by hand before it got the lock.
- **Not read:** F2 on the Poseidon2 row (its rule refuses the input, so `off` is its read), and the
  per-switch split of the `all` arm on M40's rows, which passed whole.
- The nine flagged attempts are listed at the end of `tables.md`; eight are the bench-clock rule and
  one a busy sibling CPU. Each leaves its cell one pair short.
- 1,033 s of the budget was left unspent.
