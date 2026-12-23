# #2274: M45 S, the pinned adoption read of conventional F4's switches

The note is [`docs/research/m45-s-conventional.md`](../../docs/research/m45-s-conventional.md). The
rule is `docs/MILESTONE-DEFAULTS-AND-LEADS.md` §3 S and §4; the slice (F1–F5, in read order) is
[`m45-a-baseline.md`](../../docs/research/m45-a-baseline.md) §3.2, with the decisions on #2271.

- **S tree:** `dc6cdf88` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5ef…2b2c`. Every
  arm but `z0` is this one binary under other flags.
- **Z0:** `7c194615` (tag `measured/2161-final`), `m34_matrix` SHA-256 `15273c65…aa5a`.
- Both are `--release` builds by `research/2161-integration/build.sh`'s recipe (an archive of the
  commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`), taken from the pinned
  store (`tools/pinned_store.py get <sha256>`). Nothing was built for this read.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs
  1–4 reserved (CPUs 8–39), `tools/bench-job` publication mode, attended. An attempt runs on the
  first *w* of those CPUs with the SMT siblings idle.

## Declared before any attempt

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

**Jobs,** in read order. `plan.py --list` prints them; `jobs/` holds each manifest as staged.

| Job | Rows | Engine | Workers | Arms | Repetitions | Allowed (s) |
|---|---|---|---|---|--:|--:|
| `named` | #2018's four conventional guards at 2³¹ − 1: Katsura-7, Katsura-11, Cyclic-5, Cyclic-7 | `f4` | 1, 8 | `z0`, `off`, `f1`–`f5` | 9 | 800 |
| `m40` | M40's 24 guard rows (M44 I's records) | `adaptive` | 1, 8 | `z0`, `off`, `all` | 3 | 4,060 |
| `poseidon` | Poseidon2 R_P = 3 s0 at Goldilocks, the shipped-route guard | `adaptive` | 8 | `z0`, `off`, `all` | 3 | 3,170 |
| `wide` | F1: AIR chain heights 1–4 at BabyBear. F2: MQ10 (`mq-random-10-s1`) and `mq-random-10-s3` at 2³¹ − 1 | `adaptive` (AIR), `f4` (MQ) | 8, 32 | `air-z0`, `air-off`, `air-f1`; `mq-z0`, `mq-off`, `mq-f2` | 3 | 2,100 |
| `serial` | Katsura-12, Eco-11, Eco-12, Noon-7, MQ10, `mq-random-10-s3` at 2³¹ − 1; Katsura-11, Noon-9, `mq-random-10-s0` at Goldilocks | `f4` | 1 | `z0`, `off`, `f3`, `f4`, `f5`; `f2` on the three MQ rows | 4 | 2,400 |

- **Guards.** All 24 of M40's guard rows take the signature route, where none of F1–F5 runs
  (#2271's decision), so each switch is held to the 1.02 bound on #2018's four conventional guards
  with its own arm, nine pairs a cell. `m40` and `poseidon` read one shared `all` arm. Poseidon2
  takes conventional F4 by the dispatcher (`SparseHighDegree`), so `all` is a real read there; it
  is bisected only if it fails, and the budget does not hold a bisection.
- **Claimed rows.** F1's are the AIR chain's, on the dispatcher's own route (`SparseCubic`), at 8
  and 32 workers. F2's claim was read at 1 and 4 workers, so its two rows are read at 1 (`serial`),
  8 and 32. F3–F5 are serial-pass or count claims, read at one worker; Katsura-11 at 2³¹ − 1 at
  one worker is in `named`. Noon-7 and Noon-9 are the rows #1273 and the lane-rule note name as
  F5's loss.
- F5 is one arm for both lanes. The lane threshold has no flag and stays at 40.

**Budget.** 14,400 s (4.0 h) of child wall over the five jobs, retries included. The allowances
sum to 12,530 s; the expected spend is about 10,600 s (`plan.py`, the comment above `JOBS`). Each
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
- A timeout is not a time. Three or four pairs are descriptive; a speed claim needs nine.

## Files

| File | What |
|---|---|
| `records.py` | the `serial` and MQ rows' records, generated by Z0's `sig_f4_study` (`eef1148f…`, in the pinned store) and checked against each row's earlier frozen record |
| `plan.py` | the five jobs as declared; every input is named by SHA-256 in the pinned store |
| `jobs/` | the manifests as staged |
| `run.sh` | the attended chain with the budget check |
| `tables.py` | `extract`, `ledger`, `tables` |
| `records.jsonl.gz`, `tables.md` | the read: one line an attempt, and the tables generated from it |

## Reproduce

```sh
python3 research/2274-f4-switches/records.py "$(tools/pinned_store.py get eef1148f31fc)" \
    7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922 DIR     # then `pinned_store.py put` each record
python3 research/2274-f4-switches/plan.py named --agent "$(scripts/agent/zb-claim.sh id)" > named.json
tools/bench-job submit named.json              # prints the job id; likewise the other four
tools/bench-job quiet-needed                   # exit 1 = no job to wait for
tools/bench-reserve.sh reserve 1,2,3,4
research/2274-f4-switches/run.sh named=<id>=800 m40=<id>=4060 poseidon=<id>=3170 wide=<id>=2100 serial=<id>=2400
tools/bench-reserve.sh release
python3 research/2274-f4-switches/tables.py extract /buildcache/bench-jobs/<id>... \
    --out research/2274-f4-switches/records.jsonl.gz
python3 research/2274-f4-switches/tables.py tables research/2274-f4-switches/records.jsonl.gz \
    > research/2274-f4-switches/tables.md
```

## Ledger

Filled in as the jobs run.
