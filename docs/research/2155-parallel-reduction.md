# M44 B: worker teams fitted to the workspace cap, and the Faugère–Lachartre team on Poseidon2 (#2155)

**Verdict:** rejected as a default: `fit_parallel_workers` stays opt-in, by citation and with no M45 read ([`m45-a-baseline.md`](m45-a-baseline.md) §5; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Its row is Poseidon2 R_P = 4, which M45 does not attempt, where the peak was 80.1 GiB against 36.4 (#2136). When written: `F4Reduction::fit_parallel_workers` (#2155, opt-in) runs a batch too wide for the whole team's 64 MiB workspace on the workers that fit instead of on one thread. On Poseidon2 R_P = 4's batch 26 (240,996 columns, 4,807 pair rows), which the shipped 32-worker pass refuses and runs serially, it ran on 27 workers in 386 s of elimination, balanced to within 0.5%, with the candidates of the fitted Faugère–Lachartre arm. It changed no candidate in any replayed batch and no basis in any call, and where the cap does not bind (every batch of R_P ≤ 3 and of every control) it changes no dispatch, so its timings there are the shipped team's to within this host's noise. The scored whole-call read is the P620's (#2136, §7). The Faugère–Lachartre order on the same team computes the same candidates in every batch but gives no reliable gain over the shipped forward team here: 1.13 to 1.26× on R_P = 2 at 8 and 16 workers, 0.95 to 1.24× on R_P = 3's two largest bounded batches, and still 0.67 to 0.86× on `cyclic-7`, so it stays opt-in. The 2× elimination target was not shown on this host.

**Status:** dev-mode evidence for M44 package B, 2026-12-15. One library change, opt-in; nothing
default changed. Scored timings and any default belong to #2136.

**Measured at:** `93ff6585` (controls, whole calls, the first R_P = 2 and R_P = 3 arm runs),
`70f621d9` (the repeated R_P = 3 arm run) and `1b53464e` (the bounded R_P = 4 arm run), kept
reachable as tags `measured/2155-arms`, `measured/2155-repeat` and `measured/2155-rp4`. Threadripper PRO 5995WX bench host, rustc 1.99.1, `release`
profile, `CARGO_INCREMENTAL=0`, no CCD reservation, each run under `taskset` on 16 or 32 physical
cores while other sessions built and measured (**load average 43 to 94: every duration is a
development figure**; two arms that run the identical code path differed by up to 1.5× within one
run). Candidate and basis equality, worker counts and dispatch counts are exact. Records:
[`research/2155-parallel-reduction/`](../../research/2155-parallel-reduction/README.md).

## 1. The question

#2146 found two reasons M43's Poseidon2 R_P = 4 run sat on one thread in
`reduce_rows_against_pivots_tuned` for four hours
([`2146-pivot-dependencies.md`](2146-pivot-dependencies.md) §5, §8):

1. the concurrent forward pass is refused outright once a batch is wider than its workspace cap
   allows the whole team (215,092 Goldilocks columns at 32 workers), and the batch then runs
   serially;
2. in the forward order 75 to 85% of the products reduce rows against frozen reducer pivots, but
   none of that work comes before a pivot the batch discovers; the Faugère–Lachartre (FL) sweep
   makes 85 to 91% of the products row-independent with identical reduced rows.

The plan (M44 §3 B) asks for a team over independent targets with private accumulators and shared
immutable pivots, a serial fallback, replay equality before any time, and 2× faster elimination on
preselected large batches.

## 2. What changed

`F4Reduction::fit_parallel_workers` (default off at every preset). The gate that every concurrent
F4 pass already shares (`f4::parallel::gate`: the forward order's pass, and the FL sweep and `D'`
echelon) asks `concurrent::Workspace::fit` for the most workers, at most the gate's own choice,
whose workspace the kernel would admit on the pass's columns: a dense row per worker, plus a
publication slot and claim per column for the forward kernel. A team cut to one worker stays serial
under `Auto` (a `Forced` team of one still takes the concurrent kernel, as before);
`ParallelForwardStatistics::fitted_batches` counts the batches cut. The serial fallback is
untouched: a batch whose single worker does not fit, or whose reservation crosses the live-entry
budget, falls back exactly as it did.

Nothing about a pass changes but its worker count, and worker count never changes a candidate:
concurrent discovery publishes different echelon pivots but the same pivot columns, and candidate
finishing reduces them to the unique reduced rows (`ParallelForward`'s contract since #752). The
FL order was already on the team (#816, #828); this study re-measures it on Poseidon2 and on the
controls that kept it opt-in, with fitting on.

Tests (Red-Green; `src/linalg/concurrent.rs`, `src/grobner/f4/parallel.rs`):

- `fitted_workers_are_the_kernels_own_boundary`: for `reduce` and `sweep`, over `Zp13` and
  `Bn254Fr`, the fitted count is the largest the kernel admits at a cap, one byte less refuses it,
  and an overflowing width fits no worker;
- `a_wide_batch_runs_on_the_workers_that_fit`: Katsura-7 under a test cap that admits two workers
  on its widest batch, over `Zp13`, `Zp2147483647`, Goldilocks and `Bn254Fr`, in both batch
  orders: unfitted, the wide batches fall back to serial; fitted, they run cut (`fitted_batches > 0`,
  no fallback, workspace under the cap), and the basis equals the serial one either way;
- `auto_keeps_a_batch_fitted_to_one_worker_serial` and `fitting_off_leaves_the_gate_unchanged`.

The tests were written with the gate change rather than run red against the tree before it; the
second's fitted assertions (`fitted_batches > 0` with no fallback) cannot hold without the change,
since the unfitted half of the same test shows those batches falling back.

## 3. Method

`examples/pivot_dependency_map.rs --arms` (§9) re-reduces preselected batches through the library's
own `reduce_batch`, from the basis and pairs F4 handed the batch, once per arm, the arms interleaved
`R` times: the serial forward and FL orders at one worker, and at each worker count the shipped
`ParallelForward::Auto` team (`forward`), the same with fitting (`forward-fit`) and the FL order
with fitting (`fl-fit`). The first arm's candidates are the reference; every other arm's must equal
them before the batch line is printed, and the line carries their SHA-256. Times are the median
elimination stage (forward plus backward, or sweep plus echelon plus candidate finishing) and the
`reduce_batch` wall, which adds the batch's symbolic preprocessing and construction.

Whole calls use `m34_matrix --engine adaptive --stages` (M43's arm) with the new
`--fit-parallel-workers` and `--faugere-lachartre` switches, one process per call, the arms
interleaved over five rounds. The controls use `batch_order_study`, the #816/#828 instrument, whose
arm now takes a `+fit` suffix, likewise one process per call over five rounds.

## 4. Replay equality

| Case | Batches compared | Arms per batch | Result |
|---|---:|---:|---|
| R_P = 2, every batch ≥ 9,000 columns | 8 | 8, × 3 repeats | candidates equal in every arm |
| R_P = 3 bounded, batches 25 and 26 (48,828 and 53,447 columns) | 2 | 8 | equal; the same SHA-256 in both runs |
| R_P = 3 bounded, repeated | 2 | 4, × 3 repeats | equal; the same SHA-256 |
| R_P = 4 bounded, batch 26 (240,996 columns), 32 workers | 1 | `forward-fit`, `fl-fit` | equal (416 candidates, `3edda1c1…`) |
| R_P = 2 whole call | 40 calls | 1, 8, 16 workers × 3 arms | one basis digest (`7999b57a…`) |
| Controls (§6) | 200 calls | 8 | one basis digest per problem |

Below R_P = 4 fitting cut no batch: `fitted_batches` is zero, and no shipped pass fell back. That is
the expected outcome below the cap (R_P = 3's widest bounded batch is 59,506 columns against a
16-worker cap of 364,722) and is why the fitted arms time like the shipped ones there. On R_P = 4
it binds where #2146 §5 predicted (§5a).

## 5. Poseidon2 timings

Elimination, summed over the replayed batches (median per batch), and the ratio against the shipped
team at the same worker count. `forward-fit` runs the identical code path as `forward` whenever the
cap does not bind, so its column is a direct read of the noise.

| Case | Arm | 1 worker | 8 workers | 16 workers |
|---|---|---:|---:|---:|
| R_P = 2, 8 batches, 3 repeats | `forward` (shipped) | 14,307 ms | 2,140 ms | 1,817 ms |
| | `forward-fit` | | 2,178 ms (0.98×) | 1,708 ms (1.06×) |
| | `fl` / `fl-fit` | 14,220 ms (1.01×) | 1,886 ms (1.13×) | 1,487 ms (1.22×) |
| R_P = 3, batches 25–26, 1 repeat | `forward` | 396.9 s | 54.7 s | 38.4 s |
| | `forward-fit` | | 56.8 s (0.96×) | 25.4 s (1.51×) |
| | `fl` / `fl-fit` | 327.8 s (1.21×) | 58.1 s (0.94×) | 19.7 s (1.95×) |
| R_P = 3, batches 25–26, 3 repeats | `forward` | | 63.0 s | 30.8 s |
| | `fl-fit` | | 50.9 s (1.24×) | 32.5 s (0.95×) |

Per batch in the repeated run, `fl-fit` against `forward` was 1.04× and 1.45× at 8 workers and
1.11× and 0.84× at 16. The 1.51× of `forward-fit` over `forward` in the single-repeat run, for
identical code, bounds what any one ratio here can mean. What holds across both R_P = 3 runs is that
the shipped team is already 7 to 13× the serial kernel on these batches, which leaves the FL order
no 2× to find against it on this host; and that FL's serial pass is 1.21× the forward order's on
the two largest batches (it does 0.79× the products, #2146 §4) but 1.01× on R_P = 2.

### 5a. R_P = 4's first batch past the cap

The bounded run (`--arm-workers 32 --arm-labels forward-fit,fl-fit --min-columns 216000
--max-batches 27`, 32 physical cores, 21 minutes) drove F4 through batch 25 on a fitted 32-worker
team and replayed batch 26: 178,488 rows, 240,996 columns, 4,807 pair rows, 416 candidates. A
32-worker forward pass needs 312 bytes a column there, 75.2 MB against the 67.1 MB cap, so the
shipped `Auto { max_workers: 32 }` refuses it and runs the batch on the calling thread, which is
M43's stop. Fitted:

| Arm | Workers | Fitted | Elimination | Forward (or sweep + echelon) | Backward | Worker busy, summed | Slowest worker |
|---|---:|---|---:|---:|---:|---:|---:|
| `forward-fit` | 27 | yes | 386.1 s | 343.8 s | 42.3 s | 9,230.8 s | 343.7 s |
| `fl-fit` | 32 | no (the sweep's row fits 32) | 384.6 s | 328.3 + 36.0 s | 20.3 s | 11,376.0 s | 362.9 s |

The 27 workers were busy for 9,231 s between them and the slowest finished within 0.5% of the pass,
so the cut team is balanced; the shipped path would have spent that work on one thread. That serial
time was not measured here (an hour or more on this host), so no ratio against it is claimed: it is
step 2 of §7. The FL arm reaches all 32 workers, because the sweep charges no publication slots,
but does more summed work and finishes in the same time.

Whole call, R_P = 2 complete (`m34_matrix --engine adaptive`, 5 interleaved rounds, 14 batches on
the team at 8 and 16 workers):

| Workers | Arm | Call | Elimination | Ratio (call, elimination) |
|---:|---|---:|---:|---|
| 1 | shipped (serial) | 33.42 s | 30.53 s | |
| 1 | `fl-fit` | 32.02 s | 29.09 s | 1.04×, 1.05× |
| 8 | shipped | 7.27 s | 4.61 s | |
| 8 | fitted | 6.67 s | 4.57 s | 1.09×, 1.01× |
| 8 | `fl-fit` | 6.98 s | 4.47 s | 1.04×, 1.03× |
| 16 | shipped | 5.41 s | 3.39 s | |
| 16 | fitted | 5.86 s | 3.45 s | 0.92×, 0.98× |
| 16 | `fl-fit` | 5.52 s | 2.70 s | 0.98×, 1.26× |

## 6. The controls that kept the FL order opt-in

`batch_order_study`, complete calls, 5 interleaved rounds per arm on 16 physical cores; elimination
median, ratio against the shipped forward team at the same worker count:

| Problem | `forward+fit` 8 | `fl+fit` 8 | `forward+fit` 16 | `fl` 16 | `fl+fit` 16 |
|---|---:|---:|---:|---:|---:|
| `cyclic-7` at 32003 | 1.05× | 0.86× | 0.95× | 0.73× | 0.67× |
| `cyclic-7` at 2^31 − 1 | 0.92× | 0.83× | 0.92× | 0.67× | 0.72× |
| `katsura-10` at 32003 | 1.06× | 0.94× | 1.00× | 0.88× | 0.95× |
| `mq-random-10` at 32003 | 0.90× | 0.97× | 1.20× | 1.05× | 1.12× |
| `mq-planted-wide-14` (64-bit) | no batch on workers; every arm 1.4–1.6 ms | | | | |

`cyclic-7` still loses 14 to 33% in the FL order, as in #828 (0.94–0.98× there, on a quieter box),
and no arm fitted or fell back. The planted 64-bit MQ rung in the corpus is too small to dispatch,
so the 64-bit evidence is Poseidon2 itself (§5). The plan's planted MQ-16 was not run: the
generated corpus stops at 14 variables and Z0's `mq-full-16` takes tens of minutes a call at 8
workers, past this study's hour.

## 7. For #2136: the P620 read

Build `--release` at this commit or later. `m34_matrix`'s conventional `counters` now carry
`parallel_batches`, `parallel_fallback_batches`, `parallel_fitted_batches` and
`parallel_max_workers`.

```sh
python3 -B tools/permutation_corpus.py catalog poseidon2-rf2-rp3-s0@goldilocks \
    poseidon2-rf2-rp4-s0@goldilocks > catalog.json
bin=$CARGO_TARGET_DIR/release/examples
# 1. R_P = 3 complete, whole call, shipped vs fitted vs fitted FL at 32 workers (interleave rounds):
for flags in "" "--fit-parallel-workers" "--fit-parallel-workers --faugere-lachartre"; do
  $bin/m34_matrix --catalog catalog.json --id poseidon2-rf2-rp3-s0@goldilocks \
      --engine adaptive --workers 32 --stages $flags
done
# 2. R_P = 4 bounded at 32 workers: shipped and fitted under the same wall. Shipped should report
#    parallel_fallback_batches > 0 from batch 26; fitted, parallel_fitted_batches > 0 and none.
for flags in "" "--fit-parallel-workers"; do
  $bin/m34_matrix --catalog catalog.json --id poseidon2-rf2-rp4-s0@goldilocks \
      --engine adaptive --workers 32 --stages --wall-s 3600 --heartbeat rp4.beat $flags
done
# 3. Batch level, R_P = 4's first batches past the 32-worker cap, fitted forward vs fitted FL with
#    candidate equality (the shipped arm would be the serial kernel there, so it is left out):
$bin/pivot_dependency_map --catalog catalog.json --id poseidon2-rf2-rp4-s0@goldilocks --arms \
    --arm-workers 32 --arm-labels forward-fit,fl-fit --min-columns 216000 --max-batches 28
```

Run each under `taskset` on exactly 32 cores; `Auto` never uses more than the process may.

## 8. What this leaves

- **Fitting** is exact, inert below the cap, and puts R_P = 4's first refused batch on 27 balanced
  workers, so it is a candidate default once step 2 above shows the whole call; until then it is
  opt-in, as M44 requires before Z0 is frozen (#2145). The shipped behaviour it replaces is a
  refusal that idles every worker but one, so the decision is between that and a smaller team.
- **The FL team** has no case for a default: it ties or beats the shipped team on Poseidon2 by a
  margin this host cannot separate from noise and still loses on `cyclic-7`.
- **Panels** (#2146 §8.3) were not built: nothing here needs pivot selection held to the forward
  order, since every arm's candidates already agree.

## 9. The instrument

`examples/pivot_dependency_map.rs` gains `--arms`, `--arm-workers`, `--min-columns` and
`--arm-labels`, and lifts the live-byte budget with the other limits so that bounded R_P = 4 runs
reach the wide batches. #2146 §9 asked that the example leave with this study; it stays because §7
step 3 is #2136's batch-level read and the example has no feature of its own. Retire it with
#2136.
