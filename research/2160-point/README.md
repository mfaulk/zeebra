# #2160 and #1778: M44 package G, the point task and the border ceiling

The finding is [`docs/research/m44-g-point.md`](../../docs/research/m44-g-point.md). The jobs were
declared and staged before any attempt (PR #2239) and run 2026-12-17 under
`tools/bench-reserve.sh reserve 1,2,3,4`; the two optional jobs were not run.

**Measured at:** Z0 `9b61b171` (the pinned binaries of #1908, never rebuilt) beside
`main` at `7e10f19d`, built from `git archive 7e10f19d` (`main.tar` SHA-256 `0963bab9…`) into the
empty `/buildcache/cargo-target/zeebra-2160/target` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked -j24 --example m34_matrix` (15 min 43 s).

| Arm binary | SHA-256 |
|---|---|
| Z0 `m34_matrix` | `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36` |
| `main` `m34_matrix` (`7e10f19d`) | `1ce0fd33b4f6307bee7b19b6f2f1ec6dfeba4a5f15d4d3eb567977eaedf62e15` |

`main` carries #2181 (conversion borrows the basis) and `--moment-certificate`. Z0 has neither.
`plan.py` regenerates `jobs/*.json`; `bench-job submit` copies the binaries and checks the hashes.
`tables.py extract b14a7d1ff2f7 4d1502c809bf 969785e60447 --out records.jsonl.gz` reads the
journals under `/buildcache/bench-jobs/`, and `tables.py tables records.jsonl.gz > tables.md`
writes the tables (42 attempts, all clean and complete).

## Jobs

Publication mode, CPUs 8-39 (physical cores of CCDs 1-4), `placement: whole-ccd`, ten-minute wait,
`interleave: rotate`, no retries. The estimate is child wall; the budget is the estimate plus one
attempt's cap, which the journal charges ahead.

| Job | Id | Rows, workers | Arms | Reps | Estimate | Budget | Required |
|---|---|---|---|--:|--:|--:|---|
| `point` | `b14a7d1ff2f7` | Goldilocks R_P = 3 point task, 16 and 32 | `z0`, `main`, `main-moments` | 3 | 1.6 h | 2.17 h | yes |
| `k13` | `4d1502c809bf` | Katsura-13, 8 and 16 | `z0`, `main`, `main-ceilings` | 3 | 0.5 h | 0.75 h | yes |
| `k14` | `969785e60447` | Katsura-14, 8 and 16 | `main-ceilings-team` | 3 | 1.4 h | 1.83 h | yes |
| `k14-denominator` | `a7aa91244b3b` | Katsura-14, 8 | `main-noceil-team` (160 GiB limit) | 2 | 0.8 h | 1.33 h | no |
| `point-repeat` | `ff15b00f2109` | the `point` row, 16 and 32 | `z0`, `main-moments` | 3 | 1.0 h | 1.54 h | no |

Required: about 3.5 h estimated, 4.75 h of budget. All five: about 5.3 h estimated, 7.6 h of budget.
The estimates come from Z0's stage splits (`docs/research/m44-z0.md` §2.4: 375 s and 322 s) and
M43 V's Katsura-14 walk (867-888 s); they are not measurements.

- `ceilings` is `--memory-ceiling 64G --border-ceiling 64G`. `ceilings-team` adds `--conversion
  classical --dependence-workers {workers}`, the route M43 V's read of #1778 used.
- `main-moments` is `main` plus `--moment-certificate`, so `main-moments` against `main` is the
  certificate and `main` against `z0` is #2181 and everything else since Z0.
- No R_P = 4 conversion is scheduled (`docs/research/quotient-117649-forecast.md`: 9.2 h, 296 GiB).
  Its §6 criterion applies only if an R_P = 4 basis ever completes.
- Katsura-14 without the ceilings stops at the 64 GiB limit (M42 O, M43 V), so `k14-denominator` is
  the only way to a construction ratio there. It holds about 120 GiB of the box.

## Run (an attended session)

```sh
tools/bench-job quiet-needed          # exit 1 means nothing to wait for
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job run b14a7d1ff2f7      # then 4d1502c809bf and 969785e60447; the optional two last
tools/bench-reserve.sh release
```

Do not build while a job runs. `tools/bench-job report <id>` is the per-job read; the journals and
records are under `/buildcache/bench-jobs/<id>/`.

## How to read it

- **#2160 target:** `main-moments` total call at 32 workers at most 0.80 of `z0`, the median of
  per-repetition ratios inside one job (`tools/bench_stats.py`). Z0's 32-worker point task was
  321.7 s in #2145. Report the stages (basis, operators, sequence, dependence, extraction, check)
  separately; the forecast expects the forward certificate's 66-73 s to leave `dependence`. The lex
  digest must be equal across arms and `check` must pass against the original equations. Three
  clean pairs a cell are not the nine of a speed claim (plan §4), so a ratio near the target is
  descriptive until integration reads it on the held-out seed.
- **Process RSS** is `call_peak_rss_bytes` and the cgroup peak. **Conversion heap is not in a bench
  record:** `m34_matrix` has no allocator counter. #2181's 3.52 to 0.66 GB at D = 16,807 came from
  the tracking allocator in `research/1966-operator/matrix_free.rs` (`run-bench.sh <new scratch dir>
  rp3`, development mode, Wiedemann workers fixed at 8). Run it once after the jobs on `main` and
  report it beside RSS. It has not been run at `7e10f19d`, and whether it still builds is unchecked.
- **#1778:** per `ceilings` cell, peak RSS over the operators' bytes at most 6x, Katsura-14 complete
  inside the 64 GiB, 30 minute tier, and `operator_construction_ns` at most 1.0x of the cell without
  the ceilings (`main` on Katsura-13, `k14-denominator` on Katsura-14). Tabulate with
  `research/1805-r-adoption/adoption_tables.py`, as `research/1778-o-adoption/` did.
