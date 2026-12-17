# #2157: M44 package D, the P620 validation of the AIR representation and pair options

Read 2026-12-17 on the bench host, publication mode, CCDs 1–4 reserved. The finding is
[`docs/research/2157-air-options.md`](../../docs/research/2157-air-options.md). The four required
jobs ran (1,563 attempts, 5 flagged); `air-repeat` (`3a90dd66e05c`) was cancelled unrun. Measured
commit `7e10f19d` (tag `measured/2157-air-options`). Issue #2157, plan
[`MILESTONE-FOUR-HOUR-BARRIER.md`](../../docs/MILESTONE-FOUR-HOUR-BARRIER.md) §3 D. Z0 is frozen in
[`m44-z0.md`](../../docs/research/m44-z0.md) (`9b61b171`, pinned binaries under
`/buildcache/cargo-target/zeebra-1908/`, never rebuilt).

## What is compared

One `m34_matrix` binary built from this tree, every option driven by a flag, so the arms differ
only in options. Built `--release --locked`, thin LTO, 16 codegen units, rustc 1.99.1,
`CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2157/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`
into an empty directory (15 min 42 s).

| Item | Value |
|---|---|
| Tree | `7e10f19d521df8a9479452d8543fb29b8d94b5f5` (`origin/main` when built; this branch adds only `research/2157-air-options/`) |
| `main` binary, pinned copy `/buildcache/cargo-target/zeebra-2157/pinned/m34_matrix-main` | `426c708edf586d59fae662983406845460cf98bfb06b015b3f5e0ee4d9ba405f` |
| Z0 `m34_matrix` (AIR heights 1, 2 and the narrow controls) | `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36` |
| `zeebra-z0h` (Z0 plus the height-3 shape; height 3 and `z0h` control) | `fca464a8e397000211bc38db1faf9e063beb14cfddb2587d4610899b6686750b` |
| `comparand_arm` (Z0's) and grobx driver `2258840b…` (#2168) | `58ac8f09…`, `2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa` |
| `grobx-plain.sh` (adds `signatures: false` to the driver's request) | `cf910c207d995f4ebf0fdb33621c13436fa720dd6c7c3f96055cfd72ccd858e6` |

Flags, arm suffix `main-<set>`: `leads` = `--sparse-pair-leads` (#1939, `F4Pairs::sparse_leads`);
`ordered` = `--ordered-row-insert` (#2177); `indexed` = `--indexed-term-sort` (#1941);
`symbolic` = `--sparse-symbolic` (#1939, merged as #2214, rank 5 of #2148 and not in the task list,
so it is read alone and in `all-four` only); `ordered-indexed`; `leads-ordered-indexed` ("all
three"); `all-four`; `default` = no flags (every preset has them off).

## #1936 is in every `main-*` arm; Z0 does not have it

`0bf98347` (#1936, one lcm per old element) is on `main` and not in Z0. #2018 pinned it as a guard
failure (Cyclic-7 at 2³¹ − 1, 1.167× at eight workers; AIR chain 1 1.02–1.04× slower; chain 2
faster). The gate is #2201 (PR #2205, open, #2201 re-claimed 2026-12-16). So:

- `main-default` ÷ `z0` reads "everything merged since Z0", #1936 included. It is not the options.
- `sparse_leads` replaces the full-width update above 32 variables, so `main-leads*` arms do not run
  #1936's precompute on the AIR chain. Under it, #1936 cannot be separated from the pair option.
- On the narrow rows (32 variables or fewer) `leads` and `symbolic` are never installed; the arms
  `main-leads`, `main-all-four` there must equal `main-default`, and `main-default` ÷ `z0` on
  Cyclic-7 at eight workers is expected to re-show #1936's ~1.17× until #2201 lands.
- No #1936-off arm exists (it has no flag and reverting `0bf98347` does not apply cleanly over
  #2190). When #2205 merges, rerun `air-main` as `air-repeat` on that tree (new binary, new commit
  in the manifest) to read it.

## Jobs

All publication mode, CPUs 8–39 (`placement: whole-ccd`), attended, `interleave: rotate`, attempt
cap 600 s (300 s narrow), the Z0 job's RSS and memory limits. Z0 and the defaults sit inside every
job so every ratio is paired inside one job. Estimates are `plan.py`'s cost model (Z0's medians,
smoke-tested option speed-ups, 15% margin); the manifests hold them as aggregate caps.

| Job id | Name | Required | Cells | Reps | Estimate | What |
|---|---|---|--:|--:|--:|---|
| `cc7a08d70e78` | `air-main` | yes | 483 | 7 | 2.57 h | AIR 1–3 at 1, 8, 32 workers: `z0` (h1, h2), `z0h`, `main-default`, `main-leads`, `main-ordered-indexed`, `main-leads-ordered-indexed`, grobx default, grobx plain F4 |
| `0ee96ce5b598` | `air-single` | yes | 378 | 7 | 2.48 h | `z0h`, `main-default`, then each alone: `ordered`, `indexed`, `symbolic`; and `all-four` |
| `ec76dc1caf53` | `air-stages` | yes | 162 | 3 | 1.08 h | `--stages --heartbeat` arms: `z0h`, `default`, `leads`, `ordered-indexed`, all three, all four |
| `54f6ce4a579f` | `narrow` | yes | 540 | 15 | 0.51 h | Cyclic-7 and Katsura-11 at 2³¹ − 1, `--engine f4`, 1/8/32 workers: `z0`, `default`, `leads`, `ordered-indexed`, all three, all four (#2018's guard rows; bound 1.02×) |
| `3a90dd66e05c` | `air-repeat` | optional | 483 | 7 | 2.57 h | `air-main` again: a second session, which `m44-z0.md` §1.7 item 3 needs before a comparand cell scores; cancelled unrun: no decision needed it (note §6) |

Required: about 6.6 h of the package's budget; with the optional job 9.2 h, under 10. Cell counts
are `bench-job status`'s. `plan.py --list` prints the table; `plan.py JOB --agent ID` regenerates a
manifest; `jobs/` holds those submitted.

## Reproduce

```sh
tools/bench-job quiet-needed          # exit 1: no publication job a build would hold
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job run <job id>          # attended; one at a time
tools/bench-reserve.sh release
python3 research/2157-air-options/tables.py extract /buildcache/bench-jobs/{cc7a08d70e78,0ee96ce5b598,ec76dc1caf53,54f6ce4a579f} \
    --out research/2157-air-options/records.jsonl.gz
python3 research/2157-air-options/tables.py tables research/2157-air-options/records.jsonl.gz > research/2157-air-options/tables.md
```

`tables.py` reuses M43 A's `extract` (`../1908-z0/tables.py`); `records.jsonl.gz` holds one line per
attempt and `tables.md` every median, paired ratio, digest count, peak and stage split.

## Reading the results

- **Digest equality.** `tools/bench-job report <job>` verifies basis digests across arms per row; a
  smoke outside any job (dev, one worker, CPU 60–61, not a measurement) already agrees: AIR
  chain 1 `4e12d9b7…` and chain 2 `fb8d35ab…` across Z0 and all eight option sets, Cyclic-7
  `b20be811…` and Katsura-11 `c6d8e866…` across Z0 and the option sets; grobx default and plain
  return `4e12d9b7…` on chain 1. Height 3 ran (`3c98edf3…`, all four options) and has no other
  smoke. Whether `signatures: false` takes effect in the driver is not verified beyond the request
  edit (the reply does not echo the route).
- **Ratios** are medians of per-repetition ratios inside a job (`tools/bench_stats.py`,
  paired bootstrap), never across jobs. Target: 2× on `call_ns` over Z0 at each height, per worker
  count; ≤ 5× grobx default as the stretch. Individual options before combinations: compare
  `air-single` arms to `main-default`, then `air-main`'s combinations.
- **Controls.** `z0h` ÷ `z0` at heights 1, 2 (harness control, [0.98, 1.02]); `narrow` guards.
- **Stages** from `air-stages` (`remainder_stages`, `setup`, `pairs_ns`, `symbolic`); peak RSS from
  the attempt records (`call_peak_rss_bytes` and the cgroup peak).
- Dev-smoke call times at one worker on a loaded host (context only): chain 1 Z0 2.23 s,
  default 1.85, leads 1.36, ordered 1.37, indexed 1.69, symbolic 1.75, ordered+indexed 1.28, all
  three 0.82, all four 0.69; chain 2 Z0 15.4, default 9.2, leads 5.7, ordered 7.6, indexed 9.1,
  symbolic 9.5, ordered+indexed 8.1, all three 3.8, all four 3.1.

## Not covered

Grobx plain F4 beyond the wrapper; heights above 3; the 2× target needs the published read, not
this smoke. #2201 (the lcm gate) is not in any arm.
