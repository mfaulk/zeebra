# #2457: the second lane, development A/B (M46 package C)

**Status: development reads only.** Nothing here is a scored figure. The gate count and the
projection are in [`docs/research/m46-c-census.md`](../../docs/research/m46-c-census.md) §4a, and
their records in [`../2443-census/`](../2443-census/) (`gate.jsonl.gz`, `gate.md`).

## What is compared

| Arm | Tree | Build |
|---|---|---|
| `base` | `origin/main` at the commit in `build-base.json` | `build.sh`: an archive of the commit, an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `cargo build --release --locked -j24 --example m34_matrix` |
| `lane` | the same `main` plus the branch, the commit in `build-lane.json` | the same |

Neither arm passes a flag: the lane is the default of its tree.

## Jobs (`plan.py --list`), `tools/bench-job` dev mode, CCDs 1–4, arms rotated

| Job | Rows | Workers | Pairs | Reads |
|---|---|---|--:|---|
| `ab-bb` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | 5 | the call ratio |
| `ab-b8` | `bilinear-8x8-s1@babybear` | 32 | 1 | the call ratio on the gate's row |
| `guards-guard` | M40's 24 guard rows (`research/2277-combined/plan.py`) | 8 | 1 | the basis digests, arm against arm |

## Files

| File | What |
|---|---|
| `build.sh` | one arm's binary from a commit, pinned |
| `plan.py` | the jobs: `plan.py ab --agent ID` writes `jobs/ab-*.json` |
| `ab.py` | the paired ratios and the digest comparison from the jobs' journals |
| `dev-ab.md` | its output for the three jobs: `ab-bb` `6ede1be3baf4`, `ab-b8` `e6f76c67ad8c`, `guards-guard` `f3fc5854f8ab` |

## What ran

2026-12-27, bench host (Threadripper PRO 5995WX), CCDs 1–4 reserved, dev mode with other sessions on the box. `base` `0c7f205a` (binary `fe472a7f…`), `lane` `17ea5556` (binary `4f813a5b…`), full digests in `build-*.json`. 1,889 s of child wall (0.52 h).
