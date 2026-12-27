# #2457: the second lane, development A/B and the staged scored read (M46 package C)

**Status: development reads only; the scored read is staged and not submitted.** Nothing here is a scored figure. The gate count and the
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
| `scored.py` | the scored read's jobs: `scored.py JOB --session N --agent ID` prints a manifest |
| `plan.py` | the jobs: `plan.py ab --agent ID` writes `jobs/ab-*.json` |
| `ab.py` | the paired ratios and the digest comparison from the jobs' journals |
| `dev-ab.md` | its output for the three jobs: `ab-bb` `6ede1be3baf4`, `ab-b8` `e6f76c67ad8c`, `guards-guard` `f3fc5854f8ab` |

## What ran

2026-12-27, bench host (Threadripper PRO 5995WX), CCDs 1–4 reserved, dev mode with other sessions on the box. `base` `0c7f205a` (binary `fe472a7f…`), `lane` `17ea5556` (binary `4f813a5b…`), full digests in `build-*.json`. 1,889 s of child wall (0.52 h).

## The scored read, staged (`scored.py --list`)

Declared before any attempt and not submitted. Two arms with no flag: `z0`, the `m34_matrix` of
tag `v0.11.0` (`4d6333ae`, binary `13aef68bbaa3`, already in the pinned store), and `final`, the
commit the coordinator names, built with `build.sh <commit> final`. `tools/bench-job` publication
mode, CPUs 8–39 with CCDs 1–4 reserved, arms rotated so that a repetition is a pair, no retries,
attended (`bench-job submit`, then `bench-job run <id>`). Rows, records and command lines are the
ones Z0 was read with (#2456).

| Job | Row | Workers | Pairs, session 1 / 2 | Estimate, session 1 / 2 (h) | Attempt cap (s) |
|---|---|---|--:|--:|--:|
| `h412` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | 9 / 9 | 0.25 / 0.25 | 270 |
| `b8bb` | `bilinear-8x8-s1@babybear` | 32 | 5 / 5 | 1.88 / 1.88 | 3,630 |
| `b8gl` | `bilinear-8x8-s1@goldilocks`, #2278's selected-tier line (256 GiB) | 32 | 5 / 3 | 6.25 / 3.75 | 14,400 |

Session 1 is 8.38 h of child wall and session 2 is 5.88 h. The two sessions of a job run on
different days; the session is in the job's name (`m46-c-scored-<job>-s<N>`) and sets the pairs.
The estimates take Z0's calls (17.0 and 11.5 s; 817 s; 2,674 s) and the development ratios above,
with the Goldilocks row assumed at the BabyBear ratio.

```bash
research/2457-second-lane/build.sh <FINAL> final          # when `tools/bench-job quiet-needed` exits 1
tools/bench-reserve.sh reserve 1,2,3,4
research/2457-second-lane/scored.py h412 --session 1 --agent "$(scripts/agent/zb-claim.sh id)" \
  > research/2457-second-lane/jobs/scored-h412-s1.json
tools/bench-job submit research/2457-second-lane/jobs/scored-h412-s1.json   # then: bench-job run <id>
tools/bench-reserve.sh release
research/2457-second-lane/ab.py --arms z0,final /buildcache/bench-jobs/<id>...
```

`ab.py` pairs within a job, so both sessions' job directories go on one command line.

## K's re-read, staged (`k-reread.sh`)

The plan's §3 C asks, after a go, for #2280's blocked two-pass sweep on the new scheduler, one
pair on the bilinear 8×8 call. Its four commits (`1eeb7917`, `f9e3459f`, `9e494b59`, `2d4b8e75`,
tag `measured/2280-band-block`) cherry-pick onto this branch without a conflict; the result has
not been compiled, since the box was held for a publication session when it was staged.
`build.sh <commit> kband` builds it with `--features research-band-trace`, and `k-reread.sh
OUT_DIR` runs one binary twice on CPUs 8–39, shipped and then with `ZEEBRA_BAND_BLOCK=d65536`
(K's choice), about 0.3 h. It is a development read, as K's own pair was: a `bench-job` arm cannot
carry the environment variable.

**What it can still show.** K's sweep replayed at 2.45× on the cascade pass's band sweeps and at
about 1.0× on every other trace. A ranked pass now takes one row to a claim, so on a ranked batch
those sweeps no longer exist and the blocked sweep acts in phase A only.
