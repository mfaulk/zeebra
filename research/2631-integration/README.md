# #2631: M48 I, the pre-freeze check and the integration read on the final tree

The note will be `docs/research/m48-i-integration.md`; the plan is
`docs/MILESTONE-PRODUCT-RATE.md` §4 and §5. This directory holds the jobs as declared before any
attempt, the manifests as submitted, the records and the tables.

- **Final tree (`final`):** `f68e790b2cbbabfb5a6973754d007cd1541f469e`, `main` at #2628's merge
  (PR #2657), every M48 code package merged; frozen after the pre-freeze check, tag
  `measured/m48-final-tree`. `build-final.json` holds its three links from
  `tools/guard_protocol.py build`: `l0` `07956ecfaa07ba7179c2c79282842b90f63f242760ec35f7ebbc27c5e062f083`,
  the release link every scored arm runs, `l1` `484d4d55…688e`, `l2` `a76fcedf…7b2c`. `main` gained
  one source change while the links were built (#2656, a univariate kernel, `d5b5a8bd`); it is
  not in the frozen tree.
- **Z0 (`z0`):** `8c8b6836a0e582c626f75b365193806cadbd0fe6`, tag `v0.12.0`, `m34_matrix` SHA-256
  `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`, with its relinks
  `1233e7af…5fad` and `e1c034fb…801c` (`research/2590-guard-protocol/build-z0.json`), from the
  pinned store, not rebuilt.
- **The floor:** `floor-z0.json` is M48 A's publication floor at 1, 8 and 32 workers (0.0055,
  0.0047, 0.0057), copied byte for byte from `research/2624-baseline/floor.json` on branch
  `research/2624-m48-baseline` at `ba645d79` (draft PR #2636), job `20f98754113e` and its re-reads.
- **Comparands:** grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`, msolve 0.12.0
  `ee8e27aa` as it ships, through `comparand_arm` `7256d4c4…548e` (`559a2b7f`):
  `comparand-arms.json` is the two arms of M48 A's panel job `air-d8df0a272bf9`, by hash.
- **Build:** `python3 tools/guard_protocol.py build <commit> --tree final`: a `git archive` of the
  commit into an empty target directory under `/buildcache/cargo-target/zeebra-2631`,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`
  (thin LTO, 16 codegen units, Z0's recipe), then two relinks with
  `--shuffle-sections=.text*=N`, each under `bench-job build-lock`, started with
  `tools/bench-job quiet-needed` at 1. Every binary is in the pinned store.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved), an attempt on the first
  *w* of them, arms rotated one place a repetition, no retries, unattended
  (`bench-job submit --unattended`, run by the `zeebra-bench-drain` unit).

## Declared before any attempt

No arm passes a flag. `plan.py --list` prints the jobs; every manifest is committed and pushed
before its first attempt, and kept as submitted in `jobs/<label>-<job id>.json`.

| Job | Rows | Workers | Arms | Pairs | Estimate (s) |
|---|---|---|---|--:|--:|
| `prefreeze` | M40's 24 guard rows (the protocol's screen); planted MQ-20 at 2³¹ − 1 and the held-out 4×12 at 8 and 32; the AIR chain's basis heights 1–4 at 8 | 1, 8, 32 | `z0`, `final` | 3 | 3,300 |
| `prefreeze-layout` | `babybear/mq-full-11-s0`, declared into a layout read | 8, 32 | six links | 9 | 200 |
| `prefreeze-b8` | bilinear 8×8 s1 at BabyBear | 32 | `z0`, `final` | 1 | 1,000 |
| `wide-s1`, `wide-s2` | planted MQ-20 at 2³¹ − 1 (`m31/mq-dense-20-s20`), held-out bilinear 4×12 s8014 at BabyBear | 8, 32 / 32 | `z0`, `final` | 9 / 9 | 900 / 350 |
| `air` | Poseidon2 AIR chain heights 1–4, the basis | 8 | `z0`, `final` | 9 | 1,300 |
| `air-comparands` | the same four rows | 8 | `final`, `grobx`, `msolve` | 9 | 1,800 |
| `b8bb-s1`, `b8bb-s2` | bilinear 8×8 s1 at BabyBear | 32 | `z0`, `final` | 3 / 3 | 3,000 / 3,000 |
| `b8gl-s1`, `b8gl-s2` | bilinear 8×8 s1 at Goldilocks, #2278's selected-tier line (256 GiB) | 32 | `z0`, `final` | 3 / 3 | 7,200 / 7,200 |

**Gates** (plan §4):

- **The guard gate is #2590's protocol**, decided by
  `tools/guard_protocol.py gate <records> --num final --den z0 --floor floor-z0.json` over the
  `prefreeze` screen and the layout reads. `babybear/mq-full-11-s0` is declared straight into a
  layout read at 8 and 32 workers before the screen (it read 1.024 and 1.028 of Z0 on #2628's
  development reads), so it is decided by that read whatever its default links read. Any other
  cell `due` names after the screen gets one layout read.
- **The tree is frozen only if `gate` exits 0** and the peaks of the scored rows pass: median
  paired peak-RSS ratio at most 1.10 and no pair above 1.25, one basis digest a row.
- A scored cell's figure is the median of the paired `call_ns` ratio, `final` ÷ `z0`, per
  repetition inside one job, with its 95% bootstrap interval (`tables.py scored`).
- A cell holding a harness-flagged attempt is read once more. Nothing is read past that.
- A 32-worker cell ranks only from two sessions on different local days (protocol §7.5). A
  session-2 job is submitted only on a local day after every attempt of its row's session 1.

## What ran

Unattended under the drain, which reserved CCDs 1–4 for each job. Child wall is the sum of the
attempts' `process_wall_ns` (`tables.py ledger`).

| Job | Id | Stage | Attempts | Flagged | Child wall (s) |
|---|---|---|--:|--:|--:|
| `prefreeze` | `1313111f4d09` | pre-freeze | 480 | 8 | 3,158 |
| `prefreeze-layout` | `cc56d54b5b05` | pre-freeze | 108 | 5 | 49 |
| `prefreeze-b8` | `c039e91441cb` | pre-freeze | 2 | 0 | 984 |
| `prefreeze-reread` | `043d0706adf6` | pre-freeze | 24 | 0 | 124 |
| `prefreeze-layout2` | `d26a0185c609` | pre-freeze | 108 | 1 | 3,939 |
| `prefreeze-layout-reread` | `59d1ac8bea1b` | pre-freeze | 12 | 0 | 6 |
| `prefreeze-layout2-reread` | `2cce5618c699` | pre-freeze | 6 | 0 | 9 |

The pre-freeze check ran 2026-12-30 from 13:40 to 16:45 local (EST). `gate.md` is
`guard_protocol.py gate prefreeze-records.jsonl.gz reread-records.jsonl.gz layout-records.jsonl.gz
--num final --den z0 --floor floor-z0.json`, which exits 0. The candidate was then frozen: tag
`measured/m48-final-tree`.

## Changed after staging

Every job below was written, committed and pushed before its first attempt.

- **`prefreeze-reread`**, after the screen: the six cells a flagged attempt left under three
  clean pairs (`reread.py screen`, two repetitions, so that `w59/eco-12` at 32 workers, left at
  one pair, reaches three).
- **`prefreeze-layout2`**, after the screen: the two cells `due` named, `gen-chandrasekhar-h-14`
  and `katsura-12` at BabyBear at one worker (1.026 and 1.021 on the default links).
- **`prefreeze-layout-reread`** and **`prefreeze-layout2-reread`**: the layout reads of
  `mq-full-11-s0` at 32 workers and `katsura-12` at one held seven and eight full repetitions after
  flagged attempts; each was read once more on the missing repetitions
  (`manifest layout --repetitions N`). `gate` had already called the first `pass` on its pooled
  default links, the fallback of #2658; the guide's rule, which keeps such a cell `due` until its
  one re-read, is what was followed.
- One flagged attempt of the `prefreeze` job's peak rows (MQ-20 at 32 workers, a bench clock 3.4%
  off) left that cell at two pairs. It is a peak read, not a guard, and was not re-read.
- **The pre-freeze check is four jobs, not one.** `bench-job` takes one repetition count a job, so
  the screen with the scored rows' peaks (three), the declared layout read (nine) and 8×8's peak
  (one pair) were submitted together as three jobs.

## Files

| File | What |
|---|---|
| `plan.py` | the jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `panel.py` | the panel on the final tree, M48 A's panel jobs with the final tree's arm |
| `reread.py` | a screen re-read of the cells a flagged attempt left short (M48 A's, for this read's trees) |
| `tables.py` | `extract`, `tables`, `scored`, `comparands`, `flagged`, `ledger` |
| `prefreeze-records.jsonl.gz`, `reread-records.jsonl.gz`, `layout-records.jsonl.gz`, `prefreeze-b8-records.jsonl.gz` | one line an attempt of the pre-freeze jobs |
| `gate.md` | the guard gate's table over the pre-freeze records |
| `build-final.json` | the candidate's three links, as `guard_protocol.py build` wrote it |
| `floor-z0.json` | M48 A's publication floor, the protocol's `floor` output |
| `comparand-arms.json` | the grobx and msolve arms, from M48 A's panel |
| `jobs/` | every manifest as submitted |
