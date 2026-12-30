# #2631: M48 I, the pre-freeze check and the integration read on the final tree

The note will be `docs/research/m48-i-integration.md`; the plan is
`docs/MILESTONE-PRODUCT-RATE.md` §4 and §5. This directory holds the jobs as declared before any
attempt, the manifests as submitted, the records and the tables.

- **Candidate tree (`final`):** `f68e790b2cbbabfb5a6973754d007cd1541f469e`, `main` at #2628's merge
  (PR #2657), every M48 code package merged. `build-final.json` holds its three links from
  `tools/guard_protocol.py build`; `l0` is the release link every scored arm runs.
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

## Files

| File | What |
|---|---|
| `plan.py` | the jobs: `plan.py JOB --agent ID > jobs/JOB.json` |
| `tables.py` | `extract`, `tables`, `scored`, `comparands`, `flagged`, `ledger` |
| `build-final.json` | the candidate's three links, as `guard_protocol.py build` wrote it |
| `floor-z0.json` | M48 A's publication floor, the protocol's `floor` output |
| `comparand-arms.json` | the grobx and msolve arms, from M48 A's panel |
| `jobs/` | every manifest as submitted |
