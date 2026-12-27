# #2460: M46 I, the integration read on the final tree

The note is [`docs/research/m46-i-integration.md`](../../docs/research/m46-i-integration.md); the
plan is `docs/MILESTONE-WORKING-CORES.md` §4 and §5. This directory holds the jobs as declared
before any attempt, the manifests as submitted, the records and the tables. It also carries the
scored read of #2457 (`research/2457-second-lane/scored.py`) and the pinned read #1916 owed
(`research/1916-wide-ring/pinned_manifest.py`), which share the final tree.

- **Final tree (`final`):** `7dcccdebefd01479da403b18bd819ea952634f3f`, `main` at #2517's merge.
  `research/2457-second-lane/build-final.json` holds its `m34_matrix` SHA-256,
  `ea81fd7931e8f0c6621ae55f611820ddc7c6ab1c67509f6aa540fb013e4f59b7`.
- **Z0 (`z0`):** `4d6333aef628e448ea94102e3d7349cbfdd85b01`, tag `v0.11.0`, `m34_matrix` SHA-256
  `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`, from the pinned store, not
  rebuilt.
- **The #2339 decision's arms:** `base` is `main` at `fe51d5a6e842d8e9964ea7961971e5c0b70b070b`
  (`build-base.json`, `a9e8bfcd…d05a`); `cand` is draft #2517 rebased onto it,
  `5f9153d3c637d78a3f8d17b87221c0aa27d72e7c` (`build-probe.json`, `0d444896…fe34`).
- **K's re-read:** `32726d7c88909bf8efa917edfe30b9d8bbdeb090`, branch `research/2457-k-reread`
  (#2280's four commits) rebased onto the final tree, built with `--features research-band-trace`
  (`build-kband.json`, `f50dadbb…c330`).
- **Comparands:** grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`, msolve 0.12.0
  `ee8e27aa` (`dd49faeb…242f`) as it ships, through `comparand_arm` `7256d4c4…548e` (`559a2b7f`):
  M45's panel arms by hash (`research/2279-panel/jobs/air-c84b5f7b51ff.json`), nothing rebuilt.
- **Build:** an archive of the commit into an empty target directory, `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0 cargo build --release --locked -j24 --example m34_matrix`, thin LTO and 16
  codegen units from `Cargo.toml` (`research/2457-second-lane/build.sh <commit> final`; the other
  three arms by the same recipe under `/buildcache/cargo-target/zeebra-2460`), each started with
  `tools/bench-job quiet-needed` at 1. Every binary is in the pinned store
  (`tools/pinned_store.py get <sha256>`).
- **Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
  `tools/bench-job` publication mode on CPUs 8–39 (CCDs 1–4, reserved by the drain), an attempt on
  the first *w* of them, arms rotated one place a repetition, no retries, unattended
  (`bench-job submit --unattended`, run by the `zeebra-bench-drain` unit). K's re-read is the one
  development read.

## Declared before any attempt

No arm passes a flag. `plan.py --list` and `research/2457-second-lane/scored.py --list` print the
jobs; every manifest of both sessions was committed and pushed before its first attempt.

| Job | Rows | Workers | Arms | Pairs, session 1 / 2 | Estimate (s) |
|---|---|---|---|--:|--:|
| `probe` | Katsura-12 at BabyBear, Katsura-7 at 2³¹ − 1, AIR chain heights 1 and 2, the point task | 8 | `base`, `cand` | 9 / – | 300 |
| `guards` | M40's 24 guard rows | 1, 8, 32 | `z0`, `final` | 3 / 3 at 32 (`guards-s2`) | 3,000 / 1,100 |
| `scored-h412` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | `z0`, `final` | 9 / 9 | 900 / 900 |
| `air` | Poseidon2 AIR chain heights 1–4, the basis | 8 | `z0`, `final` (`new`) | 9 / – | about 1,800 |
| `air-comparands` | the same four rows | 8 | `final`, `grobx`, `msolve` | 3 / – | 900 |
| `scored-b8bb` | `bilinear-8x8-s1@babybear` | 32 | `z0`, `final` | 5 / 5 | 6,750 / 6,750 |
| `scored-b8gl` | `bilinear-8x8-s1@goldilocks`, the selected tier's line (256 GiB) | 32 | `z0`, `final` | 5 / 3 | 22,500 / 13,500 |

**Gates** (plan §4), applied by `tables.py`, which is #2277's with this read's arms:

- A cell's figure is the median of the paired `call_ns` ratio, `final` ÷ `z0`, per repetition
  inside one job, with its 95% bootstrap interval. T32 ÷ T8 on the held-out row is reported beside
  it and scores nothing.
- A guard cell is *over* when that median is above 1.02 and **fails** when the whole interval is.
- Median paired peak-RSS ratio at most 1.10 and no pair above 1.25.
- One basis digest a row across every arm and clean attempt.
- A cell holding a harness-flagged attempt is read once more (`guards-reread`, or the job again).
- A 32-worker cell ranks only from two sessions on different days (protocol §7.5): session 2's
  manifests are `jobs/scored-*-s2.json` and `jobs/guards-s2.json`, staged and not submitted on
  2026-12-27.
- The #2339 decision: #2517 merges if both Katsura rows are inside 1.02 of `base` with the
  interval of the paired ratio.
