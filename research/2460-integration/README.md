# #2460: M46 I, the integration read on the final tree

The note is [`docs/research/m46-i-integration.md`](../../docs/research/m46-i-integration.md); the
plan is `docs/MILESTONE-WORKING-CORES.md` §4 and §5. This directory holds the jobs as declared
before any attempt, the manifests as submitted, the records and the tables. It also carries the
scored read of #2457 (`research/2457-second-lane/scored.py`) and the pinned read #1916 owed
(`research/1916-wide-ring/pinned_manifest.py`), which share the final tree.

- **Final tree (`final`):** `fdc3dc22f6ebabe0b97a06c65af65274c140dca4`, `main` at #2523's merge,
  one commit after the gate fix of #2555. `research/2457-second-lane/build-final.json` holds its
  `m34_matrix` SHA-256, `1203e360e17b63af960f9c395a48d544d50799a14064ae05639d9634f45b7d77`.
- **First final tree (`preview/`):** `7dcccdebefd01479da403b18bd819ea952634f3f`, `main` at #2517's
  merge, `ea81fd7931e8f0c6621ae55f611820ddc7c6ab1c67509f6aa540fb013e4f59b7`
  (`preview/build-final.json`). One session was read on it; it missed two gates and scores nothing.
- **Z0 (`z0`):** `4d6333aef628e448ea94102e3d7349cbfdd85b01`, tag `v0.11.0`, `m34_matrix` SHA-256
  `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`, from the pinned store, not
  rebuilt.
- **The #2339 decision's arms:** `base` is `main` at `fe51d5a6e842d8e9964ea7961971e5c0b70b070b`
  (`build-base.json`, `a9e8bfcd…d05a`); `cand` is draft #2517 rebased onto it,
  `5f9153d3c637d78a3f8d17b87221c0aa27d72e7c` (`build-probe.json`, `0d444896…fe34`).
- **K's re-read:** `32726d7c88909bf8efa917edfe30b9d8bbdeb090`, branch `research/2457-k-reread`
  (#2280's four commits) rebased onto the first final tree, built with `--features research-band-trace`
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
jobs; every manifest was committed and pushed before its first attempt.

| Job | Rows | Workers | Arms | Pairs, session 1 / 2 | Estimate (s) |
|---|---|---|---|--:|--:|
| `probe`, `probe-k7` | Katsura-12 at BabyBear, Katsura-7 at 2³¹ − 1, AIR chain heights 1 and 2, the point task | 8 | `base`, `cand` | 9 and 45 / – | 300, 60 |
| `guards` | M40's 24 guard rows | 1, 8, 32 | `z0`, `final` | 3 / 3 at 32 (`guards-s2`) | 3,000 / 1,100 |
| `guards-near` | `katsura-12@babybear` | 8 | `z0`, `final` | 6 more / – | 600 |
| `scored-h412` | `bilinear-4x12-s8014@babybear`, the held-out row | 8, 32 | `z0`, `final` | 9 / 9 | 900 / 900 |
| `air` | Poseidon2 AIR chain heights 1–4, the basis | 8 | `z0`, `final` (`new`) | 9 / – | about 1,800 |
| `air-comparands` | the same four rows | 8 | `final`, `grobx`, `msolve` | 3 / – | 900 |
| `scored-b8bb` | `bilinear-8x8-s1@babybear` | 32 | `z0`, `final` | 5 / 5 | 6,750 / 6,750 |
| `scored-b8gl` | `bilinear-8x8-s1@goldilocks`, the selected tier's line (256 GiB) | 32 | `z0`, `final` | 3 / 3 | 13,500 / 13,500 |

**Gates** (plan §4), applied by `tables.py`, which is #2277's with this read's arms:

- A cell's figure is the median of the paired `call_ns` ratio, `final` ÷ `z0`, per repetition
  inside one job, with its 95% bootstrap interval. T32 ÷ T8 on the held-out row is reported beside
  it and scores nothing.
- A guard cell is *over* when that median is above 1.02 and **fails** when the whole interval is.
- Median paired peak-RSS ratio at most 1.10 and no pair above 1.25.
- One basis digest a row across every arm and clean attempt.
- A cell holding a harness-flagged attempt is read once more, and a guard cell above 1.015 on
  three pairs is read to nine. Nothing is read past that.
- A 32-worker cell ranks only from two sessions on different local days (protocol §7.5). A
  session-2 job was submitted only on a local day after every attempt of its row's session 1.
- The #2339 decision: #2517 merges if both Katsura rows are inside 1.02 of `base` with the
  interval of the paired ratio.

## What ran

Unattended under the drain, which reserved CCDs 1–4 for each job. `tables-s1.md` and
`tables-s2.md` §0 are the ledgers; `jobs/<label>-<job id>.json` is each manifest as submitted.
Session 1 is 2026-12-28, 05:43 to 13:09 local; session 2 is 2026-12-29, 00:00 to 05:50, 05:00Z to 10:50Z local.

| Job | Id | Session | Attempts | Flagged | Child wall (s) |
|---|---|--:|--:|--:|--:|
| `guards` | `67392ef6aeac` | 1 | 432 | 7 | 2,575 |
| `guards-near` | `75f04a8baecf` | 1 | 12 | 0 | 8 |
| `scored-h412-s1` | `3ebaada8003d` | 1 | 36 | 0 | 530 |
| `air` | `46dfe1e28b28` | 1 | 72 | 1 | 1,289 |
| `air-comparands` | `732459b432f5` | 1 | 36 | 0 | 713 |
| `scored-b8bb-s1` | `0ecb0230c18d` | 1 | 10 | 0 | 6,711 |
| `scored-b8gl-s1` | `4046a25b29a2` | 1 | 6 | 0 | 11,649 |
| `guards-reread` | `ec81cc469b22` | 1 | 36 | 4 | 30 |
| `guards-near` (second) | `fbb619c1ad83` | 1 | 48 | 0 | 162 |
| `air-reread` | `98fff6a2838f` | 1 | 18 | 0 | 51 |
| `guards-s2` | `41adb1d8e48c` | 2 | 144 | 4 | 467 |
| `scored-h412-s2` | `ed3efc831c06` | 2 | 36 | 0 | 532 |
| `guards-reread-s2` | `9823da5b35e4` | 2 | 24 | 0 | 25 |
| `scored-b8bb-s2` | `8b81b13f58b5` | 2 | 10 | 0 | 6,723 |
| `scored-b8gl-s2` | `966b0fa648e6` | 2 | 6 | 0 | 11,718 |

The #2339 decision's two jobs (`6dcc121fcc26`, `2f75a0aaede6`) ran on 2026-12-27 with the first
final tree's session; their records are in `preview/records.jsonl.gz`.

## Changed after staging

- **The refreeze.** The first final tree's manifests, records and tables moved to `preview/`, and
  every scored job was declared again against the final tree. Goldilocks 8×8 became three pairs a
  session.
- **`guards-reread`**, added after `guards` was scored: the six cells with a flagged attempt
  (`tables.py flagged`), three more pairs each.
- **The second `guards-near`**, added after `guards` was scored: `katsura-13@babybear` at 1, 8 and
  32 workers and `w59/mq-full-11-s0` at 32, the cells above 1.015 on three pairs, six more each.
- **`air-reread`**, added after `air` was scored: height 1, whose job had one flagged attempt.
- **`probe-k7`**, added after `probe` was scored: Katsura-7's call is 5 ms.
- The re-reads' arms are `guard<N>-z0` and `guard<N>-final`, one group a worker count, because a
  job cannot give a row two worker sets; `tables.py` pools them with `guards`' cells. A pair is
  always two attempts of one repetition of one job. The sessions are kept apart by file:
  `records-s1.jsonl.gz` and `records-s2.jsonl.gz`.
- **`guards-reread-s2`**, added after `guards-s2` was scored: its four cells with a flagged attempt,
  three more pairs each.

## K's re-read

`k-reread.sh` is the script of branch `research/2457-k-reread` with its binary's hash read from
`build-kband.json` here. One development pair on `bilinear-8x8-s1@babybear`, 32 workers on CPUs
8–39 under `tools/bench-reserve.sh run` with CCDs 1–4 reserved by this session, 2026-12-28 01:09Z
to 01:25Z, between `guards-near` and `scored-b8gl-s1`: one binary, `shipped` with
`ZEEBRA_BAND_BLOCK` unset and then `blocked` with `d65536`. `k-reread/pair.jsonl` holds the two
replies' clocks, peaks and digests.

## Files

| File | What |
|---|---|
| `plan.py` | the jobs this directory adds: `plan.py JOB --agent ID > jobs/JOB.json` |
| `tables.py` | `extract`, `tables`, `scored`, `comparands`, `flagged`, `ledger` |
| `build-base.json`, `build-probe.json`, `build-kband.json` | commit and `m34_matrix` SHA-256 of each arm built here; the final tree's is `../2457-second-lane/build-final.json` |
| `jobs/` | every manifest as submitted |
| `records-s1.jsonl.gz`, `records-s2.jsonl.gz` | one line an attempt of the Zeebra jobs of a session, cut from the journals by `tables.py extract` |
| `comparands.jsonl.gz` | one line an attempt of `air-comparands`, by #2279's extraction |
| `tables-s1.md`, `tables-s2.md` | a session's ledger, every ratio, the digests and the attempts not timed |
| `scored-s1.md`, `scored-s2.md`, `comparands.md` | the scored cells with their pairs' range, and the comparand table |
| `k-reread.sh`, `k-reread/pair.jsonl` | K's re-read, on the first final tree |
| `preview/` | the first final tree's session, by the same scripts: it scores nothing |

```sh
python3 research/2460-integration/tables.py extract /buildcache/bench-jobs/<job id>... \
    --out research/2460-integration/records-s1.jsonl.gz
python3 research/2460-integration/tables.py tables research/2460-integration/records-s1.jsonl.gz \
    > research/2460-integration/tables-s1.md
python3 research/2460-integration/tables.py scored research/2460-integration/records-s1.jsonl.gz \
    > research/2460-integration/scored-s1.md
python3 research/2460-integration/tables.py comparands <job id> \
    --out research/2460-integration/comparands.jsonl.gz > research/2460-integration/comparands.md
```
