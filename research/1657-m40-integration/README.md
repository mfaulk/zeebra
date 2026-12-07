# M40 package I: the combined default on the untouched BabyBear rows (#1657)

The report is §13 of
[`docs/MILESTONE-SERIAL-STAGES.md`](../../docs/MILESTONE-SERIAL-STAGES.md#13-integration-report-1657).

**Measured at:** Zeebra `420b39ee` (tag `measured/1657-f`: `main` after #1683, with
`GradedEngine::Adaptive` the default and M40's four switches on by default). Every Zeebra binary was
built from one `git archive` of that commit, each in an empty target directory, with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked`. The control arm is package
A's Z0 binary, `ddee8418` (tag `measured/1651-z0`), used by verified copy. grobx 0.202.1
`0ac297af` runs through `tools/external/grobx-driver`, in package A's `--release` build. msolve
0.11.0 is the provisioned binary. All jobs ran through `tools/bench-job` in publication mode on
CPUs 8–23 of the reserved bench host (Threadripper PRO 5995WX), 2026-12-06 to 2026-12-07.

| File | What |
|---|---|
| `manifest.py` | writes each job's inputs and manifest: `confirm`, `guard`, `stages`, `msolve` |
| `records.jsonl.gz` | one line per attempt of the confirmation and guard jobs: job, arm, row, workers, repetition, call time, basis digest, peak RSS, flags, clock |
| `stage-records.jsonl.gz` | the stage job's attempts, with Zeebra's stage clocks, `call_cpu_ns`, `band_rows` and grobx's report summed by run |
| `msolve-records.jsonl.gz` | the msolve job's attempts, in `../1351-small-prime-panel/panel.py extract`'s format |
| `pextract.py` | `panel.py extract` with its per-attempt parse over a process pool. The serial extract ran over 20 minutes on the printed bases without finishing; this wrote the committed records in about 3 |
| `tables.py` | `extract`, `tables`, `extract-stages`, `stages` and `msolve`. Records and the one-worker ratios are M39 I's (`../1610-m39-integration/tables.py`); `stages` is package A's (`../1651-m40-a/tables.py`), which is M39 T's table |
| `tables.md` | every table and range of §13.3 and §13.4 |
| `stage-tables.md` | §13.5's stage table at F; its title line is rewritten from package A's |
| `msolve.md` | §13.6's msolve read |

## The jobs

| Job | Read | Rows | Arms (workers or threads) | Repetitions |
|---|---|---|---|--:|
| `ea5082dc7f6f` | `m40-i-confirm`, scored | the 13 untouched BabyBear rows M37–M39 read, from the same request files (their record SHA-256s match M39's job `278737b15162`) | `zeebra-exact` = `m34_matrix --engine adaptive` at F (1, 4, 8, 16); `zeebra-z0`, the same at Z0, on 11 rows (1, 4, 8, 16); `grobx-exact` = `exact_reduction` (1, 4, 8); `grobx`, its default route (1, 4, 8) | 3 |
| `489668c04572` | `m40-i-guard` | the 11 development rows at 2⁶⁴ − 59, from #1549's request files | `zeebra-exact` at F (1, 4, 8, 16); `zeebra-z0` (1); `zeebra-off`, F's binary with `--no-parallel-symbolic --no-band-cascade --no-keep-cascade --no-interreduction-team` (1); `grobx-exact` (1, 4, 8) | 3 |
| `1876a1938934` | `m40-i-stages` | the five kernel rows at 2³¹ − 1 | `zeebra-sig` = the `research-sigf4` build with `--engine sig --stages` (1, 4, 8); `zeebra-exact` (1, 4, 8); `grobx-exact` (1, 8) | 3 |
| `5edaf7a5341e` | `m40-i-msolve-t1`, reported | #1351's T1 rows at GF(65521) | `zeebra-adaptive` = the `zeebra` command line (`external-runners`) with `--engine adaptive`; `msolve-exact` = `msolve -l 2`; each at 1, 4, 8, 16 | 3 |

- The confirmation job holds every count X31 compares, so none of its ratios crosses two jobs.
- `zeebra-z0` skips Eco-14 and Chandrasekhar-H 14, the two rows over 40 s a call.
- F runs with default arguments; the four M40 switches are on because they are the defaults.
  `zeebra-off` is the one-binary arm #1488 asks for before a guard miss counts.
- Three repetitions everywhere, against M39's five: the price of Z0 at every count, grobx's
  default above one thread, X64, the stage table and msolve inside package I's 4 hours.
- All four jobs were submitted `--unattended` and started by the drain service.

## Sessions

| Job | UTC | Attempts | Flagged, all by the clock rule | Void | Bench minutes |
|---|---|--:|--:|---|--:|
| `ea5082dc7f6f` | 12-06 20:48:29–22:33:42 | 522 | 9 (1.7%) | no | 105.2 |
| `489668c04572` | 12-06 22:33:45–23:28:17 | 297 | 2 (0.7%) | no | 54.5 |
| `1876a1938934` | 12-06 23:28:20–23:45:05 | 120 | 0 | no | 16.7 |
| `5edaf7a5341e` | 12-06 23:45:08–12-07 00:14:57 | 288 | 2 | no | 29.5 |

No job was re-run and no corrective iteration was spent. 205.9 bench minutes, 3.43 hours of
package I's 4.

## Binaries

| Binary | Commit | SHA-256 |
|---|---|---|
| `m34_matrix`, F | `420b39ee` | `8450f54412a766490820249d27fadcb2561b5ead189c3fa0e8d3e428c06e2be7` |
| `m34_matrix --features research-sigf4`, F | `420b39ee` | `83af9a8cc0516f8a21e1dd1e1bc82503fb0981ce21efa85754ccbeb0a19b618d` |
| `zeebra --features external-runners`, F | `420b39ee` | `cdccb0f0421c0862f6d38a051207decd24659f914735b3f902eff7b5532c3db0` |
| `m34_matrix`, Z0 | `ddee8418` | `e8119a5108db94c17036d8da4f537bf18f90a06775fac6df1a2dd56c03d07f0b` |
| `grobx-driver`, 0.202.1 | `0ac297af` (grobx) | `9d23bd71…`, package A's (`../1651-m40-a/README.md`) |

The two `m34_matrix` builds ran together at `-j12` in 599 s; the command line took 231 s. Every
target directory's `release/incremental` is empty.

## Reproducing

```sh
C=420b39ee2a105c5691c733ea9aff6201eddcd061
B=/buildcache/cargo-target/zeebra-1657; S=$B/src-F; mkdir -p "$S" "$B/tmp" "$B/bin/F/sig"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target-F cargo build -j12 --release --locked --example m34_matrix)
(cd "$S" && CARGO_TARGET_DIR=$B/target-sig cargo build -j12 --release --locked --example m34_matrix \
  --features research-sigf4)
(cd "$S" && CARGO_TARGET_DIR=$B/target-cli cargo build -j24 --release --locked \
  --features external-runners --bin zeebra)
cp $B/target-F/release/examples/m34_matrix $B/bin/F/
cp $B/target-sig/release/examples/m34_matrix $B/bin/F/sig/
cp $B/target-cli/release/zeebra $B/bin/F/
Z=/buildcache/cargo-target/zb-m40/z0   # Z0's m34_matrix and the grobx driver, package A's
M=research/1657-m40-integration/manifest.py
COMMON="--commit $C --agent $(scripts/agent/zb-claim.sh id)"
python3 $M confirm $COMMON --babybear /buildcache/cargo-target/zb-m39/1610/inputs --inputs $B/inputs \
  --zeebra $B/bin/F/m34_matrix --z0 $Z/m34_matrix --grobx $Z/grobx-driver > $B/confirm.json
python3 $M guard $COMMON --dev /buildcache/cargo-target/zeebra-1651/inputs --inputs $B/inputs \
  --zeebra $B/bin/F/m34_matrix --z0 $Z/m34_matrix --grobx $Z/grobx-driver > $B/guard.json
python3 $M stages $COMMON --dev /buildcache/cargo-target/zeebra-1651/inputs --inputs $B/inputs \
  --zeebra $B/bin/F/m34_matrix --sig $B/bin/F/sig/m34_matrix --grobx $Z/grobx-driver > $B/stages.json
python3 $M msolve $COMMON --panel $B/panel-inputs --cli $B/bin/F/zeebra \
  --msolve ~/.local/opt/zeebra-ext/bin/msolve > $B/msolve.json
for j in confirm guard stages msolve; do tools/bench-job submit --unattended $B/$j.json; done
T=research/1657-m40-integration/tables.py; O=research/1657-m40-integration; J=/buildcache/bench-jobs
python3 $T extract $J/<confirm> $J/<guard> $O/records.jsonl.gz
python3 $T extract-stages $J/<stages> $O/stage-records.jsonl.gz
python3 $O/pextract.py research/1351-small-prime-panel/panel.py $J/<msolve> $B/panel-inputs \
  $O/msolve-records.jsonl.gz 48   # or panel.py extract, the same records, serially
python3 $T tables $O/records.jsonl.gz > $O/tables.md
python3 $T stages $O/stage-records.jsonl.gz > $O/stage-tables.md
python3 $T msolve $O/msolve-records.jsonl.gz > $O/msolve.md
```

`--babybear` is M39 package I's input directory and `--dev` package A's, each regenerated as their
READMEs say. `--panel` is written by `../1351-small-prime-panel/catalog.py build` and `panel.py
inputs`; `git status` stays clean after it, so the inputs match the panel's declared digests.
`extract` reads a job's journal under `/buildcache/bench-jobs`, which is pruned; its output is
committed. The `m34_matrix` builds' timings above are with the two run at once.
