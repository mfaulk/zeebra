# M39 package I: the untouched BabyBear rows with the band on (#1610)

The report is §13 of
[`docs/MILESTONE-BAND-ELIMINATION.md`](../../docs/MILESTONE-BAND-ELIMINATION.md#13-integration-report-1610).

**Measured at:** Zeebra `55320494` (tag `measured/1610-m39-integration`: `main` with the four-row
band on by default, PR #1635), `m34_matrix` built from a `git archive` of that commit with
`CARGO_INCREMENTAL=0 cargo build --release --locked` in an empty target directory; the control
arm is package A's Z0 binary, `6cf14a21` (tag `measured/1605-z0`), used by verified copy; grobx
0.202.1 `0ac297af` through `tools/external/grobx-driver`, package A's `--release` build, whose
source is unchanged between the two commits. `tools/bench-job` in publication mode on CPUs 8–23
of the reserved bench host (Threadripper PRO 5995WX), 2026-12-05.

| File | What |
|---|---|
| `manifest.py` | writes a job's inputs and manifest from the saved requests |
| `records.jsonl.gz` | one line per attempt, extracted from both jobs' journals: job, arm, row, workers, repetition, call time, basis digest, peak RSS, flags, clock |
| `tables.py` | `extract` writes the records; `tables` writes `tables.md` from them. Records and the one-worker ratios against grobx are #1573's (`../1573-m38-integration/tables.py`) |
| `tables.md` | every table and range §13 quotes |

## The jobs

| Job | Read | Rows | Arms (workers or threads) | Repetitions |
|---|---|---|---|--:|
| `278737b15162` | `m39-i-confirm`, scored | the 13 untouched BabyBear rows M37's and M38's package I read, from the same request files (their SHA-256 match the manifest of M38's job `52c5ef08e57a`) | `zeebra-exact` = `m34_matrix --engine adaptive` at F (1, 4, 8, 16); `zeebra-z0`, the same at Z0, on 11 rows (1); `grobx-exact` = `exact_reduction` (1); `grobx`, its default route (1); `grobx-exact-t4`, `grobx-exact-t8` | 5 |
| `a835cf2d48cf` | `m39-i-guard` | the 11 development rows at 2⁶⁴ − 59, and dense MQ-11, dense MQ-12 and Noon-9 at 2³¹ − 1, from #1549's request files | `zeebra-exact` at F (1); `zeebra-z0` (1); `zeebra-noband`, F's binary with `--no-band` (1) | 7 |

- One job holds every count X31 compares, so none of its ratios crosses two jobs.
- `zeebra-z0` skips Eco-14 and Chandrasekhar-H 14, the two rows over 40 s a call, as M38's
  control did.
- F runs with default arguments: the band is on because it is the default. `row_reuse` and
  `packed_keys` are off. `zeebra-noband` is the one-binary arm #1488 asks for before a guard miss
  counts, and it separates the band from the build on the dense MQ rows.
- grobx's default route was not read above one thread: D31 is a one-thread score and X31 is
  defined on `exact_reduction`.
- `run.mode_wait_seconds` is 14,400 and 7,200. The budget is spent by run time as well as by
  waiting (#1623), and at 3,600 package A's two jobs each stopped at their sixtieth minute.
- Both jobs were submitted `--unattended` and started by the drain service.

## Sessions

| Job | UTC, 2026-12-05 | Attempts | Flagged, all by the clock rule | Void | Bench minutes | Mode wait |
|---|---|--:|--:|---|--:|--:|
| `278737b15162` | 13:09:40–15:33:45 | 575 | 30 (5.2%) | no | 144.1 | 525 s |
| `a835cf2d48cf` | 15:33:48–16:25:58 | 294 | 29 (9.9%) | no | 52.2 | 143 s |

Neither job was re-run, no attempt was incomplete, and every arm returns one basis digest per
row. 196.3 bench minutes, 3.27 hours of package I's 4.

## Binaries

| Binary | Commit | SHA-256 |
|---|---|---|
| `m34_matrix`, F | `55320494` | `65a022278d54f6dec85da017d4e7a5fdfd8b22c19b1e84ead08989ab7c587f16` |
| `m34_matrix`, Z0 | `6cf14a21` | `7131c7610cecd3137d61923f771206f214cae6cf51d457c81ab5620694de4655` |
| `grobx-driver`, 0.202.1 | `0ac297af` (grobx), driver source at `6cf14a21` | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f` |

F's build shell had `CARGO_INCREMENTAL=0` exported and checked (`env | grep CARGO_INCREMENTAL`),
and its `target/release/incremental` is empty. The workstation's shells export `1`, which reads
5–18% slow on some rows ([`1626-main-vs-z0.md`](../../docs/research/1626-main-vs-z0.md)).

## Reproducing

```sh
C=55320494ffd9acd3e4d990eb0a0ccb5e398f163d
B=/buildcache/cargo-target/zb-m39/1610; mkdir -p "$B/src-F" "$B/tmp" "$B/bin/F"
git archive -o "$B/F.tar" "$C"; tar -xf "$B/F.tar" -C "$B/src-F"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp"
(cd "$B/src-F" && CARGO_TARGET_DIR=$B/target-F cargo build -j24 --release --locked --example m34_matrix)
cp "$B/target-F/release/examples/m34_matrix" "$B/bin/F/"
# Z0's m34_matrix and the grobx driver: research/1605-m39-a/README.md, by hash.
M=research/1610-m39-integration/manifest.py
ARGS="--inputs $B/inputs --commit $C --zeebra $B/bin/F/m34_matrix --z0 $B/bin/z0/m34_matrix \
      --agent $(scripts/agent/zb-claim.sh id)"
python3 $M confirm $ARGS --babybear /buildcache/cargo-target/zeebra-1573/inputs \
    --grobx $B/bin/grobx/grobx-driver > confirm.json
python3 $M guard $ARGS --dev /buildcache/cargo-target/zeebra-1549/inputs > guard.json
tools/bench-job submit --unattended confirm.json; tools/bench-job submit --unattended guard.json
T=research/1610-m39-integration/tables.py
python3 $T extract /buildcache/bench-jobs/<confirm> /buildcache/bench-jobs/<guard> \
    research/1610-m39-integration/records.jsonl.gz
python3 $T tables research/1610-m39-integration/records.jsonl.gz > research/1610-m39-integration/tables.md
```

`--babybear` holds `babybear/<row>/record.json` and `grobx.json`; it is regenerated by
`research/m37-scoreboard/m37_scoreboard.py inputs` from package A's catalog
(`research/1424-m37-panel/`). `--dev` is #1549's input directory. `manifest.py` refuses a
`grobx.json` that is not the one-thread default request. `extract` reads a job's journal under
`/buildcache/bench-jobs`, which is pruned; its output is committed.
