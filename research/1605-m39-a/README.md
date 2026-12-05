# M39 package A: Z0, its scores, and X31's baseline (#1605, #1599)

The note is [`docs/research/m39-a-z0.md`](../../docs/research/m39-a-z0.md).

**Measured at:** Zeebra `6cf14a21` (tag `measured/1605-z0`), `m34_matrix` built from a `git
archive` of that commit with `--release`; the paired arm is #1568's Z0 binary, `a70aa22a` (tag
`measured/1568-z0`); grobx 0.202.1 `0ac297af` through `tools/external/grobx-driver` from the same
archive, built with `--release`. `tools/bench-job` in publication mode on CPUs 8–23 of the
reserved bench host (Threadripper PRO 5995WX), 2026-12-04.

| File | What |
|---|---|
| `manifest.py` | writes a job's inputs and manifest from #1549's saved requests for the 22 development rows |
| `records.jsonl.gz` | one line per attempt, extracted from the jobs' journals: job, arm, row, workers, repetition, call time, basis digest, flags, clock |
| `tables.py` | `extract` writes the records; `tables` writes `tables.md` from them. Records and one-worker ratios are #1573's (`../1573-m38-integration/tables.py`) |
| `tables.md` | every table and range the note quotes |

## The jobs

Rows: the 11 development rows at 2³¹ − 1 (`m31`) and at 2⁶⁴ − 59 (`w59`), from #1549's request
files (`research/1549-grobx-0202/`), which are M37's with the derived grobx requests added.

| Job | Read | Arms (workers or threads) | Repetitions |
|---|---|---|--:|
| `d9e67bf61d69` | `m39-a-one-worker`, scored | `zeebra-exact` = `m34_matrix --engine adaptive` at Z0 (1); `zeebra-m38-z0`, the same at M38's Z0 (1); `grobx-exact` = `exact_reduction` (1); `grobx`, its default route (1) | 5 |
| `cf8019bab034` | `m39-a-counts`, #1599's grid | `zeebra-exact` (1, 4, 8, 16); `grobx-exact-t1`, `-t4`, `-t8`; `grobx-t1`, `-t4`, `-t8` | 3 |

- Both jobs were submitted `--unattended` and started by the drain service
  (`docs/guide/benchmarking.md`, *Draining the queue unattended*).
- The counts job reads every count it compares, the one-worker cells included, so no ratio of
  §4 of `tables.md` crosses two jobs. Its §4d sets the two jobs' one-worker cells side by side.
- No opt-in switch is on in any arm.
- 64 of the one-worker job's 440 attempts were flagged and 23 of the counts job's 660, nearly all
  by the clock rule; neither session is void. Each job stopped once with `mode-refused` and was
  resumed by the drain, 87 and 115 minutes later (#1623).
- 209 bench minutes: 91 and 118.

## Binaries

| Binary | Commit | SHA-256 |
|---|---|---|
| `m34_matrix`, Z0 | `6cf14a21` | `7131c7610cecd3137d61923f771206f214cae6cf51d457c81ab5620694de4655` |
| `m34_matrix`, M38's Z0 | `a70aa22a` | `55d657c159c4480aaf953e5dafae4a45218c0e60325d892a15eb2a091f16f2f7` |
| `grobx-driver`, 0.202.1 | `0ac297af` (grobx), driver source at `6cf14a21` | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f` |

The driver is byte-identical to the one #1573 built from `a12af7bd`. Z0's `m34_matrix` and the
driver are kept for M39's other packages at `/buildcache/cargo-target/zb-m39/z0/`, with a
`SHA256SUMS` and the recipe in `BUILD.txt`; that directory is on the bench host and is pruned
with the rest of `/buildcache`, so the recipe below is the durable form.

## Reproducing

```sh
C=6cf14a21fa133651f8c22427ee98c29f25cac1fd
B=/buildcache/cargo-target/zeebra-1605; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target-z0 cargo build -j24 --release --locked --example m34_matrix)
(cd "$S/tools/external/grobx-driver" && CARGO_TARGET_DIR=$B/grobx \
   RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build -j24 --release --locked)
M=research/1605-m39-a/manifest.py
ARGS="--from /buildcache/cargo-target/zeebra-1549/inputs --inputs $B/inputs \
      --z0 $B/target-z0/release/examples/m34_matrix --grobx $B/grobx/release/grobx-driver \
      --agent $(scripts/agent/zb-claim.sh id)"
python3 $M one-worker $ARGS --m38-z0 /buildcache/cargo-target/zeebra-1568/bin/plain/m34_matrix > one-worker.json
python3 $M counts $ARGS > counts.json
tools/bench-job submit --unattended one-worker.json; tools/bench-job submit --unattended counts.json
T=research/1605-m39-a/tables.py
python3 $T extract /buildcache/bench-jobs/<one-worker> /buildcache/bench-jobs/<counts> \
    research/1605-m39-a/records.jsonl.gz
python3 $T tables research/1605-m39-a/records.jsonl.gz > research/1605-m39-a/tables.md
```

`--from` is #1549's input directory, which holds `<field>/<row>/record.json` and `grobx.json`;
`manifest.py` refuses a `grobx.json` that is not the one-thread default request. M38's Z0 binary
is rebuilt the same way from `a70aa22a` and matches by hash (`research/1602-main-vs-z0/` did so).
`extract` reads a job's journal under `/buildcache/bench-jobs`, which is pruned; its output is
committed.
