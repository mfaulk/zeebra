# M40 package A: Z0, its scores, the X31 and X64 grids, and the stage table (#1651)

The note is [`docs/research/m40-a-z0.md`](../../docs/research/m40-a-z0.md).

**Measured at:** Zeebra `ddee8418` (tag `measured/1651-z0`), two `m34_matrix` binaries built from
one `git archive` of that commit with `--release`, each in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`; the paired arms are M39's F, `55320494` (tag
`measured/1610-m39-integration`), and M39's Z0, `6cf14a21` (tag `measured/1605-z0`), the binaries
those packages measured; grobx 0.202.1 `0ac297af` through `tools/external/grobx-driver` from the
same archive, built with `--release`. `tools/bench-job` in publication mode on CPUs 8–23 of the
reserved bench host (Threadripper PRO 5995WX), 2026-12-05 and 2026-12-06 UTC.

| File | What |
|---|---|
| `manifest.py` | writes a job's inputs and manifest; the instances and grobx arms are M39 package A's (`../1605-m39-a/manifest.py`) |
| `records.jsonl.gz` | one line per attempt of both jobs: job, arm, row, workers, repetition, call time, basis digest, flags, clock |
| `stage-records.jsonl.gz` | the counts job's attempts on the kernel rows at 2³¹ − 1, with Zeebra's stage clocks, `call_cpu_ns`, `band_rows` and grobx's report summed by run |
| `tables.py` | `extract` and `extract-stages` write the two record files; `tables` and `stages` write the two tables files. The one-worker and counts tables are M39 package A's and the stage tables M39 package T's (`../1609-m39-t/table.py`) |
| `tables.md` | the scores, the paired confirmation and the grids |
| `stage-tables.md` | Z0 by stage at 1, 4 and 8 workers, and grobx by report clock at 1 and 8 threads |

## The jobs

Rows: the 11 development rows at 2³¹ − 1 (`m31`) and at 2⁶⁴ − 59 (`w59`), from #1549's request
files, as in M39's package A.

| Job | Read | Arms (workers or threads) | Repetitions |
|---|---|---|--:|
| `eaf08fb36d67` | `m40-a-one-worker`, scored | `zeebra-exact` = `m34_matrix --engine adaptive` at Z0 (1); `zeebra-m39-f`, the same at M39's F (1); `zeebra-m39-z0`, the same at M39's Z0, on the 11 rows at 2³¹ − 1 (1); `grobx-exact` = `exact_reduction` (1); `grobx`, its default route (1) | 5 |
| `b4dc57804ec3` | `m40-a-counts`, the grid and the stage clocks | `zeebra-exact` (1, 4, 8, 16); `zeebra-sig` = the `research-sigf4` build with `--engine sig --stages`, on the five kernel rows at 2³¹ − 1 (1, 4, 8); `grobx-exact-t1`, `-t4`, `-t8`; `grobx-t1`, `-t4`, `-t8` | 3 |

- Both jobs were submitted `--unattended` and started by the drain service
  (`docs/guide/benchmarking.md`, *Draining the queue unattended*).
- The counts job reads every count it compares, so no ratio of the grid crosses two jobs, and the
  stage table's three arms (`zeebra-sig`, `zeebra-exact`, `grobx-exact`) are paired inside it.
- No opt-in switch is on in any arm. The band is on by default at Z0 and at M39's F; M39's Z0
  predates it.
- M39's Z0 is not read at 2⁶⁴ − 59: the band does not act there, and M39's package I read its F
  against that Z0 on those rows (`../1610-m39-integration/tables.md` §5).
- The kernel rows are Eco-13, Katsura-13, Chandrasekhar-H 13, dense MQ-12 and Noon-9 (plan §5).
  The stage arm is read at 4 workers as well as at 1 and 8 so that package T's tables apply
  unchanged.

## Binaries

Kept on the bench host for M40's other packages at `/buildcache/cargo-target/zb-m40/z0/`, with a
`SHA256SUMS` and the recipe in `BUILD.txt`. That directory is pruned with the rest of
`/buildcache`, so the recipe below is the durable form.

| Binary | Commit | SHA-256 |
|---|---|---|
| `m34_matrix`, Z0, no feature | `ddee8418` | `e8119a5108db94c17036d8da4f537bf18f90a06775fac6df1a2dd56c03d07f0b` |
| `sig/m34_matrix`, Z0, `research-sigf4` | `ddee8418` | `f474081dba29525f0a75ed4eedfbb25445b52717734dde1414b16109115aa36e` |
| `m34_matrix`, M39's F | `55320494` | `65a022278d54f6dec85da017d4e7a5fdfd8b22c19b1e84ead08989ab7c587f16` |
| `m34_matrix`, M39's Z0 | `6cf14a21` | `7131c7610cecd3137d61923f771206f214cae6cf51d457c81ab5620694de4655` |
| `grobx-driver`, 0.202.1 | `0ac297af` (grobx), driver source at `ddee8418` | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f` |

Both Z0 binaries carry the stamp `profile=release; opt-level=3; lto=thin; codegen-units=16;
debug-assertions=false; incremental=false; rustflags=-C target-cpu=x86-64-v3`. The two M39
binaries predate #1629 and record no `incremental=` field; `submit` noted it. Their packages built
them with `CARGO_INCREMENTAL=0` (`../1605-m39-a/README.md`, `../1610-m39-integration/README.md`).
The driver is byte-identical to M39's.

## Reproducing

```sh
C=ddee84183bb01b738ca922fa1ab595e00b0eeece
B=/buildcache/cargo-target/zeebra-1651; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target-z0 cargo build -j12 --release --locked --example m34_matrix)
(cd "$S" && CARGO_TARGET_DIR=$B/target-sig cargo build -j12 --release --locked --example m34_matrix \
   --features research-sigf4)
(cd "$S/tools/external/grobx-driver" && CARGO_TARGET_DIR=$B/grobx \
   RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build -j24 --release --locked)
Z=/buildcache/cargo-target/zb-m40/z0     # the three binaries, copied
M=research/1651-m40-a/manifest.py
ARGS="--from /buildcache/cargo-target/zeebra-1549/inputs --inputs $B/inputs \
      --z0 $Z/m34_matrix --grobx $Z/grobx-driver --agent $(scripts/agent/zb-claim.sh id)"
python3 $M one-worker $ARGS --m39-z0 /buildcache/cargo-target/zb-m39/z0/m34_matrix \
    --m39-f /buildcache/cargo-target/zb-m39/1610/bin/F/m34_matrix > one-worker.json
python3 $M counts $ARGS --sig $Z/sig/m34_matrix > counts.json
tools/bench-job submit --unattended one-worker.json; tools/bench-job submit --unattended counts.json
T=research/1651-m40-a/tables.py
python3 $T extract /buildcache/bench-jobs/<one-worker> /buildcache/bench-jobs/<counts> \
    research/1651-m40-a/records.jsonl.gz
python3 $T extract-stages /buildcache/bench-jobs/<counts> research/1651-m40-a/stage-records.jsonl.gz
python3 $T tables research/1651-m40-a/records.jsonl.gz > research/1651-m40-a/tables.md
python3 $T stages research/1651-m40-a/stage-records.jsonl.gz > research/1651-m40-a/stage-tables.md
```

Both builds ran at once and took 8 minutes 41 seconds and 9 minutes 54 seconds. `extract` and
`extract-stages` take the job directories first and the output path last, and refuse an output
inside a job directory. They read a job's journal under `/buildcache/bench-jobs`, which is pruned;
their output is committed.
