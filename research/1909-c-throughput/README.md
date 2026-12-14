# #1909: M43 package C, the AIR chain basis against grobx on the bench host

The finding is [`docs/research/m43-c-throughput.md`](../../docs/research/m43-c-throughput.md),
which declares the rows, arms, repetitions and the reading of the verdict before any timing (its
§1). The laptop stage's records are [`../1909-air-chain-attribution/`](../1909-air-chain-attribution/README.md).

**Measured at:** Zeebra `21b3fe570da4744e7c3fe4d0e0961a709100b97e` (`main`). `m34_matrix`
(SHA-256 `faf72b3cff301c156eb8d3a3851944ff5add31dd302afcdcd378a34fb9c2e500`) and `comparand_arm` (`b0deb0c444711d8baa0d0afaa6ae67edf60cf3beb0ce73a785a38320fc00da9b`) built `--release --locked` (thin LTO, 16
codegen units) with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and no feature, in an empty target
directory; rustc 1.99.1.

**grobx:** 0.202.1 at `0ac297af`, through `tools/external/grobx-driver` as built
`--release --locked` at `28f72318` for #1855 (SHA-256
`7e0e18e5176bd4dcfa2f6649177e4cbf8f8c6e9a265380761d64ce426fe96e36`). The adapter's source is
unchanged on `main` since. It is not M40's pinned driver build (`9d23bd71…`), which refuses a
system of more than 128 variables.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), the
job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved), an attempt on the first *w* of
them with the SMT siblings idle. One job, `74ff5ae05576`, in publication mode on 2026-12-14: 54 attempts, 0.15 hours of child wall.

| File | What |
|---|---|
| `plan.py` | the job as declared: rows, arms, repetitions, budget |
| `jobs/` | the manifest as submitted, named by job id |
| `extract.py`, `records.jsonl.gz` | one line an attempt, read as [`../1908-z0/tables.py`](../1908-z0/tables.py) reads one |
| `shares.py`, `shares.md` | attempts by cell, Zeebra ÷ grobx, and the staged call by stage |

**Clocks.** Zeebra's `call_ns`. grobx's `solve_ns`, read from the directory `comparand_arm
--work-dir` keeps for each attempt; the arm's own `call_ns` is the driver's process wall (#2027)
and is in the records as `process_call_ns`.

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1909-c
cargo build -j24 --locked --release --example m34_matrix --example comparand_arm
E=$CARGO_TARGET_DIR/release/examples R=research/1909-c-throughput
python3 $R/plan.py c-air --agent "$(scripts/agent/zb-claim.sh id)" --zeebra $E/m34_matrix \
    --runner $E/comparand_arm --grobx /buildcache/cargo-target/zeebra-1855-driver/release/grobx-driver --work $CARGO_TARGET_DIR/work \
    --commit 21b3fe570da4744e7c3fe4d0e0961a709100b97e > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 $R/extract.py /buildcache/bench-jobs/74ff5ae05576 --out $R/records.jsonl.gz
python3 $R/shares.py $R/records.jsonl.gz > $R/shares.md
```
