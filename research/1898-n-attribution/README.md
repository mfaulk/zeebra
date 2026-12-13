# #1898: M43 package N, the signature call by stage at 32 workers on the default routes

The finding is [`docs/research/m43-n-attribution.md`](../../docs/research/m43-n-attribution.md),
which declares the rows, arms, repetitions and the go rule's reading before any timing (its §1).

**Measured at:** Zeebra `b49e7e85375617c9de6159e689ab5a7091d96d53` (`main` after #2078). Both arms are one
`m34_matrix` (SHA-256 `c50cee74a13c8e2fa232ecce6345c620cfa262b9ed329016c5285eec98c934b6`), built
`--release --locked` (thin LTO, 16 codegen units) with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and
no feature, in an empty target directory; rustc 1.99.1.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), every
job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved), an attempt on the first *w* of
them with the SMT siblings idle. Each job's mode is in `tables.md` §0.

| File | What |
|---|---|
| `plan.py` | the three jobs as declared: rows, arms, repetitions, budgets |
| `shares.py`, `shares.md` | each stage's seconds and its two shares, and the go rule per term |
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz`, `tables.md` | one line an attempt, and the cells ([`../1843-l-adoption/tables.py`](../1843-l-adoption/tables.py)) |

## Reproduce

```sh
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1898-n
cargo build -j24 --locked --release --example m34_matrix
B=$CARGO_TARGET_DIR/release/examples/m34_matrix R=research/1898-n-attribution
python3 $R/plan.py n-w32 --agent "$(scripts/agent/zb-claim.sh id)" --binary $B \
    --commit b49e7e85375617c9de6159e689ab5a7091d96d53 > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1843-l-adoption/tables.py extract /buildcache/bench-jobs/{8f716f7b373c,8a6fe97c91de,80bc97499c09} --out $R/records.jsonl.gz
python3 research/1843-l-adoption/tables.py tables $R/records.jsonl.gz --pair stages=wall > $R/tables.md
python3 $R/shares.py $R/records.jsonl.gz > $R/shares.md
```
