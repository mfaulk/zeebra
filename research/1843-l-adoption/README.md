# #1843: M43 package L, the pinned adoption read of the small-prime lane's default

The finding is [`docs/research/m43-l-adoption.md`](../../docs/research/m43-l-adoption.md), which
declares the rows, arms and repetitions before any timing (its §1).

**Measured at:** Zeebra `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (Z0, tag `measured/1908-z0`).
Every timed arm is package A's frozen `m34_matrix` (`--release`, SHA-256
`61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36`) under other flags; the two
`count-*` arms are its `research-sigf4` build (`b99634b1…`), which reports the forced signature
route's `lane_batches` and is timed nowhere. Nothing was built for this read.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), every
job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved), an attempt on the first *w* of
them with the SMT siblings idle. Each job's mode is in `tables.md` §0. A ratio is paired by
repetition inside one job.

| File | What |
|---|---|
| `plan.py` | every job of this read and of package K's, as declared: rows, arms, repetitions, budgets |
| `noon_base.py` | the Noon rows' catalog records from Z0's generator, and a base manifest for them |
| `tables.py` | `extract` (one line an attempt) and `tables`; package K's read uses it too |
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz`, `tables.md` | the read |

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-1908          # package A's build of Z0
S=/buildcache/cargo-target/zeebra-kl            # scratch
python3 research/1843-l-adoption/noon_base.py $W/target-sigf4/release/examples/sig_f4_study \
    9b61b17146f98443ad2b1c0fb4346b9183c4b0ba $S/inputs > $S/noon-base.json
python3 research/1843-l-adoption/plan.py --list
python3 research/1843-l-adoption/plan.py l-noon-w1 --agent "$(scripts/agent/zb-claim.sh id)" \
    --noon $S/noon-base.json > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && TMPDIR=$S/tmp tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1843-l-adoption/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1843-l-adoption/tables.py tables records.jsonl.gz --pair rule=z0 --pair never=z0 \
    --pair ir=z0 --pair rule+ir=z0 --pair rule+ir=ir > tables.md
```
