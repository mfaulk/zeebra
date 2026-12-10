# #1804: M42 package A, Z0 and the baseline for point solving

The finding is [`docs/research/m42-a-z0.md`](../../docs/research/m42-a-z0.md), which declares
the rows and the baseline's rule before any timing (its §1).

**Measured at:** Zeebra `610eb940` (tag `measured/1804-z0`): `examples/m34_matrix` built from a
`git archive` of that commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`
(rustc 1.99.1; SHA-256 `772262edc4f7b34ea3d071099a344d16378b149c408819ace5dd848db518c923`). The
`T-PT1` arms run `tools/external/point_pipeline.py` from the same archive. grobx 0.202.1
`0ac297af` is M40 package A's driver build (SHA-256 `9d23bd71…`); msolve 0.11.0 is the
provisioned binary (`557470de…`); roots come from FLINT 3.6.0 through `flint-primitives-driver`
(`2cea60e3…`, built by `tools/external/provision-univariate-primitives.sh`).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10 UTC, every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved with
`tools/bench-reserve.sh reserve 1,2,3,4`), an attempt on the first *w* of them with the SMT
siblings idle. **Dev mode.** Publication mode's start conditions did not hold at any submit:
`bench_contamination.py check --mode publication` refused on `load1 27.12 >= 4` and
`4 compiler process(es)` before the first job, and the other four CCDs carried the unpinned runs
and builds of three other packages all session. Every attempt was judged by dev mode's sibling,
foreign-time and clock rules; `quiet` in the records marks the attempts that also met
publication's two extra rules. Absolute figures are *beside other sessions*; a ratio inside one
job is paired by repetition.

| File | What |
|---|---|
| `manifest.py` | writes the inputs and the `bench-job` manifest of one job |
| `smoke.sh` | the comparand smoke: one small row a family, and existence on the declared seeds |
| `smoke.jsonl.gz` | its `point-pipeline-v1` records, with the Feistel-MiMC existence probe |
| `tables.py` | `extract` (one line an attempt) and `tables` |
| `records.jsonl.gz`, `tables.md` | the read |

## Reproduce

```sh
python3 research/1804-z0/manifest.py point-mq --commit 610eb940653049ab18733665eb39364f039de07e \
    --src <archive of the commit> --bin <its generator examples> --zeebra <its m34_matrix> \
    --grobx "$(command -v grobx-driver)" --msolve "$(command -v msolve)" \
    --roots "$(command -v flint-primitives-driver)" --work <scratch> --gamba <fixtures> --air <export> \
    --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 2900 --mode dev > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1804-z0/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1804-z0/tables.py tables records.jsonl.gz --m41 research/1732-z0/records.jsonl.gz
```

`--budget-s` is the journal's budget of child wall. A job stops before an attempt whose cap (the
tier's 30 minutes) would pass it, so it must be the wall the job may spend plus one cap.
