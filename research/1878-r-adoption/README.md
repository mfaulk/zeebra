# #1878: M43 package R, the bench-host regret read

The finding is [`docs/research/m43-r-adoption.md`](../../docs/research/m43-r-adoption.md), which
declares the rows, arms, repetitions and the gate before any timing (its §1).

**Measured at:** Zeebra `0fa5007cf85be97679816fabd4faf625e539c6b6` (`main` after #2059 and #2061,
tag `measured/1878-r`). `examples/m34_matrix` built twice from a `git archive` of that commit in
empty target directories with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked
-j24` (rustc 1.99.1): once with `--features research-sigf4`, which the forced signature arm needs
(every regret arm is that one binary; SHA-256
`a036fa740c5c6cd117d17d14169e5bb780413d7e294f099b6e4eb3ac9ee01306`), and once without, as Z0
was built (the guard arms; `95317df0c7b8b32b63e788d7afc330e597da61148d4906f4c5260ccabf62f77f`).
Each attempt's record carries its binary's commit and SHA-256.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-13 UTC, every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved with
`tools/bench-reserve.sh reserve 1,2,3,4`), an attempt on the first *w* of them with the SMT
siblings idle. Each job's mode is in `tables.md` §0. A ratio is paired by repetition inside one
job, arms rotated.

| File | What |
|---|---|
| `rows.py` | the rows package A's Z0 jobs do not hold (Poseidon2 at KoalaBear, Kipnis–Shamir, `gen-phosphorylation-7@p31`), as catalogs and a base manifest |
| `plan.py` | every job as declared: rows, arms, repetitions, walls, budgets; and `r-guard-reread`, added after the first guard pass |
| `regret.py` | `tables.md` from the records |
| `routes.tsv` | the route of every read, panel and guard row under each switch at 1, 8, 16 and 32 workers (`research/1878-frontier-routes/census.py`; nothing is solved) |
| `jobs/` | the manifests as submitted, named by job id |
| `records.jsonl.gz`, `tables.md` | the read (`research/1843-l-adoption/tables.py extract`, one line an attempt) |

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-1878-r        # the archive's two target directories, inputs, scratch
D=research/1878-r-adoption
python3 $D/rows.py $W/inputs 0fa5007cf85be97679816fabd4faf625e539c6b6 > $W/rows-base.json
python3 research/1878-frontier-routes/census.py $W/target-sigf4/release/examples/m34_matrix \
    "$W/census/*/record/record.json" --workers 1,8,16,32 > $D/routes.tsv
python3 $D/plan.py --list
python3 $D/plan.py r-cubic-w1 --agent "$(scripts/agent/zb-claim.sh id)" --rows $W/rows-base.json > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && TMPDIR=$W/tmp tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1843-l-adoption/tables.py extract /buildcache/bench-jobs/<job>... --out $D/records.jsonl.gz
python3 $D/regret.py $D/records.jsonl.gz > $D/tables.md
```

`$W/census/` holds one link a row to its catalog: the rows of `rows.py`, the two AIR chain exports
and the records package A's panel and guard jobs kept.
