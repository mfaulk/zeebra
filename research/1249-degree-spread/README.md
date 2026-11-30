# #1249 / #1151: the `DegreeSpread` refusal against the current signature engine

**Measured at:** development read at `079cf302` (`main`); deciding read with `base` at `079cf302`
and `rule` at `3e8513b6` (tag `measured/1249-degree-spread`); second read with `base` at `4ab1027c`
and `rule` at `76a024c9` (tag `measured/1249-second-read`).

Findings: [`docs/research/degree-spread-dispatch.md`](../../docs/research/degree-spread-dispatch.md).
Each read was declared on #1249 before it ran. Neither adopted the rule.

| File | What it is |
|---|---|
| `rows.py` | The development and held-out rows as `corpus-instance-v1` catalogs. Ladders and planted rows come from `tools/m34_structural_corpus.py`; five local families (thinned planted, Cyclic's degree profile on random supports, sparse homogeneous, hidden triangular chain, minors with mixed column degrees) are defined here. It asserts that every copied public-corpus row is in the M34 development cohort. |
| `features.py` | The pre-solve features of a catalog's records, as `signature_route` reads them. |
| `probe.py` | The development read: conventional F4 and the forced signature engine per row at 1 and 16 workers, plus a staged F4 run for its counters. Unpinned single runs. |
| `probe-dev.jsonl`, `tables-dev.md` | Its records and rendered tables. |
| `attempts-11a8bc4d5bfa.jsonl.gz`, `table-deciding.md` | The deciding read's 1395 attempts (`campaign.py extract`) and its scored table. Development mode. |
| `campaign.py` | The deciding read: `inputs`, the `tools/bench-job` `manifest`, `extract` and the scored `table`. |
| `second.py` | The second read: the same four steps for `rows.py second`, plus `short` (the cells the one predeclared extension re-reads). Its `table` applies the 20 ms floor and reads peak RSS against the base arm's own spread. |
| `attempts-second-627103bb23a0.jsonl.gz`, `table-second.md` | The second read's scored attempts (job `627103bb23a0`, 3264, and its one-worker extension `f73e45242c16`, 72) and its scored table. Publication mode. |
| `attempts-void-*.jsonl.gz` | The second read's three void sessions, kept for the record and scored nowhere: the dev-mode session `dd1f04f07636` and both runs of the 16-worker extension, `760e89187652` and `1b3ddbd5f774`. |

## Reproducing

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1249 RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example sig_f4_study

# development read
python3 research/1249-degree-spread/rows.py development > development.json
python3 research/1249-degree-spread/probe.py run --binary $CARGO_TARGET_DIR/release/examples/sig_f4_study \
    --catalog development.json > probe-dev.jsonl
python3 research/1249-degree-spread/probe.py table probe-dev.jsonl

# deciding read: one binary per arm, each built from `git archive <commit>` in its own target dir
python3 research/1249-degree-spread/campaign.py inputs --out inputs
python3 research/1249-degree-spread/campaign.py manifest --base BASE_BIN --base-commit 079cf302... \
    --rule RULE_BIN --rule-commit 3e8513b6... --inputs inputs > manifest.json
tools/bench-job submit manifest.json          # prints the job id; run it per docs/guide/benchmarking.md
python3 research/1249-degree-spread/campaign.py extract --job-dir /buildcache/bench-jobs/<job-id> > attempts.jsonl
python3 research/1249-degree-spread/campaign.py table attempts.jsonl

# second read: both arms built with `--profile release-fat` from `git archive <commit>`
python3 research/1249-degree-spread/second.py inputs --out inputs
python3 research/1249-degree-spread/second.py manifest --base BASE_BIN --base-commit 4ab1027c... \
    --rule RULE_BIN --rule-commit 76a024c9... --inputs inputs --mode publication \
    --agent "$(scripts/agent/zb-claim.sh id)" > manifest.json
tools/bench-job submit manifest.json
python3 research/1249-degree-spread/second.py extract --job-dir /buildcache/bench-jobs/<job-id> > attempts.jsonl
python3 research/1249-degree-spread/second.py table attempts.jsonl
python3 research/1249-degree-spread/second.py short attempts.jsonl     # cells for the extension
# after the extension: extract with every valid job's --job-dir, then `table --extended`
```

`campaign.py table` scores a cell by what the candidate does to it. A cell whose route changes is
scored on its part's regime gate (upper 95% bound at most 1.05, and the part's geometric mean at
most 0.80). A cell whose route does not change is an adverse control under
`bench_stats.regression_verdict` at 1.05. Peak RSS must stay within 1.15× and digests must agree
in both.

`second.py table` adds what the second read declared: a cell whose `base` median is under 20 ms is
reported and does not gate; a gating cell needs nine clean pairs, and one with fewer has not been
read; peak RSS fails only when the ratio exceeds 1.15 and the `base` arm's own max ÷ min. The first
read's rows appear as `reproduction` and gate nothing where the candidate changes their route.
