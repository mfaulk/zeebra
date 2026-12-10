# #1779: M42 package S, the pinned adoption read

The finding is [`docs/research/m42-s-adoption.md`](../../docs/research/m42-s-adoption.md).

**Measured at:** Zeebra `49757a2ae30d95b3b1a4c54a4f17f839178e9d16` (`main` at `b0ee9d31` with
#1835's commit) and Z0 `610eb940` (tag `measured/1804-z0`, its frozen binary, SHA-256
`772262ed…`). The candidate was built from a `git archive` of its commit in an empty target
directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example
m34_matrix -j24` (SHA-256 `32336f7a…`). The record of each attempt carries its binary's commit
and SHA-256.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10 UTC, every job through `tools/bench-job` in **dev mode beside other sessions**, on
CCDs 5–6 (a lane of CPUs 40–47, 48–55 or 40–55; the record's `lane`) while package A's jobs held
CCDs 1–4. Absolute seconds are beside other sessions; a ratio is paired inside one job.

| File | What |
|---|---|
| `s_seq_manifest.py` | the manifest of a scalar-sequence job on the held-out row |
| `point_record.py` | writes the held-out row's catalog record from the candidate's generator |
| `jobs/` | the manifests as submitted, named by job id |
| `sequence.jsonl.gz` | the held-out row at 8 and 16 workers: `point_stages` and `fglm` of each attempt |
| `katsura-13.jsonl.gz`, `katsura-13.md` | Katsura-13 at 8 and 16 workers, every arm beside Z0, and teams of 8 and 16 side by side |

The Katsura-13 manifests were derived from package A's conversion job with
`adoption_manifest.py`, and every record here was extracted and
tabulated with `adoption_tables.py`; both are in `research/1805-r-adoption/`, which lands with package R's read (#1805).

## Reproduce

```sh
python3 research/1779-s-adoption/s_seq_manifest.py <m34_matrix> <commit> "$(scripts/agent/zb-claim.sh id)" 8 8-15 1,8 > job.json
tools/bench-job submit job.json && tools/bench-job run <job id>
python3 research/1805-r-adoption/adoption_tables.py extract /buildcache/bench-jobs/<job> --out sequence.jsonl.gz
python3 research/1805-r-adoption/adoption_tables.py tables katsura-13.jsonl.gz --baseline z0 --clock conversion_ns
```

The Z0 arm of the sequence read drops `--conversion wiedemann`, which Z0's `m34_matrix` does not
have; the row takes the Wiedemann route there by the shipped rule.
