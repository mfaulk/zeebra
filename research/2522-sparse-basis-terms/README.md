# Basis terms kept as sparse keys: the A/B (#2522)

Reported by [`docs/research/2522-sparse-basis-terms.md`](../../docs/research/2522-sparse-basis-terms.md).

- **Commits:** main `d9fdab76aff470810d9427180896659599e1291e`. Candidate 1 is `e182f99b6933c87ad6fe1f55a170ff9fa1d1c5aa`
  (tag `measured/2522-sparse-terms-1`). Candidate 2 is `c4907dddc5d95688f5dde39ef65529cf25d752cd`
  (tag `measured/2522-sparse-terms-2`), which is candidate 1 with `shifted_terms` back to a bare map.
- **Build:** `m34_matrix` built with `cargo build --release --locked -j24 --example m34_matrix` from a `git archive`
  of each commit into an empty target directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, under
  `tools/bench-job build-lock`. Binary SHA-256: main `a59135f05a4660fa…`, candidate 1 `b741d7ccac4f2536…`,
  candidate 2 `ca3edc87eaa31fb5…`, Z0 (v0.12.0) `a4b53f905b4ed8bc…`. All four are in the pinned store.
- **Runner:** `tools/bench-job` dev jobs `0b39047045af` (main, candidate 1, Z0 on the chain) and `014b50a0918a`
  (main, candidate 2). Both ran unattended on CPUs 8-23 with 8 workers, 9 repetitions and the arms interleaved.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-30.

| File | What |
|---|---|
| `ab_manifest.py` | writes a job's manifest |
| `jobs/0b39047045af.json`, `jobs/014b50a0918a.json` | the manifests as the jobs ran them |
| `ab.jsonl.gz` | one line per attempt of both jobs: `ab.py extract /buildcache/bench-jobs/<job>` |
| `ab.py` | `extract`, and `table` prints the note's paired tables |

The time is `call_ns`. A ratio is the median, over repetitions, of the base arm's time divided by the
candidate's in the same repetition. An attempt flagged by the session verdict is left out of both arms.
