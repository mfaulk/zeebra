# The small AIR chain calls split against msolve (#2629)

Reported by [`docs/research/m48-w-air-small-heights.md`](../../docs/research/m48-w-air-small-heights.md).

- **Commit:** `d9fdab76aff470810d9427180896659599e1291e` (main; tag `measured/2629-air-small-heights`).
- **Build:** `m34_matrix` built with `cargo build --release --locked -j24 --example m34_matrix` from a
  `git archive` of the commit into an empty target directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`,
  under `tools/bench-job build-lock`. Binary SHA-256: `a59135f05a4660fae20a9d5cf94dd3f20b090a204b978415e90b6837903cdf7b`.
  msolve 0.12.0 (`dd49faeb…`) ran through the pinned `comparand_arm` (`7256d4c4…`, commit `559a2b7f`).
- **Runner:** `tools/bench-job` dev job `c6e3fa4c9e14`, run unattended. CPUs 8-23, beside other sessions,
  9 repetitions with the arms interleaved. The session verdict flagged 35 of the 108 attempts for clock
  drift; `split.py` leaves those out.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-30.

| File | What |
|---|---|
| `split_manifest.py` | writes the job's manifest (arms `plain`, `staged` = `--stages`, `msolve`) |
| `jobs/c6e3fa4c9e14.json` | the manifest as the job ran it |
| `split.jsonl.gz` | one line per attempt: `split.py extract /buildcache/bench-jobs/c6e3fa4c9e14` |
| `split.py` | `extract`, and `table` prints the note's tables (`--all` keeps flagged attempts) |

Zeebra's figures come from `call_ns`, the `stages` clocks and the `remainder_stages` clocks in
`m34_matrix --stages` output. msolve's come from `engine_stages`, the TIMINGS block of its `-v 1`
log, which reports at 10 ms resolution. These are development figures, for attribution only.
