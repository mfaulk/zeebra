# The guard protocol's layout floor, a development read (#2590)

Reported by [`docs/research/2590-guard-layout-protocol.md`](../../docs/research/2590-guard-layout-protocol.md).

- **Commit:** Z0 of M48, tag `v0.12.0`, `8c8b6836a0e582c626f75b365193806cadbd0fe6`, in three links
  (`build-z0.json`): `l0` is the release link, SHA-256 `a4b53f90…e387`, the binary #2624 pinned;
  `l1` (`1233e7af…5fad`) and `l2` (`e1c034fb…801c`) are the same compile linked with
  `--shuffle-sections=.text*=1` and `=2`.
- **Build:** `python3 tools/guard_protocol.py build v0.12.0 --tree z0`, which is
  `cargo build --release --locked -j24 --example m34_matrix` from a `git archive` of the commit
  into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, then
  `cargo rustc … -- -C link-arg=-Wl,--shuffle-sections=.text*=N` for each variant. All three are
  in the pinned store under their digests.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), `tools/bench-job` **dev** mode
  on the `8-23` lane shape, 8 workers, arms rotated one place a repetition, no retries. A
  development figure: the publication floor is #2624's. Job `034f40c0a12f`, 2026-12-30: 216
  attempts, none flagged, 0.23 h of child wall.

| File | What |
|---|---|
| `build-z0.json` | the three links' digests and recipe, as `guard_protocol.py build` wrote it |
| `jobs/floor-dev.json` | the job as submitted, from `guard_protocol.py manifest floor --workers 8 --mode dev` |
| `floor-records.jsonl.gz` | one line an attempt, from `research/2460-integration/tables.py extract` |
| `floor.json` | `guard_protocol.py floor`'s output: the floor at 8 workers and each row's spread |
| `floor.md` | the per-row table of the note, from `floor.json` |
