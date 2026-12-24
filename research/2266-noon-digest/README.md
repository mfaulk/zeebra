# 2266-noon-digest: `m34_matrix`'s time outside the call on Noon-10

Five `m34_matrix` binaries on `noon-10@babybear` and `noon-10@w59` at one worker, three
interleaved rounds each, reported in
[`docs/research/post-call-digest-noon.md`](../../docs/research/post-call-digest-noon.md) (#2266).

- **Commits:** `9b61b171` (Z0, `measured/1908-z0`), `10a9b4c9` and `51a20e26` (the two sides
  of the bisect), `7c194615` (M44's final tree), and the fix,
  `6c8f520a7c83beae5c0bc860536620617d954138` (tag `measured/2266-fix`, `m34_matrix` SHA-256
  `dc990c15…ca4e`). Each
  `--release` (thin LTO), `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, `-j24`: the bisect pair from a
  `git archive` of its commit, the fix in its worktree at that commit, and the Z0 and final
  binaries are the ones job `95a5a066c982` ran.
- **Machine:** Threadripper PRO 5995WX, 502 GB, no CCD reservation, every run `taskset -c 44`
  beside other sessions' work, load average 8–28. Dev figures, not timing records.
- **Input:** the record files of job `95a5a066c982`
  (`research/2161-integration/job-95a5a066c982.json`), SHA-256 `11f7a2b5…de30` (BabyBear) and
  `073d4e51…9e0b` (w59), with that job's guard argv:
  `--catalog <record> --id noon-10@<field> --workers 1 --wall-s 300 --engine adaptive`.
- **Files:** `run.sh` runs one arm and prints one line (tidied after the session; same argv);
  `timings.txt` is its output for the session. `outside` is the process wall, clocked around the pinned process, less `call_ns`.
