# #2758: the column-local head guard, development A/B

Note: [`docs/research/m49-s-column-guard.md`](../../docs/research/m49-s-column-guard.md).

- `plan.py` declares the A/B job before any attempt; `jobs/ab.json` is the manifest submitted.
- `build-base.json` (`main` at `70e1ff98`, #2725 in) and `build-cand.json` (the guard's commit)
  are the two binaries, each built by `tools/guard_protocol.py build --layouts 1` from an archive
  of its commit (empty directory, `--release --locked -j24`, `CARGO_INCREMENTAL=0`, under
  `bench-job build-lock`, pinned).

A development read, `cand` ÷ `base` paired per repetition. It is not against Z0 (`v0.13.0`),
whose pinned binary and A/B are #2757's.
