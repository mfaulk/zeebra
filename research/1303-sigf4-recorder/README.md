# 1303-sigf4-recorder

The development A/B for #1303's second box: the signature engine's research instruments moved
behind no-op recorders (`src/grobner/sigf4/recorder.rs`). Reported in
[`docs/research/1303-sigf4-recorder.md`](../../docs/research/1303-sigf4-recorder.md).

- **Arms.** A: `3b8d3f4f` (main before the change). B: `bd5442a4` (the change, tag
  `measured/1303-sigf4-recorder`). C: A plus one
  `std::hint::black_box(0u8)` at the top of `engine::run_session`, a layout-only control.
- **Build.** `cargo build --release -j24 --features external-runners --example m33_qualify`, each arm
  from its own source copy into an empty target directory, `CARGO_INCREMENTAL=0`,
  `RUSTC_WRAPPER=""`, rustc 1.99.1. Default engine features: no `research-*` feature. Binary sha256
  prefixes: A `95e64383cf662380`, B `be888fa8221baede`, C `6af41672434aba88`.
- **Machine.** The shared 64-core bench host, no CCD reservation, other agents' builds running.
  `taskset` to CPU 16 (one worker) or 16–23 (eight); `ab2` and `ac2` used CPU 40.
- **Runs.** `ab.sh` alternates the arm order every round; each process runs `--engine adaptive`
  (every row took the `Signature` route) with `--repeat K` calls, and a round's figure is the
  median of its calls. `ab1`: A/B, every row at 1 and 8 workers. `ab2`: A/B, MQ-12 at 1 worker
  again. `ac`, `ac2`: A/C with `ab.sh`'s arm pair edited to `A C` (MQ-12 and Katsura-11, then MQ-12).
- **Summary.** `python3 summarize.py ab1.jsonl.gz` prints the ratio table; it asserts every run
  completed on the signature route and that both arms' bases agree.
