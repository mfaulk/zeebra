# 2218-team-idle-noop

The development A/B for #2218: `grobner::team_idle`'s stage marks compiled in every build, as
zero-sized guards with empty bodies when `research-team-idle` is off. Reported in
[`docs/research/2218-team-idle-noop.md`](../../docs/research/2218-team-idle-noop.md).

- **Arms.** A: `a43cc7f8` (main before the change). B: `33007422` (the change, local tag
  `measured/2218-team-idle-noop`).
- **Build.** `cargo build --release --locked --features external-runners --example m33_qualify`,
  each arm from its own checkout into an empty target directory, `CARGO_INCREMENTAL=0`,
  `RUSTC_WRAPPER=""`, `RUSTFLAGS=--remap-path-prefix=<checkout>=/zeebra` so that both arms embed
  the same source paths, rustc 1.95.0. Default engine features: no `research-*` feature. Binary
  sha256 prefixes: A `7385feaa27abf147`, B `ea1847d1390a48ee`.
- **Machine.** A macOS laptop (Apple M4 Pro, 10 performance and 4 efficiency cores, 48 GiB,
  macOS 15.7.3, on AC power). No pinning and no reservation: macOS has no `taskset`, and other
  sessions were running. These are development figures.
- **Runs.** `ab.sh` is `research/1303-sigf4-recorder/ab.sh` without `taskset` and with one
  conventional-F4 row added (`--engine f4`, Katsura-10), since the change also touches `f4/`. It
  alternates the arm order every round; each process runs `--repeat K` calls and a round's figure
  is the median of its calls. `ab.jsonl.gz`: every row at 1 and 8 workers.
- **Summary.** `python3 summarize.py ab.jsonl.gz` prints the ratio table; it asserts every run
  completed, that an `adaptive` run took the signature route, and that both arms' bases agree.
