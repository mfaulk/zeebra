### 13.0 Header

- **F, the final tree:** `origin/main` at `6c1e9ad3` (tag `measured/1911-final`), which holds
  the milestone's three default flips: L's small-prime lane (#2059), K's `pairs_team` (#2061)
  and R's `sparse_cubic_linear` (#2078). The scored arm is package A's `zeebra-gb` command line
  (`m34_matrix --task gb --engine adaptive` with the discovery tier's flags and the ceiling
  stated). Built as plan §8 has it: a `git archive` of the commit, an empty target directory,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (SHA-256 `55c3a0ab…`).
- **Z0:** `9b61b171` (tag `measured/1908-z0`), package A's frozen binary (`61f7bcd6…`), not
  rebuilt. Read in the same jobs as F with the arm order rotated.
- **After F:** #2131 (package X's corrective note) merged while this read ran. It changes no
  source file and is in no figure here.
- **Comparands** were run again in this session: grobx 0.202.1 `0ac297af` and msolve 0.11.0,
  M42's pins, through Z0's `comparand_arm`, each on its own clock. Every W ratio of §13.4 is
  paired inside one job, which M42's were not. §13.9 says why the 32-worker grobx cells are
  also read against package A's.
- **Host and mode:** the bench host (Threadripper PRO 5995WX, 64 cores, 502 GB), 2026-12-14
  20:11 UTC onward, through `tools/bench-job` on reserved CCDs 1–4 (CPUs 8–39), whole CCDs, SMT
  siblings idle. At most 32 workers; no whole-box session. **Publication mode** for every job
  but one six-attempt diagnostic; no attempt flagged.
- **Repetitions:** nine pairs on the level rows, the held-out seed and L's memory cell; three
  elsewhere; one at one worker, on Poseidon2's Z0 arm and on the comparand cells that take
  minutes. An interval over three pairs understates the spread.
- **Measured at:** `6c1e9ad3` beside `9b61b171` (§13.3–§13.6). Every other figure is quoted
  from the note named beside it and keeps that note's commit and mode.
- **Evidence:** [`research/1911-integration/`](../research/1911-integration/README.md) and
  [`m43-i-integration.md`](research/m43-i-integration.md), whose §1 was committed before the
  first attempt; every figure of §13.3–§13.6 is in the generated `tables.md`.
