# Wide-ring census of conventional F4 on the AIR chain (#1916)

Reported by [`docs/research/1916-wide-ring-counts.md`](../../docs/research/1916-wide-ring-counts.md).

- **Commit:** `f501910995fb922bb0520bb19912bb1d3c2ba37a` (tag `measured/1916-wide-ring-counts`).
- **Build:** `cargo build --release --locked --example wide_ring_counts`, with and without
  `--features research-wide-ring`, from a `git archive` of the commit into empty target
  directories, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Binaries: census
  `00c323855b9c84f4…`, plain `cb34e3eb6e87726a…` (SHA-256).
- **Input:** the Plonky3 Poseidon2 AIR export, `poseidon2_chain.json` (SHA-256 `eaf18443…`) and
  `poseidon2_chain.trace.txt` (`7afdbb8d…`), as in `research/1909-air-chain-attribution/`.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-26, development mode, other
  sessions building (load average 53).

| File | Command | Lines |
|---|---|---|
| `census.jsonl.gz` | `wide_ring_counts DIR H --workers 8` for H = 1..4, the census build | 4 |
| `stages.jsonl.gz` | `taskset -c 8-15 wide_ring_counts DIR H --workers 8 --stages`, the plain build: heights 1 and 2 three times interleaved, heights 3 and 4 once | 8 |

A census line's `dense` maps a site to `[monomials, exponent slots, nonzero slots]` and `sparse`
maps an event to its count; the sites and events are documented on `Site` and `Event` in
`src/grobner/wide_census.rs` at the commit. The counts are of the algorithm, not the machine. The
stage clocks are development figures from a loaded host.

## The builds' development A/B

Reported by [`docs/research/1916-wide-ring-builds.md`](../../docs/research/1916-wide-ring-builds.md).

- **Runner:** `tools/bench-job`, dev mode, pinned beside other sessions: CCDs 1 and 2 reserved,
  8 workers on CPUs 8-15, 9 repetitions, arms interleaved with the order rotated.
- **Build:** `m34_matrix` from a `git archive` of each arm's commit, `cargo build --release
  --locked --example m34_matrix` in an empty target directory, `RUSTC_WRAPPER=""
  CARGO_INCREMENTAL=0`. Each arm's commit and binary SHA-256 are in its job's manifest and on
  every record line. `z0` is v0.11.0's pinned binary.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-27.

| File | What |
|---|---|
| `jobs/8b4c6687a30c.json` | Job 1: the tree before the builds, the first three steps and the setup step stacked on them, and Z0, on the AIR chain at heights 1 to 4 and five narrow guards |
| `jobs/caeef02806b0.json` | Job 2: `main` with two steps merged, the four later steps, and Z0, on the same rows |
| `ab.jsonl.gz` | One line per attempt of the two jobs: instance, arm, repetition, commit, binary, `call_ns`, the basis or point digest, and whether the job flagged the attempt |
| `jobs/054700c0cdbd.json`, `ab-2339.jsonl.gz` | Job 3 (#2339): `--task point`, the point probe on a team (`c297682c`, tag `measured/2339-probe-team`) against its base (`39a88446`), on the AIR chain and four narrow guards; the same record format |
| `ab.py` | `extract` made `ab.jsonl.gz` from the jobs' journals; `table` prints a paired table from it |
| `pinned_manifest.py` | Writes the manifest of the publication read the issue still owes |

An attempt the job flagged as contaminated is kept in `ab.jsonl.gz` and left out of every ratio.
Every wall is a development figure; the paired ratios are the result.
