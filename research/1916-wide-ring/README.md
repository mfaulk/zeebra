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
