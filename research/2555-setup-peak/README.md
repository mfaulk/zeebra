# The team setup's peak, and Katsura-12 at 8 workers (#2555)

Reported by [`docs/research/2555-setup-peak.md`](../../docs/research/2555-setup-peak.md).

- **Commits:** the new tree `b921a3f318a8a5b4b9fec226f36b9d8e1ad5a1b1` (tag
  `measured/2555-setup-peak`, `m34_matrix` SHA-256 `43428bd5…630e`) beside Z0
  `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`, `13aef68b…441b`) and M46's first
  final tree `7dcccdebefd01479da403b18bd819ea952634f3f` (`ea81fd79…59b7`). The bisect's other arms
  are named in `manifests.py`; its last is the first final tree with #2523 picked onto it,
  `888cf436bd6aba2c8878fb045f8d5f82275e81e9` (tag `measured/2555-final-nocensus`,
  `bf9e44c8…e19b`).
- **Build:** `cargo build --release --locked -j24 --example m34_matrix` from a `git archive` of
  the commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`; every binary
  is in the pinned store under its digest. The two built here were built with
  `tools/bench-job quiet-needed` at 1.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), 2026-12-28, `tools/bench-job`
  publication mode, unattended under the drain, CCDs 1 and 2 reserved, 8 workers on CPUs 8-15,
  arms rotated one place a repetition, no retries.

| File | What |
|---|---|
| `manifests.py` | writes the four manifests; `jobs/` holds them as submitted |
| `tables.py` | `extract` reads the job directories into `records.jsonl.gz`; `tables` writes `tables.md` |
| `records.jsonl.gz` | one line an attempt: `call_ns`, the solver's peak resident size, the basis digest, flags |
| `tables.md` | every figure of the note |

| Job | Id | Rows | Arms | Pairs |
|---|---|---|---|--:|
| `bisect` | `18f56b96bad2` | `katsura-12@babybear` | Z0 and seven trees up to the first final tree | 9 |
| `air` | `7dabfe95c0c2` | AIR chain heights 1-4, basis | Z0, new | 9 |
| `katsura` | `a39b1637e63b` | `katsura-12@babybear` | Z0, first final tree, new | 27 |
| `guards` | `f5830d9887a3` | M40's other 23 guard rows | Z0, new | 3 |

The guard rows and their pinned inputs are those of #2460's guard job
(`research/2460-integration/jobs/guards-a0a76abae7b4.json` on that read's branch), which
`manifests.py` reads from `origin/research/2460-integration`.
