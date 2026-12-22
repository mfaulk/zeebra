# #2007: PolyBoRi, Bosphorus and CryptoMiniSat on verified GF(2) points, on the laptop

The finding is
[`docs/research/2007-boolean-solvers.md`](../../docs/research/2007-boolean-solvers.md).

**Measured at:** Zeebra `2d4da7d0847b4de78a8737c92c339313d18e1947`, with `boolean_rows.rs` copied
into `examples/` (no library file differs). PolyBoRi as BRiAl 1.2.15 through Sage 10.10
(conda-forge, osx-arm64, Python 3.14.10). CryptoMiniSat 5.18.0 (`97c6efea`, the commit
`tools/external/provision-sat.sh` pins) and Bosphorus 4.1.0 (`fc05ad6e`), both the upstream
`mac-arm64` release binaries:

| Tool | Release archive SHA-256 | Binary SHA-256 |
|---|---|---|
| `cryptominisat5-v5.18.0-mac-arm64.tar.gz` | `8b425995fa1f2262605b8c7ef11591d528eb40c833701144c224d1814f380419` | `f79082d7bfafbe109f93fee017ac323dcef2ac6417ab684b9ab7f86c929a9199` |
| `bosphorus-v4.1.0-mac-arm64.tar.gz` | `012ab4ef25173737537ad041c8be40ef2f5460f96ae08cfdbbf3d07ac91e68da` | `7372e27fd6de2587948f9758404e95d230be86c13a42c4f6661d860e9dcb2b2f` |

Apple M4 Pro laptop (macOS 15.7.3, arm64), rustc 1.95.0, release build with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, 2026-12-22. Unpinned, one
thread an engine, three repetitions, 120 s wall limit: every time here is a development figure.
The fixtures, their root sets and every check outcome are machine-independent.

## Files

| File | What |
|---|---|
| `fixtures.py` | generates the 16 fixtures from fixed seeds and enumerates each one's root set without any solver; `check` regenerates and compares |
| `fixtures/` | the generated `.anf` files and `fixtures.json` (shape, root count, every root, file SHA-256) |
| `boolean_rows.rs` | Zeebra's arms: GF(2) enumeration (first point, all points) and F4 with field equations |
| `pbori_points.py` | PolyBoRi's arm: basis, one point by fixing variables, `variety()` count; reports ZDD nodes |
| `run.py` | the direct ANF-to-CNF encoder, the driver for all nine arms, the witness checks, and `table` |
| `rows.jsonl` | 144 lines, one a fixture and arm. `wall_s` is process wall a repetition |
| `tables.md` | `run.py table rows.jsonl` |
| `bosphorus-gb.txt` | Bosphorus with `--gb 2` (default) and `--gb 0` on eight fixtures, one run each, by hand |

## Fixtures

Variables are `x(0)..x(n-1)` in the Boolean ring (x² = x); one equation `p = 0` a line.

| Family | Fixtures | Shape |
|---|---|---|
| `dense-mq` | `mq-dense-n16-m16`, `-n16-m32`, `-n20-m40` | each x(i)x(j) and x(i) with probability 1/2, constant set so a seeded point is a root |
| `dense-mq-many` | `mq-dense-n16-m10` | the same with 10 equations: 68 roots |
| `dense-mq-unsat` | `mq-dense-n16-m24-unsat` | planted, then constants flipped by seed until enumeration finds no root |
| `sparse-mq` | `mq-sparse-n20-m20` | 3 quadratic and 3 linear terms an equation, planted |
| `xor-heavy` | `xor-heavy-n20`, `-n24` | 12 (14) affine rows over half the variables each, plus 8 (10) sparse quadratics, planted |
| `circuit` | `mul3x3-c{49,35,12,37}`, `mul4x4-c{225,143,36,251}` | an array multiplier as gate equations with the product fixed: one, two, several and no factorisations |

Algebraic fixtures are enumerated over all 2ⁿ points by truth table. Circuit fixtures are
enumerated over the 2²ᵏ input pairs, every other variable being a gate output, and each root is
then substituted into the equations.

## Reproduction

```sh
python3 research/2007-boolean-solvers/fixtures.py check research/2007-boolean-solvers/fixtures

# tools, each into its own directory
micromamba create -p $SCRATCH/env -c conda-forge sage
gh release download release/v5.18.0 -R msoos/cryptominisat -p 'cryptominisat5-v5.18.0-mac-arm64.tar.gz'
gh release download release/v4.1.0 -R meelgroup/bosphorus -p 'bosphorus-v4.1.0-mac-arm64.tar.gz'

export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cp research/2007-boolean-solvers/boolean_rows.rs examples/boolean_rows.rs
CARGO_TARGET_DIR=$SCRATCH/t cargo build --release --example boolean_rows

python3 research/2007-boolean-solvers/run.py run \
  --fixtures research/2007-boolean-solvers/fixtures \
  --zeebra $SCRATCH/t/release/examples/boolean_rows \
  --sage-python $SCRATCH/env/bin/python \
  --cms $SCRATCH/cms/cryptominisat5 --bosphorus $SCRATCH/bosphorus/bosphorus \
  --work $SCRATCH/work --repetitions 3 --wall 120 > rows.jsonl
python3 research/2007-boolean-solvers/run.py table rows.jsonl
```

Sage needs its environment's `bin` on `PATH` (it starts `gap`); `run.py` sets that for the
PolyBoRi arms.

## Bench-host plan (#2011)

Nothing here was run on the bench host. A `bench-job` manifest names absolute binaries and their
digests, so it is written there; these are its parts.

- **Tools.** CryptoMiniSat from `tools/external/provision-sat.sh` (the same commit as the release
  binary used here). Bosphorus 4.1.0 from the `linux-amd64` release archive, or built at tag
  `release/v4.1.0`; record the archive and binary digests either way. Sage from conda-forge into a
  prefix on `/buildcache`, with BRiAl's version recorded. None of the three is on the host today.
- **Arms.** The nine of `run.py`. Split `run.py run` so one invocation is one fixture and one arm
  (a `--fixture` and `--arm` filter), so an arm's wall and peak RSS are that engine's. Keep the
  checks in the driver, outside the timed command.
- **Startup.** Sage's import is 1.2 s of every PolyBoRi row here. #2011 asks for cold process time
  apart from warm library calls: publish `basis_s` and `point_s` beside process wall, and for
  Zeebra `inner_s` beside process wall.
- **Instances.** These 16 are the development rows. For held-out rows change the seed strings in
  `fixtures.py` and extend: dense MQ at n = 24, 28, 32 with m = n, 1.5n and 2n; the XOR-heavy and
  sparse families at n = 32 and 40; multipliers at 6×6 and 8×8 (84 and 176 variables by the same
  construction). Above n = 26 the truth-table enumeration is too large: enumerate by Zeebra's
  `points-all` and by `cryptominisat5 --maxsol`, require the two root sets to be equal, and record
  that the root set is then cross-checked and not independently enumerated.
- **Arms to add.** Bosphorus with `--gb 0`, so preprocessing proper is separate from its
  Gröbner engine (the note's §4). Zeebra's crossbred enumeration (`Gf2Method::Crossbred`) above
  n = 32, where `points` stops. `solve_one` with raised row and column budgets where the default
  refuses.
- **Limits.** #2000's rule: equal wall and memory limits an arm, process peak RSS recorded, a
  refusal or timeout kept as a censored row.
- **Read.** Per family and size: fraction of fixtures with a checked answer by the deadline, time
  to a checked point, and Bosphorus's simplify time beside the solver time it saves.
