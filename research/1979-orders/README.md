# Grevlex variable orders (#1979)

[Research note](../../docs/research/1979-orders.md) · [Tables](tables.md) · [Raw attempts](runs.jsonl.gz)

**Measured at:** `a72b1980c21fab2b6b8fd6fd73d00f42f43ab7b0`, 2026-12-13,
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, release without LTO,
default features. Unpinned laptop development runs. The binary SHA-256 was
`0b1d188636097eabe1c588b140d533bd0f175f5190763d89716cdd61499de24f`.

## Inputs and permutations

`fixtures.py` exports T-PT1 equations from the permutation corpus.
`k2/k3` and `g2/g3` are Poseidon2 RF2 RP2/3 seed 0 over KoalaBear and
Goldilocks respectively. Blocks contain the free inputs (2 or 1), a singleton
per partial round, then the final full round (16 or 8). Feistel-MiMC
`m7/m8/m9` over the prime 2^64 − 59 has one variable per round.
`air` is BabyBear Poseidon2 chain height 1. Its two blocks are the 16 public
values and 298 trace cells. There are no trace rows to reorder at height 1.
Katsura and full MQ (seed 0) each use eight variables over M31 in one block.

Each entry of `sources` gives the old variable index for a new position.
The six rules share measurements wherever they give identical permutations.

- `import` preserves the original order, already chronological (`early`).
- `reverse` reverses every variable. `late` reverses blocks, preserving order inside each.
- `incidence` sorts by decreasing number of equations mentioning a variable.
- `width` repeatedly removes a minimum-degree variable from the graph
  connecting variables in a common equation, making its remaining neighbors
  a clique. The driver checks this greedy width against
  `IncidenceStructure.elimination_width`. There is no optimality guarantee.
  Both graph-based rules break ties by original index.

## Measurements

Each distinct permutation runs twice in fresh processes, in opposite sequence
on the second pass. Times are arithmetic means. Speedup divides imported F4
time by candidate F4 time. A dash means incomplete or unavailable. The record
keeps elapsed time for stopped stages. Cooperative limits can overshoot.

F4 uses conventional grevlex, baseline serial execution, an 8 GB live budget
and a 12 s clock. Matrix observation is timed. The table shows the largest
observed matrix by area across both runs (0 × 0 if none), including partial
runs. Peak is the larger whole-process RSS from macOS `/usr/bin/time -l`,
including any conversion and extraction. FGLM uses recommended options with
one Wiedemann worker, dimension cap 20,000 and an 8 s clock. Neither timer
includes permutation, basis hashing, the separate staircase check or extraction.

D is the quotient dimension. For each standard monomial m, multiply by the
last variable. Count products outside the staircase (border), and among them
those absent from the leading monomials of the reduced basis (missing).
Zero missing permits direct read-off of all last-operator columns.

The driver checks inverse relabelling of equations and a point round trip.
After successful conversion it attempts extraction through D = 3,000 with
seed 1979. It recovers each returned point and evaluates all original equations.
`none` means no base-field point and `unit` means inconsistent. The summary
checks repeated basis hashes within each order and compares available
dimensions and extraction outcomes across orders.

## Replay

From the repository root, regenerate the table with
`python3 -B research/1979-orders/summarize.py`. For fresh reads on macOS,
set AIR_EXPORT to the absolute output directory of the
[AIR exporter](../../tests/fixtures/air/README.md) run with `--poseidon2`
at Plonky3 `0d803737b681774186cd283b1fd2d8e493655c82`. Collection checks
the lowered chain against the SHA-256 in collect.py. The example reuses
the #1976 observer, fixture loader and digest, the #1858 parser and the
m33_qualify MQ generator in a scratch checkout.

```sh
set -eu
s="$PWD/research/1979-orders"
scratch=$(mktemp -d)
python3 -B "$s/fixtures.py" "$scratch/data"
python3 -B "$s/prepare.py" "$scratch/work"
unset CARGO_TARGET_DIR
export CARGO_PROFILE_RELEASE_LTO=false CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=6 RUSTC_WRAPPER=""
(cd "$scratch/work" && cargo build --release --locked --example orders &&
 cargo run --release --locked --example air_chain -- "$AIR_EXPORT" 1 >"$scratch/data/chain1.ms")
python3 -B "$s/collect.py" "$scratch/work" > "$scratch/runs.jsonl"
gzip -nc "$scratch/runs.jsonl" > "$scratch/runs.jsonl.gz"
python3 -B "$s/summarize.py" "$scratch/runs.jsonl.gz"
```
