# Nonlinear auxiliary substitution (#1975)

[Findings](../../docs/research/1975-aux.md) · [Tables](tables.md) · [Records](runs.jsonl.gz)

**Measured at:** `a874b2194e52afbfc8a798e052e2030092db3d0d`, 2026-12-13,
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, Python 3.14.2 and rustc 1.95.0.
Unpinned development reads. Default features, release without LTO, one
optimized driver per surviving variable count. Each measured record stores
the driver and compact input SHA-256.

## Rule

Start each arm from the same equations and visit each variable once in
import order. Recompute eligibility in the current equations. Exactly one
generator must contain the variable just once as a bare term, with no other
occurrence in that generator. Require nonlinear remainder. Divide by the
pivot coefficient to obtain x = h. For each touched monomial of degree t
and x exponent e require t + e(deg h − 1) ≤ cap. Inputs already above the
cap pass through unchanged. Affine pivots belong to #1978.

For r terms in h, sum C(r+e−1,e) over affected monomials outside the
definition. Skip the pivot above 50,000 contributions or 16 times the
allowed system size, whichever is smaller. This bounds candidate expansion
before cancellation. Then actually substitute, merge equal monomials and
remove zeros in the field. Accept only if the remaining system has at most
twice the original terms. The extra cap-9 control allows four times.
The procedure does not search alternative elimination orders.

Write the surviving variables in original relative order, with a separate
Rust const generic for each arity. Check every solution in the compact
ring, lift in reverse substitution order, then evaluate every original
equation. Also project a recovered witness into every arm of its family,
check the transformed equations and require exact recovery, including on
arms where F4 refused the solve. The small-field tests enumerate both
solution sets independently.

## Cost

Two passes through all solve arms in opposite order, fresh process per
call. The driver uses serial conventional grevlex F4, an 8 GB live budget,
20,000 rows and columns per matrix and a 15 s cooperative clock. FGLM
uses recommended options with one Wiedemann worker and a 10 s clock.
Extraction uses seed 1975. Call is the sum of basis, conversion and
extraction, excluding parsing and separate checks. Times are arithmetic
means in ms. Basis includes elapsed time to refusal. Peak is the larger
macOS maximum RSS across the pair, including parsing and the compact
point check. The Python controller runs separately. Prep is a single
projection time excluding loading, packing and serialization. Lift + check
includes decoding the point and evaluating the original system in Python.
No total or speedup is assigned to incomplete calls.

## Replay

Regenerate the tables with `python3 -B research/1975-aux/summarize.py`.
For fresh runs on macOS set AIR_EXPORT to the directory generated with
[`--poseidon2`](../../tests/fixtures/air/README.md) at Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82`. The sweep checks all three
lowered file hashes and reuses the [#1977](../1977-structure/README.md)
T-PT1 generator and seed list. From the repository root run

```sh
set -eu
s=research/1975-aux
work=$(mktemp -d)
export CARGO_TARGET_DIR="$work/target" CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=6
export CARGO_PROFILE_RELEASE_LTO=false RUSTC_WRAPPER=""
python3 -B "$s/test_sweep.py"
cargo build --release --locked --lib
set -- "$CARGO_TARGET_DIR"/release/deps/librand-*.rlib
test "$#" = 1
export RAND_RLIB="$1"
bash "$s/build.sh" "$work"
for height in 1 2 4; do
    cargo run --release --locked --example air_chain -- "$AIR_EXPORT" "$height" >"$work/chain$height.ms"
done
python3 -B "$s/audit.py" "$work"  # check committed projections and points
python3 -B "$s/collect.py" "$work" >"$work/runs.jsonl"
gzip -nc "$work/runs.jsonl" >"$work/runs.jsonl.gz"
python3 -B "$s/summarize.py" "$work/runs.jsonl.gz"
```
