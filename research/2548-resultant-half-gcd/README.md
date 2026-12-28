# #2548: the public univariate resultant on half-GCD above the crossover

Reported by [`docs/research/2548-resultant-half-gcd-dispatch.md`](../../docs/research/2548-resultant-half-gcd-dispatch.md).

**Machine and build.** Apple M4 Pro (aarch64), 48 GB, macOS 15.7.3, rustc 1.95.0, `--release`
with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every arm, one
worker, unpinned and unreserved, 2026-12-27. Development figures.

**Arms.** `before` is `examples/univariate_primitives` built at `74b19e95` (origin/main); `after`
is the same example built from this branch. Each job is the #1206 harness's own export (`n` is
`deg f`, `deg g = n - 1`), run with `run path=<job> reps=3`; the figure is `min_ns`. `run.sh`
alternates the arm order per round and `cmp`s the two arms' outputs (no `MISMATCH` line in any
record).

| File | `after` built from | Rounds |
|---|---|--:|
| `results-index-step.tsv` | `f8d90cb2`: dispatch, with the index-loop `remainder_in_place` and #1207's crossover | 3 |
| `results-old-crossover.tsv` | `f912be0e`'s vectorized step with #1207's crossover (2048 / 1536 / 1024) | 2 |
| `results.tsv` | `f912be0e`: vectorized step, crossover 3072 / 3584 / 1024 | 4 |
| `crossover.md` | `examples/resultant_crossover` at `f912be0e`, Euclidean against half-GCD on coefficient slices, best of up to 7 | 1 |

`crossover.md` ran while another agent's build was compiling (12 `rustc` processes); its ratios
agree to within 3% with a quiet read taken before the constant change. The `results*.tsv` runs had
no concurrent build.

`python3 summarize.py results.tsv` prints the before/after table (min over rounds).
