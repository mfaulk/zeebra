# Fill-gated affine projection for point tasks (#1978)

**Verdict:** rejected: removed in M45 (#2329). The pinned read ([`m45-s-point.md`](m45-s-point.md) §3) found the projection 1.18–1.29× slower than the complete route on the AIR chain and inert on six controls; `transform::fill_gate`, `solve_one_projected`, the orchestrator's projection probe and `examples/projection_point.rs` were deleted, and `507cd063` is the last commit that carried them. The development read below, 1.8–2.9x on the AIR chain with no planted-row regression at `max_growth = 1.0`, was against a complete route that has since changed.

Larger factors bring the regressions back.

**Measured at:** `7a38a346` (the first read and the AIR first read ran a build of the same library
code from `4282a494`), AMD Ryzen Threadripper PRO 5995WX, Linux, rustc 1.99.1, release
build, one pinned core per run (`taskset -c 120`–`122`, outside the CCDs a publication job held).
These are development figures: the box ran a publication job and other agents' work throughout,
and two runs ran side by side. [Samples and reproduction](../../research/1978-projection/README.md).

## What was built

`transform::eliminate_affine_gated` bounds, for each affine generator `g` and each variable `x_v`
in it, the system's total term count after substituting `x_v` everywhere: a term with `x_v^e`
becomes at most `C(r + e − 1, e)` terms for `r` the other terms of `g` (the same bound as
`ScalarSubstitution::fill_bound`). It takes the smallest bound while it is at most
`max_growth` times the input's count, recomputes the bounds the step touched, and stops at the
first refusal. A one-term expression (a pinned value, or `x_v = c·x_u`) cannot grow anything and
skips the scan. `transform::solve_one_projected` pins the eliminated variables to zero at the same
dimension, solves with the caller's `SolveOptions`, lifts with `AffineElimination::reconstruct` and
verifies against the original generators. A negative is certified only when
`AffineElimination::defined_by(original)` holds; an elimination that consumed an added equation
returns `Unknown(Stop::BoundReached)`. Every point in every table was verified.

## The regressions

`docs/research/sat-and-algebra.md` §4's planted rows over GF(2), `n − k` random quadratics and `k`
affine forms, with field equations, under the default `SolveOptions` (direct lex F4). `s4` is that
section's own arm, eliminate on the raw system, project to `n − k` variables and then add field
equations; the other arms take the closed system and pin. Minimum of three, wall milliseconds, two
independent reads; ratios against `plain` from the same read.

Each cell is read 1 / read 2. `plain` is milliseconds, the rest are ratios to it; `s4` ran only in
the second read.

| row | plain (ms) | s4 | blind (pinned) | gated 1.0 | gated 1.25 | gated 2.0 |
|---|---:|---:|---:|---:|---:|---:|
| n=16 seed 1 | 36 / 42 | — / 3.78 | 1.15 / 1.08 | 1.03 / 0.98 | 1.02 / 0.98 | 1.14 / 1.08 |
| n=16 seed 2 | 35 / 42 | — / 6.86 | 1.06 / 0.96 | 1.04 / 0.95 | 1.03 / 0.94 | 1.04 / 0.95 |
| n=16 seed 3 | 234 / 241 | — / 0.70 | 0.16 / 0.15 | 1.02 / 0.98 | 1.01 / 1.03 | 0.16 / 0.15 |
| n=16 seed 4 | 36 / 37 | — / 0.79 | 0.96 / 0.88 | 1.04 / 0.97 | 1.03 / 0.97 | 0.96 / 0.89 |
| n=16 seed 5 | 218 / 221 | — / 0.87 | 1.15 / 1.13 | 1.00 / 0.97 | 1.00 / 0.99 | 1.14 / 1.15 |
| n=20 seed 1 | 46,422 / 48,418 | — / refused | 0.82 / 0.90 | 0.99 / 1.02 | 0.99 / 1.02 | 0.82 / 0.86 |
| n=20 seed 2 | 2,870 / 2,980 | — / 1.06 | 12.80 / 13.92 | 1.02 / 1.03 | 1.01 / 1.02 | 12.81 / 13.89 |
| n=20 seed 3 | 27,853 / 27,353 | — / 0.11 | 1.20 / 1.23 | 1.01 / 1.04 | 0.99 / 1.05 | 1.20 / 1.22 |
| n=20 seed 4 | 21,568 / 20,519 | — / 1.21 | 1.69 / 1.75 | 1.01 / 1.09 | 1.02 / 1.11 | 1.78 / 1.77 |
| n=20 seed 5 | 2,870 / 2,796 | — / 0.96 | 0.96 / 1.01 | 1.04 / 1.02 | 17.50 / 17.60 | 0.97 / 0.95 |

`gated 1.0` refused every substitution on all ten rows: each affine form has about half the
variables, so substituting into the squares bounds out at well over the input. It then solves the
same system as `plain`, and its only extra work is the gate, 0.1 ms at `n = 16` and 0.3 ms at
`n = 20`, at most 0.3% of the smallest row. Its wall ratio, 0.95–1.09, is the spread of two
identical solves on this loaded box: `gated 1.25`, which also took nothing on that row, read 1.11
on `n = 20` seed 4 in the same pass.

`s4` reproduces the section's result: 3.8x and 6.9x on `n = 16` seeds 1 and 2, and the refusal at
200 000 columns on `n = 20` seed 1. Pinning instead of projecting changes which rows lose — `blind`
keeps substituted field equations and loses 12.8–13.9x on `n = 20` seed 2 and 1.7x on seed 4 — but
not the conclusion that unbounded substitution is unsafe here. Both forms also win on some rows
(`n = 16` seed 3: 6.5x pinned, 1.4x projected), so the gate gives up gains the bound cannot see.

A factor above 1.0 is worse than either extreme. At 1.25, `n = 20` seed 5 took one of its five
substitutions and was 17.5x slower (2.87 s to 50.2 s); at 2.0 every substitution is taken and the
gate is `blind`. A partial elimination is not a midpoint between none and all.

## The AIR chains

The coupled Plonky3 Poseidon2 chain over BabyBear with its sixteen public values bound
(`examples/air_chain.rs`'s system), grevlex F4 then FGLM, minimum of three (first read: one run).

| chain | variables | terms | plain | gated 1.0 | of which transform | ratio | first read |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 314 | 130,243 | 1,932 | 1,095 | 859 | 0.567 | 0.439 |
| 2 | 612 | 260,455 | 10,408 | 4,274 | 3,245 | 0.411 | 0.348 |

Every factor eliminates all variables: the 32 bindings pin the inputs, and recomputing after each
step finds the next equation left affine, so the gate cascades through the trace as propagation
does (#1983). The solve that remains is 314 or 612 pins. The dispatch rule moved from
`Shipping(SparseCubic)` on the original to `Shipping(Linear)` on the pinned system; no row moved to
a worse engine. The transform is most of the cost and grows faster than the chain, about 4x for 2x
the rows, because every substitution rescans the touched generators' full-width monomials.
Propagation reaches the same point in 89 and 362 ms on a laptop (`1983-propagation.md`), so on this
family the gate is the slower of the two opt-in routes; it is the one that also applies when the
affine part does not determine everything.

## Controls

Nothing is affine in either, so the wrapper costs one scan for an affine generator and a term sum.

| control | probe | complete solve | share |
|---|---:|---:|---:|
| dense planted MQ, 6 variables, KoalaBear | 27 ns | 1.5 ms | 0.002% |
| `pt-poseidon2-rf2-rp2-s0@koalabear` CICO | 44 ns | 1,860 ms | 0.000003% |

## Against the acceptance

- No fixture slower than 1.05x of the untransformed solve: met at 1.0 by construction on these
  rows (nothing taken, at most 0.3% of gate overhead); the wall ratios, up to 1.09, are noise
  between identical solves, and a quiet-box read would tighten them. Not met at 1.25 or 2.0.
- At least 1.5x on one circuit family: 1.76x and 2.44x on the AIR chain (2.28x and 2.87x on the
  first read).
- Every point verified: yes, in every arm and repetition.
- Controls under 1%: 0.002% and below.

Not covered: the small importer fixtures and the halo2 rows #1977 named were not timed here, and no
deployed circuit was available (#1368). The default solve path is unchanged.
