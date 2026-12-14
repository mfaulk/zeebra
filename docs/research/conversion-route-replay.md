# Conversion routing by stage rates (#1968)

**Verdict:** rejected. The rate model exceeds 1.10× on 11 of 22 held-out comparisons, reaching 2.177× on Katsura-11 at eight workers. The current rule misses six, all on noncyclic projections.
**Measured at:** `32d3e0fe3175b1c2c64ac631df485a42678fb30e` on an unpinned Apple M4 Pro, macOS arm64, rustc 1.95.0, release with LTO off and 16 codegen units. V rates come from `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba`, release on the pinned Threadripper PRO 5995WX in development mode. [Records and reproduction](../../research/1968-routes/README.md).

## What the solver can know before choosing

Let D be the quotient dimension, N the variable count and C the last operator's stored
cells plus standard columns. These are available before the solver builds the other
operators. Use separate nanosecond rates for five stages. Choose W when

```text
sequence × (2D−1)C + certificate × DC + reconstruction × ND²
  < dependence × D³/2 + construction × (N−1)CD/4
```

The walk still uses the [operation count](m42-w-dense-operator-rule.md) estimates
of half D² row operations of length D and a quarter of C per other operator. The last
operator is common. This is an offline candidate. The default stays unchanged.

### What V measures

The [pinned V archive](m43-v-adoption.md) supplies the following median rates on
Katsura-13 at D = 4,096 (three runs per entry). Sequence is ns per stored cell per
product on Z0, using the single built operator and 2D−1 products. The archive counts
unit columns over all variables, so this omits the last operator's unit columns.
Dependence is ns per observed row operation on the forced walk with the indicated team.

| Worker budget | Sequence | Serial walk | Team 8 | Team 16 | Team 32 |
|---:|---:|---:|---:|---:|---:|
| 8 | 0.2462 | 12480 | 3157 | — | — |
| 16 | 0.1725 | — | 3146 | 2274 | — |
| 32 | 0.1831 | — | — | 3182 | 2789 |

At one worker V gives 1.4338 ns per cell on Katsura-11 and 1.4438 on
Katsura-12. At eight the same rows give 0.6264 and 0.3201. Worker budget alone
hides the product team's 50,000-cell threshold. V lacks a complete set of paired
routes by family. The script prints the available rates by dimension, budget, arm,
route and sample count. It excludes flagged or incomplete attempts and the duplicate
flip arm. Keep those pinned wide-field observations separate from the local field.

## Laptop replay

Three fresh processes per arm and budget, rotating arm order, over GF(65537).
Use the lifted pipeline limits, cap F4, border construction and Wiedemann products
at the named worker count, and keep serial dependence. Compare conversion only,
excluding F4 and hashing. Check the input and sorted full lex basis hashes across
all arms, repetitions and budgets, and against the historical classical record for
`pquad-10-1`. This checks agreement without independently certifying the bases.

For each budget hold out one entire group at a time (Katsura and pquad together,
chains including powers, or cyclic). For each training input divide each median
stage time by its work estimate above, then take the median rate across inputs.
Use all forced walks for dependence. Only successful W inputs supply scalar rates
and extra construction time (classical minus W operator time, floored at zero).
Only D, N, C and the budget enter prediction on the held-out input.

W means attempting Wiedemann, including fallback. C means going straight to the walk.
Times are median conversion ms. A is measured adaptive time divided by the faster
forced median, so jitter can take it below one. Replay divides the chosen forced
median by that same minimum and excludes decision overhead.

| Input | Cap | D | Product team | W ms | C ms | Adaptive ms | A | Replay |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-9 | 1 | 256 | 1 | 20.433 | 32.780 | 20.418 | W 0.999 | C 1.604 |
| katsura-9 | 8 | 256 | 1 | 20.641 | 16.727 | 18.001 | C 1.076 | C 1.000 |
| katsura-10 | 1 | 512 | 1 | 142.590 | 225.272 | 142.511 | W 0.999 | C 1.580 |
| katsura-10 | 8 | 512 | 1 | 142.156 | 108.360 | 110.268 | C 1.018 | C 1.000 |
| katsura-11 | 1 | 1024 | 1 | 1083.189 | 2094.020 | 1083.409 | W 1.000 | C 1.933 |
| katsura-11 | 8 | 1024 | 6 | 388.387 | 845.426 | 390.126 | W 1.004 | C 2.177 |
| pquad-9-1 | 1 | 512 | 1 | 115.189 | 119.484 | 114.342 | W 0.993 | C 1.037 |
| pquad-9-1 | 8 | 512 | 1 | 114.383 | 84.187 | 87.008 | C 1.034 | C 1.000 |
| pquad-10-1 | 1 | 1024 | 1 | 874.247 | 847.466 | 872.132 | W 1.029 | C 1.000 |
| pquad-10-1 | 8 | 1024 | 5 | 331.659 | 604.777 | 332.004 | W 1.001 | C 1.823 |
| wd-3-8 | 1 | 512 | 1 | 2.489 | 6.419 | 2.450 | W 0.984 | W 1.000 |
| wd-3-8 | 8 | 512 | 1 | 2.471 | 6.350 | 2.446 | W 0.990 | W 1.000 |
| wd-3-10 | 1 | 1000 | 1 | 7.154 | 32.194 | 7.100 | W 0.992 | W 1.000 |
| wd-3-10 | 8 | 1000 | 1 | 7.151 | 32.480 | 7.120 | W 0.996 | W 1.000 |
| wdns-3-8 | 1 | 1024 | 1 | 28.508 | 25.289 | 28.583 | W 1.130 | W 1.127 |
| wdns-3-8 | 8 | 1024 | 1 | 28.176 | 24.874 | 28.478 | W 1.145 | W 1.133 |
| wdnr-3-8 | 1 | 1024 | 1 | 28.299 | 25.155 | 28.274 | W 1.124 | W 1.125 |
| wdnr-3-8 | 8 | 1024 | 1 | 28.404 | 25.182 | 28.557 | W 1.134 | W 1.128 |
| powers | 1 | 512 | 1 | 0.920 | 0.874 | 0.924 | W 1.058 | W 1.053 |
| powers | 8 | 512 | 1 | 0.896 | 0.844 | 0.902 | W 1.068 | W 1.061 |
| cyclic-7 | 1 | 924 | 1 | 66.844 | 52.693 | 66.016 | W 1.253 | W 1.269 |
| cyclic-7 | 8 | 924 | 1 | 56.430 | 44.563 | 57.318 | W 1.286 | W 1.266 |

The summary prints input, cap, D, C (last cost), product team, closed degree,
terms at closure, attempts and the timing and choice columns above. A zero degree
and term count means no short closure was recorded. All 198 runs agreed per input.

On `pquad-10-1`, OperationCount picks W at both budgets and stays within 1.03×
here. The [old 1.12×](wiedemann-pipeline-vs-grobx.md) covered a different host
and the whole solve. This read cannot attribute the difference to a rule change.
At eight workers the last operator supports five product workers. Holding out dense
inputs leaves only serial product teams to calibrate W, and the sparse walks can
skip many row operations. The model then chooses C across the dense group.
A follow-up should require calibration coverage for the actual team and model
sparse walk work separately before attempting a default change.

## When is a short recurrence certified?

The private probe records the first successful check of p(T)·1 = 0 in the current
schedule, counting sequence terms before the additional degree-many verification
products. Each forced W run on these inputs made one attempt and fell back.
Both budgets and all repetitions agree.

| Input | D | Degree | Terms / 2D | Fraction |
|---|---:|---:|---:|---:|
| wdns-3-8 | 1024 | 512 | 2048 / 2048 | 100% |
| wdnr-3-8 | 1024 | 512 | 2048 / 2048 | 100% |
| cyclic-7 | 924 | 203 | 512 / 1848 | 27.7% |
| powers | 512 | 8 | 64 / 1024 | 6.25% |

Checkpoints double from 64 up to the work budget. A degree L prefix needs at
least 2L + 16 terms before verification. For the two independent y factors
(y²−1 or y²), even an unlimited doubling schedule first reaches 1040 terms at
the full sequence. The actual budget stops at 256 terms. An earlier check cannot
certify those examples under the current stability test at a small fraction of 2D.

The staircase alone cannot decide cyclicity. Compare the powers ideal
(x₀⁸, x₁⁸, x₂⁸) with `wd-3-8` (x₀⁸−x₁, x₁⁸−x₂, x₂⁸−x₀−1).
Their pairwise coprime graded leading monomials give the same 8×8×8 staircase.
In the first algebra the last variable generates just eight independent powers.
In the second, x₀ = x₂⁸−1 and x₁ = x₀⁸, so x₂ generates the entire algebra.

The bench-host stage remains open for matched pinned forced routes, including
Poseidon2 and Feistel, through 32 workers and D ≥ 4096. Any successor needs the
full family holdout and lex agreement, adding #1967 and #1964 when available.
