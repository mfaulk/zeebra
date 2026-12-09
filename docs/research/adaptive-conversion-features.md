# Quotient-algebra features for adaptive order conversion (#1017, laptop stage)

**Verdict:** pending. Routing calibration awaits a bench-host read. The [noncyclic certificate](certified-noncyclic-projection.md) landed separately.

**Status:** Laptop stage. It gives the eligibility matrix, the qualified candidates, the comparison
protocol and a bounded experiment. Nothing here changes a default or a public API. The routing
rule is restated as a cost model, and its calibration is left for the bench host (§8).
**Measured at:** `3cc875a5` for every laptop timing and feature in §6–§7
(`examples/lex_pipeline.rs`, arms `probe`, `adaptive`, `wiedemann`, `classical`, `shape`) and
`650bb8b1` for the classical walk's operation counts. The two commits differ only in the fields
the example reports. The library code is the same, and the counts are deterministic. The bench-host
figures in §7 are quoted from #1039's records at `5cce19f0` (tag `measured/1039-wiedemann-lex`,
`research/1039-wiedemann-lex/records-*.jsonl.gz`), before #1233.
**Machine:** M4 Pro laptop (macOS, arm64), unpinned (no `taskset`), no RSS, one worker, n = 3 per
arm with the arms rotated within each repetition.
**Across profiles:** the laptop figures used release with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. The quoted bench-host figures used the repository's
fat-LTO, one-CGU, x86-64-v3 release profile on a Threadripper PRO 5995WX. The two are never divided
into one ratio. Each machine's routes are ranked against each other on that machine, and §7
compares only the rankings and the per-operation rates.
**Data:** [`research/1017-adaptive-conversion/`](../../research/1017-adaptive-conversion/).
`tables.md` there is regenerated from the records by `summarize.py`. `mac_probe.py` is the driver.

## 1. Question and short answer

After a zero-dimensional grevlex basis exists, which features decide the cheapest correct
conversion? And does the shipped `Adaptive` rule (D < 128 → classical; last operator's cost
`c` > D²/4 → classical; otherwise up to three certified scalar-Wiedemann projections) leave
measurable regret now that #1233 builds only the last operator on the Wiedemann route?

- **Regret exists, and it is located by mechanism, not by machine.** It comes from two of the
  rule's three branches.
  - **The failed projections (`NonCyclicProjection`).** They are 69% of the conversion on
    `cyclic-7` on the laptop, and the regret there is 3.47 on the conversion and 1.67 on the
    task. #1039 measured 1.36 on the bench host. The cause is machine-independent: three full
    `2D`-term sequences are spent on an operator whose Krylov space from 1 has dimension 203 of
    924. One projection plus a closure test certifies that, so the two retries can be skipped
    (§5.3). That cuts the products to 0.37–0.42 of today's.
  - **The density cut (`DenseOperator`, D²/4).** It is wrong in opposite directions on the two
    machines. On the laptop it sends `pquad-9/10/11-1` to Wiedemann, at regret 1.18, 1.39 and
    1.31 on the conversion. On the bench host the #1039 stage times predict that it sends
    `katsura-11` to classical, at about 1.7–2.6 on the conversion, where the Wiedemann route now
    wins. No fixed cut on `c / D²` is regret-free on both machines: the laptop needs a cut below
    0.226, and the bench host needs one above 0.301.
- **The two walks' costs can be predicted from operation counts. The operator stage cannot.** On
  every dense row the classical walk performs `R = (0.505–0.527) · D²` row operations of length D,
  and a successful Wiedemann attempt performs `3Dc` operator products. Both kernels run at
  0.99–1.22 ns per counted operation on the laptop's dense rows, and at 1.00 and 1.13 on the bench host
  (`katsura-11`). What separates the machines is the cost of constructing the `N − 1` other
  operators, which only the classical path pays after #1233. On `katsura-11` that stage is 267 ms
  on the laptop and 1,273–2,260 ms on the bench host.
- **The D < 128 branch costs nothing that matters.** Its conversion regret is 1.5–1.7 on
  `katsura-6/7`, at most 0.5 ms in absolute terms.
- **The Krylov shape route is never the cheapest.** It runs 1.20–1.45 times the best of
  Wiedemann and classical on the dense rows, and 8–36 times it on the chains. It stays as a
  diagnostic and is not a selection candidate.

## 2. Conversion contracts

These refine `adaptive-selection-contracts.md` §2 (T-GB-conv, T-PT1, T-PTALL, T-ALG, T-RAD) at the
conversion stage, after a reduced grevlex basis of a zero-dimensional ideal exists.

| Contract | Output | Multiplicity | Who may ask for it |
|---|---|---|---|
| **C-LEX** | The reduced lex basis of the *same* ideal | preserved (D counts it) | T-GB-conv; T-PT1 and T-PTALL through `solve_from_lex_basis` |
| **C-SHAPE** | C-LEX when the ideal is in shape position for `x_{N-1}` | preserved; a nonradical ideal can be in shape position (`fglm/shape.rs`, `<x − 1, (y − 1)²>`) | A special case of C-LEX, so it can be returned wherever C-LEX is asked for, and only when the shape is certified |
| **C-RAD** | A lex basis or univariate representation of `√I` | dropped | T-PT1, T-PTALL, T-RAD, and T-ALG over distinct points. **Never** T-GB-conv |
| **C-PTS** | The distinct points, in any coordinates the caller can map back | dropped | T-PT1 and T-PTALL only |

D counts points over the algebraic closure, with multiplicity, so it predicts *scale* and not the
method. A known certificate of zero-dimensionality (a pure power of every variable among the leading
monomials) bounds the staircase. The absence of one in a partial computation proves nothing. A
branch that computes a radical, or works in changed coordinates, applies only to C-RAD or C-PTS.

## 3. Features after a graded basis, and their cost

| Feature | Source | Cost on the panel | Predicts |
|---|---|---|---|
| D | `QuotientBasis` | free (0.3–66 ms quotient-basis stage, paid by every route) | Scale. Budget refusals. The `SmallQuotient` branch |
| Staircase stability, module rank, last-variable leaders | `fglm::module_census` (#1191) on the leading monomials | free | Whether the last operator is read off with no normal form (#1233). All dense rows here are stable, the chains are not |
| Border size of the other operators (normal forms the classical path needs) | Border classification from the staircase | free, counted before reduction | The cost of the classical path's extra operators. It is the machine-specific term (§7) |
| `c` = last operator's stored cells + unit columns | Built on the Wiedemann path anyway | 0.1–44 ms (read off on stable rows) | The cost of one product, so Wiedemann's walk is `3Dc` |
| `c / D²` | from the above | free | The shipped `DenseOperator` cut (0.25). The dense rows run 0.226–0.313, the chains and `cyclic-7` under 0.03 |
| `R / D²`, the classical walk's row operations | **only after the walk**, but stable at 0.505–0.527 on every dense row and 0.04–0.08 on the chains and Cyclic | none, if modelled as D²/2 (dense) | The classical walk, `R·D` |
| Krylov degree `m` of one projection, and closure `p(T)·1 = 0` | Probe arm (new here), the same seed as the route's first attempt | one attempt: `2D + m` products, 12–5,228 ms | Cyclicity. Closed with `m < D` **certifies** that no projection can succeed |

No feature computed before projecting predicts cyclicity. `wdns-4-6` and `wd-4-6` have
operators of the same density, and only the sequence separates them. The best available move is
to make the first projection decisive (§5.3), not to predict it.

## 4. Candidates and eligibility

| Candidate | C-LEX | C-SHAPE | C-RAD | C-PTS | Acceptance | Status |
|---|---|---|---|---|---|---|
| Classical FGLM (`ConversionStrategy::Classical`) | yes | yes | — | via C-LEX | deterministic | **qualified** |
| Certified scalar Wiedemann on `x_{N-1}` (`Wiedemann`) | only when `x_{N-1}` separates, otherwise a classical fallback | yes, nonradical included | — | via C-LEX | exactly certified randomized: the shape relations are evaluated on the operators | **qualified** |
| `Adaptive` (the default) | yes | yes | — | via C-LEX | as its route | **qualified**. The rule is the question here |
| Krylov shape route (`shape_lex_basis`) | only in shape position, otherwise `NotSeparating` | yes | — | via C-LEX | deterministic | qualified but **dominated** (§6.2). Not a selection candidate |
| Direct lex F4 | yes | yes | — | via C-LEX | deterministic | qualified. It is chosen **before** the graded basis exists, so it is #1188's planner question (PR #1261), not this issue's |
| Wiedemann on a generic linear form `t = Σ aᵢxᵢ` | **no** (changed coordinates) | — | with a radical step | yes, if `t` separates the points | would be certified like the shape route | **not qualified**. It needs every operator, which loses #1233's read-off. It is the only scalar route that could help a derogatory `x_{N-1}` (`cyclic-7`) |
| Faugère–Mou radical/LEX branch for shape position (JSC 80, 2017, [arXiv:1304.1238](https://arxiv.org/abs/1304.1238)) | no | — | yes | yes | not designed here | **not qualified**. Only the abstract is relied on here. The full text's applicability conditions must be read before this is qualified |
| BMS-based sparse FGLM for non-shape ideals (same paper) | yes | — | — | via C-LEX | probabilistic, needs a certificate | **not qualified**, no implementation |
| Block Krylov | — | — | — | — | — | rejected (#731, Amdahl bound 1.22×; reopened only for dense shape rows, #1039 §6) |
| Polynomial-matrix change of order | — | — | — | — | — | no-go (#1191, `polymatrix-change-of-order.md`) |

The architecture Faugère–Mou describe is the one Zeebra already has: test shape position through
a scalar sequence, take the specialized route when the test passes, and keep the classical method
available. What Zeebra lacks is their branches for inputs *outside* shape position. The panel does
not justify building them (§9).

## 5. Cost-inclusive comparison protocol

A route is charged with everything the complete task pays, from the reduced grevlex basis to a
certified C-LEX basis. The fields are already in `lex_pipeline`'s report, and the
`selection-outcome-v1` keys are in `benchmark-schema.md` §8.2.

1. **Features.** D and the staircase are paid by every route. `c` is paid only by a route that
   builds the last operator. A cyclicity probe is charged in full, as `krylov_ns` here, unless the
   route reuses its sequence.
2. **Multiplication data.** The classical path pays all `N` operators. The Wiedemann path pays the
   last one (`operators_built = 1`). A fallback pays the completion, with the border normal forms
   already computed reused (`QuotientAlgebra::complete_controlled`).
3. **Validation.** The Wiedemann certificate costs `D` forward products and is charged inside the
   route (`certificate_ns`). A random sequence can miss the full minimal polynomial, and that is
   exactly what the certificate and the fallback cover.
4. **Discarded work and fallback.** Every failed projection (`2D − 1` products, a
   Berlekamp–Massey and a numerator gcd) is discarded work, and the classical walk after it is the
   fallback. Both are reported separately (`costs_ns.discarded`, `costs_ns.fallback`).
5. **Regret** is `adaptive` ÷ the faster of the `classical` and `wiedemann` arms on the same
   machine and in the same session. It is reported for the conversion and for the whole task.
   `shape` is reported alongside it but is not a selection candidate.
6. **Operation counts beside every time.** These are `3Dc` for a Wiedemann success,
   `3(2D − 1)` products for three failed projections, `R·D` for the classical walk, and the
   normal-form count for operator construction. The counts are machine-independent. The rate per
   operation is the machine's. A routing threshold is a ratio of rates, so it must be calibrated
   on the machine it ships for. The laptop can falsify a rule, but it cannot set one.

### 5.1 The decision as a cost model

With `ρ_W` and `ρ_C` the two walks' cost per counted operation and `K_other` the construction cost
of the `N − 1` other operators, Wiedemann is the cheaper route in shape position exactly when

```
3·D·c·ρ_W  <  R·D·ρ_C + K_other,         R ≈ D²/2 on dense rows,
```

which is `c / D² < (ρ_C / ρ_W) / 6 + K_other / (3 D³ ρ_W)`. Below are the values on the two
machines. The first term is about 0.17 on both, because `ρ_C ≈ ρ_W` on both. The shipped 0.25
therefore credits the classical route's extra operators with a fixed 0.08. On the laptop that credit
is too large, and on the bench host it is too small (§7).

### 5.2 What the D < 128 branch protects

`katsura-6/7` show conversion regret 1.5–1.7, but the absolute difference is under 0.5 ms and at
the laptop's timing floor. The branch is a fixed-overhead guard and is kept.

### 5.3 Certified early verdict for a derogatory last operator

Write `p_u` for the minimal recurrence of `u·T^k·1`. It divides the minimal polynomial `μ₁` of 1
under `T`. If `p_u(T)·1 = 0`, then `μ₁ = p_u`. So when `m = deg p_u < D`, the cyclic subspace
`K[T]·1` has dimension `m < D`, `x_{N-1}` does not generate the algebra, and *no* projection can
return a full-degree recurrence. The verdict is deterministic, it costs `m` forward products, and
the two retries become unnecessary. If the closure fails, the projection was unlucky and a retry
is justified. With Berlekamp–Massey stopped early (linear complexity stable for a window, then
the closure test) the first attempt shrinks to about `2m + window + m` products. The early stop
is only a trigger, and the closure test certifies it.

## 6. Bounded experiment

**Panel.** These are the zero-dimensional ladders that run on the laptop: `katsura-6…12`,
`cyclic-6/7`, `pquad-9/10/11-1`, and the chain family `wd-4-6`, `wd-4-8`, `wdsq-4-6`, `wdcu-3-8`,
`wdns-4-6` and `wdnr-4-6`. D runs from 32 to 4,096, the shipping cap. All rows use p = 65537 and a
lifted budget. The available D range spans all three branches of the rule on both sides. That is
enough for this stage, but not for a calibration, which needs pinned runs.

**Correctness.** Every completed arm on a row returned the same `m33-basis-v1` lex digest. The
example's tests (13) cover the new probe fields against `wdns-3-6` (m = 216 of 432, closed) and
`wd-3-6` (m = D).

### 6.1 Features (probe arm, deterministic)

| Row | N | D | stable | c | c / D² | Krylov degree m | closed | probe ms |
|---|---:|---:|---|---:|---:|---:|---|---:|
| `katsura-9` | 9 | 256 | yes | 20,544 | 0.313 | 256 | yes | 11.8 |
| `katsura-11` | 11 | 1,024 | yes | 315,649 | 0.301 | 1,024 | yes | 667.6 |
| `katsura-12` | 12 | 2,048 | yes | 1,245,739 | 0.297 | 2,048 | yes | 5,228.4 |
| `pquad-9-1` | 9 | 512 | yes | 64,898 | 0.248 | 512 | yes | 78.7 |
| `pquad-10-1` | 10 | 1,024 | yes | 258,820 | 0.247 | 1,024 | yes | 913.4 |
| `pquad-11-1` | 11 | 2,048 | yes | 947,762 | 0.226 | 2,048 | yes | 3,838.0 |
| `cyclic-6` | 6 | 156 | no | 799 | 0.033 | **48** | yes | 0.4 |
| `cyclic-7` | 7 | 924 | yes | 18,216 | 0.021 | **203** | yes | 11.8 |
| `wd-4-8` | 4 | 4,096 | no | 4,608 | 0.0003 | 4,096 | yes | 92.2 |
| `wdns-4-6` | 5 | 2,592 | no | 3,024 | 0.0005 | **1,296** | yes | 45.5 |

The full table is in `tables.md`. On every non-shape row the first projection's recurrence closed,
so §5.3 would have certified the fallback after one attempt.

### 6.2 Conversion and task regret (laptop, medians, ms)

| Row | `adaptive` route | adaptive | wiedemann | classical | shape | conversion regret | task regret |
|---|---|---:|---:|---:|---:|---:|---:|
| `katsura-9` | classical (`DenseOperator`) | 19.8 | 20.8 | 18.7 | 22.7 | 1.06 | 1.05 |
| `katsura-10` | classical (`DenseOperator`) | 120.0 | 147.1 | 121.3 | 145.3 | 0.99 | 0.99 |
| `katsura-11` | classical (`DenseOperator`) | 881.2 | 1,101.8 | 872.3 | 1,076.6 | 1.01 | 1.01 |
| `katsura-12` | classical (`DenseOperator`) | 6,922.2 | 8,551.0 | 6,931.6 | 8,560.6 | 1.00 | 1.00 |
| `cyclic-6` | 3 projections → classical | 3.5 | 3.5 | 2.2 | unsupported | 1.61 | 1.18 |
| `cyclic-7` | 3 projections → classical | 200.3 | 194.4 | 57.7 | unsupported | **3.47** | **1.67** |
| `pquad-9-1` | Wiedemann | 122.8 | 123.2 | 104.4 | 134.8 | 1.18 | 1.07 |
| `pquad-10-1` | Wiedemann | 899.5 | 907.4 | 646.5 | 788.5 | **1.39** | **1.21** |
| `pquad-11-1` | Wiedemann | 6,405.7 | 6,403.7 | 4,896.5 | 7,115.7 | **1.31** | 1.18 |
| `wd-4-6` | Wiedemann | 13.9 | 14.5 | 117.2 | 115.2 | 0.96 | 0.96 |
| `wd-4-8` | Wiedemann | 73.3 | 71.6 | 2,666.9 | 2,595.4 | 1.02 | 1.02 |
| `wdsq-4-6` | Wiedemann | 49.0 | 48.7 | 1,139.0 | 1,100.4 | 1.01 | 1.01 |
| `wdcu-3-8` | Wiedemann | 18.5 | 18.5 | 251.7 | 247.9 | 1.00 | 1.00 |
| `wdns-4-6` | 3 projections → classical | 537.4 | 530.5 | 472.8 | unsupported | 1.14 | 1.14 |
| `wdnr-4-6` | 3 projections → classical | 523.5 | 520.2 | 457.2 | unsupported | 1.15 | 1.15 |

### 6.3 Operation counts and rates

| Row | D | `3Dc` (W walk) | R | R / D² | `R·D` (C walk) | W ÷ C walk ops | W ns/op | C ns/op | C operators ms (N built) | W operator ms (1 built) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `katsura-9` | 256 | 1.58e7 | 34,569 | 0.527 | 8.85e6 | 1.78 | 1.14 | 1.22 | 6.3 | 0.8 |
| `katsura-11` | 1,024 | 9.70e8 | 533,821 | 0.509 | 5.47e8 | 1.77 | 1.10 | 1.06 | 266.6 | 11.6 |
| `katsura-12` | 2,048 | 7.65e9 | 2,118,392 | 0.505 | 4.34e9 | 1.76 | 1.10 | 1.08 | 2,115.3 | 43.5 |
| `pquad-9-1` | 512 | 9.97e7 | 135,269 | 0.516 | 6.93e7 | 1.44 | 1.15 | 1.12 | 21.2 | 2.6 |
| `pquad-10-1` | 1,024 | 7.95e8 | 533,816 | 0.509 | 5.47e8 | 1.45 | 1.11 | 0.99 | 89.6 | 8.8 |
| `pquad-11-1` | 2,048 | 5.82e9 | 2,118,382 | 0.505 | 4.34e9 | 1.34 | 1.08 | 1.00 | 504.6 | 33.7 |
| `wd-4-8` | 4,096 | 5.66e7 | 1,047,044 | 0.062 | 4.29e9 | 0.01 | 0.68 | 0.62 | 1.0 | 0.7 |
| `wdsq-4-6` | 2,592 | 2.69e7 | 704,494 | 0.105 | 1.83e9 | 0.01 | 0.82 | 0.62 | 0.8 | 0.4 |

On every dense row the Wiedemann walk does 1.34–1.78 times the classical walk's operations, at
the same rate. It wins only if the classical path's other operators cost more than that
difference. On the laptop they never do. `pquad-10-1` is the case the rule misroutes: the
difference is 0.45 × 5.47e8 ops, about 270 ms, and the other nine operators cost 81 ms.

### 6.4 Failed projections

| Row | D | m | discarded ms | share of `adaptive` | products today, 3(2D − 1) | with §5.3, 2D − 1 + m | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| `cyclic-6` | 156 | 48 | 1.2 | 36% | 933 | 359 | 0.38 |
| `cyclic-7` | 924 | 203 | 137.3 | 69% | 5,541 | 2,050 | 0.37 |
| `wdns-4-6` | 2,592 | 1,296 | 58.6 | 11% | 15,549 | 6,479 | 0.42 |
| `wdnr-4-6` | 2,592 | 1,296 | 58.0 | 11% | 15,549 | 6,479 | 0.42 |

At the same rate, §5.3 alone would bring `cyclic-7`'s laptop conversion from 200 ms to about
57.7 + 0.37 × 137 ≈ 109 ms (regret 1.9). With an early Berlekamp–Massey stop (about 3m + 64 ≈ 673
products, 0.12 of today's) it would be about 74 ms (regret 1.3). These are predictions from the
counts, not measurements.

## 7. Does the rule leave regret after #1233?

**On the laptop (measured):** yes, in two branches.

- **`DenseOperator`.** It is right on Katsura (0.99–1.06) and wrong on the planted quadratics,
  1.18–1.39 on the conversion and 1.07–1.21 on the task. All three `pquad` rows sit just under the
  0.25 cut (0.226–0.248), and on this machine the break-even, with the other operators credited,
  is `(R·D·ρ_C + K_other) / (3D³ρ_W)` ≈ (541 + 81) / 3,573 ≈ 0.17 on `pquad-10-1`, and 0.23 on
  `katsura-11`.
- **`NonCyclicProjection`.** It is wrong on Cyclic, 1.61 and 3.47 on the conversion and 1.18 and
  1.67 on the task, and marginal on the D = 2,592 controls (1.14–1.15).

**On the bench host (predicted from #1039's stage medians at `5cce19f0`; not measured):** also
yes, but on the other dense family.

- `katsura-11`: the Wiedemann scalar stages were 986 ms (sequence 739, reconstruction 13,
  certificate 235), so `ρ_W` ≈ 1.00 ns/op. The classical walk was 617–623 ms, so `ρ_C` ≈ 1.13.
  These rates are the laptop's, within 10%. Operator construction, however, was 1,273–2,260 ms
  for all eleven operators, against 267 ms on the laptop. #1233 cut the laptop's Wiedemann
  operator stage 19×. Applying the same factor gives a Wiedemann conversion of about 1.1 s against
  1.9–2.9 s for the classical route `Adaptive` takes: a **conversion regret of about 1.7–2.6, and a
  task regret of about 1.5–2.2**. #1233's own prediction (1,554 ms for the Wiedemann task) agrees.
- `pquad-10-1`: Wiedemann about 0.87 s against classical 1.25 s, so the rule is right there.
- `cyclic-7`: 1.36 on the task, measured, and #1233 does not change it.

So the regret is real on both machines and exceeds #1039's 1.2× bar on two families on each. On
the laptop those are Cyclic and the planted quadratics. On the bench host they are predicted to
be Cyclic and Katsura. The `NonCyclicProjection` regret can be removed everywhere by §5.3, and
that fix does not depend on the machine. The `DenseOperator` regret cannot be removed by moving
the cut: the laptop needs it below 0.226 and the bench host above 0.301. It has to be replaced by
§5.1's model with a calibrated `K_other` (per normal form, or per other-operator entry), and that
calibration belongs on the bench host.

**Why the operator stage differs 5–8× between the machines is not explained here.** Between `5cce19f0`
and `3cc875a5`, the only commit in `src/grobner/fglm/` that touches operator construction is #1233,
and #1233 leaves the classical path's construction unchanged. Commits outside that directory were
not checked for an effect on normal forms. #1210's 31-bit linear-algebra lane, for example, applies
at p = 65537. Confirming that figure on the current tree is the
first bench-host step, because the `katsura` prediction rests on it.

## 8. Left for the bench host

All of this is #1233's open work item 4 ("re-derive the `DenseOperator` rule"), restated here as a
calibration of §5.1:

1. Pinned fat-LTO runs of `lex_pipeline --arm adaptive|wiedemann|classical` on `katsura-10/11/12`,
   `pquad-9/10/11-1` and `cyclic-7` at the current `main`, with `span_row_operations`,
   `normal_form_calls` and the stage times. This confirms the operator-stage figure (§7) and the
   predicted `katsura` regret.
2. Fit `ρ_W`, `ρ_C` and `K_other` per normal form (or per other-operator entry) on that machine,
   and check that §5.1 ranks every row correctly on both machines with each machine's own
   constants.
3. The chain rows (`wd-4-10`, `wdsq-4-10`, `wd-6-6`) as the no-regression control, because there
   `c / D²` is under 0.001 and every model agrees.

## 9. Disposition and follow-ups

- **No default changes here.** The example gained two report groups: the probe arm's
  `krylov_degree`, `krylov_closed` and `krylov_ns`, and the walk counts `candidates_considered` and
  `span_row_operations`.
- **Follow-up (implementation-sized, machine-independent):** the §5.3 certified early verdict for
  `NonCyclicProjection` in `fglm/wiedemann.rs`, with the optional early Berlekamp–Massey stop. It
  must poll `FglmControl` at the same safe points as the sequence. Filed as #1264. The certified
  verdict is implemented, and products fall to 0.37–0.42 on the derogatory rows
  ([`certified-noncyclic-projection.md`](certified-noncyclic-projection.md)). The early stop is
  not implemented (#1274).
- **Follow-up (bench host):** §8, posted on #1233 rather than filed again.
- **Not pursued:** the generic-linear-form and Faugère–Mou radical branches (§4). Among the ladders, the
  derogatory rows whose points a linear form could separate are `cyclic-*` and the radical `wdns`
  control. C-LEX, which every current caller asks for, can use neither branch.

## 10. Limits

- Laptop, unpinned, n = 3. The rankings in §6.2 are this machine's, and the bench-host column of
  §7 is a prediction from earlier medians, not a measurement.
- D ≤ 4,096 on the laptop panel. The large chain rows of #1039 (D up to 10⁵) are covered by
  #1039's bench-host table, where the rule already picks Wiedemann with regret 1.00–1.02.
- Every dense row is stable, so the last operator was read off entirely. A non-stable dense row,
  where the Wiedemann path would pay `t` normal forms for its operator, is not in the panel.
- `R ≈ D²/2` holds on Katsura and the planted quadratics, which are both generic dense rows. A
  structured dense family could differ. `R` itself is only known after the walk.
