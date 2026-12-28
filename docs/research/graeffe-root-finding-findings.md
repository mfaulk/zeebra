# Graeffe root finding: the published algorithm, its cost in transforms, and the implementation's departures

**Verdict:** reference. Records the Graeffe derivation, access-cost measurements and root-finding evidence.

**Measured at:** publication bound `2b8aa354`…`43ff9fa4` — the commits that published these figures,
recovered from git rather than recorded at the time ([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)).

**This note is what stayed of `graeffe-root-finding.md` when it moved out (#2534).** The complete
original — the papers and how they were obtained, the problem instance, the memory-access model,
the go/no-go and the attack scoping — lives in the repository that owns the models; zeebra's
history preserves it at the commit the removal PR names. What the code cites is kept here, under
the same section numbers: the algorithm, the implementation's departures from it, and the
measurements the doc comments pin.

## 3. The algorithm, as pseudocode

The transform is not the algorithm: it is two half-degree squarings, and the root finder built on
it is where all the content is.

### 3.1 Definition and the two lemmas the algorithm rests on

[PC] Definition 2: for `ℓ` coprime to `p`, `GT_ℓ(f)` is the unique `g` with

```
g(x^ℓ) = f(x) · f(x·ω_ℓ) · … · f(x·ω_ℓ^(ℓ−1)),       ω_ℓ a primitive ℓ-th root of unity
```

- **[PC] Lemma 1** — `GT_ℓ(f) ∈ F_p[x]` and `deg GT_ℓ(f) = deg f`.
- **[PC] Lemma 2** — `GT_{ℓ_0}(GT_{ℓ_1}(f)) = GT_{ℓ_0 ℓ_1}(f)`: a transform of smooth order
  factors into cheap prime-order steps.
- With `ℓ | p − 1`: if `µ ∈ F_p` is a root of `f` then `µ^ℓ` is a root of `GT_ℓ(f)`; **conversely**,
  if `ν` is a root of `GT_ℓ(f)` and has its `ℓ`-th roots in `F_p`, then at least one of them is a
  root of `f`. The converse is the direction the un-squaring step relies on.

### 3.2 The order-2 transform, and its cost in NTTs

Writing `f(x) = f_0(x²) + x·f_1(x²)`:

```
f(x)·f(−x) = f_0(x²)² − x²·f_1(x²)²    ⇒    GT_2(f)(x) = f_0(x)² − x·f_1(x)²
```

computable with **three NTTs of size `≥ d+1`, not `≥ 2d+1`** — a factor of two in transform size
against an ordinary product. For `ℓ ≥ 3` there is a recursive product tree on
`P_h(x) = f(x)f(xω_ℓ)…f(xω_ℓ^{h−1})`; an `r^k`-fold product costs `O(r^k d log(r^k d))` against
`O(k·r·d·log(rd))` for `k` iterated order-`r` steps.

### 3.3 Algorithm A — the general root finder

```
ALGORITHM A  (root finding by Graeffe transform)
input   f ∈ F_p[x] of degree d; the factorization p − 1 = q_1 q_2 … q_k
output  a root of f in F_p, if one exists

 1  β ← p − 1 ;  g_0 ← f
 2  for i ← 1 to k:
 3      β ← β / q_i
 4      g_i ← GT_{q_i}(g_{i−1})  mod (x^β − 1)
 5  if g_k has no roots in F_p: return ⊥
 6  µ_k ← a root of g_k
 7  for i ← k down to 1:
 8      µ_{i−1} ← a common root of g_{i−1} and (x^{q_i} − µ_i)
 9  return µ_0
```

- **The reduction in line 4 is what keeps it cheap**: every root that descends from an `F_p`-root
  of `f` lies in the subgroup of order `β`, so reducing modulo `x^β − 1` loses no wanted root and
  caps the degree at `β − 1`.
- **The un-squaring in line 8 resolves the root ambiguity by a gcd, not by a choice.** `µ_i` has
  `q_i` distinct `q_i`-th roots; the one that is a root of `g_{i−1}` is picked out by the common
  root of `g_{i−1}` and `x^{q_i} − µ_i`. There is no ambiguity to resolve by guessing and no sign
  convention to track through the descent.
- **Termination** is by exhaustion of the factor list: `k` forward steps, `k` backward steps. The
  `⊥` branch is the only failure mode, and it is exact rather than heuristic.
- **Multiplicity** is not handled and does not need to be for one root.

### 3.4 Algorithm B — the Goldilocks instantiation

The same descent over `p_64 − 1 = 2^32 · 3 · 5 · 17 · 257 · 65537`: 32 order-2 steps, then one
step per odd factor, then the descent back up; the residue `µ` tracked through the modulus
`x^β − µ` is what lets the descent restart. Line 16 recovers `λ` itself from `λ^{2^32}` by the
same gcd descent. "The computation is dominated by the first `log2(p64) − log2(d) + 1` order-2
Graeffe transforms", and intermediates need not all be stored.

### 3.5 Algorithm C — the single-root variant that was actually implemented

```
ALGORITHM C  (single root finding)
input   P ∈ F_p[x] of degree d; r = 2^k and s with p = r·s + 1
output  α ∈ F_p with P(α) = 0, if one exists

 1  if d = 0: return ∅
 3  if P(0) = 0: return 0
 5  G ← P ;  for i ← 0 .. k−1:  G ← G_2(G)                    # O(M(d) log r)
 6  P̃ ← G mod (x^s − 1)                                      # coefficient folding, max(d−s,0) adds
 7  V ← NTT_s(P̃) using ω_s                                   # O(s log s)
 8  find i with V[i] = 0 ;  if none: return ∅
10  β ← ω_s^i                                                 # β = α^r
14  for i ← 0 .. k−1:  β ← sqrt(β)                            # k square roots in F_p
15  for i ← 0 .. r−1:                                         # O(r)
16      α ← ω_r^i · β
17      if P(α) = 0: return α
19  return ∅
```

- Line 7 is the subgroup search: iterating the transform does **not** separate roots by magnitude,
  as the real-number original does — it drives every `F_p`-root into the order-`s` subgroup, where
  one NTT finds it.
- **Lines 14–18 are `O(r)` only where the candidate test is one permutation call, not one
  polynomial evaluation**; as a standalone root finder they are `O(r·d)` and unusable — see §3.9.

### 3.6 Progressive degree reduction — the memory lever

Since `α^{2^i}` is a root of `x^{(p−1)/2^i} − 1`, reduction can begin at iteration
`i = ceil(log2((p−1)/d))` and the working degree then **halves every step** down to `s`: the sum of
transform sizes over the whole Graeffe iteration is a small constant times the largest one, not `k`
times it.

### 3.9 Where the implementation departs from Algorithm C, and why

**Algorithm C lines 14–18 are not usable in a standalone root finder.** Over KoalaBear
`r = 2^24`, so that is 16.8 M evaluations of a degree-`3^13` polynomial — `2.6 × 10^13` field
operations, four orders of magnitude more than the Graeffe iteration it is meant to finish. The
scan is `O(r)` only because the attack's candidate test is one permutation call, not one polynomial
evaluation. `src/poly/univariate/graeffe.rs` therefore uses **[PC] Algorithm 2 line 8's descent**
instead: the common root of `G_{2^(i−1)}` and `x^2 − µ_i` for `i = k` down to 1 — `k = 24` folds,
each linear in the degree it folds, measured at **58.8 ms** against the iteration's 3.04 s (1.89%
post-#161, 0.45% of the pre-#161 call). It costs memory rather than time — the descent needs every
`G_{2^i}`, which is §6.4's 384 MB. Two batched alternatives (one `NTT_r` scan, or one exponentiation
via `gcd(r, s) = 1`) are correct but slower: the batched scan trades 195 MB and 58.8 ms for 134 MB
and ~0.9 s.

#### 3.9.1 An original result: the reduction introduces no surviving false candidate

**Stated in neither paper; a contribution of this repository, offered as a proof sketch rather than
a published theorem.**

> **Claim.** For every `i ≤ k`, the roots of `G̃_{2^i}` that lie in the subgroup of order
> `β_i = (q−1)/2^i` are exactly `{α^(2^i) : α ∈ F_p^*, f(α) = 0}` — no root introduced by the
> reduction modulo `x^(β_i) − 1` survives in the subgroup.

*Step.* `G_2(h)(ζ^2) = (−1)^deg h · h(ζ)h(−ζ)`, so `G_2(G̃_{2^i})(ρ) = 0` means `ζ` or `−ζ` is a
root of `G̃_{2^i}`, for `ζ^2 = ρ`; the induction then makes `ρ = α^(2^(i+1))` for a base-field root
`α` of `f`. ∎

Three consequences: the subgroup search produces **no false candidates at all**, so the first zero
entry may be taken rather than looping over all `s`; the descent has **at least one valid child at
every level and no invalid one**, so it is deterministic with no backtracking — the `a = b = 0`
branch may take either square root freely; and §4.4's `cands` column is the **exact count of
distinct base-field roots of the input**, not an upper bound. **Caveat:** a proof sketch, checked
against every test in `graeffe.rs` and against `roots` at every degree the quadratic finder reaches,
not peer-reviewed; if wrong, the failure mode is a returned `None` where a root exists — never a
wrong root, since `graeffe_root` verifies `f(α) = 0` before returning.

#### 3.9.2 The dual failure mode, found and fixed: a reduction that lands on zero

Reduction modulo `x^(β_i) − 1` loses no root **in the subgroup**, but it can lose the polynomial:
if `x^(β_i) − 1` divides `G_{2^i}` then the fold lands on the zero polynomial, which is stored
identically to a polynomial with none, and `DensePolynomial::degree` reports `0` for it — so the
`degree() == 0` short-circuit read it as "no candidates" and `graeffe_root` returned `None`. The
smallest witness: `f(x) = x^127 − 1` over KoalaBear, 127 distinct base-field roots, reported as
none. **The fix is at the fold, not at the search**: `fold_if_needed` refuses a fold onto zero and
returns `None` — "keep what you have" — so the unreduced transform is retained and the ordinary
subgroup routes find the roots. Regression tests in `graeffe.rs`:
`test_a_subgroup_vanishing_polynomial_still_yields_a_root`,
`test_a_vanishing_factor_in_a_larger_polynomial_still_descends`, and
`test_a_fold_onto_the_zero_polynomial_is_refused`.

## 4.4 Measured here: Graeffe root finding at `3^13` over KoalaBear

**Measured, not estimated.** `examples/graeffe_root.rs`, `src/poly/univariate/graeffe.rs`, one core
of the 64-core/300 GB workstation, under `tools/benchlock.sh`, release with the repository's
defaults. The input at each degree is a random cofactor times four planted linear factors, and every
returned root is asserted to be one. Two revisions are reported, both measured on the same machine
with the same binary source: pre-**#161** (the iterative in-place NTT) and post-#161 — the pair is
the only measurement in this repository of what #161 was worth to a downstream consumer.

#### 4.4.1 Current, post-#161 — KoalaBear in a `u64`

| degree | steps | transforms | largest `n` | forward | subgroup | descent | **total** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3^6` = 729 | 24 | 72 | `2^10` | 0.0015 s | 0.13 ms | 0.05 ms | **0.0017 s** |
| `3^10` = 59 049 | 24 | 72 | `2^16` | 0.1081 s | 0.10 ms | 3.12 ms | **0.1118 s** |
| `3^12` = 531 441 | 24 | 72 | `2^20` | 1.5019 s | 0.09 ms | 20.70 ms | **1.5272 s** |
| **`3^13`** = 1 594 323 | 24 | 72 | **`2^21`** | 3.0412 s | 0.10 ms | 58.76 ms | **3.1122 s** |

**`3^13` completes in 3.11 s.** The `u32`-backed KoalaBear — the type the registered challenge
actually uses — is **2.2662 s**.

#### 4.4.3 What #161 was worth, here

At `3^13`, KoalaBear `u64`: total wall **13.8466 s → 3.1122 s (4.45x)**; forward iteration
**4.53x**; peak live heap **383.9 MB → 194.7 MB (1.97x)**; implied `ns/element` at `2^21`
182.4 → **40.3**; `u32` total **12.3349 s → 2.2662 s (5.44x)**.

## 6.1 Pre-#161 baseline, measured

**Superseded in part by §6.3.1, which re-takes this curve post-#161 from the committed binary.**
Agent C replacing `src/fft/evaluate.rs`'s recursive split with an iterative in-place kernel:
single core, KoalaBear in a `u64`. The arithmetic comparand in the same binary: **1.560–1.572 ns
per multiply-accumulate (636–641 M mul/s)**. The pre-#161 NTT ran at **8.7%–9.6% of its own
field-multiplication rate, and the shortfall is flat in working-set size** — `ns/butterfly` varies
by `±13%` over a 16 384-fold range of `n` and is *worst at the smallest size*, where the entire
working set is in L1. So the 90%+ deficit is **not** a cache effect: it is the recursive
formulation's allocation at every one of the `log2 n` levels (`evaluate` builds two fresh `Vec`s, a
copy, a split and an output `Vec` per level — the arithmetic behind `fast-univariate.md` §3.2's
measured `7nB` peak). That is exactly what #161 removes.

### 6.3 Specification for the committed `examples/` binary

The specification `examples/ntt_access.rs` implements: the pre-#161 baseline of §6.1, re-taken
post-#161 from a committed binary — eight bytes per element, matching §6.1's pre-#161 width —
which is why the answer lands in §6.3.1: **access binds at 16–32 MB, and not at the L3 boundary.**

## 6.5 Goldilocks: where the method does not pay, measured

`examples/graeffe_root.rs`, `goldilocks degrees=256,…,4096`, same conditions:

| degree | forward | **subgroup** | descent | total | forward share |
|---:|---:|---:|---:|---:|---:|
| 256 | 0.0011 s | 0.0243 s | 0.04 ms | 0.0254 s | 4.3% |
| 1 024 | 0.0040 s | 0.3244 s | 0.10 ms | 0.3286 s | 1.2% |
| 4 096 | 0.0183 s | **5.0725 s** | 0.38 ms | 5.0915 s | **0.36%** |

**The forward iteration is 0.36% of the call and the subgroup search is 99.6%**, growing
quadratically. **#161 sharpened this finding rather than softening it**: making the transforms
faster cannot help a stage that is not transforms. The reason is structural: Goldilocks' odd part
is `2^32 − 1`, so **the progressive reduction never bites at any degree of interest** — the final
polynomial still has the input's degree, the order-`s` subgroup has `2^32 − 1` elements and cannot
be enumerated, and the search falls back to `roots` on a polynomial as large as the input. The
iteration is then pure overhead on top of the quadratic finder it was meant to replace.

**The contrast is the single most useful engineering fact in this document: the Graeffe route is a
property of the field's `p − 1`, not of the degree.** KoalaBear's odd part of 127 is what makes the
registered challenge's field the good case. #593 wired the odd-order steps in — the crossover is a
degree property too (over Goldilocks the steps pay **from about degree 1 024 and not below it**).

## 9.7.4 The `roots` curve, superseding the two-point fit

`roots` by doubling, eight points: 256 → 0.0048 s, 4 096 → 0.8519 s, 16 384 → 11.7957 s,
65 536 → 175.5648 s. The local exponent settles at **1.90–1.97**, so the two-point **1.933** was
right and is now supported by eight points instead of two.
