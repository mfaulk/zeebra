# ePrint 2026/3151, Kudo–Yokoyama's one-example criterion: a certificate a reader can check without the engine (#2426)

**Verdict:** adopted. `grobner::specialization_certificate` produces and checks certificates for
Kudo–Yokoyama's one-example criterion with nothing trusted beyond field arithmetic, a Hilbert-series
recursion and three theorems (Buchberger's criterion, Fröberg's inequality, the paper's own). All
nine published examples, type `(8; 2^m)` for `m = 8 … 16` over `F_31`, certify, with the authors'
Hilbert functions and basis sizes. Of the 28 types certified in all, the paper's nine among them, 17
are new relative to the paper and the results it cites, among them `(4; 3, 3, 3, 3)`, the type the
paper notes no power-of-linear-forms sequence can settle, `(4; 4^4)`, `(5; 3^5)`, `(6; 3^6)`, and
complete intersections of `n` quadrics for `n = 6, 7, 9, 10`; by Corollary 3.10 each complete
intersection settles its degree sequence in every number of variables. The producer, a cofactor-
tracking Buchberger, reaches `(10; 2^10)` in 21 minutes and 1.4 GB and is stopped by the one-hour
wall at `(11; 2^11)`; the 16 GB budget was never approached, and the certificate's size (104 MB at
`n = 10`) keeps the largest rows out of the records. The owner-action issue #2510 asks whether the
new rows are worth a literature check and a write-up.

**Measured at:** `7cb620db` (the campaign commands of §7; the binary was built from that commit's
sources before its lint-only rewrites of the module, which change no behaviour; every timing is a
development figure from a shared macOS laptop).

M47 package B. The paper is Momonari Kudo and Kazuhiro Yokoyama, *Specialization of Gröbner
Bases and a Criterion for Moreno-Socías' Conjecture*, IACR ePrint 2026/3151. The copy read is the
one `scripts/fetch-eprint 2026/3151` serves, installed from arXiv 2611.39419 v1 (29 November
2026), 28 pages; the arXiv version was not compared with the ePrint revision of 4 December 2026,
so a theorem number below is the arXiv one. Page numbers are the PDF's. The paper is pure
commutative algebra: no cipher, no attack, nothing #668 keeps out.

The question (#2426): can Zeebra produce certificates that a concrete homogeneous system meets
the paper's hypotheses, checkable without trusting F4, the signature engine or Magma; do the
paper's published examples pass; and are there (number of variables, degrees) combinations the
paper does not cover that the laptop reaches?

## 1. The criterion, exactly

### 1.1 Objects

`R = K[x_1, …, x_n]` with the standard grading; `≺` is the graded reverse lexicographic order
with `x_1 ≻ ⋯ ≻ x_n` (p. 4); `in_≺(I)` the initial ideal, `GB_≺(I)` the reduced Gröbner basis.
A *type* is `τ = (n; d_1, …, d_m)`, positive degrees, and `V_τ = R_{d_1} × ⋯ × R_{d_m}` the
coefficient space of sequences `F = (f_1, …, f_m)` of forms of those degrees, `I_F = ⟨F⟩`
(§2.2). The *generic Hilbert series* `H^gen_τ` is that of the quotient by the universal generic
sequence over the rational function field in the coefficients (Definition 2.7). Fröberg's
predicted series is

```text
H^Fr_τ(z) = [ Π_{j=1}^m (1 − z^{d_j}) / (1 − z)^n ]                                  (2.3)
```

where `[·]` truncates a power series immediately before its first non-positive coefficient.
This is exactly the crate's `SemiregularSeries` (`hilbert.rs`), and the note calls it Fröberg's
series as the paper does.

**Definition 2.1 (weakly reverse lexicographic).** A monomial ideal `J` is WRL when, for every
minimal generator `t` of `J`, every monomial `t′` with `deg t′ = deg t` and `t′ ≻ t` lies in
`J`. (Cho–Park's "almost reverse lexicographic" is the same notion, as the paper notes on p. 14.) Lemma 2.2 restates it: `LM_≺(GB_≺(I)_d)` is an initial segment of
`B_d(I)`, the degree-`d` monomials not divisible by a lower-degree leading monomial, for every
`d`.

**The two conjectures.** Fröberg (Conjecture 2.10): `H^gen_τ = H^Fr_τ` for every type.
Moreno-Socías (Conjecture 2.12): `in_≺(I^gen_τ)` is WRL for every type. Pardue showed the second
implies the first; the paper's criteria are per type.

### 1.2 The specialization theorem

**Theorem 3.1** (p. 9). `(B, m)` a Noetherian local domain, `L = Frac(B)`, `k = B/m`,
`I_B ⊂ B[x]` homogeneous, `I_L = I_B L[x]`, `I_k = π_k(I_B)`. If `HF_{k[x]/I_k}(d) =
HF_{L[x]/I_L}(d)` for `0 ≤ d ≤ D` and `in_≺(I_k)` is WRL up to degree `D`, then for every
`d ≤ D`, `GB_≺(I_L)_d ⊂ B[x]`, `π_k(GB_≺(I_L)_d) = GB_≺(I_k)_d`, and the leading monomials
agree. The proof is degree by degree: equal Hilbert functions fix how many new basis elements
degree `d` has, the initial-segment property fixes which monomials they lead on in the special
fiber, lifts of the special elements reduced by the generic basis of lower degree have a
coefficient matrix whose square block on those monomials reduces to the identity over `k`, so
its determinant is a unit of `B` and row operations over `B` give the generic basis elements.
Appendix A gives a second proof through Lella–Roggero marked families (Theorem A.9: equality of
Hilbert series is equivalent to `I_B` belonging to the `J`-marked family for `J = in_≺(I_k)`,
and a `J`-marked basis is a reduced Gröbner basis when `J` is WRL, Lemma A.8).

Two hypotheses, then, and nothing about the prime beyond the ring being a local domain. The
"variable order it assumes" the issue asks about is `x_1 ≻ ⋯ ≻ x_n` under grevlex, and Remark
4.7 shows it is not cosmetic: in the prescribed-zero setting the conclusion holds for the point
`(0 : ⋯ : 0 : 1)` and fails for `(1 : 0)`.

### 1.3 The one-example criteria

With `H^gen_τ(F)`, `H^Fr_τ(F)` and `W(F)` the properties "`HS_{R/I_F} = H^gen_τ`",
"`HS_{R/I_F} = H^Fr_τ`" and "`in_≺(I_F)` is WRL" of one sequence `F ∈ V_τ` over an infinite
field `K`:

- **Theorem 3.3.** Moreno-Socías for `τ` ⟺ one `F ∈ V_τ` has `H^gen_τ(F) ∧ W(F)`. (Apply
  Theorem 3.1 at `B = O_F`, the coefficient ring localized at `F`, with `D` past both bases.)
- **Corollary 3.5 (simultaneous criterion).** `H^gen_τ = H^Fr_τ` and `in_≺(I^gen_τ)` WRL ⟺ one
  `F ∈ V_τ` has `H^Fr_τ(F) ∧ W(F)`. The classical one-example criterion for Fröberg
  (Proposition 2.11: `H^gen_τ` is coefficientwise minimal over `V_τ` and `≽_lex H^Fr_τ`, so one
  sequence attaining `H^Fr_τ` forces equality) supplies `H^gen_τ(F)`.
- **Corollary 3.7 (lifting from a prime field).** `p` prime, `F̄ = (f̄_1, …, f̄_m)` forms over
  `F_p` of degrees `d_j` with `HS_{F_p[x]/I_{F̄}} = H^Fr_τ` and `in_≺(I_{F̄})` WRL. For *any*
  homogeneous lifts `f_j ∈ Z[x]` of the `f̄_j`, `I = ⟨f_1, …, f_m⟩ ⊂ Q[x]` has
  `HS_{Q[x]/I} = H^Fr_τ`, `GB_≺(I) ⊂ Z_(p)[x]`, `π_p(GB_≺(I)) = GB_≺(I_{F̄})`, and the leading
  monomials agree; consequently Fröberg's and Moreno-Socías' conjectures hold for `τ` over
  every field of characteristic zero. (Lemma 3.6, the rank of the integer Macaulay matrix over
  `Q` is at least its rank modulo `p`, gives the Hilbert series; Theorem 3.1 at `B = Z_(p)`
  gives the rest.) Remark 3.8 reads the same statement as a lucky-prime criterion for modular
  Gröbner computation, checkable entirely over `F_p`, and notes the converse: if both
  conjectures hold over `Q` for `τ`, all but finitely many primes carry such an example.

So the hypotheses to certify for a sequence over `F_p` are two: `H^Fr_τ(F̄)` and `W(F̄)`. What
they buy is Corollary 3.7's conclusions for `τ` in characteristic zero and, extending scalars
from `F_p` to any infinite field of characteristic `p` (both properties are invariant under
extension of the coefficient field, Remark 2.5 and the proof of Proposition 3.9) and applying
Corollary 3.5, both conjectures for `τ` there. Proposition 3.9 states it for `F̄_31`.

### 1.4 The rest of the paper

- **Corollary 3.10.** By Pardue's reduction, one homogeneous *regular sequence* of degrees
  `d_1, …, d_m` in `m` variables with WRL initial ideal settles Moreno-Socías for
  `(n; d_1, …, d_m)` for every `n`. The `m = 8` row of Proposition 3.9 is such a sequence, so
  eight quadrics in any number of variables are settled over characteristic zero and over
  infinite fields of characteristic 31. Problem 3.11 asks for a uniform construction; powers of
  linear forms do it under Cho–Park's degree condition (3.6) and cannot do it for `(3, 3, 3, 3)`
  (Harima–Sakaki–Wachi).
- **Section 4.** The same theorem on the affine space `Z_p` of sequences with a prescribed
  projective zero, a Krull-dimension-one criterion (Theorem 4.5) with the predicted series
  `max{H^Fr_τ, 1/(1 − z)}`, and Conjecture 4.6. Not exercised here.
- **Proposition 3.9 and Appendix B.** For `τ_m = (8; 2^m)`, `m = 8, …, 16`, one sequence over
  `F_31` each with `H^Fr_{τ_m}(F) ∧ W(F)`, found by a random search in Magma V2.25-3 (seed
  `20261031 + m`, at most 100 trials, uniform coefficients in `0..30`), verified by Magma's
  `HilbertSeries` and `GroebnerBasis`. The coefficient matrices are published in the authors'
  repository (`github.com/Momonari-Kudo/moreno-socias-magma-examples`, commit `82a9ec00`),
  which also records the Hilbert functions and reduced basis sizes: 128, 97, 84, 74, 64, 61,
  58, 55, 53 elements for `m = 8, …, 16`. The paper's own check trusts Magma for the basis and
  the Hilbert series; §2 below is what replacing that trust costs.

## 2. The certificate and the checker

`src/grobner/specialization_certificate.rs`; the command line is
`examples/specialization_certificate.rs`.

### 2.1 Format

`specialization-certificate-v1` is a JSON object: `characteristic` `p`, `variables`
(`x1 … xn`, the order of `≺`), `degrees` (the type), `system` (the forms as text), `basis`
(the claimed reduced grevlex basis, monic), and `cofactors`, one row per basis element with
`basis[i] = Σ_j cofactors[i][j] · system[j]`. The initial ideal and the Hilbert series are
**not** stored: both are derived from `basis` by the checker, so a certificate cannot assert
them. A certificate of the paper's `m = 8` system is TODO MB uncompressed, most of it cofactors.

### 2.2 The seven steps, and what each discharges

| Step | Check | Establishes | Trusts |
|---|---|---|---|
| 1 | each `f_j` a nonzero form of degree `d_j`; each `g` a nonzero monic form | the type `τ`; monic basis | — |
| 2 | no `LM(g)` divides another or a monomial of another element | `G` reduced, `LM(G)` the minimal generators of `⟨LM(G)⟩` | — |
| 3 | `f_j →_G 0` for every `j` | `I_F ⊆ ⟨G⟩` | — |
| 4 | `Σ_j u_{ij} f_j = g_i` re-multiplied | `⟨G⟩ ⊆ I_F`, so `⟨G⟩ = I_F` | — |
| 5 | Hilbert series of `R/⟨LM(G)⟩` by the Bigatti recursion, compared with (2.3) through a degree past both numerators | `HS_{R/⟨LM(G)⟩} = H^Fr_τ` | the Hilbert recursion (`hilbert.rs`, tested against enumeration) |
| 6a | S-polynomials of pairs with lcm degree `≤ D_0` reduce to zero modulo `G`, coprime pairs skipped | `in_≺(I_F) = ⟨LM(G)⟩` | Buchberger's criterion and product criterion |
| 6b | nothing computed | the same | Fröberg's inequality (§1.3) |
| 7 | Definition 2.1 on the minimal generators, every monomial of each generator degree above the smallest generator | `W(F)` | — |

Step 4 is the one the paper's Magma check has no counterpart for, because Magma is trusted to
have computed the basis *of the given ideal*. Without it, a reduced basis of any larger ideal
with Fröberg's series passes steps 3, 5 and 7: `⟨x², xy, y³⟩` beside the system
`(x² + y², xy + 3y²)` is the module's test case. Steps 3 and 4 together give `⟨G⟩ = I_F`
outright; step 6 is then only about whether `G` is a Gröbner basis of that ideal.

Step 6a's truncation is the degree-by-degree form of Buchberger's criterion for homogeneous
input: if every S-polynomial of lcm degree `≤ D_0` reduces to zero, `G` is a `D_0`-truncated
Gröbner basis; when `H_{R/⟨LM(G)⟩}(D_0) = 0` every monomial of degree `D_0` is a leading
monomial of `⟨G⟩_{D_0}`, which is therefore all of `R_{D_0}`, and the same holds in every
higher degree. For the paper's `m = 8` system that is TODO pairs of 8128. When the quotient is
positive-dimensional there is no `D_0` and every pair is reduced.

Step 6b is the paper's own argument (Proposition 2.11, Lemma 3.6) pointed at the computation:
`⟨LM(G)⟩ ⊆ in_≺(I_F)` gives `HF_{R/I_F} ≤ H^Fr_τ` coefficientwise after step 5, and
`HS_{R/I_F} ≽_lex H^Fr_τ`, which the paper records as holding over any field and for any
positive degrees (§2.3, pp. 8), forbids a first difference. It costs nothing and trusts a
published theorem; 6a costs the S-polynomials and trusts nothing beyond the arithmetic. The
checker runs both by default and reports each.

### 2.3 What a passing certificate certifies

`H^Fr_τ(F̄) ∧ W(F̄)` for the stated `p`, `τ` and `F̄`, hence Corollary 3.7's conclusions for
`τ` over every field of characteristic zero and, by Corollary 3.5 after extension of scalars,
over every infinite field of characteristic `p`. It certifies nothing about the engine that
found the basis, nothing about the search that found `F̄`, and nothing about another type.

### 2.4 The producer, and the comparands

`produce` is Buchberger's algorithm with cofactors carried through every S-polynomial and
reduction (quotients from `multi_div_rem`, subtracted from the cofactor rows), pairs by lcm
degree, the product criterion, a stop at the first degree where the leading monomials' Hilbert
function vanishes, then minimalization and tail reduction with the cofactors still attached. It
is slow and allowed to be wrong; the checker is what decides. F4 is not called. Agreement of the
certified basis with F4's (`--f4`) and with msolve's `-g 2` basis (`--msolve`), element for
element after making msolve's monic, is reported as corroboration: a reader who trusts neither
engine has lost nothing, and a reader who trusts one has an independent check of the other.

## 3. The paper's examples through the checker

The nine systems of Proposition 3.9 were transcribed from the coefficient matrices `C_8 … C_16`
and the 36-row exponent table of the authors' `examples.m` (`paper_examples.py convert`), and
the transcription was compared term by term with the authors' expanded `equations/m08.txt …
m16.txt`: all nine agree. No Magma code was read into the crate; the reading is recorded in
`docs/research/external-provenance-policy.md` §13. For each system `produce` built a
certificate and `check --route both --f4 --msolve` examined it.

**All nine certify.** The Hilbert functions and reduced basis sizes the checker derives from
the certified initial ideals are the ones the authors' README states for every `m`:

| m | Hilbert function (authors) | checker | dim R/I | basis (authors) | checker | max deg | S-pairs reduced / coprime / above D₀ | D₀ | WRL monomials examined | F4 | msolve | certificate MB |
|---:|---|---|---:|---:|---:|---:|---|---:|---:|---|---|---:|
| 8 | 1,8,28,56,70,56,28,8,1 | same | 256 | 128 | 128 | 9 | 4357 / 2126 / 1645 | 9 | 23894 | agrees | agrees | 3.05 |
| 9 | 1,8,27,48,42 | same | 126 | 97 | 97 | 5 | 423 / 1528 / 2705 | 5 | 1130 | agrees | agrees | 0.52 |
| 10 | 1,8,26,40,15 | same | 90 | 84 | 84 | 5 | 638 / 1227 / 1621 | 5 | 1183 | agrees | agrees | 0.30 |
| 11 | 1,8,25,32 | same | 66 | 74 | 74 | 4 | 210 / 1086 / 1405 | 4 | 415 | agrees | agrees | 0.15 |
| 12 | 1,8,24,24 | same | 57 | 64 | 64 | 4 | 250 / 901 / 865 | 4 | 423 | agrees | agrees | 0.11 |
| 13 | 1,8,23,16 | same | 48 | 61 | 61 | 4 | 297 / 844 / 689 | 4 | 444 | agrees | agrees | 0.09 |
| 14 | 1,8,22,8 | same | 39 | 58 | 58 | 4 | 357 / 787 / 509 | 4 | 453 | agrees | agrees | 0.07 |
| 15 | 1,8,21 | same | 30 | 55 | 55 | 3 | 50 / 709 / 726 | 3 | 133 | agrees | agrees | 0.04 |
| 16 | 1,8,20 | same | 29 | 53 | 53 | 3 | 55 / 679 / 644 | 3 | 134 | agrees | agrees | 0.04 |

"S-pairs reduced" are the pairs step 6a reduced to zero (every one did); "coprime" the pairs
the product criterion dismissed; "above D₀" the pairs whose lcm degree exceeds the first
degree where the quotient vanishes, which the truncation argument of §2.2 makes irrelevant.
Step 6b (Fröberg's inequality) applied in every row as well. "WRL monomials examined" counts
the monomials step 7 tested for membership; the budget (50 million) was never approached. The
"max deg" column is the paper's own Table 1 reading, since the basis degree of the `m = 8`
complete intersection is `Σ(d_j − 1) + 1 = 9` and every `m > 8` row's basis ends one degree
past the Fröberg series' last nonzero term, as Lemma 2.2 requires of a WRL initial ideal.

The whole `m = 8` certificate is 3.05 MB uncompressed (546 kB gzipped), nearly all of it the
cofactor rows: 128 rows of 8 polynomials in degrees up to 7. The check of that certificate took
3.8 s and 49 MB on the laptop (development figures); every other paper row is under half a
second. `produce` took 5.9 s for `m = 8`. F4 (the crate's engine) and msolve `-g 2` each
recomputed every basis and agreed element for element; that is corroboration, §5.

One consistency observation the checker makes available: the `m = 8` paper system and the
crate's own `homogeneous_mq::<8, Zp31>(0)` row of the #2479 corpus have *identical* initial
ideals (minimal generators 8, 14, 22, 28, 28, 20, 7, 1 in degrees 2 … 9), though their
coefficients have nothing to do with each other. That is Lemma 2.2 at work: a weakly reverse
lexicographic monomial ideal with a given Hilbert function is unique (its degree-`d` part is
the initial segment of `B_d` of the right length), so two certificates for the same type must
carry the same initial ideal, and any difference would have been a failed certificate.

## 4. New combinations

### 4.1 What was tried

Three families, every cell `seed 0` unless a seed is named:

- `mq:FIELD:n:seed`: the #2479 corpus generator `homogeneous_mq::<n, F>(seed)`, `n` random
  quadrics in `n` variables: `n = 6 … 11` over `F_31`, `n = 6 … 9` over `F_{2^31−1}`, `n = 6, 7,
  9` over `F_32003`. A certified cell is a complete intersection of quadrics, which Corollary 3.10
  turns into `(n′; 2^n)` for every `n′`.
- `forms:FIELD:n:d_1-…-d_m:seed`: `random_forms`, uniform coefficients on every monomial of
  the degree, for types with `m = n` (cubics in 4, 5, 6 variables; quartics in 4; `(4; 3, 3, 3,
  4)`), `m = n + 1` (quadrics, `n = 5 … 10`) and `m > n + 1` (quadrics in 8, 9 and 10
  variables; a 12-variable cell was started and abandoned, §4.3).
- The limit per process is one hour of wall and 16 GiB resident, enforced by `campaign.py`
  by polling `ps`; a stopped cell is a row of `runs.jsonl` with its reason.

### 4.2 The table

| type (n; degrees) | m vs n | certified over | not certified | covered by (paper's citations) | status |
|---|---|---|---|---|---|
| (4; 3^4) | complete intersection | gf31, gf32003, gf65537, m31 | gf31 seed 0: does not certify | - | new relative to the paper and its citations |
| (4; 3, 3, 3, 4) | complete intersection | gf31 | - | Capaverde-Gao | reproduced |
| (4; 4^4) | complete intersection | gf31, gf32003, m31 | - | - | new relative to the paper and its citations |
| (5; 2^5) | complete intersection | gf31 | - | Capaverde-Gao | reproduced |
| (5; 3^5) | complete intersection | gf31, gf32003, m31 | - | - | new relative to the paper and its citations |
| (5; 2^6) | m = n + 1 | gf31 | - | - | new relative to the paper and its citations |
| (6; 2^6) | complete intersection | gf31, gf32003, gf65537, m31 | - | - | new relative to the paper and its citations |
| (6; 3^6) | complete intersection | gf31 | - | - | new relative to the paper and its citations |
| (6; 2^7) | m = n + 1 | gf31 | - | - | new relative to the paper and its citations |
| (7; 2^7) | complete intersection | gf31, gf32003, m31 | - | - | new relative to the paper and its citations |
| (7; 2^8) | m = n + 1 | gf31 | - | - | new relative to the paper and its citations |
| (8; 2^8) | complete intersection | gf31, m31 | - | Prop. 3.9 m = 8 with Cor. 3.10 | reproduced |
| (8; 2^9) | m = n + 1 | gf31 | - | Prop. 3.9 m = 9 | reproduced |
| (9; 2^9) | complete intersection | gf31, gf32003, m31 | - | - | new relative to the paper and its citations |
| (8; 2^10) | m = n + 2 | gf31 | - | Prop. 3.9 m = 10 | reproduced |
| (9; 2^10) | m = n + 1 | gf31 | - | - | new relative to the paper and its citations |
| (10; 2^10) | complete intersection | gf31 | - | - | new relative to the paper and its citations |
| (8; 2^11) | m = n + 3 | gf31 | - | Prop. 3.9 m = 11 | reproduced |
| (10; 2^11) | m = n + 1 | gf31 | - | - | new relative to the paper and its citations |
| (11; 2^11) | complete intersection | - | gf31 seed 0: stopped: wall 3600 s over 3600 s | - | no certificate |
| (8; 2^12) | m = n + 4 | gf31 | - | Prop. 3.9 m = 12 | reproduced |
| (9; 2^12) | m = n + 3 | gf31 | - | - | new relative to the paper and its citations |
| (8; 2^13) | m = n + 5 | gf31 | - | Prop. 3.9 m = 13 | reproduced |
| (8; 2^14) | m = n + 6 | gf31 | - | Prop. 3.9 m = 14 | reproduced |
| (8; 2^15) | m = n + 7 | gf31 | - | Prop. 3.9 m = 15 | reproduced |
| (10; 2^15) | m = n + 5 | gf31 | - | - | new relative to the paper and its citations |
| (8; 2^16) | m = n + 8 | gf31 | - | Prop. 3.9 m = 16 | reproduced |
| (8; 2^17) | m = n + 9 | gf31 | - | - | new relative to the paper and its citations |
| (8; 2^20) | m = n + 12 | gf31 | - | - | new relative to the paper and its citations |

The "covered by" column applies only the results the paper itself cites, as `campaign.py
coverage` encodes them (its docstring has the inequalities): Cho–Park's (3.6), Capaverde–Gao's
bound, Harima–Sakaki–Wachi's `n = 4` with a degree 2, and Proposition 3.9 with Corollary 3.10.
Moreno-Socías' conjecture has a wider literature than those four results, and this note did
not survey it; "new relative to the paper and its citations" is exactly that claim and no
more. The owner-action issue (§6) asks for the literature check before anything is written up.

Three rows deserve a sentence each.

- **`(4; 3, 3, 3, 3)`.** The paper singles this type out (p. 15): by Harima–Sakaki–Wachi no
  sequence of powers of linear forms has a weakly reverse lexicographic initial ideal, so the
  uniform construction Problem 3.11 asks for cannot be that one. Random cubics do have one:
  seeds 1, 2, 3 over `F_31` and seed 0 over `F_32003`, `F_65537` and `F_{2^31−1}` certify. Seed
  0 over `F_31` does **not**: its initial ideal has `x_4^8` as a minimal generator in degree 8
  while `x_3 x_4^7 ∉ in(I)`, and it has 28 basis elements where the WRL ideal with that Hilbert
  function has 29. The checker reports exactly that (`reports/forms-4-d3-3-3-3-s0-gf31.json`),
  and the row stays in the records as the one negative: a random sequence over a small field
  fails the criterion sometimes, and the certificate is what tells the two apart.
- **`(n; 2^n)` for `n = 6, 7, 9` (and `10, 11` where certified).** Complete intersections of
  quadrics outside Capaverde–Gao's bound (`n ≤ 5`) and beside the paper's `n = 8`. Each row,
  with Corollary 3.10, settles `n` quadrics in any number of variables over characteristic zero
  and over infinite fields of the certificate's characteristic.
- **`(8; 2^17)` and `(8; 2^20)`.** The paper's list stops at `m = 16`; these are the next cells
  of the same family and are the least interesting rows: the Fröberg series is `1 + 8z + (36 −
  m)z²`, so a certificate says only that the generic `m` quadrics lead on the top `m` quadratic
  monomials and span every cubic.

The complete intersections all have the Fröberg series automatically; what they certify is
`W(F)`. The `m > n` rows certify `H^Fr(F)` as well, and for them step 5 is doing the work
Fröberg's conjecture asks about.

### 4.3 Where it stops

The producer stops the study, not the checker, and the certificate's size stops the records
before either. On the quadric complete intersections (development figures, one process at a
time on the shared laptop):

| type | basis | S-pairs reduced | WRL monomials | produce | check | peak RSS (produce / check) | certificate | F4 on the same system |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| `(8; 2^8)` | 128 | 4357 | 23,894 | 5.5 s | 3.8 s | 31 / 49 MB | 3.0 MB | 5 ms |
| `(9; 2^9)` | 223 | 14,197 | 91,281 | 75 s | 54 s | 241 / 194 MB | 17.7 MB | 12 ms |
| `(10; 2^10)` | 426 | 53,667 | 350,332 | 1231 s | 1014 s | 1.36 / 0.94 GB | 103.5 MB | 41 ms |
| `(11; 2^11)` | — | — | — | stopped at 3600 s | not run | 2.26 GB / — | — | — |

Every row certifies where it finished; the `(10; 2^10)` certificate and its `(9; 2^9)`
predecessor are recorded by SHA-256 and not committed (19.5 MB and 3.3 MB gzipped). The
`(12; 2^13)` cell, `m = n + 1` in twelve variables, was abandoned by hand ten minutes into
`produce` at 0.9 GB to keep the session inside its time; it has no record.

The factor of about 30,000 between F4 and the producer on `(10; 2^10)`, and of 25,000 between
F4 and the checker, is the price of the chain in §2: a Buchberger run that carries cofactors,
and a check that re-multiplies them and reduces 53,667 S-polynomials one at a time with the
crate's generic division. Neither was tuned, and neither should be before #2509 decides what a
certificate has to carry. The 16 GiB budget was never approached; the hour was, by the producer,
at `n = 11`.

## 5. What a reader has to trust

The certificate chain is the point of the study, so this section is explicit.

**Trusted by the checker.** (i) Field arithmetic in `Zp31`, `Zp32003`, `Zp65537_32` and
`Zp2147483647`, polynomial multiplication and division with remainder: the crate's `fields/`
and `poly/` modules, tested against enumeration and against the external engines elsewhere.
(ii) The Hilbert-series recursion of `hilbert.rs` (Bigatti's pivot recursion; tested there by
enumeration against `monomial_count`). (iii) Buchberger's criterion, the product criterion and
the truncation argument of §2.2, which are theorems, and for route 6b Fröberg's inequality
(Fröberg 1985, the paper's [8]), also a theorem. (iv) The checker's own code, some 1,270 lines before its tests
(producer and JSON forms included; the seven steps are about a third of that), in one file; its tests include a certificate for a
basis of a strictly larger ideal (caught at step 4), a non-reduced basis, a wrong cofactor, a
dropped generator and a missing basis element (each caught at its step).

**Not trusted.** F4, the signature engine, msolve, Magma and `produce` itself. `produce` may
return any basis of any ideal; the checker decides. The `--f4` and `--msolve` comparisons are
corroboration in the plain sense: two further programs computed the same reduced basis. Two
engines agreeing is not a proof of anything; a reader who distrusts both has lost nothing,
since neither enters the chain, and a reader who trusts one gains an independent check of the
other.

**Trusted by the conclusion.** Kudo–Yokoyama's Theorem 3.1 and Corollaries 3.5 and 3.7, and
for the complete-intersection rows Pardue's reduction (Corollary 3.10). Those are the paper's,
and this note reproduces their statements (§1) but not their proofs.

**Not certified.** Anything about another type, another prime for the same sequence (a
certificate is for its `p`), or the search that produced the sequence.

## 6. What was filed

| Issue | What | Why |
|---|---|---|
| #2510 (`owner-action`, Medium) | whether the new rows of §4.2 are worth a literature check and a write-up | the issue's "Done when" makes that the owner's decision |
| #2509 (`opportunity`, Low) | a certificate without cofactor rows: step 4 by a certified rank of the Macaulay matrix per degree | the cofactors are 98% of a certificate and grow faster than the basis (`(9; 2^9)`: 17.7 MB), which is what keeps the larger certificates out of the records |

Deferred, not filed, as the milestone plan directs (§3 B): counters inside the engines.
Nothing here needed one; every count the note reports is the checker's own.

## 7. Reproducing

```bash
export CARGO_TARGET_DIR=<scratch>/target-2426 RUSTC_WRAPPER="" CARGO_BUILD_JOBS=4
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --example specialization_certificate
BIN=$CARGO_TARGET_DIR/release/examples/specialization_certificate

# The paper's systems, from the authors' examples.m (not committed; the JSON is):
python3 research/2426-specialization-certificates/paper_examples.py convert <examples.m> \
  research/2426-specialization-certificates/paper
python3 research/2426-specialization-certificates/paper_examples.py check \
  research/2426-specialization-certificates/paper          # SHA-256 of each system file

# One certificate by hand:
$BIN produce --field gf31 --system research/2426-specialization-certificates/paper/kudo-yokoyama-m08.json \
  --name kudo-yokoyama-m08 --out m08.json
$BIN check m08.json --route both --f4 --msolve /opt/homebrew/bin/msolve --report m08-report.json
# exit 0 = certifies, 1 = a step failed (the report says which), 2 = could not run

# The campaign (appends runs.jsonl, writes certificates/ and reports/):
cd research/2426-specialization-certificates
python3 campaign.py paper --example $BIN --msolve /opt/homebrew/bin/msolve
python3 campaign.py new --example $BIN --msolve /opt/homebrew/bin/msolve \
  --cells mq:gf31:6:0,forms:gf31:4:3-3-3-3:1,forms:m31:4:3-3-3-3:0
python3 campaign.py summarize      # the per-cell table
python3 campaign.py coverage       # the table of §4.2

# Re-check a committed certificate:
gunzip -k certificates/kudo-yokoyama-m08.json.gz
$BIN check certificates/kudo-yokoyama-m08.json --route both
```

The module's tests: `cargo nextest run --profile ci --lib -E 'test(specialization_certificate)'`.
msolve 0.12.0 at `/opt/homebrew/bin/msolve` was the second engine; `--msolve` is optional, and
without it the report has no `msolve_agrees` entry.
