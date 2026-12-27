# Improved Dixon Resultants on reduced-round Poseidon: the claims, the ingredient map, and the paper's S/4 row beside Zeebra's bivariate route (#2429)

**Verdict:** reference. The paper's bivariate route — Villard inverse projection on the
Dixon–Bézout matrix — is the same shape as the comparator it beats by 4.2–4.5×, and Zeebra's
shipped bivariate route is that comparator's shape; on the paper's family S/4 row both return
the paper's two points, the paper's code in 0.505 s at one worker where Zeebra's route takes
24.0 s on the same laptop, a 47.5× gap the paper's construction plausibly closes and #2480's
ranked fixes already close in part. The
decision is a prototype issue for the Bézout–Hankel eliminant with a go rule fixed before
measurement; the multivariate half feeds #2483, which this note unblocks.

**Measured at:** instrument commits `a8ba71cd` and `767ff5b3` (this PR carries them and retires the
instrument; `767ff5b3` is the last commit that did), 2026-12-27, on the macOS 15.7.3 arm64
laptop (Apple M4 Pro, 14 cores, 48 GB) shared with other agents' builds; `--release --features
research-work`, `RUSTC_WRAPPER=""`. **Every wall below is a development figure**; the bench host
owes the pinned read. The paper's own figures were taken by its authors on their hardware and are
quoted as such, with table and page.

M47 package R, first step (`docs/MILESTONE-RESULTANT-ROUTES.md` §3). The paper is Haohai Suo,
Shiyao Chen, Guowei Liu and Meiqin Wang, *Improved Dixon Resultants: Applications to Poseidon*,
IACR ePrint 2026/3174, published 2026-12-02, revised 2026-12-07. The copy read is the one
`scripts/fetch-eprint 2026/3174` serves (imported from the owner's download on 2026-12-26): 55
pages, PDF creation date 2026-12-06, sha256
`e5fe2d19dd860757af9e36f880b6d996bcb79a975f9ba7d155a75ba789f65986`. All 55 pages were read from
the PDF; equations and tables are cited by their paper numbers. The artifact snapshot read
alongside it is `drsolve/dixon_improved` at `c0d98c54`, and the implementation `drsolve/drsolve`
at `9ab09ac1` (snapshot `solver/` version 0.6.4; the shipped static binary reports v0.6.3 with
FLINT 3.7.0-dev and PML).

Scope follows #668: the computational algebra is evaluated; no attack code or cipher model enters
the crate, and third-party code stays out either way. Nothing below is taken from the paper's
text beyond what a citation needs; the tables quote figures and name their paper tables.

## 1. The claims, separated

The paper makes three kinds of claim: theorems about the Dixon construction (§1.1), arithmetic
estimates that follow from them (§1.2), and measured solving times on reduced-round Poseidon
systems (§1.3). All the Poseidon work is **reduced-round**: the instances have 3–22 rounds against
the published full-round schedules, and the paper claims no full-round consequence anywhere; its
security setting is the CICO-2/CICO-k challenge instances of [ABM24, BTA26, BH26, BBB+26].

### 1.1 The construction theorems (no experiments)

Dixon's construction [Dix09] keeps one variable `t` and eliminates `x₁…x_m` at once: the Dixon
polynomial `∆` is the determinant of the cancellation matrix `C_{j,i} = f_i(y₁,…,y_j,x_{j+1},…,x_m,t)`
divided by `∏(x_j − y_j)`, the Dixon matrix `B(t)` is its coefficient matrix in the row and column
monomial labels, and the eliminant is the determinant of a **maximal-rank minor** `B_{I,J}(t)`.
Kapur–Saxena–Yang [KSY94] give the validity criterion; [SC26] bounded the matrix *size* by
lattice-path counting. This paper's contributions are all on top of that scaffold:

| # | Claim | Where |
|---|---|---|
| 1 | **Universal rank bound.** `rank B ≤ ρ_{n,d} = A_{n,d}(a) + A_{n,d}(b) − C_a`, `a=⌊N/2⌋`, `b=⌈N/2⌉`, `N=n(d−1)`, valid over **every field and every coefficient specialization**; each sum is O(n) terms (Eqs. 5–7). For three equations the generic rank is exactly `⌊5d²/4⌋` in every characteristic (Cor. 1, with an explicit attaining family). For `n` quadratics: full size `M_{n,2} = Θ(4ⁿ/n^{3/2})` (Catalan), bound `ρ_{n,2} = Θ((3√3/2)ⁿ/√n)`, prescribed Schur core `h = Θ(2ⁿ/√n)`; at `n=8`: 1430, 480, 70. | Thm. 1, Cor. 1–2, App. A |
| 2 | **Exact projected construction.** The requested monomial rectangle's downward closure is an ideal of the monoid ring, so discarding terms outside it commutes with every multiplication: building the requested entries from a *projected* divided-difference recursion loses nothing. Measured at `n=8`: construction 1.498 → 0.513 s, peak RSS 125.7 → 55.8 MiB. | Thm. 2, App. B.2, Table 10 |
| 3 | **Schur compression with a constant determinant.** Pairing reserved labels at complementary degrees makes the complementary block's determinant a **field constant** (`det Q ∈ K*`), so one Schur step is valid at *every* parameter value, and the core determinant has degree ≤ `dⁿ` on a matrix of order `h = C_a`. Measured at `n=8`: determinant stage 1.028 → 0.174 s, elimination wall 2.683 → 1.789 s (Table 11). | Prop. 2–3, Cor. 3, Table 11 |
| 4 | **Bivariate resultants by inverse Hankel projection.** The Dixon matrix of two equations is the classical Bézout matrix (order `b`, half the Sylvester order), and its inverse is Hankel, so its `2b−1` moments come from one extended-GCD pass — no dense inverse. Villard's spaced projection then recovers `det B` from a `ν×ν` sampled fraction. Generic cost `Õ(a² + ab^{2−1/ω})`, matching the Sylvester-based bound of [BBHN26]; measured 4.21–4.51× faster than that implementation on dense equal-degree pairs (d = 64/128/192), 2.62–3.47× on unequal-degree pairs. | §4, Thm. 4, Prop. 4, Tables 1, 16 |
| 5 | **Cost of the certified route.** Construction `O*(L_{n,d})`, selection `O(σρ²)` at a test point plus `O(ρω)`, determinant `Õ(σρω)`; for quadratics the exponential base is `max{β, (3√3/2)^ω} ≈ 14.63ⁿ` at `ω=2.81` against the full route's `≈ 49.18ⁿ`. | Thm. 3, 5, App. B.6 |

What "improved" means, against the classical Dixon workflow of [KSY94, SC26]: the *matrix size*
bound (SC26) is replaced by a **rank** bound, which is what actually determines the minor's order;
the coefficient matrix is **not built** — only the requested rectangle, exactly; and the final
determinant runs on a Schur core of order `h ≈ 2ⁿ/√n` instead of `ρ ≈ (3√3/2)ⁿ/√n`. Extraneous
factors are handled exactly as in [KSY94] — not removed: the eliminant's roots are candidates,
parameter coverage is certified by the rank-drop argument or an input-specific elimination
certificate (App. B.9), and substitution into the original equations discards spurious points.
The bivariate half replaces `det`-per-sample Sylvester evaluation entirely with moment sampling
and matrix-fraction reconstruction.

The **modelling** of the Poseidon instances is the [ABM24, BTA26, SC26] lineage, worth naming
because it is what sets the degrees: a first-round coordinate change `u_i = (x_i + c_i)^α` skips
one power-map composition wherever the first nonlinear layer acts on the input; auxiliary
variables `s_i − L_i(u, s_1..s_{i−1})^α = 0` trade one variable for a degree cut (the
`(27, 21, 21)` → `(3, 9, 9, 9)` row of Table 13 is this trade); the shared-branch model cancels
the common highest branch `g^{α²}` between the `k` output equations, cutting their degree from
`α²δ` to `δ(α² − α + 1)`; the GSR slices of [BTA26] fix partial-round S-box inputs to leave `k`
free parameters with `d = 3^{R_P + R_f1 − 24 + 2k}` at width 24 and exponent 3; and the binary
field model exploits that an affine form in `v` variables has at most `(v+1)·wt₂(α)` terms after
exponentiation. All of it is slicing and substitution — the Dixon engine itself sees nothing but
square systems and degree bounds.

### 1.2 The arithmetic estimates (Table 3 and the cost models)

For the five GSR CICO-k slices of [BTA26] over `p = 2130706433` (width 24, exponent 3), the paper
estimates `log₂` bit-operations per slice at `ω = 2.37`, against the reference's own models:

| Instance | (R_f0, R_P, R_f1) | d | SyCZ [BTA26] | Dixon [SC26] | GB + FGLM | Ours |
|---|---:|---:|---:|---:|---:|---:|
| CICO-3 | (1, 18, 4) | 81 | 55.67 | 44.30 | 62.01 | **42.99** |
| CICO-4 | (1, 16, 4) | 81 | 106.39 | 61.69 | 81.03 | **57.71** |
| CICO-5 | (1, 14, 2) | 9 | 106.39 | 45.67 | 53.27 | **41.28** |
| CICO-6 | (1, 12, 1) | 3 | 106.39 | 33.96 | 39.86 | **31.77** |
| CICO-7 | (1, 10, 1) | 3 | 207.83 | 39.97 | 46.14 | **36.14** |

The Dixon column is the full-matrix estimate of [SC26, Eq. (20)]; the last column is
attained by grid construction, a maximal-rank minor of order ≤ ρ, and a direct determinant
(App. D.1). Root extraction dominates CICO-3's estimate, the minor determinant CICO-4's, grid
construction CICO-5–7's. The dense GB model is the regular-sequence Macaulay count plus classical
cubic FGLM — a baseline the paper itself calls improvable; the Dixon column **estimates**,
nothing in this table was measured.

### 1.3 The measured solving times (reduced-round, all of them)

| Instance | Schedule | Field | Hardware, threads | Dixon (paper) | Comparand (paper) | Paper table |
|---|---|---|---|---:|---|---|
| Family S/4 CICO-2, Poseidon w4 | F–P⁴–F, d=729 | 2³¹−2²⁴+1 | Ryzen 9 7945HX, 1 / 16 | **1.58 / 0.46 s** | 11 s, Villard [BH26], Xeon 5218, 1 | 5 |
| Family S/5–S/8 | R_P = 5…8 | 2³¹−2²⁴+1 | same | 14.15/2.21, 94.95/11.86, 647.12/64.82, 4743.74/294.31 s | 74, 445, 3063, 19080 s | 5 |
| GSR CICO-3, Poseidon w24 | (1,18,3), d=27 | 2³¹−2²⁴+1 | Ryzen 9 7945HX | **19.6 s** | 1772 s DRSolve[SC26]; 38329 s Magma 2.29-7 | 4 |
| GSR CICO-4 | (1,16,2), d=9 | 2³¹−2²⁴+1 | same | **39.4 s** | 631 s; 1836 s | 4 |
| GSR CICO-6 | (1,12,1), d=3 | 2³¹−2²⁴+1 | same | **2.5 s** | 16 s; 24 s | 4 |
| GSR CICO-7 | (1,10,1), d=3 | 2³¹−2²⁴+1 | same | **58.9 s** | 1563 s; 660 s | 4 |
| Poseidon1 bounty CICO-2 | (6,6) | bounty params | 2×Xeon Gold 6240, 32 thr | **22.39 h, 235.6 GB** | 41 h, 128 cores [BH26] | 6 |
| Poseidon2-31k CICO-2 | (6,4), w16, d=3 | 2³¹−2²⁴+1 | same | **0.46 h, 31.5 GB** | 2.60 h, 120 thr, 10 TB [BBB+26] | 6 |
| Poseidon2-31m CICO-2 | (6,1), w16, d=5 | 2³¹−1 | same | **7.40 h, 386.1 GB** | 40 h, 1000 cores, 5.4 GB [BBB+26] | 6 |
| CICO-3 prime, Poseidon w6 | degrees (27,21,21) | 1073741831 | Ryzen 9 7945HX, 1 | **29.833 s** | Magma 241.7 s | 13 |
| CICO-3 prime, aux. vars | degrees (3,9,9,9) | 1073741831 | same | **13.645 s** | Magma 339.6 s | 13 |
| CICO-3 binary toy Poseidon2b w16 | F–P–F, degrees (7,7,7,7) | 2⁸…2¹²⁸ | Ryzen 9 7945HX, 16 | **5.869 / 7.921 / 12.736 / 16.785 / 36.967 s** | Magma 15.85 / 44.04 / 135.07 / 465.85 / 629.18 s | 13 |
| Dense bivariate pairs | d = 64/128/192 | 1e9+7 | Ryzen 9 7945HX, 1 | **0.183 / 1.129 / 3.563 s** | 0.773 / 5.088 / 15.919 s, Villard [BBHN26] | 1 |
| Dense bivariate pairs, unequal | 64/32…192/128 | 1e9+7 | same | block 0.082–2.608 s | 0.216–7.997 s | 16 |
| MQ ablation n=5…8 | quadratics | 65537 | Ryzen 9 7945HX, 1 | projection and Schur gains, §1.1 #2–3 | full construction | 10–11 |
| Uniform-degree curves n=3–5 | d ≤ 20 | 536870923 | Ryzen 9 7945HX | Dixon **slower than Magma's GB** on the larger MQ systems; faster than DRSolve[SC26] everywhere | Magma 2.29-7 | Fig. 1 |

The one comparison the paper loses: Figure 1's larger MQ systems, where Magma's lex Gröbner basis
is still faster than Dixon elimination — the paper says so and plots it. Everything else in the
tables is a Dixon win over the comparand it names, and Table 5's and 6's comparands are the
published resultant attacks this route replaces, not Gröbner bases.

## 2. What the Lean formalization covers

The `lean/` project in the artifact snapshot (Lean 4.31.0 + mathlib, nine modules) formalizes
**Theorem 1 and its counting chain only**: the ballot/Fuss–Catalan support counts
(`DixonBallot`, `DixonSupport`), the finite-sum formulas (6)–(7) (`DixonCounts`), the cancellation
matrix and divided differences (`DixonColumns`), bounded ideal membership, the Macaulay quotient
dimensions (`GenericSupport`), the generic rank bound (`DixonRank.generic_rank_bound`), the
specialization argument that extends it to every field (`DixonSpecialization.universal_rank_bound`,
`central_rank_bound_explicit`), and one generic Schur-core block-determinant identity
(`LinearAlgebra.schur_core`). **Not covered:** the sharpness family for three equations (Cor. 1),
the quadratic counts (Cor. 2), the candidate construction and its degree budget (Prop. 2), the
compression cost (Prop. 9), everything bivariate (Prop. 4, Thm. 4), the Poseidon models, and all
experiments. The paper's AI disclosure (Claude Fable 5 on the rank formula, GPT-6 Astra on
implementation and Lean) is recorded here because provenance notes in this repository name such
assistance when the source does.

## 3. Provenance

Recorded in [`external-provenance-policy.md`](external-provenance-policy.md) §2 with the access
date and pinned SHAs: **DRSolve** (`drsolve/drsolve`, `9ab09ac1`) is **GPL-2.0-or-later** —
`README.md:315` and SPDX headers agree; **the artifact snapshot** (`drsolve/dixon_improved`,
`c0d98c54`) carries **no licence file and no grant sentence**, so free use cannot be confirmed and
is recorded as an exclusion — reading is unrestricted and nothing is reused either way; the
**Villard comparator snapshot** inside it (`villard/`, source `daa8b60b`) is **GPL-3.0**
(`villard/LICENSE`); the **Poseidon2b reference parameters** (`poseidon/binary/`) are **MIT**
(Poseidon-Hash, 2025). Family S's matrix and round constants come from the public implementation
of [BH26] as retained by the artifact. Nothing from any of these enters the crate.

## 4. The ingredient map

| Paper ingredient | Zeebra today | Missing part and its cost |
|---|---|---|
| Univariate resultants, monic reduction, extended GCD | exists: `src/grobner/resultant.rs` `bivariate_resultant`, the Euclidean and half-GCD determinant kernels (#350, #1207) | — |
| Bézout matrix `B`, its inverse's Hankel moments in `Õ(b)` | the half-GCD machinery serves the moment computation, but no Bézout/Hankel path exists | a small wrapper over the half-GCD kernel: trivial matrix assembly, moment extraction by one extended-GCD pass |
| Villard spaced projection and matrix-fraction reconstruction (interpolant basis, [HNS19]-style) | missing | **the real new primitive.** An order-basis/interpolant-basis algorithm over `K[t]` built on the existing univariate fast arithmetic; a moderate project, the size of #1207 not the size of an engine |
| Dixon polynomial `∆` (n ≥ 3): divided differences of the cancellation matrix | the dense multivariate arithmetic exists; nothing Dixon-shaped | either the cached suffix-minor recursion (B.2) or the grid evaluation/interpolation route (B.3, which needs multivariate evaluation/interpolation on a lower set — missing) |
| Support counts, rank bound `ρ_{n,d}`, prescribed label sets | missing (pure integer counting, `O(n)` sums) | small: a table of the formulas (6)–(7) and the label construction (B.1); this is what #2483's go rule wants first |
| Exact projected construction on a downward closure | missing; Zeebra's hash-map representation can filter terms, but no projection primitive | small–medium |
| Maximal-rank minor selection over `K(t)`, Schur compression, fast polynomial-matrix determinant | missing; overlaps #689 (polynomial-matrix determinants), which is open; evaluation/interpolation determinants are buildable from existing pieces | medium–large; the determinant is the known-hard item (#689, owner-gated by #1811) |
| Root finding, back-substitution, verification | exists: `resultant_points`, `poly::roots` | — |

For the **bivariate** half the missing pieces are one small wrapper and one moderate algorithm; for
the **multivariate** half the map is exactly the input #2483 asked this note for, and its heavy
item (#689's polynomial determinant) is already on the board with an owner gate.

## 5. The reproduced comparison: family S/4

The smallest instance the paper reports, chosen because it is the entry row of Table 5 and its
systems are two dense bivariate polynomials, the shape Zeebra's resultant route takes directly.
The pair was expanded from the artifact's own circuit generator and parameters
(`poseidon/cico2/generate.py` + `params.json`, family `single`, R_P = 4): initial state
`(0, 0, x, y)`, one initial MDS mix, rounds (0 full, 1–4 partial, 5 full), first two outputs
constrained to zero, over `p = 2130706433`. Both outputs are dense of total degree 729 — 266 815
terms each — and the independent scalar permutation check in the same scratch script accepts the
paper's two points `(43376031, 606202941)` and `(1127778097, 592194703)`. The expansion script
lives in the session scratch directory, not the repository; the pair file is its output.

Zeebra's route is `resultant_points` with the Euclidean kernel and early termination — the
configuration `docs/research/2480-resultant-recost.md` ranks as today's best, not the shipped
defaults, whose dense kernel this pair needs `(16/3)·729⁵ ≈ 1.1e15` products for by that note's
model. One worker and sixteen, this laptop, `767ff5b3`:

| workers | samples | sampling | interpolation | validation | root finding | back-sub + verify | route wall | points |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 6 576 | 15.49 s | 14.6 ms | 8.33 s | 43 ms | 76 ms | **23.98 s** | the paper's two |
| 16 | 6 576 | 2.15 s | 15.1 ms | 1.10 s | 44 ms | 81 ms | **3.42 s** | the paper's two |

The eliminant has degree 6 561, exactly the paper's `DI = 3^{R_P+4}`; 6 576 samples is 15 past
the true degree, so the early stop held. Both arms return **exactly** the paper's two solutions,
so the solution sets agree. The validation column is the known dense cost (#2480 §2.1): eight
off-domain dense determinants at order 1 458, a third of the one-worker wall.

Against that, the paper reports **1.58 s at one thread and 0.46 s at sixteen** for the same
instance on a Ryzen 9 7945HX (their hardware, single runs). The authors' code was built natively
for this laptop from the snapshot source (`solver/`, `9ab09ac1`, no LTO) against FLINT main
`4c9eadc8` with GMP/MPFR from a scratch micromamba environment, and run on the committed
`single-rp4.drc` circuit with the paper's own invocation (`--circuit … --threads N --time`):

| threads | resultant | roots + backsub | total wall | points |
|---:|---:|---:|---:|---|
| 1 | 0.487 s | 0.016 s | **0.505 s** | the paper's two |
| 16 | 0.129 s | 0.016 s | **0.147 s** | the paper's two |

1464 sampling points in one attempt, eliminant degree 6 561, 33 MiB peak at one thread (63 MiB
at sixteen) — the paper's own machinery reproducing its Table 5 row on this laptop. The paper's
1.58 s bundles the circuit-file generation its protocol counts, and its build is the November
DRSolve with an older FLINT, so the two single-thread figures are the same run to within
measurement protocol, not a hardware verdict. (The snapshot's static Linux x86-64 binary also
runs here under QEMU but ~10³× slower, so it was not used.) Both solution sets are the paper's
two points, which is the agreement the reproduction checks for.

The ratio to take away is **Zeebra's route is 47.5× the paper's at one worker and 23.3× at
sixteen, same machine, same pair**. The gap decomposes into the structural one — their route
samples `Õ(b)` inverse-Hankel moments per point against our `≈0.26·(2b)²` remainder-sequence
products per sample (§1.1 #4), with the eliminant degree known up front from the pair's
structure, where the shipped route discovers it by early termination against a 2×-loose Bézout
bound — and the two known-fix items #2480 already ranked first (the kernel default; the
dense validation, worth 8.3 s of the 24 s here). The prototype's go rule in §6 is written against
that gap.

## 6. The decision

**A prototype issue for the bivariate Bézout–Hankel eliminant, with the go rule fixed before
measurement** — filed as #2528 and linked from here. The rule, as written there: on the S/4 pair
of this note (the instrument row, 266 815 terms, eliminant degree 6 561), the projected count is
`T = 2⌈D_res/ν⌉ + 1 ≈ 1 459` sampling points — the eliminant degree `D_res` is known up front
from the pair's structure, and the paper's measured `ν = max{min(6,d), ⌊d^{1/3}⌋} = 9` for
`d = 729` — of `Õ(b)` moment work per point, plus a `ν^ω·T ≈ 7e5` reconstruction: about three and
a half orders of magnitude under the shipped route's
measured 3.6e9 sampling products and 8.2e9 validation products on the same row; a build is
justified only if the prototype's measured eliminant on this row, same worker count, is at most
**one quarter** of the shipped route's one-worker eliminant wall — the sampling, interpolation
and validation stages, 23.83 s of the 23.98 s route — with the
verified points still the paper's two. The stricter-than-the-paper's bar (their 4.2–4.5× was
against their own Sylvester route on dense random pairs) is deliberate: the prototype must beat
the route it would replace on the row that matters, and #2480's ranked fixes — the kernel default
and validation on the sampling kernel — are cheaper and land first either way.

The **multivariate** half is #2483's question, which this note unblocks: its go rule can now be
written from §1.1's counts (full size, rank bound, Schur core per (n, d)) and §4's map, with
#689 as the gating determinant and #1811 as the owner gate.

## 7. What the paper does not give Zeebra

- **No full-round claim.** Every Poseidon figure is a reduced-round CICO instance; the paper's
  contribution to security is that the challenge instances fall to *this* elimination faster than
  to the previous resultant attacks, not that any full-round parameter set moves.
- **No comparison against a fast F4 engine.** Magma is the only Gröbner comparand, and it loses
  the GSR rows by 13–2000×; how the Dixon route stands against Zeebra's own F4/FGLM on the same
  slices is exactly the unmeasured question — #2480 §4's counters (the resultant beats
  grevlex+FGLM by 18–364× on synthetic pairs shaped like the slice rows) bound the likely answer
  but do not settle it.
- **Nothing past the go rule.** The construction is not in Zeebra, and this note files the
  prototype rather than building it.

## 8. Provenance of this note

Rows and figures: the paper's tables are quoted with their numbers; the Zeebra figures are the
runs of §5 at `767ff5b3` on the machine named in the header, the pair expanded by the scratch
script from the artifact's generator as described. The instrument `examples/dixon_poseidon_row`
(`# Owner: #2429` in `Cargo.toml`) is added and retired within this PR; `a8ba71cd` added it and
`767ff5b3` is the commit the figures were measured at. Earlier notes this one builds on: [`2480-resultant-recost.md`](2480-resultant-recost.md)
(the shipped route's stage costs and the ranked fix list),
[`resultant-elimination.md`](resultant-elimination.md) (the route's history),
[`external-comparison-protocol.md`](external-comparison-protocol.md) §10 (publication bounds).
