# The modified Villard resultant on reduced-round Poseidon: the claims, the confirmed degree profile, and the paper's R_P = 4 row beside Zeebra's bivariate route (#2430)

**Verdict:** reference. The paper adapts Villard's bivariate-resultant algorithm to the Poseidon
setting where the ideal degree `DI = d^{2RF+RP}` sits far below the Bézout bound `δ²`: `DI/m`-sized
sampling of a structured Sylvester inverse block per point, a matrix-fraction recovery, and
`Õ(DI·δ^{1−1/ω})` time; the authors' own `ubot` mode confirms their Conjecture 2 degree profile at
two rows. On the family S/4 row (the same pair `2429-dixon-resultants.md` (moved out in #2534) §5 expands) both routes
return the paper's two points and the eliminants agree up to the unit `λ = 1718723595`; the paper's
code takes **2.44 s** at one worker where Zeebra's route takes **24.84 s** on the same laptop, a
10.2× gap that decomposes into a 5.2× per-sample kernel (`0.48 ms` NTL half-GCD resultant against
`2.5 ms` Zeebra Euclidean at order 1 458, Zeebra's own half-GCD kernel engaging only above 2 048),
the 8.3 s of off-domain validation the paper's route has no analogue for, and the 9.2× sample count
from knowing `DI` up front — every item already named in `2480-resultant-recost.md`'s ranked list or
in #2528's go rule. The decision is a **stop record**: the paper's genuinely new primitive is the
fraction-reconstruction recovery, the same missing piece #2528's Bézout–Hankel prototype already
scopes, and its Sylvester variant here adds no new issue; #2528's context is amended instead.

**Measured at:** instrument commit `a5848560` (this PR carries it and retires the instrument),
2026-12-27, on the macOS 15.7.3 arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with other
agents' builds; `--release --features research-work`, `RUSTC_WRAPPER=""`. **Every wall below is a
development figure**; the bench host owes the pinned read. The paper's own figures were taken by its
authors on their hardware and are quoted as such, with table and page.

The paper is Antoine Bak and Maël Hostettler, *A Better Bivariate Resultant Attack on Round-Reduced
Poseidon*, read in its **ToSC 2026(4)** published version (32 pages, DOI `10.46586/tosc.a3c39qrd0z5o`,
received 2026-08-27, accepted 2026-11-19, final 2026-11-25, CC BY 4.0), the copy
`scripts/fetch-eprint 2026/1905` serves, sha256
`1d453a804a33029ed912705969507290d566619a63ed46e3dd079cf4a38499a5`. The ePrint entry (published
2026-09-07, revised 2026-11-20) was read too, from the Internet Archive snapshot of 2026-09-18
(sha256 `e77758ca8849db899d1c94f64c1f945a085342e04fc3ea9271be69601723d6e0`), to note what the
November revision changed (§1.5). All 32 pages were read from the PDF; equations and tables are cited
by their paper numbers. The implementation snapshot is `AntoineBak/PoseidonCicoTwo` at `b77a66c8`
(§3).

Scope follows #668: the computational algebra is evaluated; no attack code or cipher model enters
the crate, and third-party code stays out either way. Nothing below is taken from the paper's text
beyond what a citation needs; the tables quote figures and name their paper tables.

## 1. The claims, separated

The paper makes three kinds of claim: the algorithm and its cost model (§1.1), the structural
analysis that justifies the point count (§1.2), and the measured solving times on reduced-round
Poseidon (§1.3), plus the asymptotic comparison (§1.4). All the Poseidon work is **reduced-round**;
the only full-round statement is an estimate, and the paper says so.

### 1.1 The modified Villard algorithm and its stated cost

The modelling is the [BBB+26] lineage: input `(X, Y, 0, …, 0)` makes two output equations
`P(X, Y), Q(X, Y)` of total degree `δ = d^{RF+RP}`, and the ideal `⟨P, Q⟩` has degree
`DI = d^{2RF+RP}` ([BBB+25]'s bound, the observation of [BBB+26]). Theorem 2 pins the connection the
whole route hangs on: when the X-leading coefficients of `P, Q` are coprime,
`deg(Res_X(P, Q)) = DI` (a consequence of [BKM05, Prop. 5]).

Algorithm 1 adapts Villard [Vil18] by replacing its `4δ⌈δ/m⌉ + 1` evaluation points with
`npoints = 2⌈DI/m⌉ + 4⌈√(2DI)⌉ + 2m + 1`, `m = δ^{1/ω}`: evaluate `P(X, y_i), Q(X, y_i)` at
`npoints` points `y_i` in geometric progression; per point compute the **bottom-left** `m×m` block
`H_i = Π_bot S(P(X,y_i), Q(X,y_i))^{-1} Π_left` of the Sylvester inverse; recover a matrix fraction
`H(Y) = D(Y)^{-1}N(Y)` by FractionReconstruction (the denominator in Popov form); return
`R(Y) = Polydet(D(Y))`, which is `λ·Res_X(P, Q)` under Heuristic 2. The stated costs: the block
computations `O(M(δ) log δ)` per point, the recovery and determinant
`O(m^ω · M(npoints) log npoints)`, together `O(δ^{1−1/ω} M(DI) log(DI))` (Eq. 1). For Poseidon the
evaluation step is the symbolic trick: evaluating `P(X, y_i)` **is** evaluating the permutation with
one coordinate symbolic, `O(M(δ))` per point, `O(M(δ)·DI/δ^{1/ω})` in all (Eq. 2) — the `δ²` input
term of the generic case disappears because `P, Q` are never materialized — and memory is
`O(npoints·m²) = O(DI·δ^{1/ω})` (Eq. 3). The overall claim is `Õ(DI·δ^{1−1/ω}) =
Õ(d^{(3−1/ω)RF + (2−1/ω)RP})`, which beats the designers' `d^{2(RF+RP)}` resistance bound whenever
`RP > (ω−1)RF`. With `τ` threads the two for-loops parallelize but the recovery does not; taking
`m = (δ/τ)^{1/ω}` gives speedup `τ^{1−1/ω}`, and a parallel `m×m` matrix multiplication would give
`τ` (`Õ(DI δ^{2/3}/τ)`).

### 1.2 The structural analysis

Why **bottom-left**: Theorem 3 says the shifted Popov form (shifts `(2δ, …, 2, 1)`) of the Sylvester
matrix `S_X(P, Q)` has the shape `U(Y)·S_X = [I, H; 0, F]` where `F(Y)`'s rows represent the
polynomials of the ideal whose leading monomials lie in the **bordering in Y** `F_Y(I)` of the
grevlex initial ideal, so the bottom-left block of `S_X^{-1}` is the bottom-left block of
`F(Y)^{-1}U_bot(Y)` with `f_s = u_s P + v_s Q`. Under stability (Definition 4, always reachable by a
generic coordinate change, Theorem 4) the border has `|F_Y(I)| ≥ √(DI/2)` rows (Lemma 1). The
Remark 2 asymmetry is load-bearing: the bottom-*right* block would carry `deg(v_s) ∼ δ`, sending the
count back up to `δ²`. Two heuristics make the fraction reconstruction work, both justified for
random matrices of the same degree profile (App. C): Heuristic 1 bounds the fraction degrees by
`DI/m + √(2DI)`, which sizes `npoints`; Heuristic 2 says `det(D(Y)) = λ·Res_X(P, Q)`.

Conjecture 2 refines the degree budget of `U_bot Π_left`: for `i ≤ ⌊√(2DI)⌉` the degree of the i-th
column is at most `i − 1 + g(d, Rf1, Rf2, RP)⁺` with
`g = ⌊√(2DI)⌉ − 2·d^{RF} − (d−1)·RP·d^{Rf1} + 1` (`RF = Rf1 + Rf2`), stated to hold whenever the
ideal has *vanilla Gröbner stairs* (the `DI` lowest grevlex monomials). The paper verifies it
experimentally (Fig. 3) for `d = 3` with `2(Rf1+Rf2)+RP ≤ 11`, `d = 5` with `≤ 7`, `d = 7` with
`≤ 6`. **I re-ran the authors' own `ubot` mode on two rows and the profile matches the formula
exactly**: `(Rf1, Rf2, RP) = (1, 1, 4)` gives `DI = 6561`, `m = 115` rows, maximum column degree
`188 = (m−1) + 74`, and `g = 115 − 2·3² − 2·4·3 + 1 = 74`; `(1, 1, 5)` gives `DI = 19683`,
`m = 198`, maximum `348 = 197 + 151`, and `g = 198 − 2·3² − 2·5·3 + 1 = 151`. Vanilla stairs held
in both runs. Conjecture 1 extends the same algorithm to generic systems conditioned on
`deg(Res) ≤ D` in time `Õ(max(δ², D·δ^{1−1/ω}))`, where the `δ²` term is the unavoidable input size.

### 1.3 The measured solving times (Table 3, all reduced-round)

`p = 2³¹ − 2²⁴ + 1 = 2130706433`, width 4, `d = 3`, `RF = 2` (`Rf1 = Rf2 = 1`), single-threaded on
a Cascade Lake Xeon 5218 (16 cores, 2.4 GHz, 128 GB), evaluation-interpolation and Villard on the
PML library, the Gröbner arm Magma's `Variety` plus FGLM:

| R_P | GB (Magma) T, M | Eval.-Inter. T, M | Villard T, M |
|---:|---|---|---|
| 4 | 1d3h, 4.6 GB | 13 s, 0.006 GB | **11 s**, 0.1 GB |
| 5 | — | 3m39s, 0.01 GB | **1m14s**, 0.46 GB |
| 6 | — | 43m14s, 0.017 GB | **7m25s**, 2.4 GB |
| 7 | — | 8h05m, 0.046 GB | **51m03s**, 10.8 GB |
| 8 | — | 2d7h, 0.22 GB | **5h18m**, 50 GB |

The paper's own reading: Villard wins from `R_P ≥ 4`, the gap grows with the rounds (≈ 10× at
`R_P = 8` against the ≈ 32× the cost models predict — "a constant overhead close to 4 or 5"), and
memory is Villard's bottleneck, 50 GB at `R_P = 8`.

### 1.4 The asymptotic comparison (Table 2) and the bounty runs (Table 4)

At `ω = 2.81` (Strassen), `RF = 8`, width 8, first full round skipped (`DI = d^{14+RP}`,
`δ = d^{7+RP}`), the paper's route breaks the most rounds on every column of Table 2: on the 128-bit
`d = 3` column it reaches `R_P = 32` in `2^127` against `2^124`/`2^126`/`2^126` for the Gröbner,
evaluation-interpolation and Guess & GCD comparands, and it estimates the full instance
(`R_P = 41`) at `2^151` against the `2^128` generic bound. No attack below 256-bit security breaks
the full-round instance at `ω = 2.81`; at the designer-conservative `ω = 2` the 256-bit `d = 3`
instance is estimated at `2^245`, and a 384-bit-security full Poseidon (`p ∼ 2^192`) at `2^381` with
`ω = 2.81` — an estimate, not a computation, and the paper's conclusion proposes the revised
designer bound `C_res2 = d^{2.5(RF−1)+1.5RP}`, better than the previous `d^{2(RF+RP−1)}` when
`RP > RF−1`. The bounty rows (Table 4, Ethereum initiative instances on Poseidon1; the paper's
runs on a single AMD EPYC 9354, 128 cores, with NTL + PML, the one flagged run also on an H100 with
CUDA polynomial-matrix multiplication):

| problem | rounds R_F(r_F), R_P(r_P) | compute | time | source |
|---|---|---|---:|---|
| CICO-2 | 6(1), 6(0) | 128 CPU cores | 1d17h | the paper |
| CICO-2 | 6(1), 7(0) | 128 CPU cores | 21d5h | the paper |
| CICO-2 | 6(1), 8(0) | 96 GPUs | 7h | [SV26] |
| CICO-2 | 6, 10 | — | no public information yet | — |
| ZeroTest | 6(2), 7(2) | 4 GPUs | 10h27m | [SV26] |
| ZeroTest | 6(2), 8(2) | 4 GPUs | 2d2h | [SV26] |
| ZeroTest | 6(2), 8(0) | 128 CPU cores | 3d5h | the paper |
| ZeroTest | 6(2), 9(1) | 128 CPU cores | 3d13h | the paper |
| ZeroTest | 6(2), 10(2) | 28 GPUs | ≈ 2d16h† | [SV26] |
| ZeroTest | 6(2), 10(1) | 552 CPU cores + 1 GPU | ≈ 5d + 9h30m∗ | the paper |
| ZeroTest | 6(2), 11(2) | 28 GPUs | ≈ 8d† | [SV26] |
| ZeroTest | 6(2), 12(2) | 28 GPUs | ≈ 24d† | [SV26] |

(∗ preemptable heterogeneous cluster, the first-phase timing approximate; † the [SV26] authors
lost the logs, times approximate.) The paper concedes the [SV26] GPU route beats it on the CICO-2
bounty rows because its own growth in full rounds is `d^{2.66RF}` against `d^{RF}`, it can skip
only one full round there, and its recovery stage is not GPU-friendly.

### 1.5 What the November revision changed

Diffing the 2026-09-07 ePrint against the ToSC final (all 383 non-equal blocks reviewed): **nothing
algorithmic moved** — Algorithm 1, the conjectures, and the Table 2/3 numbers are identical. The
changes are presentation and scope: Hostettler's affiliation filled in (LIX); a notation sentence in
the abstract; a new §3.4 paragraph on the evaluation-interpolation memory trick; Theorem 2's
attribution moved from [Laz85] to [BKM05, Prop. 5]; §5.1's Gröbner discussion expanded (the weighted
graded-lex basis computation, Eq. (4), the [BNSED22] HNF-based FGLM estimate); a new conservative
`ω = 2` paragraph (the `2^245` figure); §5.2's constant-overhead and memory-bottleneck discussion;
Table 4 gained the three [SV26] ZeroTest rows and the lost-logs footnote; acknowledgments added;
references reformatted with editors and DOIs ([ZSVD26] upgraded from ePrint to CRYPTO 2026,
[GKK+26] to CiC 2(4):15); and Appendix B was restructured from a structure-theorem proof to the
border-shape lemma the ToSC text actually uses.

## 2. The ingredient map

| Paper ingredient | Zeebra today | Missing part and its cost |
|---|---|---|
| Univariate resultants per sample, `O(M(δ) log δ)` | exists: the Euclidean and half-GCD determinant kernels (#350, #1207), but the half-GCD kernel engages only above order 1 536 (8-byte) / 2 048 (4-byte); the S/4 row's order is 1 458 | the kernel default, ranked first in `2480-resultant-recost.md` §5 |
| The `DI`-sized sample count | the shipped route samples against the `2d²` Bézout bound and discovers the true degree by early termination — which lands at `DI + 15` samples on this row; `DI` itself is not read off the input's structure | the degree stop, ranked second in `2480-resultant-recost.md` §5; the point route's Bézout count is the shipped-route version of the same idea |
| Structured Sylvester inverse block per point (PML `structured_lzz_p`) | missing; the half-GCD kernel is the quasi-linear answer, `Õ(M(δ) log δ)`-shaped but a different object | already on the board as the #1206 standing (5–21× behind FLINT/NTL at degree 2¹⁶–2¹⁷) |
| Matrix-fraction reconstruction (interpolant basis, [BBHN26, Lem. 2]) and Popov-form denominator | missing | **the real new primitive** — the same item `2429-dixon-resultants.md` (moved out in #2534) §4 maps for the Bézout–Hankel route and #2528 scopes as its prototype |
| Polydet of the `m×m` Popov denominator | missing; overlaps #689 (polynomial-matrix determinants), which is open | already mapped there by `2429-dixon-resultants.md` (moved out in #2534); here `m = 31` and the code uses a randomized linear-solve determinant, no new technology |
| The symbolic permutation evaluation (never materialize `P, Q`) | the route takes the materialized pair and specializes by forward differences; the modelling is upstream of the route | outside the route's input contract; nothing to build |
| Root finding, back-substitution, verification | exists: `poly::roots`, `resultant_points` | — |
| Off-domain validation | Zeebra-specific: 8 dense determinants the paper's route has no analogue for (8.3 s here, a third of the wall) | ranked third in `2480-resultant-recost.md` §5 |

## 3. The reproduced row: family S/4

The smallest reported instance, Table 3's `R_P = 4` row, chosen because it is also the pair
`2429-dixon-resultants.md` (moved out in #2534) §5 expands and measured — two dense bivariate polynomials of total degree
729, 266 815 terms each, over `p = 2130706433`. The instance identity is established operationally:
the authors' code, run on this laptop, returns **exactly the pair's two points**
`(43376031, 606202941)` and `(1127778097, 592194703)`, and the eliminant degree 6 561 in both
routes.

The authors' code was built natively from the snapshot (single commit `b77a66c8`, NTL 11.6.0 with
the repo's own `patchNTL.sh` FFT-bound patch, PML 0.5, both at the pinned submodule revisions) with
two local build fixes noted in §7, and run single-threaded exactly as Table 3 does:

| run | wall | stage walls | degree | points | peak RSS |
|---|---|---:|---:|---:|---:|---:|
| `naive` (1,1,4) | **3.15 s** | — | 6 561 | the paper's two | — |
| `villard` (1,1,4) | **2.44 s** | 0.90 s block inverses (716 points, `m = 31`) + 1.53 s reconstruction & determinant | 6 561 | the paper's two | 167 MB |
| `naive` (1,1,5) | 45.4 s | — | 19 683 | one point | — |
| `villard` (1,1,5) | **15.7 s** | 6.63 s (1 272 points, `m = 51`) + 9.05 s | 19 683 | one point | 1.27 GB |
| `naive` (1,1,6) | 544.8 s | — | 59 049 | none | — |
| `villard` (1,1,6) | **109.7 s** | 40.7 s (2 294 points, `m = 82`) + 69.0 s | 59 049 | none: the instance has no F_p solutions | — |

The paper's Xeon figures are 11 s / 1m14s / 7m25s for the same villard rows — a consistent ≈ 4–5×
hardware ratio — and the villard-over-naive ratios agree closely (paper 1.18× / 2.96× / 5.83×, here
1.29× / 2.89× / 4.97×). The `R_P = 6` eliminant was checked against the definition: at three random
`y`, `res(y) / Res(P(X,y), Q(X,y))` is the constant `1286255096`, and the `naive` arm agrees on both
the degree and the empty solution set, so the no-solution outcome is the instance's, not the
algorithm's. The `naive` arm is the paper's own evaluation-interpolation, the same shape as
Zeebra's shipped route.

Zeebra's route is `resultant_points` with the Euclidean kernel and early termination — the
configuration `docs/research/2480-resultant-recost.md` ranks as today's best, not the shipped
defaults, whose dense kernel this pair needs `(16/3)·729⁵ ≈ 1.1e15` products for by that note's
model — at `a5848560`:

| workers | samples | sampling | interpolation | validation | eliminant wall | route wall | points | peak RSS |
|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 1 | 6 576 | 16.49 s | 15.1 ms | 8.31 s | **24.84 s** | 24.99 s | the paper's two | 104 MB |
| 16 | 6 576 | 2.16 s | 15.4 ms | 1.08 s | **3.27 s** | 3.40 s | the paper's two | — |

6 576 samples is 15 past the true degree, so the early stop held, exactly as in the Dixon note. The
eliminant agreement is checked **up to a unit**, not just on points: at `y = 0, 1, 2, 3, 4` the
ratio of the authors' villard eliminant to Zeebra's is the constant `1718723595` at all five points.
(The authors' resultant eliminates `x` and lives in `y`; Zeebra's arm eliminates variable 0 to
match. Both routes' solution sets are the paper's two points.)

The takeaway ratio: **Zeebra's route is 10.2× the paper's villard at one worker, same machine, same
pair — and 7.9× the paper's *naive* arm**, the route whose shape Zeebra actually ships. The gap
decomposes in §4; nothing in it is new to the board.

## 4. Step by step

| step | the paper's modified Villard (as built) | Zeebra's route (Euclidean + early termination) |
|---|---|---|
| input | the round structure evaluated symbolically at `(X, y_i)`, `O(M(δ))` per point; `P, Q` never materialized | the materialized pair (266 815 terms each), specialized per sample by forward differences |
| sample count | 716 = `2(⌈DI/m⌉ + m + ⌊√(2DI)⌋) + 2` with `m = 31` (the code's `cbrt(1.5·n·log n·log(1+n²/DI))` heuristic; the paper's Algorithm 1 states the safer `2⌈DI/m⌉ + 4⌈√(2DI)⌉ + 2m + 1` = 947 at this `m`) — `DI` known from the round structure | 6 576 = eliminant degree + 15, discovered by early termination against the `2d²+1 = 1 062 883` bound |
| per-sample kernel | structured Sylvester inverse block via PML `structured_lzz_p`, quasi-linear: 1.26 ms/point | Euclidean remainder sequence, `0.268·(2δ)² ≈ 570k` products/sample: 2.5 ms/point (the half-GCD kernel would engage only above order 2 048) |
| recovery | matrix-fraction reconstruction of the `m×m` bottom-left block (`pmbasis_geometric`) + randomized determinant of the Popov denominator by linear solving: 1.53 s | Lagrange/Karatsuba interpolation of the scalar eliminant: 15 ms |
| correctness | none beyond the run itself; the unit `λ` is left unfixed, and roots do not need it | 8 off-domain dense determinants: 8.31 s, a third of the one-worker wall |
| roots, back-substitution | `gcd(res, x^p − x)`, roots, per-root `gcd`: 42 ms | the same shape: 45 ms + 5 ms + 77 ms |
| memory | `O(npoints·m²)`: 167 MB here, the paper's known weakness (50 GB at `R_P = 8`) | 104 MB here |

The 10.2× gap is the product of three named items, not one mystery: **(a)** the per-sample kernel —
the authors' own `naive` arm, the same evaluation-interpolation shape as Zeebra's route, takes
0.48 ms/point with NTL's half-GCD resultant at order 1 458, where Zeebra's Euclidean kernel takes
2.5 ms/point, a 5.2× kernel gap at exactly the order where Zeebra's own half-GCD kernel (#1207) has
not yet engaged — that is #2480's ranked item 1 (the kernel default) and #1206's standing, at a
smaller degree than either note measured; **(b)** the validation — 8.31 s of dense off-domain
determinants with no analogue in the paper's route, #2480's known dense cost and ranked item 3; and
**(c)** the sample count — the paper samples 716 points against Zeebra's 6 576 because `DI` is known
up front, the shipped-route version of which is #2480's ranked item 2 (the degree stop). The
paper's villard beats its *own* naive by only 1.29× at this row: the 9.2× sample saving is largely
spent on a per-point structured inversion 2.6× dearer than the half-GCD resultant, plus the 1.53 s
recovery — which is the observation that makes the recovery primitive, not the structured inverse,
the load-bearing new ingredient at these sizes.

## 5. The decision

**A stop record, amending #2528 rather than filing a new issue.** The paper's new ingredient
relative to Zeebra is the matrix-fraction recovery of a `DI`-sized sample set — the same primitive
`2429-dixon-resultants.md` (moved out in #2534) §4 maps as missing for the Bézout–Hankel route and #2528 already scopes
as its prototype with a go rule fixed before measurement. This paper is that route in Sylvester
form: its `DI`-up-front sample count is the Bézout count #2528's go rule already prices, its
`npoints = 2(⌈DI/m⌉ + m + ⌊√(2DI)⌋)` and `cbrt` heuristic for `m` are now on record there, and
Conjecture 2's degree profile — verified here at two rows against the authors' own code — is the
degree budget that rule can cite. Nothing moves in `2480-resultant-recost.md`'s ranking: this row's
5.2× per-sample kernel gap is its item 1 at a smaller degree than it measured, the 8.3 s validation
is its known dense cost, and the sample count is its item 2 — and #689 gains nothing new, since the
Polydet stage here is an `m = 31`-order determinant by randomized linear solving, already mapped
there by the Dixon note.

## 6. What the paper does not give Zeebra

- **No full-round break.** The only full-round statement is the `2^381` estimate on the
  384-bit-security instance at `ω = 2.81`, explicitly not a computation; below 256-bit security the
  paper attacks reduced-round instances only, and says so.
- **Unproven heuristics.** Heuristic 1, Heuristic 2 and Conjecture 2 are justified for random
  matrices of the same degree profile and verified experimentally; the paper's open-problems
  paragraph asks for the proofs.
- **No comparison against a fast F4 engine.** The only Gröbner comparand is Magma's `Variety` plus
  FGLM, which loses by 3–4 orders of magnitude on the `R_P = 4` row; how the route stands against
  Zeebra's own F4/FGLM on the same slices remains the unmeasured question `2480-resultant-recost.md`
  §4 bounds on synthetic pairs.
- **No parallel recovery.** The stated `τ^{1−1/ω}` speedup applies to the sampling loops only; the
  multi-threaded implementation's GPU parts are bespoke CUDA, and the paper concedes the recovery
  stage is what keeps it off GPU clusters.

## 7. Provenance of this note

Rows and figures: the paper's tables are quoted with their numbers; the Zeebra figures are the runs
of §3 at `a5848560` on the machine named in the header, on the pair file expanded by the Dixon
note's scratch script (`/tmp/eprint3174/s4_pair.txt`, from the `dixon_improved` artifact's
`poseidon/cico2/generate.py` + `params.json`). The instrument `examples/bivariate_villard_row`
(`# Owner: #2430` in `Cargo.toml`) is added and retired within this PR; `a5848560` added it and is
the commit the figures were measured at. The authors' code was built at `b77a66c8` with NTL
`be43be35` (11.6.0) patched by the repo's own `patchNTL.sh` and PML `590e90d1` (0.5), two local
build fixes applied and noted in
[`external-provenance-policy.md`](external-provenance-policy.md) §2: `NTL::set` qualification at two
call sites (the libc++ ambiguity a Linux build does not see) and a five-line dump of the eliminant's
values at `y = 0..4` for the §3 up-to-unit check. The `ubot` runs of §1.2 are the unmodified `ubot`
mode. Earlier notes this one builds on: `2429-dixon-resultants.md` (moved out in #2534) (the
same pair, the Bézout–Hankel map and #2528's go rule),
[`2480-resultant-recost.md`](2480-resultant-recost.md) (the shipped route's stage costs and the
ranked fix list), [`resultant-elimination-findings.md`](resultant-elimination-findings.md) (the route's history),
[`univariate-primitives-comparison.md`](univariate-primitives-comparison.md) §4 (#1206's standing).
