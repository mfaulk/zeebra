# Support-minors linearisation with Wiedemann against the basis route on MinRank: the screen (#1790)

**Verdict:** pending: the rule below is declared; no count or time has been read.

**Status:** rule declared before any count, cost or time was computed, 2026-12-10.

## 1. The rule, declared before any number was read

**Question.** On #1789's planted MinRank pencils, does solving the support-minors modelling by
linearisation at degree b ≤ 2, with Wiedemann on the linearised system, cost at least 3× less
than Zeebra's basis route, at the largest size the basis route completes on this laptop?

**Source.** Bardet, Bros, Cabarcas, Gaborit, Perlner, Smith-Tone, Tillich, Verbel, *Improvements
of Algebraic Attacks for Solving the Rank Decoding and MinRank Problems*, ASIACRYPT 2020, LNCS,
pp. 507–536 (doi:10.1007/978-3-030-64837-4_17; title, venue and pages checked against
Crossref), read in full as arXiv:2002.08322v4. It is not ePrint 2020/1022, which is another
paper. The
linearisation at degree b multiplies the support-minors equations by the monomials of degree
b − 1 in the linear variables (§5.2); the number of independent rows is Heuristic 2, eq. (22);
the route applies when b < r + 2 and eq. (23) holds; its cost is eq. (24),
O(K(r + 1) · (C(n, r) C(K + b − 1, b))²), by Wiedemann. The paper's pencil is homogeneous in
K matrices. #1789's is affine, M0 + Σ x_i M_i, which is the homogeneous pencil in K + 1 matrices
with x0 = 1, so every formula is read at K' = K + 1, and fixing x0 and the last maximal minor
to 1 moves one column to the right-hand side.

**Instances.** `tools/minrank_corpus.py`'s `sm` rows at GF(32003), seed 1, square (m = n). For
r ∈ {2, 3} and n from r + 3 upward, two pencils per (n, r):

- **b = 1:** the largest K with a unique planted solution (K < (m − r)(n − r)) at which eq. (23)
  holds at b = 1.
- **b = 2:** the largest such K at which it holds at b = 2 and not at b = 1.

A ladder stops at the first rung the basis route does not complete, or at n = 14, the
generator's bound. K is fixed by the formulas alone, before anything is built or timed.

**Counted (no solver built).** For each row and b ∈ {1, 2}: the linearised system's rows,
columns and nonzeros, counted on the matrix built from the generator's own equations; the
predicted rank (eq. (22)); and, at the smallest b ≤ 2 at which the system linearises, the
predicted Wiedemann cost: 3N sparse matrix–vector products (2N for the sequence, N to recover
the solution) on an N × N operator with the system's mean row weight w, **3 · N² · w**
multiply-adds, N the column count. Berlekamp–Massey (O(N²)), the preconditioning and choosing
N independent rows are not charged; each omission favours the counted route.

**Rate.** One-core sparse matrix–vector product over GF(32003) (32-bit entries, 64-bit
accumulation, one reduction per row), on a random matrix with the largest row's mean weight,
in cache. Two calibration runs, before and after the measured rows; the slower is the rate *r*.
It is a laptop rate, not a bench-host one. The costs are also read at *r*/4.

**Measured.** Zeebra's grevlex basis of the same `sm` row, one worker, release build, one
process, in two arms: `F4Options::default()` (the route as shipped) and the same with
`GradedEngine::Conventional` forced (what #1850's off-by-default switch sends these rows to).
The comparand is the **faster** arm. Three repetitions, interleaved, median; one repetition
above 30 s; a 600 s wall per attempt. Every basis must vanish at the planted point. On these
rows a unique solution makes the reduced basis linear, so the basis is the point.

**Decision.**

- **Proceed to a prototype (item 2)** if, at the largest rung the basis route completes on some
  ladder, that rung linearises at b ≤ 2 and its predicted Wiedemann cost is at least 3× below
  the basis route's median at *r* and at *r*/4.
- **Defer to the bench host** if it is at least 3× below at *r* only.
- **Reject (item 3, a stop record)** otherwise, recording for each ladder the predicted cost
  against the measured wall at every rung, and the rung, if any, where the ratio would cross 3×
  on the trend of the measured walls.
