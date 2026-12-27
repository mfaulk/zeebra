# ePrint 2026/3150, Suo–Liu–Chen–Wang on the complexity of F4 for MQ: both engines' matrices by degree on homogeneous MQ, against the Macaulay count and the paper's bounds, across characteristics (#2425)

**Verdict:** reference. Conventional F4 is the paper's model, measured: on all 420 cells of #2479's corpus no round of either engine, or of msolve's two F4s, is above any of the paper's column, row or pair bounds where the bound's hypothesis holds (3,725 F4 rounds against the a priori bounds, 3,593 against the measured-ideal ones, none above); Theorem 3.5's pair bound is exact on every generic cell; F4's columns are the almost-revlex closure `|ℛ_d|` itself at `n ≤ 7` and 94–100 % of it above, its peak width 1.27–1.36 × 2^n at `n = 6..12` where the dense Macaulay width is 10–450× larger, and the slack in every other bound is the bound's. The signature engine builds matrices 0.45–0.9× as wide and 2.4–7.9× smaller in area, reducing 2,492 targets where F4 reduces 15,039 pairs at `n = 12`, which the model does not describe; msolve 0.12.0 as shipped is now that kind of engine. No count but the nonzeros moves with the characteristic on a generic cell — 31, 2^31 − 1 and Goldilocks give one F4 profile per `n`, 31 being 3 % sparser — but 30 % of the GF(31) cells leave the generic staircase, where the closure is not a bound and the paper's hypothesis ladder holds exactly; #2479's five odd seeds are one vanished pivot each. One Low issue ([#2511](https://github.com/mfaulk/zeebra/issues/2511)): for the identical pairs Zeebra's reducer choice reaches 1–14 % more columns than msolve's at the middle degrees.

**Measured at:** `377e2028` (the pushed commit whose tree built the instrument;
`homogeneous_mq_counts` release binary SHA-256
`638ec49b1c22b0fad165034fa0e62c40f3a49cdb82a1d622fab377e813b6a3fc`), 2026-12-26, on a macOS
15.7.3 arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with another agent's builds, rustc
1.95.0; `--release --features research-sigf4` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker; msolve 0.12.0 (Homebrew). **Counts are the
result.** The `call_ns`, `wall_ns` and `peak_rss_bytes` fields in the records are development
figures and no timing is published here.

M47 package B. The paper is Haohai Suo, Guowei Liu, Shiyao Chen and Meiqin Wang, *On the
Complexity of the F4 Algorithm for MQ Systems*, IACR ePrint 2026/3150, 140 pages with appendices
and a Lean formalisation; the copy read is the one `scripts/fetch-eprint 2026/3150` serves,
imported from the owner's download on 2026-12-26. Page, theorem and table numbers below are the
PDF's. Scope follows #668: the computational algebra is evaluated; no attack code is carried.
The companion read is [`2431-solving-degree-bounds.md`](2431-solving-degree-bounds.md) (Di
Muzio–Semaev, the solving degree and pair criteria on a wider panel); the corpus is #2479's
(`research/2479-homogeneous-mq/`).

The question (#2425): how large are the matrices F4 actually builds on generic square homogeneous
quadratic systems, degree by degree, against (a) the dense Macaulay count and (b) the paper's
column bounds, and does the answer depend on the characteristic?

## 1. What the paper bounds, exactly

### 1.1 The model

The paper's F4 (Model 2.1, Definition 2.2, pp. 5–6) is *degree-ordered homogeneous F4*: a basis
of homogeneous polynomials with pairwise nondividing leading monomials, pairs inserted by the
incremental Gebauer–Möller update with equal-lcm representatives, every pending pair of the least
lcm degree selected at once, two multiples per pair as initial rows, and symbolic preprocessing
run to closure: every monomial in the rows that is divisible by a maintained leading monomial gets
one reducer row. `𝒞_d` is the set of monomials appearing in the rows of the degree-`d` round, so
the round's matrix has `|𝒞_d|` columns; degree 2 is the input's own elimination with `N(m, 2)`
columns. The model processes **every** selected pair, zero reductions included (Theorem 4.3:
"Both bounds include all selected pairs and zero reductions"), which is the point at which it
differs from a signature engine (§4). Gebauer–Möller's three criteria are the only pair
criteria; there is no Hilbert-driven cap.

### 1.2 The column bounds, in increasing strength of hypothesis

`m` variables, `m` quadrics, `N(m, d) = C(m + d − 1, d)` the dense count of degree-`d`
monomials, `J` the grevlex initial ideal, `S_d`, `G_d`, `H_d` its standard monomials, minimal
generators and Hilbert function in degree `d`. `D = m` is the last degree with `H_d > 0` and
`E = ⌊m/2⌋` the last one after setting `x_m = 0`.

| bound | statement | hypothesis | where |
|---|---|---|---|
| `N(m, d)` | the ambient count; the dense Macaulay matrix of degree `d` has this many columns, `N(m, m + 1) = C(2m, m + 1) = O*(4^m)` at the degree where generic quadrics finish | none | p. 1, Corollary 3.14 |
| `V_d ≤ |𝒜_d|` | `|𝒞_d| ≤ V_d = rk(max 𝓔_d)`, the grevlex rank of the largest seed `x_k v`, `v ∈ G_{d−1}`, `k < maxvar(v)`; and `|𝒞_d| ≤ |𝒜_d|`, the shadow of the largest standard monomial of degree `d − 2` under the quadrics (eq. 3.4) | `J` strongly stable (Definition 3.2); measured, from the initial ideal | Theorem 3.5, Proposition 3.8, Corollary 3.9 |
| `B_d` | `|𝒞_d| ≤ N(m, min{d, E + 2})` | `R_{m−1}/I^{(m−1)}` Artinian with cutoff `E` | Corollary 3.11 |
| `L_d` | `|𝒞_d| ≤ N(m, 2 + min{d − 2, m − d + 2})`; peak `O*((3√3/2)^m)`, exponent 1.377 | `H_d = C(m, d)` and `x_m` a strong Lefschetz element; generic in characteristic zero (Lemma 3.12) | Corollary 3.14 |
| `|𝓛_2(d)|` | the lattice-path envelope with excess 2, `O(m 2^m)` uniformly in `d` | `J` the almost-revlex staircase with Hilbert series `(1 + z)^m` (the Moreno-Socías prediction for generic forms in characteristic zero) | Theorem 3.22 |
| `|ℛ_d|` | the closure of the seeds under every admissible reducer step; `𝒞_d ⊆ ℛ_d ⊆ 𝓛_2(d)`, and `ℛ_d = ∅` above `m + 2` | the same | Definition 3.18, Theorem 3.23 |

and from below, `W = max_d |𝒞_d| ≥ |G_d| ≥ H_{d−1} − H_d` for every `d` (Proposition 3.24: a
drop in the Hilbert function forces that many distinct pivot columns into one matrix), with the
explicit constants of Corollary 3.26 for `m ≥ 5`: `2^m / 32 ≤ W ≤ 256 m 2^m` and (Corollary 5.3)
`2^m / (4 m^{3/2}) ≤ R ≤ 512 m^{3/2} 2^m` for the rows. Table 1 (p. 2) sets the exponents
beside the dense Macaulay `4^m` and Kouba–Neiger–Safey El Din's traced `(3√3/2)^m` rows: the
Lefschetz width is `(3√3/2)^m` unconditionally for generic input in characteristic zero, the
reachable width `2^m` under the almost-revlex hypothesis.

### 1.3 Rows and pairs

Theorem 3.5 (eq. 3.1): a pair selected at degree `d` has `v ∈ G_{d−1}` and lcm `x_k v` with
`k < maxvar(v)`, so `p_d ≤ Σ_{v ∈ G_{d−1}} (maxvar(v) − 1) ≤ (m − 1) γ_{d−1}`. Rows (eq. 4.2 and
C.1): reducer rows `r_d^red ≤ V_d − h_d^seed` where `h_d^seed` is the number of standard
monomials at or below the largest seed, and all rows `r_d^all ≤ 2 p_d + |𝒜_d| − H_d`. The
paper's experiments (Appendix E) report msolve 0.9.5 and 0.11.0 round logs against these bounds
and never found a round above them (Table 19: 248 of 248 rounds).

### 1.4 Counter correspondence

| paper | conventional F4 (`F4Options::conventional`) | signature engine (`SigF4Options::default`) | msolve 0.12.0 |
|---|---|---|---|
| `|𝒞_d|`, columns of the degree-`d` round | `MacaulayMatrix::num_columns` through the `BatchObserver` of `examples/support/batch_observer.rs`, one matrix per lcm degree on this corpus; every column of a round has the round's degree (the observer's split says so on all 420 cells) | `SignatureBatch::columns` per round of signature degree `d`, which on a homogeneous input is the polynomial degree | the `mat` column of the `-v 2` round log |
| rows, reducer rows, pair rows | `DegreeStatistics::max_matrix_rows`, `reducer_rows`, `candidate_rows` | `rows`, `reducer_rows`; a target is a signature's row, not a pair half | `mat` rows |
| `p_d` pairs selected | `pairs_reduced` per degree | `selected` targets | `sel` |
| new pivots, zero reductions | `candidate_rank_contribution`, `dependent_candidate_rows` | `selected − zero_rows`, `zero_rows` | `new`, `zero` |
| nonzeros | `MacaulayMatrix::nonzeros` as built | `matrix_entries` | `density` (not kept) |
| `H_d`, `G_d`, `J` | the reduced basis's leading monomials, `HilbertSeries::of_monomial_ideal`; `V_d`, `|𝒜_d|`, strong stability and the almost-revlex test computed from them in `bounds.py` | the same basis | the same basis, digested |

Nothing was added inside `f4/` or `sigf4/`; every figure is read through counters the engines
already publish. The signature engine publishes no column degree (#2498); on a homogeneous input
the signature degree is the column degree, so nothing is missing here.

### 1.5 msolve 0.12.0's default is a signature engine

msolve 0.12.0 (Homebrew) turned on `--signature-f4 -1` by default over prime fields: its `-v 2`
round log is then a signature-based F4's, and on this corpus its per-round `new`/`zero` split
equals Zeebra's signature engine's `selected − zero_rows`/`zero_rows` at nearly every degree
(§4). With `--signature-f4 0` it is the conventional F4 the paper logged with 0.9.5 and 0.11.0,
and it reproduces the paper's Table 24 (msolve 0.11.0, ten quadrics over F₁₇) row for row. Both
arms are recorded; anyone reading msolve's matrix log against this paper must pass
`--signature-f4 0`. The linear-algebra option (`-l 1`, `2`, `44`) changes none of the dimensions.

## 2. The panel

#2479's corpus entire: `mq-homogeneous-n-s<seed>`, `n = 6..12`, seeds 0–19, over GF(31),
2^31 − 1 and Goldilocks, 420 cells. Per cell, one process each under 600 s and 16 GB:
conventional F4 (`F4Options::conventional()`, `profile_degrees`, the batch observer), the
signature engine (`SigF4Options::default()`, `measure_stages`), msolve 0.12.0 as shipped and with
`--signature-f4 0` (characteristics below 2^31 only), all at one worker; then `bounds.py`'s
analysis of the cell's own initial ideal. The tables of every figure below are
`research/2425-f4-matrix-growth/tables.md`, rendered by `tables.py` from the records.

- **Every cell completed in every arm**, and every arm returned the same reduced grevlex basis:
  four `m33-basis-v1` digests agree on each of the 280 cells below 2^31, the two Zeebra engines'
  on the 140 Goldilocks cells where no comparand runs. The two engines' leading-monomial sets are
  equal on all 420 cells, so one initial ideal per cell feeds the bounds.
- **413 cells are regular** (Hilbert function `C(n, d)`, quotient dimension `2^n`), the seven
  that are not being #2479's (all at 31, positive-dimensional). Of the regular cells, **all 280
  at 2^31 − 1 and Goldilocks have the almost-revlex staircase** the paper's a priori bounds
  assume; at 31 only 98 of 133 do, and 17 more are strongly stable without being almost-revlex
  (§8). A bound is read against a cell only where its hypothesis holds there; the exceedance
  table says how many rounds that left.
- A cell with the generic staircase is called *generic* below. On the generic cells conventional
  F4's per-degree columns, rows, pivots and zero reductions are **one profile per `n`** at
  2^31 − 1 and Goldilocks, identical across the two fields and the 40 seeds; §7 says what GF(31)
  does to it.

## 3. Columns by degree against the bounds

Conventional F4 on the generic cells, the bounds beside it. `H_d` is the Hilbert function,
`N(m, d)` the dense count, then the paper's bounds from the weakest hypothesis to the strongest,
then the engine (one matrix per degree on every cell). The full set for `n = 6..12` is in
`tables.md`; `n = 10` is the paper's own Table 17 instance size and `n = 12` the largest here.

**n = 10** (60 generic cells: 14 at 31, 20 at 2^31 − 1, 20 at Goldilocks; a range is over the
GF(31) cells, §7):

| d | H_d | N(m,d) | L_d | \|𝒜_d\| | V_d | \|𝓛_2(d)\| | \|ℛ_d\| | F4 columns | F4 rows | pivots | zero | sigF4 columns | sigF4 rows |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 45 | 55 | 55 | — | — | 55 | 55 | 55 | 10 | 10 | 0 | 55 | 10 |
| 3 | 120 | 220 | 220 | 220 | 219 | 220 | 219 | 219 | 99 | 36 | 0 | 219 | 99 |
| 4 | 210 | 715 | 715 | 680 | 660 | 680 | 560 | 560 | 410 | 106 | 60 | 530–531 | 320–321 |
| 5 | 252 | 2,002 | 2,002 | 1,695 | 1,594 | 1,610 | 1,006 | 1,006 | 950 | 217 | 196 | 626 | 410 |
| 6 | 210 | 5,005 | 5,005 | 3,493 | 3,353 | 3,010 | 1,389 | 1,317 | 1,512 | 352 | 405 | 758 | 600–601 |
| 7 | 120 | 11,440 | 11,440 | 5,619 | 5,205 | 4,410 | 1,404 | 1,389–1,396 | 1,893–1,900 | 449 | 624 | 607 | 559 |
| 8 | 45 | 24,310 | 5,005 | 3,493 | 1,274 | 4,410 | 862 | 862 | 1,552 | 438 | 735 | 325 | 343 |
| 9 | 10 | 48,620 | 2,002 | 1,695 | 559 | 4,410 | 499 | 499 | 1,129 | 334 | 640 | 195 | 225 |
| 10 | 1 | 92,378 | 715 | 680 | 200 | 4,410 | 200 | 200 | 505 | 154 | 306 | 80 | 105 |
| 11 | 0 | 167,960 | 220 | 220 | 55 | 4,410 | 55 | 55 | 135 | 46 | 80 | 19 | 27 |
| 12 | 0 | 293,930 | 55 | 55 | 10 | 4,410 | 10 | 10 | 19 | 9 | 9 | 0 | 0 |

**n = 12** (54 generic cells: 14 at 31, 20 and 20):

| d | H_d | N(m,d) | L_d | \|𝒜_d\| | V_d | \|𝓛_2(d)\| | \|ℛ_d\| | F4 columns | F4 rows | pivots | zero | sigF4 columns | sigF4 rows |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 66 | 78 | 78 | — | — | 78 | 78 | 78 | 12 | 12 | 0 | 78 | 12 |
| 3 | 220 | 364 | 364 | 364 | 363 | 364 | 363 | 363 | 143 | 51 | 0 | 363 | 143 |
| 4 | 495 | 1,365 | 1,365 | 1,326 | 1,307 | 1,330 | 1,146 | 1,146 | 744 | 163 | 93 | 1,087–1,090 | 592–595 |
| 5 | 792 | 4,368 | 4,368 | 3,867 | 3,673 | 3,731 | 2,511 | 2,511 | 2,055 | 381 | 336 | 1,719 | 1,006 |
| 6 | 924 | 12,376 | 12,376 | 9,732 | 9,476 | 8,322 | 4,551 | 4,434 | 4,382 | 746 | 872 | 2,527 | 1,718 |
| 7 | 792 | 31,824 | 31,824 | 20,854 | 20,505 | 15,103 | 5,929 | 5,563 | 6,355 | 1,183 | 1,584 | 2,487 | 1,871 |
| 8 | 495 | 75,582 | 75,582 | 34,099 | 32,510 | 21,884 | 5,602 | 5,249 | 7,229 | 1,530 | 2,475 | 2,093 | 1,796 |
| 9 | 220 | 167,960 | 31,824 | 20,854 | 7,492 | 21,884 | 3,637 | 3,637 | 6,409 | 1,634 | 2,992 | 1,188 | 1,155 |
| 10 | 66 | 352,716 | 12,376 | 9,732 | 3,184 | 21,884 | 2,278 | 2,278 | 5,083 | 1,392 | 2,871 | 770 | 825 |
| 11 | 12 | 705,432 | 4,368 | 3,867 | 1,132 | 21,884 | 1,040 | 1,040 | 2,668 | 753 | 1,640 | 374 | 462 |
| 12 | 1 | 1,352,078 | 1,365 | 1,326 | 341 | 21,884 | 341 | 341 | 923 | 274 | 583 | 120 | 162 |
| 13 | 0 | 2,496,144 | 364 | 364 | 78 | 21,884 | 78 | 78 | 198 | 67 | 120 | 23 | 33 |
| 14 | 0 | 4,457,400 | 78 | 78 | 12 | 21,884 | 12 | 12 | 23 | 11 | 11 | 0 | 0 |

**Conventional F4's matrix is the paper's reachable set, or a little less of it.** On every
generic cell `|𝒞_d| = |ℛ_d|` at every degree for `n = 6` and `n = 7`, and for every `n` at
`d ≤ 4` and from `d = n − 2` up (from `d = n − 3` at `n = 12`), where `|ℛ_d| = V_d` and the
engine attains both. The engine falls short of the closure only in two or three middle degrees
of the larger systems: by 2–5 % at `n = 8` (343 of 349 at `d = 5`, 331 of 350 at `d = 6`),
2–4 % at `n = 9`, 1–5 % at `n = 10`, 1 % at `n = 11` and 3–6 % at `n = 12` (4,434 of 4,551 at
`d = 6`, 5,563 of 5,929 at `d = 7`, 5,249 of 5,602 at `d = 8`). The paper's own `n = 6` trace
(Table 16, exact preprocessing simulation: 53, 81, 76,
46, 21, 6 columns at `d = 3..8`) differs from Zeebra's (55, 81, 76, 46, 21, 6) in the degree-3
round alone, where Zeebra reaches the two monomials the simulation's reducer policy did not.

**Against the other bounds the slack is the bound's.** At the peak degree the dense count
`N(m, d)` is 5.7× the engine's width at `n = 12` (31,824 against 5,563) and the degree-`(m + 1)`
Macaulay width `N(m, m + 1) = C(2m, m + 1)`, the `4^m` of Table 1, is 450× it (2,496,144); the
Lefschetz bound `L_d`, the paper's unconditional `(3√3/2)^m`, peaks at 13.6× (75,582); the
lattice-path envelope `|𝓛_2(d)|` at 3.9× (21,884); the measured-ideal bounds `|𝒜_d|` and `V_d`
peak one degree later, at `d = 8`, at 34,099 and 32,510, 6.5× and 6.2× the engine's 5,249
there. The ratios grow with `n` for every bound but `|ℛ_d|`: at `n = 6` they are 1.6, 9.8,
3.1, 2.0, 2.1 and 1.9 respectively.

## 4. Rows and pairs

**Theorem 3.5's pair bound is exact.** On every generic cell, at every degree `d ≥ 3` of every
`n`, the pairs conventional F4 reduces equal `Σ_{v ∈ G_{d−1}} (maxvar(v) − 1)` — 3,725 rounds,
ratio 1.000 at the minimum and the maximum. The theorem charges one pair per `x_k v` with
`v ∈ G_{d−1}` and `k < maxvar(v)`; on the almost-revlex staircase every such monomial is the
lcm of a pair the Gebauer–Möller update keeps (the paper's Proposition B.4 proves as much for
its lower bound), so the count is not a bound here but the number itself. At
`(n = 10, d = 7)` that is 714 pairs over the 90 degree-6 generators. msolve's conventional F4
reduces the same 714 (§6).

The row bounds have room, and the room is the columns'. At the same round conventional F4
builds 1,900 rows against `2 p_d + |𝒜_d| − H_d = 1,428 + 5,619 − 120 = 6,927` (eq. 4.2) and
827 reducer rows against `V_d − h_d^seed = 5,205 − 120 = 5,085` (C.1); over all rounds the
first bound is 1.4–5.4× the rows and the second 1.6–12× the reducer rows, the factor being
`|𝒜_d|` or `V_d` against the columns the preprocessing reached, since every reducer is a
distinct nonstandard column. The largest matrix of the corpus is 7,229 × 5,249 (`n = 12`,
`d = 8`); the paper's explicit row window `2^m/(4 m^{3/2}) ≤ R ≤ 512 m^{3/2} 2^m` is
`25 ≤ 7,229 ≤ 87,176,972`.

## 5. Peak width against 2^m

| n | 2^n | F4 W | at d | W / 2^n | max \|ℛ_d\| | W / max \|ℛ_d\| | paper, msolve 0.9.5 W_m / 2^m (Table 18) | sigF4 W | at d | forced pivots max (H_{d−1} − H_d) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 64 | 81 | 4 | 1.266 | 81 | 1.000 | 1.266 | 71–73 | 4 | 9 |
| 7 | 128 | 163 | 5 | 1.273 | 163 | 1.000 | 1.273 | 134–137 | 4 | 14 |
| 8 | 256 | 343 | 5 | 1.340 | 350 | 0.980 | 1.324 | 229–231 | 5 | 28 |
| 9 | 512 | 662 | 6 | 1.293 | 674 | 0.982 | 1.281 | 449–450 | 5 | 48 |
| 10 | 1,024 | 1,389–1,396 | 7 | 1.363 | 1,404 | 0.994 | 1.259 | 758 | 6 | 90 |
| 11 | 2,048 | 2,689 | 7 | 1.313 | 2,706 | 0.994 | 1.263 | 1,389 | 6 | 165 |
| 12 | 4,096 | 5,563 | 7 | 1.358 | 5,929 | 0.938 | 1.261 | 2,527 | 6 | 297 |

**`W_m = 2^{m + o(m)}` with a constant near 1.3 at these sizes.** Conventional F4's peak width
is 1.27–1.36 × 2^n with no trend over `n = 6..12`, the same figure the paper measured with
msolve 0.9.5 over F₂₅₇ (1.13–1.38 for `m = 3..14`), and it sits at 94–100 % of the almost-revlex
closure's own maximum. The paper's explicit window for `m ≥ 5`, `2^m / 32 ≤ W ≤ 256 m 2^m`, is
met with a factor 40 to spare below and 2,000 above; the forced-pivot lower bound of
Proposition 3.24, `H_{d−1} − H_d` at its largest, is 297 of 5,563 at `n = 12`. The peak sits at
`d = 4, 5, 5, 6, 7, 7, 7` for `n = 6..12`, which is Proposition 3.24's `⌊(m + √m)/2⌋ + 1` at
`n = 7` and `10` and one degree below it at the other five.

## 6. The signature engine, and what the model does not describe

The signature engine's matrices are inside every bound by a wider margin, and the bounds say
nothing about *why*: the paper's model charges `2 p_d` rows for every pair the Gebauer–Möller
update keeps and processes all of them, zero reductions included (Theorem 4.3), and the signature
engine does not.

| n | F4 pairs | F4 zero reductions | F4 Σ rows × columns | sigF4 targets | sigF4 zero | sigF4 Σ rows × columns | area ratio | peak-width ratio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 161 | 123 | 21,832 | 53 | 14 | 8,956–9,214 | 2.4 | 0.88 |
| 8 | 778 | 651 | 451,596 | 213 | 85 | 130,495–131,632 | 3.4 | 0.67 |
| 10 | 3,480 | 3,055 | 7.84–7.86 M | 723–724 | 297–298 | 1.41 M | 5.6 | 0.54 |
| 12 | 15,039 | 13,577 | 136.8 M | 2,492 | 1,029 | 17.4 M | 7.9 | 0.45 |

Conventional F4 reduces 161 to 15,039 pairs of which 76–90 % reduce to zero; the signature
engine reduces one row per surviving signature, 53 to 2,492 targets, 26–41 % to zero, and its
symbolic preprocessing therefore reaches fewer monomials: its peak width is 0.88–0.90 × F4's
at `n = 6` and 0.45 × at `n = 12`, its summed matrix area 2.4× to 7.9× smaller, the ratios
growing with `n`. Its columns are at or below F4's at every degree of every generic cell (equal
at `d ≤ 3`, where every pair is needed). The model's lower bound still holds for it (2,527 ≥ 297 forced pivots at
`n = 12`), as it must: the forced pivots are columns of any run. What the panel adds to the
paper is that the paper's exponent-`ω m` matrix phase (Theorem 4.3 (ii)) is an upper bound on
an algorithm that pays 15,039 pair reductions where 2,492 suffice; the gap between the two
engines is pair selection, not column reach, and it is the same gap the paper attributes to a
supplied trace (KNS, §4.4) — the signature engine learns it without one.

**msolve 0.12.0 as shipped is the same kind of engine.** Its default signature-based F4
(§1.5) logs rounds whose `new`/`zero` split equals the signature engine's `selected − zero_rows`
/ `zero_rows` at every degree from 5 up on `n = 10` (63/36, 90/72, 75/63, 35/40, 9/26, 1/8) but
one (`d = 6`: 84 new / 62 zero against 84 / 53), with columns within 6 % (800–802 against 758
at `d = 6`; equal at `7 ≤ d ≤ 11`), and the same holds at every `n` (2,536 against 2,527 at
`n = 12`, `d = 6`). Its summed area is 0.6–4 % above the signature engine's.

**msolve's conventional F4 is Zeebra's, up to reducer choice.** With `--signature-f4 0` msolve
reproduces the paper's Table 24 (msolve 0.11.0, ten quadrics over F₁₇) row for row, and
conventional F4 selects the identical pairs and finds the identical zero reductions at every
degree of every `n` (`n = 10`: 99, 259, 489, 714, 810, 675, 315, 81, 9 pairs and 60, 196, 405,
624, 735, 640, 306, 80, 9 zeros at `d = 4..12`), so the two engines' Gebauer–Möller updates agree
exactly. Their matrices are identical in dimension at `n ≤ 7` and at every degree of `n ≥ 8`
but the middle ones, where Zeebra's symbolic preprocessing pulls in more reducers and so more
columns:

| n | d | Zeebra F4 | msolve `--signature-f4 0` | Zeebra / msolve columns | \|ℛ_d\| |
|---:|---:|---|---|---:|---:|
| 8 | 5 | 383 × 343 | 379 × 339 | 1.01 | 349 |
| 8 | 6 | 457 × 331 | 442 × 316 | 1.05 | 350 |
| 9 | 5 | 636 × 626 | 618 × 608 | 1.03 | 653 |
| 9 | 6 | 830 × 662 | 824 × 656 | 1.01 | 674 |
| 10 | 6 | 1,512 × 1,317 | 1,484 × 1,289 | 1.02 | 1,389 |
| 10 | 7 | 1,893–1,900 × 1,389–1,396 | 1,726 × 1,222 | 1.14 | 1,404 |
| 11 | 6 | 2,531 × 2,388 | 2,505 × 2,362 | 1.01 | 2,416 |
| 11 | 7 | 3,415 × 2,689 | 3,312 × 2,586 | 1.04 | 2,706 |
| 12 | 6 | 4,382 × 4,434 | 4,106 × 4,158 | 1.07 | 4,551 |
| 12 | 7 | 6,355 × 5,563 | 5,957 × 5,165 | 1.08 | 5,929 |
| 12 | 8 | 7,229 × 5,249 | 10,166–10,196 × 4,863–4,893 | 1.08 | 5,602 |
| 12 | 9 | 6,409 × 3,637 | 8,615 × 3,607 | 1.01 | 3,637 |
| 12 | 10 | 5,083 × 2,278 | 6,205 × 2,248 | 1.01 | 2,278 |

Both are inside the closure (Zeebra at 93–100 % of it on these rounds, msolve at 87–99 %); the
difference is which reducer each takes for a reducible monomial when several basis elements
divide it, and Zeebra's choice reaches more of `ℛ_d`. At `n = 12, d ≥ 8` msolve also builds
20–40 % more *rows* than Zeebra for the same pairs, with slightly fewer columns, which looks
like 0.12.0's "row cache across rounds" reusing earlier multiples as reducers; it is noted, not
explained. The column difference is filed as [#2511](https://github.com/mfaulk/zeebra/issues/2511), Low: on these sizes it is
1–14 % of the columns of two to five rounds, and the elimination cost is the rows' (§4), where
the two agree to 10 % at `n ≤ 11`.

## 7. Does any count move with the characteristic?

**The structure does not; the coefficients do.** On the generic cells conventional F4's
per-degree columns, rows, pivots and zero reductions are identical at 2^31 − 1 and Goldilocks
on every one of the 40 seeds of every `n` — one profile per `n` — and identical again at GF(31)
on every `n` but 10, where the 14 generic GF(31) cells show five profiles that differ from the
large-field one by at most 7 columns of 1,396 (0.5 %) and 7 rows of 1,900, all below it. The
signature engine's profile varies more at 31 (three to eight profiles per `n`, one at each large
field), its rewrite and syzygy criteria seeing the coefficient-dependent tails.

The one count that carries the coefficients is the nonzeros. Summed over a run, the GF(31)
cells' median is 2.7–3.2 % below the 2^31 − 1 and Goldilocks figure at every `n` (`n = 12`:
13,396,246 against 13,838,164; on the largest matrix 3,193,772–3,198,938 against 3,301,669,
density 0.090 against 0.093), which is `1/31 = 3.2 %`: a random coefficient vanishes with that
probability, and a vanished coefficient
in a reducer's tail is a monomial the preprocessing does not reach, which is also where the
`n = 10` column deficit comes from. At 2^31 − 1 and Goldilocks the nonzero counts are equal to
the last digit on every cell (an accidental zero has probability 2^−31 per entry over
3.3 million entries), so the two large fields are indistinguishable in every count recorded
here.

**What does move with the characteristic is which cells are generic.** All 280 cells at the two
large primes are regular with the almost-revlex initial ideal. At 31, 7 of 140 are not regular
and 35 more are regular, with the generic Hilbert function, but with an initial ideal that is
not the almost-revlex staircase: by `n`, 5, 5, 9, 4, 6, 7 and 6 of 20 cells are off the
staircase, and 2, 2, 4, 1, 2, 2 and 6 fail strong stability besides, so the paper's hypotheses
hold on 70 % of the GF(31) cells against 100 % of the others. The paper saw the same at small
`q` (Table 15: at `q = 32` the strong-stability test passed on 95 % and the Hilbert profile on
97 % of its `m ≤ 6` systems; at `q = 2`, 25 % and 53 %): the generic initial ideal is the
complement of finitely many minors of the Macaulay matrices, each of which vanishes with
probability about `1/q`, and there are more of them at larger `m`.

## 8. The cells off the staircase, and #2479's five seeds

#2479's PR noted five regular GF(31) seeds whose reduced basis has one element more or fewer
than the 39, 67, 767, 1,463 of the other cells of their `n`. Read from their leading monomials
against the almost-revlex staircase (`bounds.almost_revlex`):

| cell | elements | what moved | strongly stable | F4 columns against the generic profile |
|---|---:|---|---|---|
| `mq-homogeneous-6-s11` | 38 (39) | `x_6^6` is a leading monomial and `x_5 x_6^5` the one standard monomial of degree 6, instead of the reverse; `x_6^7` is then no minimal generator | no | `d = 8`: 7 against 6 |
| `mq-homogeneous-7-s18` | 66 (67) | the same at degree 7: `x_7^7` leads, `x_6 x_7^6` stands | no | `d = 9`: 8 against 7 |
| `mq-homogeneous-12-s10` | 1,462 (1,463) | the same at degree 12: `x_12^12` leads, `x_11 x_12^11` stands | no | `d = 14`: 13 against 12 |
| `mq-homogeneous-11-s2` | 768 (767) | at the input elimination `x_2 x_5` leads and `x_4^2` stands, instead of the reverse; the swap shadows every degree (22 generators of the form `x_2 x_5 · t` become `x_4^2 · t`, and `x_4^3` is one more) | yes | +1–2 % at every degree 4–11 (837 against 819 at `d = 4`, 2,716 against 2,689 at `d = 7`) |
| `mq-homogeneous-11-s3` | 768 (767) | at degree 6 `x_3 x_7 x_9^2 x_10 x_11` leads and `x_10^6` stands; at degree 9 `x_2 x_5 x_11^7` leads and `x_10^3 x_11^6` stands | yes | `d = 8`: 2,148 against 2,010 (+7 %); `d = 11`: 273 against 265 |

The mechanism is one: the degree-`d` Macaulay matrix of a regular sequence has full rank
`N(m, d) − H_d` in every characteristic, but *which* columns carry the pivots is decided by
minors, and over GF(31) a minor vanishes with probability about `1/31`; the pivot then moves to
the next monomial down in grevlex, the Hilbert function is unchanged, and the minimal generating
set of the new initial ideal can be one shorter (when the displaced monomial's successor absorbs
a generator one degree up, as in the three `x_n^n` cases) or one longer (when the displaced
monomial's multiples need a generator of their own, as at `n = 11`). The 30 other off-staircase
regular cells have the generic count with a different set, moved at one or several degrees.

**Off the staircase the generic closure is not a bound, and the paper's ladder of hypotheses
holds exactly.** Conventional F4's columns on the 42 off-staircase cells exceed the
almost-revlex `|ℛ_d|` in 55 of their 375 rounds, in 32 of the cells, by up to 22 % on the small
systems (`n = 6` seed 1, `d = 5`: 93 against 76; `n = 7` seed 7, `d = 5`: 192 against 163) and
up to 5 % at `n ≥ 10` (`n = 10` seed 3, `d = 6`: 1,461 against 1,389); strongly stable cells
are among them (`n = 7` seed 1, `d = 8`: 33 against 28). None of these is an exceedance in the
paper's terms, since `|ℛ_d|` assumes the staircase; and on the same cells every bound whose
hypothesis *does* hold is kept: `L_d` and `B_d` on all 35 regular ones, `V_d`, `|𝒜_d|` and the
row and pair bounds on the 23 strongly stable ones, the two `n = 11` seeds included. The paper
saw the same in its own failing systems (Table 5: peak widths above the passing median by up to
17 % at `m = 3` and 1.6 % at `m = 10`). The seven non-regular cells (positive-dimensional,
`H_d = 1` from `d = n` on) finish one degree earlier than the generic ones and are within 5 %
of the generic profile elsewhere.

## 9. Exceedances, and what was filed

**No round of any engine is above any bound whose hypothesis holds in its cell**: 0 of 3,725
conventional-F4 rounds against `L_d` and `B_d`, 0 of 3,593 against `V_d`, `|𝒜_d|`, the pair
bound and the two row bounds, 0 of 3,398 against `|𝓛_2(d)|` and `|ℛ_d|`; the same zeros for the
signature engine (3,549 / 3,421 / 3,234 rounds) and both msolve arms (`tables.md`,
*Exceedances*). #2497's batch at `d = n + 2` — the `n − 1` pairs of two degree-`(n + 1)`
elements, a `(2n − 3) × n` matrix that yields nothing — is exactly `V_{n+2} = |ℛ_{n+2}| = n`
columns: the paper's model builds it too (its sum runs to `D + 2`, Proposition 4.2), so it is
not an exceedance of this paper, and the issue stands as filed from #2431.

Filed from this read:

- [#2511](https://github.com/mfaulk/zeebra/issues/2511), Low, `opportunity`: conventional F4's symbolic preprocessing reaches
  2–14 % more columns than msolve's for the identical pairs at the two middle degrees (§6), a
  reducer-choice difference inside the closure; the issue records the counts and the rounds.

Not filed, with the reason:

- The signature engine's 2.4–7.9× smaller matrix area is the engine working as designed and is
  what the dispatcher already prefers on this family (#2479 ran seed 0 of each shape through the
  signature route); the paper's model does not describe it, and nothing in the model is a target
  for it.
- The bounds' slack (§3, §5) is the bound's: the paper's own experiments (Tables 17, 18, 24) sit
  where Zeebra's F4 sits.
- The signature engine's missing column degree (#2498) costs nothing on a homogeneous input.

## 10. Reproducing

```bash
export CARGO_TARGET_DIR=... RUSTC_WRAPPER=""
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-sigf4 --example homogeneous_mq_counts
python3 research/2425-f4-matrix-growth/bounds.py check        # Tables 16, 17, 18 reproduce
python3 research/2425-f4-matrix-growth/counts.py run \
  --counts $CARGO_TARGET_DIR/release/examples/homogeneous_mq_counts \
  --msolve $ZEEBRA_EXT_PREFIX/bin/msolve \
  --output research/2425-f4-matrix-growth/counts.jsonl --jobs 3
python3 research/2425-f4-matrix-growth/counts.py pack research/2425-f4-matrix-growth/counts.jsonl
python3 research/2425-f4-matrix-growth/tables.py research/2425-f4-matrix-growth/counts.jsonl.gz \
  > research/2425-f4-matrix-growth/tables.md
cargo test --release --features research-sigf4 --example homogeneous_mq_counts
```

The records are `research/2425-f4-matrix-growth/counts.jsonl.gz` (one
`homogeneous-mq-counts-cell-v1` line a cell: four arms, the initial ideal's per-degree bounds,
the digests; hashes in the directory's README). The instrument uses the standing
`research-sigf4` feature and the observer it shares with #2431's; both tests and the
`tables.md` regeneration run in `tools/ci-research.sh research-sigf4`.
