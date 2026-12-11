# Support-minors linearisation with Wiedemann against the basis route on MinRank: the screen (#1790)

**Verdict:** pending: the screen passed its declared rule (proceed) on both r = 3 ladders, and a laptop Wiedemann prototype then solved every row it was given, 4–28× faster than the basis route where both finished; the deciding timing is a bench-host read.

**Status:** laptop stage done, 2026-12-10. Items 1 and 2 of #1790 are done; the bench-host read
and any library route are #1875. Development figures only.
**Measured at:** Zeebra `7db9d35b4aa196286225ad886123dc4d07aa5ed0` (the basis route and the
calibrations, tag `measured/1790-sm-screen`) and `1d56b08c48ff0d9412bf3ce50d67761a47c5f22f` (the
prototype, tag `measured/1790-sm-prototype`), both on `main` `c425f6cf`; no library file differs
between them or from `main`. Apple M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB,
macOS arm64), release build with thin LTO and 16 codegen units, one worker, unpinned, with other
agents building on the machine. Records, scripts and the generated tables:
[`research/1790-support-minors/`](../../research/1790-support-minors/README.md).

## 1. The rule, declared before any number was read

This section was committed (`0d4e8aab`) and posted on
[#1790](https://github.com/mfaulk/zeebra/issues/1790#issuecomment-7590742805) before any count,
cost or time was computed. It is unchanged except for the deviations listed in §6.

**Question.** On #1789's planted MinRank pencils, does solving the support-minors modelling by
linearisation at degree b ≤ 2, with Wiedemann on the linearised system, cost at least 3× less
than Zeebra's basis route, at the largest size the basis route completes on this laptop?

**Source.** Bardet, Bros, Cabarcas, Gaborit, Perlner, Smith-Tone, Tillich, Verbel, *Improvements
of Algebraic Attacks for Solving the Rank Decoding and MinRank Problems*, ASIACRYPT 2020, LNCS,
pp. 507–536 (doi:10.1007/978-3-030-64837-4_17; title, venue and pages checked against
Crossref), read in full as arXiv:2002.08322v4. It is not ePrint 2020/1022, which is another
paper. The linearisation at degree b multiplies the support-minors equations by the monomials of
degree b − 1 in the linear variables (§5.2); the number of independent rows is Heuristic 2,
eq. (22); the route applies when b < r + 2 and eq. (23) holds; its cost is eq. (24),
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

## 2. The linearised systems

The 38 rows the rule picks are in [`tables.md`](../../research/1790-support-minors/tables.md);
up to 69 unknowns every system was built from the generator's equations.

- **The counts are exact.** Built rows and columns equal the formulas on every row; nonzeros
  equal (K + 1)(r + 1) per row less the constant, minus C(n − 1, r) for each pencil entry that
  is 0 by chance (one row has one). The planted point satisfies every built row.
- **Heuristic 2 holds.** Wherever the rank was computed (below 1,500 columns, 25 systems), it is
  min(rows, columns) when eq. (23) says the system does not linearise and exactly the column
  count when it says it does: a unique solution, the planted one.
- **Size.** At b = 1 the system is roughly square (N = (K + 1) C(n, r) − 1 against m C(n, r + 1)
  rows) with w = (K + 1)(r + 1), 15–168. At b = 2, N grows by about a factor (K + 2)/2:
  1,574 columns at `m7-n7-k8-r3`, 16,739 at `m9-n9-k29-r2`, 560,559 at `m14-n14-k54-r3`.

## 3. Counted cost against the basis route

*r* is 1.8–2.4·10⁹ multiply-adds/s on this laptop's one core. Deciding rungs (the largest
rung the faster arm completed; the faster arm was `f4`, conventional F4, on every row from
n = 6 up):

| Ladder (r, b) | Deciding rung | Unknowns × eqs | N | Basis route s | Predicted s at r | Ratio at r | Ratio at r/4 | Outcome |
|---|---|---|--:|--:|--:|--:|--:|---|
| (2, 1) | `m12-n12-k39-r2` | 104 × 2,640 | 2,639 | 13.6 | 1.18 | 11.5 | 2.9 | defer |
| (2, 2) | `m9-n9-k29-r2` | 64 × 756 | 16,739 | 187 | 40.9 | 4.6 | 1.1 | defer |
| (3, 1) | `m12-n12-k26-r3` | 245 × 5,940 | 5,939 | 317 | 5.65 | 56 | 14 | **proceed** |
| (3, 2) | `m8-n8-k12-r3` | 67 × 560 | 5,095 | 75.2 | 2.01 | 37 | 9.4 | **proceed** |

**Under the rule: proceed.** Two ladders pass at *r*/4, the other two pass at *r* only.

- **The ratio grows with size on three ladders.** (3, 1) goes 12 → 9 → 12 → 17 → 46 → 43 → 56
  from n = 6 to 12, (3, 2) 1.2 → 14 → 37, (2, 2) 1.1 → 1.7 → 2.1 → 4.1 → 4.6. (2, 1) is flat at
  6–19.
- **The shipped route is far behind both.** `F4Options::default()` sends these rows to the
  signature engine (as #1850 found): 15 s against 0.08 s for conventional F4 at
  `m8-n8-k15-r2`, 405 s against 1.0 s at `m9-n9-k20-r2`, and on r = 3 from n = 9 (n = 8 at
  b = 2) it did not finish within the wall at all. It was 2–400× slower than conventional F4
  wherever both finished. The rule compared against the faster arm, so this decided nothing.
- **Where the basis route stopped.** It did not complete `m9-n9-k17-r3` (b = 2; conventional F4
  ran 1,661 s), `m10-n10-k38-r2` (b = 2; 1,486 s), or `m13-n13-k46-r2` (b = 1; the shipped arm was
  killed after 68 min and conventional F4 was not reached). Their predicted Wiedemann costs are
  20 s, 207 s and 3.0 s. Peak RSS of the basis route reached 31.9 GB at `m12-n12-k26-r3`.

## 4. The prototype (item 2)

[`wiedemann.rs`](../../research/1790-support-minors/wiedemann.rs) is an example program, not
library code, so no `research-*` feature was needed: it is opt-in by being outside the crate.
It reads the system `counts.py export` writes, runs scalar Wiedemann on
M = AᵀDA (D a random diagonal, so M is square and nonsingular when A has full column rank),
uses the library's public `berlekamp_massey`, recovers y, and accepts it only if Ay equals the
right-hand side. The x coordinates are then checked by `tools/minrank_pencil.py`, which shares
nothing with the equations but the matrices. One core, the same machine:

| Row | b | Rows × columns | Solve s | Predicted s at r | Basis route s | Basis ÷ solve | Peak RSS |
|---|--:|---|--:|--:|--:|--:|--:|
| `m7-n7-k8-r3` | 2 | 2,205 × 1,574 | 0.40 | 0.11 | 1.57 | 4.0 | 5 MiB |
| `m8-n8-k12-r3` | 2 | 7,280 × 5,095 | 6.06 | 2.01 | 75.2 | 12.4 | 14 MiB |
| `m12-n12-k26-r3` | 1 | 5,940 × 5,939 | 11.5 | 5.65 | 317 | 27.5 | 22 MiB |
| `m12-n12-k39-r2` | 1 | 2,640 × 2,639 | 2.41 | 1.18 | 13.6 | 5.7 | 12 MiB |
| `m9-n9-k29-r2` | 2 | 22,680 × 16,739 | 102 | 40.9 | 187 | 1.8 | 61 MiB |
| `m9-n9-k17-r3` | 2 | 20,412 × 14,363 | 64.9 | 20.1 | not completed in 1,661 s | > 25 | 42 MiB |

- **Every solve succeeded on the first projection**, and every returned x is the planted x\*,
  accepted by the verifier.
- **The measured solve is 2.0–3.6× the predicted cost.** AᵀDA costs two products with A per
  step, where the counted model charged one square product, and A has 1.0–1.45 times as many rows
  as columns. Berlekamp–Massey is under 0.2 s everywhere. A block or row-selected variant would
  recover part of that factor; none was tried.
- **Memory is the other difference.** 5–61 MiB against the basis route's 0.4–32 GB on the same
  rows.
- **Not all of it is algorithm.** The prototype is a one-row-at-a-time `u64` loop; the basis
  route is a general engine that does not know the system is linear in the products x^a c_T.
  The gap on `m9-n9-k29-r2` (1.8×) shows that at b = 2 with r = 2 the margin is thin.

## 5. What this does and does not establish

- **Established, on this laptop:** at the sizes Zeebra's basis route reaches, on planted
  square pencils at GF(32003), the support-minors linear system is smaller than the basis
  route's work, and a plain scalar Wiedemann solves it with verified points, 4–28× faster than
  conventional F4 at r = 3 and on rows conventional F4 does not finish.
- **Not established:** a bench-host ratio (pinned, both sides multi-worker: F4 parallelises, so
  does the matrix–vector product); the small fields MinRank schemes use (GF(16), where b ≥ q is
  the paper's harder case, §5.3); rectangular pencils, other seeds, and K below the per-b
  maximum, where the basis route is cheaper; and the cost of building the system, which the
  prototype reads from Python and does not time.
- **Kipnis–Shamir and minors are not compared.** #1850 found conventional F4 fastest on
  Kipnis–Shamir; whether linearised support minors beats F4 on the *Kipnis–Shamir* modelling of
  the same pencil is a separate question.

## 6. Deviations from the declared rule

- **A 30-minute cap per attempt, imposed during the run.** The instrument's 600 s
  `max_wall_time` did not bound either engine: conventional F4 ran to 1,486 and 1,661 s and the
  signature route to 14,340 s before stopping (the overrun #1867 reports). The run was stopped
  after 8 h 50 min. `m13-n13-k46-r2` is recorded as *not completed within 30 min* (killed by PID
  after 68 min, with only the shipped arm tried), which ends the (2, 1) ladder one rung short of
  what the rule describes, since conventional F4 might have finished it. `m13-n13-k31-r3` and
  above on the (3, 1) ladder were not started: n = 12 peaked at 31.9 GB of 48 GiB. Neither
  changes the decision, which two ladders pass on their own.
- **The "after" calibration** ran separately once the runner was stopped, with the same binary.

## 7. Follow-up

The bench-host read and an opt-in library route are #1875. It should
read the same rows pinned at 1 and 32 workers on both sides, add GF(16)/GF(256) pencils and
rectangular shapes, and time the system construction.

## Reproduce

See the [README](../../research/1790-support-minors/README.md).
