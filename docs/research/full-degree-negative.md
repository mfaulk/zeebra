# Certifying no base-field point from a full-degree recurrence (#1980)

**Verdict:** pending the bench-host comparison. The shortcut is exact.
On six negative inputs it took 0.900–0.929 of the complete point task.
Keep the prototype isolated. The 0.70 target looks unlikely on the
held-out row unless the cost of the basis or sequence also falls.

**Measured at:** `7df2741535353f402c38dc804de210e71faf67e2` with the
[private probe](../../research/1980-negative/README.md) at `1684d745`,
2026-12-14 UTC. Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release without
LTO. Unpinned, one worker, adaptive graded basis and forced Wiedemann
conversion. [Raw attempts](../../research/1980-negative/runs.jsonl).

## Time to an answer

Each stage and total is the median of four fresh processes in milliseconds.
The stage columns through search are the complete route. Operators includes
staircase construction. Reconstruct includes Berlekamp–Massey, which both
arms pay. The screen's gcd column includes modular powering. The last column
is the median of paired screen / full total times, with arm order alternating.
Medians need not add up. KB and GL denote KoalaBear and Goldilocks.
Poseidon2 uses two full rounds. Feistel-MiMC uses 2⁶⁴ − 59.

| No-point input | D | Basis | Operators | Sequence | Reconstruct | Certify | Search | Full | Gcd | Screen | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Poseidon2 KB RP2 s0 | 729 | 584.803 | 12.992 | 150.459 | 10.913 | 56.395 | 9.860 | 826.938 | 9.742 | 763.528 | 0.924 |
| Poseidon2 KB RP3 s1 | 2,187 | 12,008.244 | 99.718 | 3,506.841 | 61.414 | 1,142.271 | 73.552 | 16,909.659 | 72.661 | 15,728.422 | 0.929 |
| Feistel r4 | 81 | 0.109 | 0.111 | 0.051 | 0.228 | 0.040 | 1.221 | 1.797 | 1.217 | 1.600 | 0.904 |
| Feistel r5 | 243 | 0.134 | 0.222 | 0.356 | 1.170 | 0.225 | 8.471 | 10.649 | 8.482 | 9.562 | 0.900 |
| Feistel r6 | 729 | 0.190 | 0.659 | 3.150 | 6.791 | 1.780 | 77.903 | 90.573 | 77.882 | 83.675 | 0.925 |
| Feistel r7 | 2,187 | 0.171 | 2.118 | 30.579 | 42.603 | 17.119 | 472.683 | 565.142 | 472.740 | 518.715 | 0.918 |

On Poseidon2 KB RP3 the shortcut saves the 1.14 s certificate but
still spends most of its time on the graded basis and sequence.
On Feistel r7 the reference spends 473 ms searching for roots.
The shortcut spends almost the same time proving their absence.

| Positive control | D | Full ms | Screen ms | Ratio |
|---|---:|---:|---:|---:|
| Poseidon2 KB RP2 s6 | 729 | 828.729 | 829.577 | 1.003 |
| Poseidon2 GL RP2 s0 | 2,401 | 9,375.320 | 9,349.144 | 0.999 |
| Feistel r3 | 27 | 0.681 | 0.683 | 1.036 |

All 72 answers agreed by outcome. Every point passed substitution. The
The `koalabear-point-seeds.md` counts (moved out in #2534) independently confirm the
three KB answers. The test driver also checked all 961 monic quadratics
over GF(31) by enumeration, finding 496 with a point and 465 without.
It took the negative exit on x²+1, lifted the repeated root of (x−3)²,
and used the complete route on the unit ideal and two non-shape controls.

## How much can the shortcut save at D = 16,807?

The [M42 record](../../research/1779-s-adoption/sequence.jsonl.gz) at
`49757a2ae30d95b3b1a4c54a4f17f839178e9d16` contains four complete negative
attempts for Goldilocks RP3 s1. Each line is a single archived attempt
in seconds. The last column divides basis plus sequence by total time.
It is a lower bound **at unchanged stage costs**, even granting free
operators, recurrence recovery and gcd.

| Basis workers / product team | Basis | Sequence | Reconstruct | Certify | Extract | Total | Floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8 / 1 | 314.469 | 1,545.419 | 0.897 | 542.262 | 2.675 | 2,408.043 | 0.772 |
| 8 / 8 | 315.706 | 217.497 | 0.932 | 90.699 | 2.665 | 629.720 | 0.847 |
| 16 / 8 | 188.367 | 211.517 | 0.907 | 84.124 | 2.609 | 490.388 | 0.815 |
| 16 / 16 | 173.366 | 144.067 | 0.900 | 76.249 | 2.621 | 399.373 | 0.795 |

The archived full route used conventional F4. A fresh paired comparison
on the bench host is needed to decide the target on current code.
Feistel r8 and r9 also exceed the laptop limit of D = 2,401.

## A deterministic negative from scalar samples

Let A be the finite quotient over F of order q, with dimension D > 0,
e the class of 1 and T multiplication by the last variable. Assume the
graded basis generates the input ideal and is a Gröbner basis, so the
staircase and T are exact. Use the **first 2D fresh terms** of
s(k) = u Tᵏ e for a single projection u. No saved or mixed moments
enter this decision.

Let m be the monic polynomial of least degree annihilating e under T.
It has degree at most D by linear dependence. Multiplication by m(z)
kills every class if it kills 1, so m is also the minimal polynomial
of T. It gives a recurrence for the samples. If
[Berlekamp–Massey](../../src/poly/univariate/berlekamp_massey.rs)
returns a monic recurrence p of degree D, m must have degree D too.
For uniqueness, p − m satisfies the D available recurrence equations.
If nonzero of degree r < D, its first D residuals vanish. The residual
sequence itself obeys m, hence vanishes forever. This would give a
shorter recurrence on the samples, a contradiction. Thus p = m.
Randomness can lose a shortcut by yielding a shorter recurrence.
It cannot turn this degree test into a false negative.

Every rational solution evaluates m to zero at its last coordinate.
The [root stream](../../src/poly/univariate/root_stream.rs) computes
gcd(m, z^q − z) using modular powering. Its degree counts distinct
base-field roots, even when m has repeated factors. Degree zero proves
there is no rational point. No parametrisation or full lex certificate
is needed. The unit ideal is separate and retains its inconsistent
answer.

Conversely, degree D makes F[z]/(m) → A an isomorphism because the
first D powers are independent. Every root then lifts. The prototype
keeps the root stream, finishes and certifies the ordinary shape
relations, lifts one root and substitutes into all original equations.
Failure to lift or certify defers to the complete route. The unmodified
conversion still handles the classical fallback. A resource error
stops the trial and never produces a negative.

Without shape position, a proved annihilator with no rational roots
would still suffice. A short scalar recurrence can omit a factor,
including a rational one. For instance on F₃₁[z]/((z−1)(z²+1)) a
projection supported on the quadratic component misses 1. And a root
of the true eliminant alone need not lift when the last coordinate
fails to generate A. The control x²+1 = y = 0 has last coordinate
zero but no rational point. The prototype declines short projections
using the existing retry and fallback logic.

## Before a graded basis

A rootless univariate input already proves a negative. More generally
a verified ideal-membership identity producing such a polynomial,
or a representation of 1 using the generators and the field equations,
suffices in any order. Finding those witnesses can itself require
elimination. A partial basis or unsuccessful search offers no general
certificate. This experiment uses the completed graded basis.
