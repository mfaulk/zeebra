# PolyBoRi, Bosphorus and CryptoMiniSat on verified GF(2) points: qualified arms and a small comparison (#2007)

**Verdict:** adopted as comparands, all three, and a larger benchmark is warranted for one question only. On 16 fixtures with independently enumerated root sets, 133 of 144 runs answered and none failed a check. Below about 30 variables Zeebra's enumeration is first everywhere and nothing else is worth timing against it. What the larger read should settle is the dense overdetermined case above that size, where engines that compute in the Boolean ring finish and `solve_one` with field equations as generators refuses at its default budget. Bosphorus's gain on these fixtures is its Gröbner rule, not its rewriting: with that rule off it learns nothing on dense systems. No backend changes.

**Status:** laptop stage done, 2026-12-22. The pinned comparison is #2011's.

**Measured at:** Zeebra `2d4da7d0847b4de78a8737c92c339313d18e1947`, with
[`boolean_rows.rs`](../../research/2007-boolean-solvers/boolean_rows.rs) copied into `examples/`.
BRiAl 1.2.15 through Sage 10.10, CryptoMiniSat 5.18.0 (`97c6efea`), Bosphorus 4.1.0 (`fc05ad6e`).
Apple M4 Pro laptop (macOS arm64), rustc 1.95.0, release build with thin LTO, one thread an
engine, three repetitions, unpinned: every time below is a **development figure**. The fixtures
and every check outcome are machine-independent. Records, digests and recipe:
[`research/2007-boolean-solvers/`](../../research/2007-boolean-solvers/README.md).

## Summary

| Question | Answer |
|---|---|
| **Are they free and buildable?** | Yes. BRiAl (GPL-2.0-or-later) ships in conda-forge's Sage. CryptoMiniSat (MIT) and Bosphorus (MIT, linking GPL BRiAl and M4RI) publish release binaries for Linux and macOS. All run as subprocesses only (§1) |
| **Do they answer correctly?** | 133 of 144 runs answered; every witness satisfies the original equations and is an enumerated root, every "no root" is on a fixture enumeration shows empty, every count matches. The 11 without an answer are 8 enumerations not attempted at n = 48 and 3 `solve_one` refusals (§3) |
| **Which representation is first?** | n ≤ 27: Zeebra's enumeration, 2–125 ms. Circuits at n = 48: every other arm, 3–10 ms, with nothing between them. Dense overdetermined MQ: Boolean-ring Gröbner engines (§3) |
| **When does preprocessing help?** | When the system is overdetermined enough that a Gröbner basis of the whole system is linear: Bosphorus then hands the solver n variables and about n clauses. It costs 12 to 38 times the direct solve on the 68-root fixture, where it learns nothing (§4) |
| **Is a larger benchmark warranted?** | Yes, narrowly: dense and structured systems at n ≥ 32, where enumeration stops being free. Not for small circuits, where every arm is at process-start cost (§5) |

## 1. The tools

- **PolyBoRi.** The original is unmaintained; its maintained successor is BRiAl, which Sage wraps
  as `sage.rings.polynomial.pbori`. conda-forge's `sage` 10.10 brings `libbrial` 1.2.15 on
  osx-arm64 and linux-64. GPL-2.0-or-later, so it runs as a subprocess. Importing Sage costs
  1.2 s a process on this machine, which is every PolyBoRi row's floor.
- **CryptoMiniSat.** 5.18.0, MIT. The upstream `mac-arm64` release binary reports commit
  `97c6efea`, the commit `tools/external/provision-sat.sh` already pins for the bench host. It
  reads native XOR lines (`x1 2 3 0`) and runs Gauss–Jordan on them.
- **Bosphorus.** 4.1.0 (`fc05ad6e`), MIT with GPL libraries linked in. Release binaries for both
  platforms. It reads ANF text, rewrites it (propagation, linear and monomial Gaussian
  elimination, ElimLin, probing, a bounded SAT run), and writes ANF, CNF or a solution. Since
  version 4 it also carries its own matrix F4 over the Boolean ring, and by default computes the
  complete basis of any system with at most 40 free variables (`--gb 2`, `--gbwholevars 40`).
  Every fixture here is under that bound, which matters for reading §4.
- **Zeebra's existing pieces.** `examples/sat_algebra.rs` (#220) has an ANF-to-CNF converter and
  kissat and CryptoMiniSat replay; `tools/external/cms-xor-driver` replays XOR matrices. Neither
  takes an ANF file and returns a point, so this study's driver is a script
  ([`run.py`](../../research/2007-boolean-solvers/run.py)) and no adapter was written.
  [`sat-and-algebra.md`](sat-and-algebra.md) rejected a SAT backend; nothing here reopens that.

## 2. Fixtures and checks

Sixteen systems from fixed seeds, in the Boolean ring: dense MQ with one or two roots (n = 16
and 20), with 68 roots, and with none; a sparse MQ; two XOR-heavy systems (long affine rows plus
sparse quadratics); and 3×3 and 4×4 array multipliers as gate equations with the product fixed,
giving one, two, several and no factorisations (27 and 48 variables).

The root sets come from [`fixtures.py`](../../research/2007-boolean-solvers/fixtures.py), not
from a solver: a truth table over all 2ⁿ points for the algebraic families, and all input pairs
for the circuits, whose other variables are gate outputs. Every arm's answer is then checked
outside the arm:

- a witness must satisfy the fixture's equations and be an enumerated root;
- the same witness with any one bit flipped must be rejected unless that point is also a root;
- "no root" must be on a fixture whose enumeration is empty;
- a count must equal the enumerated count.

**Reported and certified absence are different things.** A SAT solver's `UNSATISFIABLE` and a
basis of `{1}` are the engine's report. No proof was requested or checked. What certifies absence
on the three rootless fixtures is the enumeration. On a fixture too large to enumerate, an
`unsat` row would be uncertified, and #2011 should label it so.

**Variable mapping.** x(i) is CNF variable i + 1 in the direct encodings and in Bosphorus's CNF;
auxiliary variables come after. The check reads the first n values and ignores the rest, and it
is the original equations that are evaluated, never the CNF.

## 3. The comparison

Process wall in seconds, least of three. `refused` is a budget stop, not a wrong answer.

| Fixture | n | Roots | Zeebra enumeration | Zeebra F4 | PolyBoRi | CMS, cut CNF | CMS, native XOR | Bosphorus + CMS |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `mq-dense-n16-m16` | 16 | 2 | 0.002 | 6.321 | 1.979 | 0.193 | 0.020 | 0.117 |
| `mq-dense-n16-m32` | 16 | 1 | 0.002 | 6.415 | 1.461 | 0.378 | 0.028 | 0.039 |
| `mq-dense-n20-m40` | 20 | 1 | 0.003 | refused | 1.935 | 4.509 | 0.255 | 0.117 |
| `mq-dense-n16-m10` | 16 | 68 | 0.002 | refused | 3.672 | 0.056 | 0.017 | 0.649 |
| `mq-dense-n16-m24-unsat` | 16 | 0 | 0.002 | refused | 1.340 | 0.539 | 0.069 | 0.043 |
| `mq-sparse-n20-m20` | 20 | 2 | 0.002 | 1.267 | 1.860 | 0.019 | 0.013 | 0.240 |
| `xor-heavy-n20` | 20 | 1 | 0.003 | 0.003 | 1.229 | 0.023 | 0.012 | 0.010 |
| `xor-heavy-n24` | 24 | 2 | 0.010 | 0.011 | 1.242 | 0.029 | 0.011 | 0.012 |
| `mul3x3-c49` | 27 | 1 | 0.115 | 0.003 | 1.228 | 0.007 | 0.007 | 0.007 |
| `mul3x3-c37` | 27 | 0 | 0.125 | 0.003 | 1.204 | 0.013 | 0.012 | 0.006 |
| `mul4x4-c225` | 48 | 1 | not attempted | 0.007 | 1.259 | 0.013 | 0.015 | 0.008 |
| `mul4x4-c251` | 48 | 0 | not attempted | 0.003 | 1.200 | 0.013 | 0.015 | 0.006 |

The other four multiplier rows, the all-points arms and Bosphorus's built-in solve are in
[`tables.md`](../../research/2007-boolean-solvers/tables.md); they read the same way.

**PolyBoRi's rows are mostly Sage.** Its own clock, with the basis kept apart from the point:

| Fixture | Basis s | One point s | ZDD nodes, input | ZDD nodes, basis | Basis size |
|---|--:|--:|--:|--:|--:|
| `mq-dense-n16-m16` | 0.703 | 0.012 | 988 | 23 | 15 |
| `mq-dense-n20-m40` | 0.693 | 0.016 | 3748 | 20 | 20 |
| `mq-dense-n16-m10` | 2.374 | 0.107 | 613 | 4754 | 136 |
| `mq-dense-n16-m24-unsat` | 0.130 | none | 1506 | 0 | 1 |
| `mq-sparse-n20-m20` | 0.630 | 0.015 | 168 | 29 | 19 |
| `xor-heavy-n24` | 0.026 | 0.017 | 246 | 39 | 23 |
| `mul4x4-c143` | 0.008 | 0.052 | 152 | 67 | 47 |

A basis is not a point. The point column is n further basis calls, each fixing one variable; with
one root the basis is already the point and the step is bookkeeping, and with 68 roots it is
where the 136-element basis is paid for again.

Reading the table:

1. **Enumeration owns the small end.** 2¹⁶ to 2²⁴ points take 2 to 10 ms including process
   start, and 2²⁷ takes 0.12 s. It does not care about density, root count or satisfiability. It
   doubles a variable, so it was not attempted at n = 48; `Gf2Method::Crossbred` exists for that
   range and was not run here.
2. **`solve_one` with field equations is the weak arm on dense systems.** 6.3 s at n = 16, and a
   refusal at the default 200 000-row or 200 000-column budget on three fixtures, including
   n = 20 with 40 equations, which PolyBoRi's basis finishes in 0.69 s and Bosphorus in 0.12 s.
   Raised budgets were not tried, so this says the default route stops, not how far it is from
   finishing. On the XOR-heavy and circuit fixtures it is level with the fastest arm.
3. **Native XOR is worth 3 to 18 times on dense MQ**, with the same solver and the same AND
   variables: 0.255 s against 4.509 s at n = 20. This is [`sat-and-algebra.md`](sat-and-algebra.md)
   §2 from the solver's side: the cut encoding hides the row operations.
4. **Circuits this small separate nothing.** Every arm but enumeration and Sage is between 3 and
   15 ms, which is process start.

## 4. When preprocessing helps

Direct encoding against Bosphorus's output, and what Bosphorus spent:

| Fixture | Direct CNF vars / clauses | Bosphorus CNF vars / clauses | Facts learnt | Bosphorus s | CMS after s | CMS direct, cut / XOR s |
|---|--:|--:|--:|--:|--:|--:|
| `mq-dense-n16-m32` | 1148 / 8648 | 16 / 16 | 17 | 0.036 | 0.003 | 0.378 / 0.028 |
| `mq-dense-n20-m40` | 2233 / 16990 | 20 / 20 | 21 | 0.115 | 0.003 | 4.509 / 0.255 |
| `mq-dense-n16-m10` | 457 / 2988 | 249 / 2492 | 0 | 0.588 | 0.060 | 0.056 / 0.017 |
| `mq-dense-n16-m24-unsat` | 931 / 6856 | 531 / 5802 | 0 | 0.040 | 0.003 | 0.539 / 0.069 |
| `mq-sparse-n20-m20` | 91 / 473 | 20 / 29 | 20 | 0.236 | 0.003 | 0.019 / 0.013 |
| `xor-heavy-n24` | 122 / 776 | 24 / 39 | 24 | 0.009 | 0.003 | 0.029 / 0.011 |
| `mul4x4-c143` | 92 / 324 | 48 / 77 | 40 | 0.005 | 0.003 | 0.004 / 0.003 |

- **It helps when the whole system's Gröbner basis is linear.** On the overdetermined dense
  fixtures Bosphorus learns n or n + 1 facts and writes a CNF of n variables and about n
  clauses: it has solved the system, and the SAT call is a formality. At n = 20 that is 0.12 s
  against 4.5 s for the cut encoding and 0.26 s for native XOR.
- **That gain is the Gröbner rule.** With `--gb 0`
  ([`bosphorus-gb.txt`](../../research/2007-boolean-solvers/bosphorus-gb.txt), one run each)
  Bosphorus learns nothing on the three dense planted fixtures, writes 375 to 1244 variables, and
  the solver then takes 0.15, 0.39 and 8.0 s. Its other rules find no linear consequence in a
  random dense quadratic system, as [`sat-and-algebra.md`](sat-and-algebra.md) §4 predicted for
  ElimLin. So on dense MQ "Bosphorus then SAT" is a Boolean-ring F4 with a SAT solver attached.
- **It costs where there are many roots.** With 68 roots there is no linear basis to find.
  Bosphorus spends 0.59 s, learns nothing, and the solve after it is no faster than the direct
  one: 0.65 s end to end against 0.056 s and 0.017 s. With `--gb 0` the same fixture's
  simplification is 0.04 s, so the loss is the Gröbner attempt.
- **On sparse and XOR-heavy systems it helps the encoding more than the clock.** The CNF shrinks
  to n variables, but the direct solve was already 11 to 29 ms, and on the sparse fixture
  Bosphorus's 0.24 s is twelve or more times that. With `--gb 0` the XOR-heavy fixture still yields 14
  facts from linear elimination alone.
- **On these circuits it is neutral.** It learns about 40 facts on 48 variables without the
  Gröbner rule, and every arm is at process start already.

Not shown by this study: whether Bosphorus's non-Gröbner rules pay on structured systems above
its 40-variable whole-system bound. That is where its authors measured it (stream ciphers,
S-boxes), and nothing here is that large.

## 5. Whether a larger benchmark is warranted

Yes, for #2011, with a narrower scope than the issue's title.

- **Worth measuring:** dense MQ at n = 24 to 32 with m from n to 2n, and structured systems
  (multipliers at 6×6 and 8×8, XOR-heavy and sparse at n = 32 and 40). That is the range where
  enumeration costs seconds to minutes, where Bosphorus's whole-system bound is crossed, and
  where the gap in §3 item 2 either closes with a larger budget or does not.
- **Not worth measuring:** anything at n ≤ 27. Enumeration answers in at most 0.12 s, certifies
  absence by construction, and returns every root.
- **The practical external baseline for #1933**, on this evidence: CryptoMiniSat with native XOR
  as the direct arm, since it is never far from the best SAT-side figure and needs no
  preprocessing decision; Bosphorus with its default settings as the algebraic arm. PolyBoRi
  through Sage is a correct reference whose 1.2 s start makes its process wall unusable at these
  sizes; use its own clock.
- **One hypothesis for Zeebra, not tested:** the three engines that finish the dense n = 20
  fixture all keep x² = x in the monomial representation, and `solve_one` carries it as n extra
  generators. [`boolean-solving.md`](boolean-solving.md) and the ZDD notes
  ([`boolean-zdd-normal-forms.md`](boolean-zdd-normal-forms.md)) already hold that question; this
  is one more measured reason, at one size and the default budget.

The bench-host parts (tools, arms to split and add, held-out seeds, how to cross-check root sets
too large to enumerate) are in the
[study directory's README](../../research/2007-boolean-solvers/README.md#bench-host-plan-2011).

## Limits of this read

- Sixteen fixtures, one seed a shape. The ratios in §3 and §4 are single instances, and SAT
  times vary across seeds by more than these repetitions show.
- Laptop, unpinned, process wall with a floor near 3 ms. Differences under about 10 ms are not
  differences.
- `solve_one` ran at default options only. Bosphorus and CryptoMiniSat ran at defaults, one
  thread; the `--gb 0` rows are one run each.
- Every fixture is under Bosphorus's 40-variable whole-system bound except the 4×4 multipliers,
  which propagation nearly solves.
