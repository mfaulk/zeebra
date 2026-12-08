# The `DegreeSpread` refusal against the current signature engine (#1249, #1151)

**Verdict:** rejected. Neither candidate change to DegreeSpread passed the held-out reads.

**Measured at:** development read (§3) at `079cf302` (`main`); deciding read (§5) with arm `base`
at `079cf302` and arm `rule` at `3e8513b6` (tag `measured/1249-degree-spread`), both
`sig_f4_study` built from a `git archive` of the commit: release, fat LTO, one codegen unit,
x86-64-v3, `--features research-sigf4`. Second read (§6) with `base` at `4ab1027c` (`main`) and
`rule` at `76a024c9` (tag `measured/1249-second-read`), built the same way under
`--profile release-fat`.
**Status:** complete. **The candidate rule was read twice and neither part ships; the dispatcher is
unchanged.** The first read (§5) is development mode (shared reservation, other agents' builds
beside it). The second (§6) is publication mode. Only ratios paired per repetition are reported as
results.
**Declared before each read:** [#1249, comment of 2026-11-29](https://github.com/mfaulk/zeebra/issues/1249#issuecomment-7260750873)
and, for the second, [#1249, comment of 2026-11-30](https://github.com/mfaulk/zeebra/issues/1249#issuecomment-7268183482).
**Data and scripts:** [`research/1249-degree-spread/`](../../research/1249-degree-spread/README.md).

`GradedEngine::Adaptive` and `grobner::f4_signature` share one pre-solve dispatcher
(`src/grobner/sigf4/dispatch.rs`). Since M31 it has kept every input whose nonlinear generator
degrees lie more than one apart on conventional F4 (`ShippingReason::DegreeSpread`). Two issues
report rows where that is the slower route: Cyclic-7 and Cyclic-8 at one worker (#1249) and planted
dense mixed-degree systems (#1151). This note re-measures the refusal against the signature engine
as it stands after M31–M35 and reports a narrower rule that was not adopted.

## 1. Summary

- **What the refusal protects today:** Reimer (6× slower on the signature engine at n = 6, out of
  live budget at n = 7), Hairer-2 (133×), Butcher (9×), and Cyclic from two workers up (Cyclic-8
  is 2.8× slower at 16 workers). On all of them the signature basis is 4–26× the reduced basis.
- **What it misroutes:** dense mixed-degree inputs at every worker count (signature engine at
  0.19–0.39× of conventional F4 at one worker and 0.42–0.70× at 16 on #1151's rows), and at one
  worker inputs that are homogeneous except for one generator: Cyclic-6, -7, -8 at 0.61×, 0.34×
  and 0.55×.
- **Candidate rule (§4):** keep the refusal unless the input's density is at least 0.2, or the
  caller has one worker and at most one generator is inhomogeneous.
- **Decision (§5): not adopted.** On the held-out rows the candidate ran at a geometric mean of
  0.24× (dense, one worker), 0.49× (dense, 16 workers) and 0.32× (homogeneous, one worker) of the
  current default, with one digest per row. It still fails plan §9.1 as written, on two rows:
  `cmin-2x7-n6-s1@p31` at 16 workers is 1.62× (1.55–1.64) slower, which fails (A), and
  `cyclic-8@p64` at one worker peaks at 1.16× the RSS against a bound of 1.15, which fails (B).
  The rule was not re-tuned on either.
- **Second read (§6): still not adopted.** The same rule on 32 fresh rows, publication mode, with a
  20 ms floor declared up front. The dense part ran at a geometric mean of 0.15× at one worker and
  0.34× at 16 with no row above 0.41×, and no control that could be read moved. It does not pass,
  because 14 cells at 16 workers never reached the nine clean pairs the declaration asks for: the
  contamination rule's clock test flags a quarter of the attempts on 20–110 ms solves at 16
  workers, and it voided the extension that was to re-read them, twice. The homogeneous part fails
  on memory again: homogenized Reimer-6 peaks at 1.19× and Cyclic-8 at 1.151× against 1.15.

## 2. What the refusal was put there for

The rule dates from M31-S4 ([`m31-sigf4-dispatch.md`](m31-sigf4-dispatch.md) §2, #905). Its
evidence was Cyclic alone, on the first signature engine at one worker: Cyclic-6 2.07× slower than
conventional F4, Cyclic-7 4.6× (#904) and Cyclic-8 37×, with a signature basis 7–89× the reduced
one. "Spread wider than one" was the cheapest feature that held Cyclic back, and every row inside
it ran faster.

Later notes added rows to the same side without changing the rule:

- **Hairer-2** (#1136, #1146, [`signature-variants.md`](signature-variants.md)): an oversized
  signature basis and work at signature degrees the reduced basis never reaches.
- **Reimer** (#1076, `research/1076-m35-carry/README.md`): the forced signature engine is 5.4×
  slower on Reimer-6 and exceeds the live-byte budget on Reimer-7.
- **Cyclic-8 at 8 workers** (#1134): conventional F4 scales and the signature engine does not.

And two notes found rows on the other side: #1134's planted dense rows (#1151) and #1076's
Cyclic-7 and Cyclic-8 at one worker (#1249).

## 3. Development read

Thirty-six rows at 2³¹ − 1, each on conventional F4 and on the forced signature engine, at 1 and
16 workers: the rows the two issues read, every M34 development-cohort row the refusal catches, and
two synthetic sets built to locate a feature (`rows.py`, roles `threshold` and `hypothesis`). These
are unpinned single runs beside other work. **The counts are exact; the times are exploratory and
decide nothing.** Both routes return the same reduced basis on every row both complete. All rows,
with pairs, zero rows, matrix sizes and peak RSS:
[`tables-dev.md`](../../research/1249-degree-spread/tables-dev.md).

Signature ÷ conventional F4 wall, and the count that explains it (one worker):

| rows | 1 w | 16 w | signature elements / reduced basis | largest matrix rows, F4 → signature |
|---|---|---|---|---|
| Cyclic-6, -7, -8 | 0.61, 0.34, 0.55 | 2.07, 0.77, **2.76** | 188 / 45, 883 / 209, 4,019 / 372 | 146 → 111; 1,119 → 1,008; 5,888 → 10,327 |
| planted dense 2⁴4⁴, 2⁴4³, 3⁴5² (#1151) | 0.39, 0.19, 0.22 | 0.70, 0.42, 0.48 | 222 / 6, 249 / 249, 396 / 396 | 507 → 266; 2,295 → 573; 2,557 → 936 |
| Reimer-6 | **6.05** | **12.8** | 1,638 / 95 | 1,670 → 4,171 |
| Reimer-7 | signature stops, `TooManyLiveBytes` | same | — / 227 | 10,609 → 24,291 |
| Hairer-2 | **133** | **138** | 1,873 / 72 | 2,223 → 131,610 |
| Butcher | **9.3** | **12.0** | 440 / 24 | 323 → 2,403 |
| four-body | 1.15 | 1.90 | 306 / 57 | 486 → 1,180 |
| Hairer-2-1 | 0.69 | 1.05 | 339 / 72 | 2,466 → 4,238 |

Three things follow.

**The refusal is still right where it was last defended.** On Reimer, Hairer-2 and Butcher the
signature basis is 17–26× the reduced basis and the signature matrices are 2.5–59× taller than
conventional F4's. Nothing in M31–M35 changed that.

**Cyclic changed sides at one worker and only there.** Its signature basis is still 4–11× the
reduced one, but conventional F4 spends its time on rows that reduce to zero (2,106 of 2,648
pairs on Cyclic-7, 6,014 of 7,454 on Cyclic-8) and the signature engine reduces 128 and 635 to
zero. At 16 workers conventional F4 runs Cyclic-8 5.1× faster than at one, the signature engine
does not speed up at all, and it already loses at two workers (3.8 s against 3.0 s).

**Dense mixed-degree rows favour the signature engine at both worker counts.** Its matrices are
a quarter to a half the height of conventional F4's and its signature basis is the reduced basis.

### 3.1 Two features

*Density.* The planted rows have every monomial up to each generator's degree; every row the
refusal is right about is below 3% dense. To find where the engines cross, two planted shapes were
thinned to 5–75% of their monomials (12 rows):

| density | 2⁴4³ in 7 variables, 1 w / 16 w | 3⁴5² in 6 variables, 1 w / 16 w |
|---|---|---|
| 0.05 | **1.98 / 3.34** | 0.74 / **2.55** |
| 0.10 | 0.34 / 0.91 | 0.36 / 0.74 |
| 0.20 | 0.23 / 0.62 | 0.27 / 0.63 |
| 0.35 | 0.21 / 0.51 | 0.21 / 0.45 |
| 0.50 | 0.15 / 0.40 | 0.22 / 0.55 |
| 0.75 | 0.20 / 0.43 | 0.23 / 0.52 |

The crossing is between 0.05 and 0.10. The candidate threshold is 0.2, a factor of two above the
first density at which every row favoured the signature engine, because the rule is asymmetric: a
missed win costs the saving, a wrong admission costs a multiple.

*Homogeneity.* Cyclic and Reimer have the same shape to every feature the dispatcher read: one
generator per degree, sparse, no solution at infinity by the pure-power test. They differ in
that Cyclic's generators are homogeneous except the last, and each of Reimer's carries a constant.
To test whether that is the property and not the family, Cyclic's degree profile (one generator
per degree 1..n) was put on random supports, once with every generator homogeneous but the last
and once with lower-degree terms and a constant in each (8 rows):

| row | homogeneous but the last, 1 w / 16 w | every generator inhomogeneous, 1 w / 16 w |
|---|---|---|
| n = 6, 6 terms | 0.37 / 0.74 | 0.40 / 0.79 |
| n = 6, 12 terms | 0.35 / 0.54 | 0.28 / 0.46 |
| n = 7, 7 terms | 0.20 / 0.42 | signature stops, `TooManyLiveBytes` (F4: 84 s / 15 s) |
| n = 7, 14 terms | 0.25 / 0.48 | both engines stop on their live budgets |

The homogeneous rows favour the signature engine at every size. The inhomogeneous ones do at
n = 6 and exhaust its live budget at n = 7, as Reimer does between 6 and 7. Every other row the
refusal is right about has three or more inhomogeneous generators (Hairer-2 8, Butcher 7, Reimer
n, four-body 6).

The synthetic homogeneous rows also win at 16 workers and Cyclic-8 does not, so the worker
condition comes from Cyclic, not from them.

### 3.2 Left out

- **`sd-ellipsoid-m2`** (degrees 4³6, 10 variables, 4 generators): conventional F4 stops on
  `TooManyColumns` and the signature engine completes in 1.1 s, so `Adaptive` returns a refusal
  where a basis is available. It is sparse and has three inhomogeneous generators, so neither
  feature admits it. One row is not a rule; #1134 studied the fallback that would catch it.
- **`oos-pd-5-5-d2d5-s1`** (#1151's fourth row) is refused by `Small`, not `DegreeSpread`.
- **Hairer-2-1** (0.69 at one worker) differs from Hairer-2 (133) by one linear generator. No
  pre-solve feature here tells them apart, and the candidate keeps both on conventional F4.

## 4. The candidate rule

Not adopted (§5, §6); it exists at `3e8513b6` and, re-applied on a later `main`, at `76a024c9`.
The refusal would have stayed, with two exceptions.
An input whose nonlinear degrees spread more than
`SIGNATURE_MAX_DEGREE_SPREAD` (1) goes to the signature engine when

- **(A)** `DispatchFeatures::density` is at least `SIGNATURE_SPREAD_MIN_DENSITY` (0.2), at any
  worker count; or
- **(B)** the caller has one worker and at most `SIGNATURE_SPREAD_MAX_INHOMOGENEOUS` (1) generators
  have a term below their own degree.

Both are read in the pass over the terms the dispatcher already makes
(`DispatchFeatures::inhomogeneous` is new). The small-input, linear, graded-lex and worker-crossover
rules are untouched, and a signature attempt that crosses a size limit still falls back.

## 5. Deciding read

Declared on #1249 before any held-out row was solved, and amended once, also before any was
solved: the first job (`a4fdd68fa420`) stopped on a harness panic because `sig_f4_study` has no
instantiation for 2⁶⁴ − 59 at six variables or for BabyBear and KoalaBear below eleven. Only primes
changed.

- **Arms:** `base` and `rule` are `sig_f4_study --engine entry` (`grobner::f4_signature`, the
  dispatcher `GradedEngine::Adaptive` runs) at `079cf302` and `3e8513b6`. `f4` and forced `sig`
  run on the development rows only and are diagnostic.
- **Rows** (`rows.py held-out`): ten dense rows (planted at new seeds, shapes and primes; thinned
  at 25% and 60%; a dense triangular chain under a coordinate change; minors of a matrix with
  mixed column degrees), six homogeneous rows (Cyclic-7 at 32003, Cyclic-8 at 2⁶⁴ − 59, two
  random-support ladders, two sparse homogeneous systems that are not ladders), and seven adverse
  controls (Reimer-6 at 2⁶⁴ − 353, Reimer-7 at Goldilocks, Hairer-2 at 2⁶⁴ − 59, an inhomogeneous
  ladder, thinned rows at 5% and 12%, Eco-10), plus nine development rows re-read.
- **Protocol:** `tools/bench-job`, dev mode, CCDs 1–2, 1 and 16 workers, 9 repetitions, arms
  rotated, 120 s cap, 16 GiB. Scored on the library call, paired per repetition, 95% bootstrap of
  the median (`tools/bench_stats.py`).
- **Pass rule:** plan §9.1 as written, scored separately for (A) and (B). Every held-out row whose
  route changes must complete on both arms with one digest and an upper bound of at most 1.05, with
  a geometric mean of at most 0.80 over the part; every adverse control must keep its route and
  read `no-regression` at 1.05; peak RSS within 1.15× on every row.

### 5.1 Result

Job `11a8bc4d5bfa`, 1395 attempts, all completed; 208 (14.9%) were flagged contaminated by the
journal and dropped with their pair, under the 20% that voids a session. Full table:
[`table-deciding.md`](../../research/1249-degree-spread/table-deciding.md). `rule ÷ base` on the
library call, held-out rows, median with the 95% interval of the worst row:

| part | workers | rows | geometric mean | best row | worst row | peak RSS, worst |
|---|---:|---:|---:|---|---|---:|
| (A) dense | 1 | 10 | 0.243 | 0.173 `pd-8-8-d2d4-s1@p31` | 0.731 (0.712–0.739) `cmin-2x7-n6-s1@p31` | 0.99 |
| (A) dense | 16 | 10 | 0.492 | 0.358 `pd-8-8-d2d4-s1@p31` | **1.617 (1.553–1.642)** `cmin-2x7-n6-s1@p31` | 0.92 |
| (B) homogeneous | 1 | 6 | 0.324 | 0.260 `steps-hom-7-t10-s2@p31` | 0.504 (0.499–0.511) `cyclic-8@p64` | **1.16** |
| controls, route unchanged | 1 | 11 | 1.002 | | 1.027 (1.021–1.029) `reimer-6@w353` | 1.12 |
| controls, route unchanged | 16 | 19 | 1.005 | | 1.039 (1.002–1.062) `thin-7-7-d2d4-5pc-s2@p31` | 1.15 |

The control rows include the development controls and, at 16 workers, the homogeneous rows, which
(B) leaves on conventional F4 there. Digests agree on every row at both worker counts, and no row
was refused or stopped on either arm.

**(A) fails.** `cmin-2x7-n6-s1@p31`, the maximal minors of a 2 × 7 matrix with mixed column
degrees, is a 1.2 ms solve that the signature engine takes 2.0 ms over at 16 workers. It is dense
(so (A) admits it) and tiny, and §9.1 has no size floor. The other nine dense rows are 0.36–0.60×
at 16 workers and 0.17–0.28× at one.

**(B) fails.** `cyclic-8@p64` is 0.50× in time and 1.16× in peak RSS (169 MiB against 146 MiB);
the development row `cyclic-8@p31` reads 1.17. The other five homogeneous rows are 0.26–0.36× with
RSS at 0.78–0.87.

**The read is also short of its own precision rule.** Contamination left most cells with fewer
than the nine clean pairs `regression_verdict` needs: two control cells read `no-regression`, the
rest read `stopped` at 3–8 pairs. Every control interval's upper bound is at or under 1.03 at one
worker; at 16 two cells exceed 1.05 (`thin-7-7-d2d4-5pc-s2@p31` at 1.062 and `eco-10@p31` at 1.054
on three pairs). The controls take the same route on both arms, so this measures the cost of
counting inhomogeneous generators, not a routing risk. The declared extension is for imprecise
cells, not short ones, and it could not change either failure above, so it was not run. The
controls are therefore **not shown clean**; they are unread.

### 5.2 What blocks each part

- **(A):** a floor under which dense spread inputs stay on conventional F4 at more than one worker.
  Whether an existing small-input rule should cover this row's shape is a new rule and needs its
  own declared read on rows this one has not seen.
- **(B):** the signature engine's peak memory on Cyclic-8 at one worker, 16–17% over conventional
  F4. That is the engine's, not the dispatcher's. With it under 1.15, (B) as declared has no other
  failing row here.

## 6. Second held-out read

The owner asked for the frozen candidate to be read again on a quiet machine, on rows nobody had
timed for it, with a solve-time floor stated before the data. Declared on #1249 before any timed
run; the rule is §4's, with no threshold changed.

- **Arms:** `base` and `rule` are `sig_f4_study --engine entry` at `4ab1027c` and `76a024c9` (the
  dispatcher diff of `3e8513b6` re-applied; it conflicted only in a doc comment). `main` had moved
  since the first read: #1282 changed the worker-crossover band, #1320 turned the 31-bit lane on in
  the signature engine and #1359 made `release` thin-LTO, so both arms are `--profile release-fat`
  and `bench-job` checked the fat-LTO stamp in each binary.
- **Rows** (`rows.py second`): 20 dense (planted at new seeds, primes and four new shapes; thinned
  at 30–50%; chains; column minors; products of dense forms, a new family), 12 homogeneous (Cyclic-7
  and -8 at 2⁶⁴ − 353 and 32003; random-support ladders; sparse homogeneous systems; Reimer and
  Cyclic made homogeneous with one more variable, a new family), 15 adverse controls. The first
  read's 16 route-changing rows and the five development targets were re-read as a reproduction
  and gate nothing where the candidate changes their route.
- **Floor:** a cell whose `base` median is under 20 ms is reported and does not gate. It is the
  floor of the #978 and #1141 crossover reads. Wrong output, a new stop or a changed control route
  fail at any size.
- **Peak RSS:** a cell fails only if `rule ÷ base` exceeds 1.15 and also exceeds the `base` arm's
  own max ÷ min over its clean attempts (the #1273 reading, adopted here before the data).
- **Pass rule:** plan §9.1, the two parts scored independently. Every gating cell needs nine clean
  pairs. A route-changing row needs an upper 95% bound of at most 1.05 and its part a geometric
  mean of at most 0.80 over at least four gating rows; a control needs `no-regression` at 1.05.
- **Protocol:** `tools/bench-job`, 1 and 16 workers, 12 repetitions, arms rotated, 120 s cap. One
  predeclared extension of 12 repetitions for cells short of nine clean pairs, pooled.

### 6.1 Sessions

| job | mode | attempts | contaminated | verdict |
|---|---|---:|---:|---|
| `55f1a52f1818` | publication | 0 of 2448 | | cancelled after 35 minutes: every poll refused on other sessions' compilers |
| `dd1f04f07636` | dev | 3264 | 733 (22.5%) | **void**, not scored |
| `627103bb23a0` | publication | 3264 | 257 (7.9%) | valid: the read |
| `f73e45242c16` | publication | 72 | 14 (19.4%) | valid: extension, 3 cells at one worker, pooled |
| `760e89187652` | publication | 336 | 96 (28.6%) | **void**: extension, 14 cells at 16 workers |
| `1b3ddbd5f774` | publication | 336 | 100 (29.8%) | **void**: its one re-run |

Every attempt of every job completed, with one basis digest per row. Every contamination flag in
the publication jobs is the clock test (an attempt's clock more than 3% off its arm's session
median); no attempt was flagged for foreign load. The dev session ran overnight beside other
sessions' builds and lost 675 attempts to the same test.

**The clock test is what the 16-worker cells could not get past.** In `627103bb23a0` it flagged
55 one-worker attempts and 202 at 16 workers, 193 of those on solves under 110 ms: a quarter of
the 16-worker attempts on 20–110 ms solves, and a third in the cells that ended short. On
`eco-10@p31` at 16 workers the cycle-count clock of the `rule` arm ranged from 2.6 to 3.7 GHz over
its 12 attempts, each started under the publication gate, and all 12 were flagged. An extension made only of such
cells is over the 20% line by construction, and both runs of it were. Its rule was fixed on #1249
before it ran: a void extension is re-run once, and after that its cells stay as the main session
left them. Whether those flags are real clock movement or what a cycle count reads on a 50 ms
16-thread process was not investigated here.

### 6.2 Result

Jobs `627103bb23a0` and `f73e45242c16`, publication mode, `rule ÷ base` on the library call,
paired per repetition. Full table: [`table-second.md`](../../research/1249-degree-spread/table-second.md).

| part | workers | gating rows | read (≥ 9 clean pairs) | geometric mean, read rows | best row | worst row (95%) | worst peak RSS |
|---|---:|---:|---:|---:|---|---|---:|
| (A) dense | 1 | 17 | 17 | 0.153 | 0.079 `pd-6-6-d3x3d5x3-s1@p31` | 0.212 (0.210–0.214) `chain-6-d2d4-s2@goldilocks` | 0.78 |
| (A) dense | 16 | 17 | **12** | 0.343 | 0.294 `thin-8-8-d2d4-50pc-s1@goldilocks` | 0.405 (0.403–0.409) `thin-6-6-d3d5-30pc-s3@p31` | 0.74 |
| (B) homogeneous | 1 | 11 | 11 | 0.294 | 0.139 `shom-7-d2d4-t8-s2@p31` | 0.548 (0.547–0.551) `cyclic-8@gf32003` | **1.19** |
| controls, route unchanged | 1 | 11 | 11 | 0.999 | | 1.004 (0.995–1.013) `reimer-6@goldilocks` | 1.02 |
| controls, route unchanged | 16 | 29 | **20** | 1.002 | | 1.015 (0.994–1.026) `cyclic-7@gf32003` | 1.06 |

No control changed route. Every control that was read reads `no-regression`.

**(A) does not pass, on unread cells.** At one worker all 17 gating rows and all 11 controls are
read and pass. At 16 workers five dense rows have 1–7 clean pairs (`pd-6-6-d2d5-s1@goldilocks` 1,
`chain-6-d2d3d4-s1@w353` 5, `dprod-6-d2d4-s1@p31` 6, `pd-7-8-d2d4-s1@w353` 6,
`pd-6-6-d2d4-s2@gf32003` 7; medians 0.30–0.35 on the pairs they have) and nine controls have 0–8:
`eco-10@p31` 0, `shom-6-d2d4-t8-s1@p31` 5, `shom-7-d2d4-t8-s2@p31` 5, `noon-7@goldilocks` 6,
`reimer-6@goldilocks` 6, `sd-hairer-2@p31` 6, `sd-hairer-2@p64` 6, `thin-7-7-d2d4-5pc-s2@p31` 7,
`reimer-6@p31` 8. Reimer and Hairer-2 at 16 workers are among them, and the declaration requires
each control to be read. No cell of (A) reads against it; the gate is not shown, which is not a
pass.

**(B) fails on memory.** `hreimer-6@p31` (Reimer-6 made homogeneous, seven variables) runs at 0.39×
the time and peaks at 1.194× the RSS, 79 MiB against 66, with a base spread of 1.05.
`cyclic-8@w353` runs at 0.50× and peaks at 1.151×, 171 MiB against 149, with a base spread of
1.01. The reproduction rows `cyclic-8@p64` and `cyclic-8@p31` read 1.148 and 1.146, where the
first read had 1.16 and 1.17; `cyclic-8@gf32003` reads 1.00. Cyclic-8 sits on the bound and one of
its two gating rows is over it; homogenized Reimer-6 is clearly over.

**The floor.** Seven route-changing cells are under 20 ms and do not gate: the three column-minor
rows at both worker counts (0.29–0.74×) and `steps-hom-6-t14-s5@p31` at one worker (0.28×). None is
slower on the candidate. The row that blocked (A) in the first read, `cmin-2x7-n6-s1@p31` at 16
workers, reproduces: 1.2 ms against 1.9 ms, 1.57× (1.53–1.60).

**Reproduction.** The first read's 13 dense and 8 homogeneous rows at one worker read 0.07–0.63×
and its dense rows over the floor at 16 workers 0.28–0.60×, as before.

### 6.3 What would settle each part

- **(A):** nine clean pairs on the 14 cells above. Every one is a 20–110 ms solve at 16 workers.
  That needs either a repetition count for such cells declared with the clock test's flag rate in
  mind (a third of the attempts in these cells, all of one arm on `eco-10@p31`), or a clock test that reads them.
  The time evidence is one-sided; what is missing is the read, not a margin.
- **(B):** the signature engine's peak memory. Two reads now put Cyclic-8 at 1.15–1.17× and this
  one adds a second family at 1.19×. That is the engine's, not the dispatcher's.

## 7. Not covered

- The second read measured `4ab1027c`. `main` has since changed the signature engine's final
  interreduction (#1291); nothing here was re-timed on it.
- Cyclic-9 does not finish on conventional F4 inside the 300 s research envelope, so the Cyclic
  family is held out by prime, not by size.
- (B) is fitted at exactly one inhomogeneous generator. Inputs with two are untested and stay on
  conventional F4.
- Between density 0.05 and 0.2 the signature engine won every development row from 0.10 up at one
  worker and the rule does not take them.
- From two workers up Cyclic stays on conventional F4. A signature engine that scaled there would
  reopen it; that is the engine's question, not the dispatcher's.
