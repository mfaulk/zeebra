# Inputs with many linear generators: common in reaction networks, with no gain on a large one (#1431)

**Verdict:** rejected for a substitution stage on the measured evidence. The larger solves offered no useful saving under the shipping dispatch.

**Measured at:** `17fa9f7c` for SymbolicData and `ec08196b` (tag `measured/1431-biomodels`) for
BioModels, `cargo build --release --features research-sigf4` (BioModels with thin LTO), one worker,
p = 2³¹ − 1. **Every figure is a count**; no clock was read.
**Evidence:** [`research/1431-linear-inputs/`](../../research/1431-linear-inputs/README.md).
**Follows:** [`m37-linear-generator-count.md`](m37-linear-generator-count.md) (#1421).

## Summary

#1421 found one input, `sd-robot-jcf26`, where substituting the linear generators cut the signature
engine's products to 0.357×. #1431 asks for more inputs like it, and for a gated stage if the gain
holds.

- **SymbolicData has no more.** Of its 377 systems, `Robot-jcf26` is the only one with more than 5
  linear generators. 13 others have 3 to 5.
- **BioModels has many.** 41 of the 104 nonlinear steady-state systems read from its curated models
  have 5 or more. Only 10 of the 41 take a substitute.
- **On BioModels the gain is confined to trivial solves.** Eight of the 10 were solved in both arms. The
  signature engine's products fall on four of them, the largest from 2,205 to 0, and rise on two. The
  largest solve, 107,135 products, does 1.429× the work.
- **The two hard ones do not finish in either arm,** and stop at the same signature products.
- **On SymbolicData,** the signature engine's products are 0.974×, 0.984×, 0.994× and 0.999× on the
  four others that take a substitute.
- **The shipping engine does not use the signature engine on `jcf26`.** `adaptive` sends it to
  conventional F4 (degree spread 2), which does 118,798 products against the signature engine's
  3,204,226.
- **Substituting before dispatch changes that route for the worse.** The top degree falls from 4 to
  3, so `adaptive` picks the signature engine: 1,143,761 products.

**Recommendation: no stage now.** Inputs with many linear generators exist, so the accept rule's pinned
read could be run. Counting #1421's systems too, no signature solve above 5,000 products lost more than
5.0% of them, except `jcf26`, on a route `adaptive` does not take.

## What `jcf26` is

Each of its 25 linear generators fixes one variable to a number, such as `625*D6 + 1143`. They are
the parameters of a robot platform. The substitution therefore specializes constants; it does not
eliminate relations between unknowns. In the other 13 systems, between 0 and 3 linear generators are
of that kind.

## The SymbolicData survey

`survey.py` reads every `XMLResources/IntPS` file at the revision the M34 public corpus pins. All 377
parsed. The terms columns and "taken" are from `linear_generator_count`, under #1421's conventions.

| System | Variables | Linear | Fix one variable | Substitutes taken | Terms |
|---|---:|---:|---:|---:|---:|
| Robot-jcf26 | 34 | 25 | 25 | 8 | 252 → 153 |
| Geometry.Chou.313_1 | 15 | 5 | 1 | 0 | 31 |
| Hairer_2_1 | 13 | 5 | 1 | 0 | 42 |
| Verschelde.chemkin | 13 | 5 | 3 | 0 | 46 |
| Geometry.Brocard_1 | 13 | 4 | 2 | 4 | 49 → 41 |
| Hairer_2 | 13 | 4 | 0 | 0 | 40 |
| Wang-92f | 17 | 4 | 0 | 0 | 44 |
| Geometry.Chou.296_1 | 11 | 3 | 1 | 1 | 23 → 21 |
| Geometry.Chou.296_2 | 13 | 3 | 1 | 2 | 32 → 28 |
| Geometry.Chou.297_1 | 11 | 3 | 1 | 0 | 22 |
| Geometry.Chou.35_1 | 11 | 3 | 1 | 0 | 29 |
| Geometry.Chou.445_1 | 15 | 3 | 1 | 2 | 53 → 49 |
| Hairer_1 | 8 | 3 | 0 | 0 | 17 |
| Pfister_2 | 13 | 3 | 0 | 0 | 56 |

55 gamba fixtures on disk were also scanned, and none has 5 or more linear generators. That was a
local subset, and the fixtures are GPL-3.0, so nothing from them is kept here.

## Products with the substitution, SymbolicData

Products are counted as in #1421. The reduced basis is the same on all ten pairs, by `basis_sha256`.

| System | F4 as read | F4 ratio | Signature as read | Signature ratio |
|---|---:|---:|---:|---:|
| Robot-jcf26 | 118,798 | 0.987 | 3,204,226 | 0.357 |
| Geometry.Brocard_1 | 12,484,384 | 0.933 | 4,491,891,090 | 0.974 |
| Geometry.Chou.296_1 | 653 | 0.727 | 1,639 | 0.999 |
| Geometry.Chou.296_2 | 8,014 | 0.963 | 12,024 | 0.984 |
| Geometry.Chou.445_1 | 136,938 | 0.976 | 158,839 | 0.994 |

The `jcf26` figures equal #1421's.

## The route

| System | Route, as read | Route, substituted | F4, substituted | Signature, substituted |
|---|---|---|---:|---:|
| Robot-jcf26 | conventional F4 (`DegreeSpread`) | **signature** | 117,254 | 1,143,761 |
| Geometry.Brocard_1 | conventional F4 (`DegreeSpread`) | conventional F4 (`DegreeSpread`) | 11,652,201 | 4,372,951,765 |
| Geometry.Chou.296_1 | signature | signature | 475 | 1,637 |
| Geometry.Chou.296_2 | signature | signature | 7,719 | 11,828 |
| Geometry.Chou.445_1 | signature | signature | 133,609 | 157,941 |

`SIGNATURE_MAX_DEGREE_SPREAD` is 1, and `jcf26`'s nonlinear degrees go from 2–4 to 2–3. A product does
not cost the same in the two engines, so these ratios are not time ratios.

## BioModels steady states

BioModels publishes its models under CC0-1.0
([terms of use](https://www.ebi.ac.uk/biomodels/termsofuse)). `biomodels.py` reads the 640 curated
models of release 31 (2017) from their SBML and writes each steady state: the ODE right-hand sides,
with one per conservation law replaced by that law at the initial amounts. Parameters take their
declared values and do not become generators. ODEbase derives such systems too, but its home page
states no licence, so nothing was taken from it.

| Models | Count |
|---|---:|
| Curated models | 640 |
| Refused: a rate not polynomial over ℚ, events, rate rules, no state species, variable stoichiometry | 521 |
| Systems read | 119 |
| Nonlinear systems | 104 |
| With 5 or more linear generators | 41 |
| With 10 or more | 17 |
| At least half of the generators linear | 13 |
| Of the 41, no generator fixes one variable | 28 |
| Of the 41, a substitute is taken | 10 |

Most of the linear generators are conservation laws and linear rate equations, relations between
unknowns, and most of their substitutes are longer than the generator as read. The threshold of 5 and
the population were fixed before any product was counted.

The 10 systems that take a substitute:

| System | Variables | Linear | Substitutes taken | Signature as read | Substituted | Ratio | F4 ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 50 | 14 | 12 | 2 | 38 | 18 | 0.474 | 0.800 |
| 52 | 11 | 7 | 3 | 14 | 14 | 1.000 | 0.548 |
| 94 | 33 | 8 | 1 | stops at 38,476,316,448 | stops at 38,476,316,448 | | killed |
| 105 | 33 | 8 | 5 | 1 | 10 | 10.000 | 1.208 |
| 163 | 16 | 8 | 2 | 266 | 251 | 0.944 | 0.691 |
| 205 | 194 | 59 | 2 | stops at 1,284,878 | stops at 1,284,878 | | stops |
| 314 | 10 | 6 | 2 | 8 | 4 | 0.500 | 0.448 |
| 478 | 29 | 11 | 1 | 107,135 | 153,125 | 1.429 | 0.947 |
| 546 | 7 | 5 | 2 | 0 | 0 | | 0.400 |
| 559 | 89 | 36 | 30 | 2,205 | 0 | 0.000 | 0.030 |

- **The reduced basis is the same** on all 16 completed pairs (eight systems, both engines), by
  `basis_sha256`. 105, 478 and 559 have a one-element basis.
- **94 and 205 do not finish.** 94 stops after 11 signature batches and 205 after 4, in both arms.
  Conventional F4 was killed at 90 s on 94 and stops on 205 (5,992,043 and 5,991,755 products).
- **559 is the closest to `jcf26`:** 13 generators fix one variable, and 30 substitutes are taken. All
  of the signature engine's products go.
- **Route.** `adaptive` picks the signature engine on the eight solved systems as read. On 50 and 546
  it classes the substituted input as linear and takes conventional F4.

## If a stage is built anyway (step 3)

1. **Route on the input as read.** Computing the dispatch features after the substitution makes the
   `jcf26` change above.
2. **Run it only inside the signature engine,** after dispatch has chosen that engine. On `jcf26` it
   would then not run under `adaptive`; only a forced signature run would gain. On 559 it would run.
3. **Do not gate on the number or share of linear generators.** 31 of the 41 BioModels systems take no
   substitute, and 478 (11 linear of 29) gets worse. Generators that fix one variable to a number are
   the candidate feature: `jcf26` has 25, BioModels 559 has 13, and no other nonlinear system here has
   more than 3. Both gain. Two systems, found by looking at the results, cannot set a threshold or
   score it: a gate on this count needs inputs not listed here.
4. **Keep the linear generators and every variable,** and take a substitute only where it is shorter,
   so the ideal and the reduced basis do not change.

No gate was fitted. The BioModels systems were to be split by odd and even model number, to design a
gate on one half and score it on the other; only 559 has the candidate feature, so the split was not used.

A caller who knows the parameters can already specialize them with `grobner::transform` before the
run.

## Limits

- **Two collections.** PHCpack's demonstration systems and other kinematics collections were not read.
- **The BioModels importer has one check,** a four-species enzyme network compared by hand. No second
  SBML reader confirmed the systems, the three with a one-element basis included.
- **Rational rate laws were refused,** not cleared of denominators: 213 models have a non-constant
  divisor or exponent. The 31 systems that take no substitute were not solved: both arms are equal.
- **No circuits.** Circuits compiled without optimization keep many linear constraints and were not
  counted: no circom compiler was available on this host.
- **Round-function systems are out of scope here.** #1431 names them, and the owner decision of
  2026-12-02 on #1189 keeps such models in the private research repository.
- **Wang-92f was not solved.** `m34_matrix` had no 17-variable instantiation then. It takes no substitute.
- **The substitution's own cost was not counted,** so 2,205 → 0 is not a saving of that size.
- **One field, and no time.** #1421 saw the same counts at 2³¹ − 1 and 2⁶⁴ − 59 on `jcf26`.
