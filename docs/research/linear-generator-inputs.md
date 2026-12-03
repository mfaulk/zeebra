# Inputs with many linear generators: one in 377, and its gain is off the shipping route (#1431)

**Measured at:** `17fa9f7c` (its `src/` and `examples/`), `cargo build --release --features
research-sigf4`, one worker, p = 2³¹ − 1. **Every figure is a count**; no clock was read.
**Evidence:** [`research/1431-linear-inputs/`](../../research/1431-linear-inputs/README.md).
**Follows:** [`m37-linear-generator-count.md`](m37-linear-generator-count.md) (#1421).

## Summary

#1421 found one input, `sd-robot-jcf26`, where substituting the linear generators cut the signature
engine's products to 0.357×. #1431 asks for more inputs like it, and for a gated stage if the gain
holds.

- **No more were found.** Of all 377 SymbolicData systems, `Robot-jcf26` is the only one with more
  than 5 linear generators. 13 others have 3 to 5.
- **The gain does not repeat.** On the four others that take a substitute, the signature engine's
  products are 0.974×, 0.984×, 0.994× and 0.999×.
- **The shipping engine does not use the signature engine on `jcf26`.** `adaptive` sends it to
  conventional F4 (degree spread 2), which does 118,798 products against the signature engine's
  3,204,226.
- **Substituting before dispatch changes that route for the worse.** The top degree falls from 4 to
  3, so `adaptive` picks the signature engine: 1,143,761 products.

**Recommendation: no stage.** #1431's accept rule asks for a pinned read on three inputs with many
linear generators, and this stage found one.

## What `jcf26` is

Each of its 25 linear generators fixes one variable to a number, such as `625*D6 + 1143`. They are
the parameters of a robot platform. The substitution therefore specializes constants; it does not
eliminate relations between unknowns. In the other 13 systems, between 0 and 3 linear generators are
of that kind.

## The survey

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

## Products with the substitution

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

## If a stage is built anyway (step 3)

1. **Route on the input as read.** Computing the dispatch features after the substitution makes the
   `jcf26` change above.
2. **Run it only inside the signature engine,** after dispatch has chosen that engine. On `jcf26` it
   would then not run under `adaptive`; only a forced signature run would gain.
3. **Gate on generators that fix one variable to a number,** not on the share of linear generators.
   `jcf26` has 25 of them and no other system here has more than 3. One system cannot set a threshold.
4. **Keep the linear generators and every variable,** and take a substitute only where it is shorter,
   so the ideal and the reduced basis do not change.

A caller who knows the parameters can already specialize them with `grobner::transform` before the
run.

## Limits

- **One collection.** Circuits compiled without optimization keep many linear constraints and were not
  counted: no circom compiler was available on this host.
- **Round-function systems are out of scope here.** #1431 names them, and the owner decision of
  2026-12-02 on #1189 keeps such models in the private research repository.
- **Wang-92f was not solved.** `m34_matrix` has no 17-variable instantiation. It takes no substitute.
- **One field, and no time.** #1421 saw the same counts at 2³¹ − 1 and 2⁶⁴ − 59 on `jcf26`.
