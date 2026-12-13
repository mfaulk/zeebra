# Which circuit structures survive lowering? (#1977)

**Verdict:** reference. Test row reuse and separators on the coupled AIR chain. Only two four-variable controls split into independent components. Affine elimination needs a fill check.

**Measured at:** `e5f42cb2`, Apple M4 Pro, macOS arm64, Python 3.14.2, rustc 1.95.0.
The [table](../../research/1977-structure/table.md) covers 20 importer fixtures, three
bound AIR heights, 23 Poseidon2 point presentations and nine Feistel-MiMC rounds.
The [protocol](../../research/1977-structure/README.md) specifies fields, block splits,
tests and historical solve clocks. This census changes no equations or solver policy.

## The extra trace rows repeat

| AIR height | Variables | Terms | Affine | Used once or twice | Width | Shift classes | Cross-block generators |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 314 | 130,243 | 32 | 45 | 59 | 314 | 16 |
| 2 | 612 | 260,455 | 48 | 74 | 59 | 330 | 32 |
| 4 | 1,208 | 520,879 | 80 | 132 | 59 | 330 | 64 |

At height four, 878 of 1,208 generators repeat a previous equation under translation
of the row index, including coefficients. The first extra row adds 16 transition
classes. The last two add none. A single connected component persists at every
height. The 141-variable halo2 Poseidon layout has width five yet all 139 equations
remain distinct under the same test. The ACIR logic circuit has seven classes among
40 generators under arbitrary renaming, and sum has four among 29.

## Decisions for the next experiments

- **#1932, go on AIR.** Cache translated equation structure across rows. Separate
  public bindings and transitions. Equality of input equations alone establishes
  nothing about the later elimination trace.
- **#1036, no-go as a wide-input optimization.** Only the two field variants of
  the tiny rounds AIR split. Keep them as correctness fixtures. An unused wire in
  R1CS roles-o0 contributes no independent equations.
- **#1037, go on separators.** Test the 16 inter-row equalities per AIR boundary,
  halo2 Poseidon and MiMC (width two from round three). Greedy width is an upper
  bound. It does not establish the cost of solving a separator.
- **#1978, go with a fill bound.** All 48 affine pivot choices on chain 1 bound
  the new total at 130,241 terms, only two fewer. ACIR logic ranges from 119 to
  175 against 128. Every halo2 lookup choice exceeds the original 115. The
  permutation models have no affine generators. Recalculate after each step.
- **#1975, no-go under strict no-growth.** Chain 1 has 282 variables with one
  nonlinear definition. Only 16 meet a no-growth term bound, also 16 at heights
  two and four. The audit identifies all 16 as final-row outputs in columns
  282 through 297, each used once. An internal substitution experiment needs
  some fill allowance or a tighter estimate as well as a degree cap. Goldilocks
  RP2 has ten such definitions and KoalaBear RP3 has 19, with none passing that
  conservative bound. Use these as controls for cancellation and degree growth.
- **#1979 and #1976, go on chain orders.** Compare row and reverse-row orders on
  AIR and round blocks on MiMC. The four-row AIR has 64 cross-block equations
  including the first 16 public links. The RF2 point rows have width V−1, so use
  them as dense controls. Goldilocks has eight twice-used variables despite this
  width. KoalaBear has none. Low incidence alone misses the difference in width.

The Python census separates the costs of graph construction and elimination, fill
and pattern matching. On chain 4 these took about 98, 312 and 363 ms respectively.
They price an offline study. Any online detector needs a same-machine read against
the actual solve. The small importer examples cannot establish prevalence in deployed
circuits. That question still depends on #1368. This study uses existing permutation
models only and leaves #1747 unchanged.
