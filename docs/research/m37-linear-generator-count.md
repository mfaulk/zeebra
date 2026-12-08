# Linear generators across the corpora: a count, and what substituting them does (#1421)

**Verdict:** rejected. Linear substitution did not earn a stage within M37. Broader cohorts were studied separately.

**Measured at:** `41a6f456`, plus this note's harness (`examples/linear_generator_count.rs`), which
adds no library code. **Every figure is a count**, so none depends on the machine or the build
profile, and no clock is reported. **Evidence:**
[`research/1421-linear-generators/`](../../research/1421-linear-generators/README.md).

## Summary

grobx row-reduces its generators before a run and substitutes the variables its linear generators
lead, keeping a substitute only where it is shorter. Zeebra does neither. This counts what that
preprocessing would find in 410 corpus rows (190 systems), then applies the substitution in front
of both engines on the rows where it changes anything.

- **C's rule is met.** 151 of 410 rows (36.8%) have a linear generator that leads a variable. The
  rule (plan §6) asks for a tenth.
- **A substitute is taken on 19 rows (4.6%), and on no panel row.** Katsura, Eco and Cyclic each
  have one dense linear generator, and substituting it lengthens every generator that holds the
  variable. Total terms fall by 358 of 89,577 (0.40%).
- **Where it applies, the reduced basis is unchanged and the work barely moves.** On 7 systems and
  both engines, coefficient products change by −5% to +20% on conventional F4 and by −13% to +5% on
  the signature engine. The one exception is `sd-robot-jcf26`, with 25 linear generators in 34,
  where the signature engine does 0.357× the products.
- **Decision: no-go for conventional F4. No-go inside M37 for the signature engine**, because no
  panel row can change. The `sd-robot-jcf26` result is filed as #1431, for inputs with many linear
  generators, outside the panel.

## What was counted

For each row, with generators as vectors over their monomials:

| Count | Definition |
|---|---|
| Linear | Nonzero generators whose every term has degree at most 1 |
| Led | Rows of the linear generators' reduced row echelon form that lead with a variable |
| Reduce to zero | Generators less the rank of all generators over their monomials |
| Holders | Generators of degree 2 or more that hold a led variable |
| Substitutes taken | Holders whose substitute has strictly fewer terms |
| Terms before, after | Total terms of all generators, as read and with the taken substitutes |

Two conventions matter. The echelon form takes the variables in declared order, so a row leads its
earliest declared variable. And a substitute is judged on its final length. grobx also abandons a
substitution whose intermediate sum reaches the generator's length (its `MANUAL.md`, *The linear
generators substituted*, at `8005a2a`), so these counts are an upper bound on what grobx takes.

## The count

| Cohort | Rows | With a led variable | Substitute taken | A generator reduces to zero | Terms before | Terms after |
|---|---:|---:|---:|---:|---:|---:|
| M36 panel, 52 scored and 12 frontier rows | 64 | 20 | 0 | 0 | 26,556 | 26,556 |
| Cross-library ladder (`corpus::ladder`) | 52 | 41 | 5 | 0 | 2,775 | 2,767 |
| Public corpus (#679) | 6 | 2 | 0 | 0 | 152 | 152 |
| Wide corpus | 34 | 18 | 0 | 0 | 15,832 | 15,832 |
| M34 public corpus | 124 | 50 | 14 | 6 | 10,946 | 10,596 |
| M34 structural corpus | 130 | 20 | 0 | 0 | 33,316 | 33,316 |
| **All** | **410** | **151 (36.8%)** | **19 (4.6%)** | **6** | **89,577** | **89,219** |

A row is a system at one field. By system, 68 of 190 have a led variable and 9 take a substitute.
Five wide-corpus rows at BN254 are not counted: the harness holds residues below 2⁶⁴, and the same
generators are counted at the 64-bit fields. No count differed between the fields of a system,
except `cyclic-4` over GF(2). The per-system table is
[`tables.md`](../../research/1421-linear-generators/tables.md).

On the M36 and M37 panel, the 20 rows are Katsura 12–13 and Eco 12–14 at four fields. Each has one
linear generator and leads one variable, and no substitute is shorter. Chandrasekhar-H, dense MQ
and Noon have no linear generator.

The families with a led variable:

| Family | Linear generators | Led | Substitutes taken |
|---|---:|---:|---:|
| Katsura, Eco, Cyclic 5–11 | 1 | 1 | 0 |
| Cyclic-4; sparse `mq-random-14` | 1 | 1 | 1 |
| Phosphorylation 2–7 | 3 | 3 | 0 |
| Hairer-1, Hairer-2, Hairer-2-1 | 3–5 | 3–5 | 0 |
| Bjoerk-8, Butcher, Raksanyi, Trinks, Chemkin | 1–5 | 1–5 | 0 |
| Toric slices (4 systems) | 2–7 | 2–7 | 0 |
| Signal theory f633–f966 | 2 | 2 | 2 |
| Robot fabrice24, rr | 1 | 1 | 5 |
| Robot jcf26 | 25 | 25 | 8 of 9 holders |

The only generators that row-reduce to zero are in the signal-theory systems: 1 of 9 at f633, 2 of
15 at f855 and 9 of 24 at f966.

## The substitution in front of both engines

C's rule is met, so step 2 ran. `linear_generator_count --substitute` writes each catalog record
with its taken substitutes in place, and `m34_matrix` solves the record as read and substituted at
one worker: conventional F4 (`--engine f4`) and the forced signature engine (`--engine sig`). The
14 catalog rows that take a substitute are 7 systems at two fields. Counts were identical at both
fields, so one line is shown per system. The five ladder rows (`cyclic-4`, `mq-random-14`) are not
catalog records and were not run; their change is 1 or 2 terms.

Products are row operations plus backward-pass products for conventional F4, and
`coefficient_products` for the signature engine.

| System | F4 batches | F4 products | F4 ratio | Signature batches | Signature products | Signature ratio |
|---|---:|---:|---:|---:|---:|---:|
| signaltheory-f633 | 8 → 8 | 14,917 → 17,827 | 1.195 | 9 → 9 | 4,560 → 4,401 | 0.965 |
| signaltheory-f744 | 9 → 9 | 321,219 → 321,185 | 1.000 | 9 → 9 | 1,758,909 → 1,671,796 | 0.950 |
| signaltheory-f855 | 10 → 10 | 3,738,946 → 3,810,358 | 1.019 | 15 → 15 | 60,028,091 → 62,968,667 | 1.049 |
| signaltheory-f966 | stops | stops | | 22 → 22 | 6,162,299,685 → 6,177,912,676 | 1.003 |
| robot-fabrice24 | 10 → 9 | 117,248 → 111,778 | 0.953 | 10 → 9 | 1,100,145 → 1,098,681 | 0.999 |
| robot-rr | 10 → 10 | 1,744 → 1,769 | 1.014 | 7 → 8 | 1,317 → 1,142 | 0.867 |
| robot-jcf26 | 13 → 10 | 118,798 → 117,254 | 0.987 | 10 → 10 | 3,204,226 → 1,143,761 | 0.357 |

**The reduced basis is the same on every completed pair**, 26 of 28 by `basis_sha256`. Conventional
F4 stops on its live-entry budget on `signaltheory-f966` in both arms, after the same 14 batches.

The geometric mean of the ratio is 1.025 on conventional F4 (6 systems) and 0.841 on the signature
engine (7 systems), or 0.970 without `robot-jcf26`. Fewer input terms did not mean fewer products:
`signaltheory-f633` loses 12 of 74 terms and conventional F4 does 19.5% more work.

## Decision

| Engine | Decision | Why |
|---|---|---|
| Conventional F4 | **No-go** | 1.025 on the rows that change, and 4.6% of rows change |
| Signature engine | **No-go inside M37**; follow-up #1431 | No panel row takes a substitute. One off-panel system gains 2.8× |

C's rule was pre-declared on "rows with a variable to substitute", and by that reading it is a go:
that is why step 2 ran. The stricter reading, rows where a substitute is taken, gives 4.6% and
would have failed. Step 2 is what decides the stage, and it says the stage cannot move an M37
score. #1431 covers a signature-engine stage gated on the input having many linear generators.

## Limits

- **Only the substitution was applied.** grobx also takes its inputs in reduced row echelon form.
  That was counted (6 rows have a dependent generator) but not run in front of an engine.
- **The pivot is the earliest declared variable.** A sparser choice of led variable could make a
  substitute shorter where this count found none. Katsura's and Eco's linear generators hold nearly
  every variable, so no choice helps there.
- **One system carries the signature-engine gain.** `sd-robot-jcf26` is the only input with more
  than 7 linear generators.
- **No time was read.** A product count does not price the substitution itself or a changed
  symbolic stage.

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1421 RUSTC_WRAPPER=""
bash research/1421-linear-generators/run.sh
cargo test --example linear_generator_count
```
