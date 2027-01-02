# Checked R1CS import

`zeebra::r1cs` imports a narrow R1CS v1 profile over a caller-selected prime field.
It preserves original sparse rows, row IDs, wire-to-label mapping, public-interface roles,
declared private-input counts and optional Circom symbols before producing any polynomials. The
[design gate and evidence](../research/bounded-r1cs.md) record the public fixture round-trip,
independent reader and producer identities, exhaustive small-field checks, and bounded pilot.

## Import, expand, check

```rust
use zeebra::{
    fields::Bn254Fr,
    r1cs::{ImportLimits, R1cs, WireRole},
    FiniteField, One, Zero,
};

let bytes = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/r1cs/multiplier.r1cs"));
let rows = R1cs::<Bn254Fr>::parse(bytes, &ImportLimits::default()).unwrap();
assert_eq!(rows.wire_role(1), Some(WireRole::PublicOutput));
let system = rows.expand::<3>().unwrap();
assert_eq!(system.variable_to_wire, vec![1, 2, 3]);

// The producer's original witness order is [one, product, a, b].
let wires = [Bn254Fr::one(), Bn254Fr::new(15), Bn254Fr::new(3), Bn254Fr::new(5)];
let original = rows.evaluate_assignment(&wires).unwrap();
let expanded: Vec<_> = system.polynomials.iter().map(|p| p.eval(&wires[1..])).collect();
assert_eq!(original, expanded);
assert!(original.iter().all(Zero::is_zero));
```

`evaluate_assignment` computes `(A·w)(B·w) − C·w` directly from the original sparse rows;
it does not invoke the converter or evaluate a polynomial. It returns one residual per
original row, so a nonzero value identifies a failed row. Assignment length must equal the
R1CS file's retained wire count, and assignment wire zero must be one.

The expansion substitutes constant one for wire zero and maps original wire `i > 0` to
polynomial variable `i − 1`. `expand::<N>()` refuses if `N < wire_count − 1`; it does not
change Zeebra's const-generic arity. Choose exact capacity for dimension-sensitive solving:
extra coordinates are unconstrained padding, not additional witness wires. Capacity also
cannot exceed `max_wires − 1`, which bounds each monomial's storage.

Every original row receives a polynomial and retains its row ID, including tautologies that
expand to zero and impossible constant-only rows. `ExpansionStats` reports source sparse terms,
raw A-by-B products before cancellation, retained polynomial terms, and the largest row.
No solver is invoked by import, expansion, or assignment checking.

## Accepted profile and refusals

The parser requires magic `r1cs`, version one, and exactly one each of sections 1 (header),
2 (constraints), and 3 (wire-to-label map), in any order. Custom-gate and unknown sections
return `UnsupportedSection`. This deliberately narrower profile also refuses extension
sections that the broader format permits readers to ignore.

The requested field must have equal order and characteristic and a canonical modulus width
of 8, 16, 24, or 32 bytes. The modulus must match exactly; field reduction never repairs a
wrong modulus. Sparse factors must have strictly increasing, in-range wire IDs and nonzero
coefficients strictly below the modulus. Nonminimal field widths, duplicate sections, invalid
counts, duplicate/out-of-range labels, trailing bytes, and truncation fail explicitly.
The API returns no partial model or partial expansion on failure.

`wire_role` identifies the constant and public output/input prefix. `Header.private_inputs`
is the producer's declared count, which can include optimized-out signals. It does not identify
retained private-input wires: pinned Circom 2.2.3 `--O2` keeps that original count while deleting
inputs and renumbering later internal witnesses. Nonpublic wires therefore have
`UnclassifiedWitness` role when the declared private count is nonzero, and `Internal` role
when it is zero. Private declarations need not fit the retained nonpublic wire count. No role
is inferred from label numbers or symbol names; exact private-wire identity needs additional
producer metadata. Wire zero's canonical label must be zero. Labels do not permute variables.

Attach optional UTF-8 Circom `.sym` records with `with_symbols(text)`. Labels and qualified
names must be unique, and any label selected by the binary wire map must name that same wire.
Other labels may alias a wire or retain `-1` as an optimized-out signal without acquiring a
polynomial variable. Component IDs and names are retained. Symbol order is normalized by label.

`source_digest` hashes the exact input bytes. `canonical_digest` hashes the checked binary with
section order normalized to 1, 2, 3; original rows and maps remain ordered. Symbols are excluded
from that binary identity. `symbol_digest` separately binds a nonempty canonical symbol
sidecar to the model's canonical digest. `to_bytes` emits that canonical R1CS representation.

## Limits and runnable example

Default `ImportLimits` are 16 MiB per binary or symbol sidecar, 100 wires including constant
wire zero, 1,000 rows, 10,000 symbol records, 100,000 A-by-B products, 100,000 retained expanded
terms, and a 60-second cooperative deadline per parsing, symbol or expansion operation.
The API accepts an existing byte slice, so callers must also bound input allocation before
parsing; the example uses a limited read. Callers can supply smaller or explicitly larger
limits. Deadlines do not interrupt an
individual field operation, and structural counts are not process-memory bounds.
Use an external supervisor for a hard end-to-end wall or process-memory ceiling; the retained
pilot used 60 seconds and a stricter 512 MiB virtual-address-space ceiling per child.

The example compiles fields `7` and `bn254` and capacities `0,1,2,3,4,6,8,16,32,64,99`:

```sh
cargo run --release --no-default-features --example r1cs_import -- \
  tests/fixtures/r1cs/multiplier.r1cs --field bn254 --capacity 3 \
  --symbols tests/fixtures/r1cs/multiplier.sym --assignment 1,15,3,5
```

The JSON separates parse, expansion/model, original-row checking, polynomial checking, and
process-high-water observations. An unsupported capacity or malformed file produces a structured
refusal and a nonzero exit status. `--max-products N` demonstrates the expansion budget.
`solve_ns` and `recovery_ns` are null because those operations are outside this adapter.
Only the active assignment wires are copied into a padded polynomial point.

The Rust integration suite is offline; Circom, Node and the independent reader are required
only to regenerate the pinned fixture and research evidence. See the
[reproduction commands](../../research/r1cs-725/README.md).

## Customizable constraint systems

`zeebra::ccs::Ccs` (#1368) is the form R1CS, Plonkish and AIR all lower to.
It implements the row relation in
[Setty, Thaler and Wahby, Definition 2.2](https://eprint.iacr.org/2023/552.pdf#page=4).

A system has sparse `m × n` matrices `M_0..M_{t-1}` and terms `(c_i, S_i)`, where each `S_i` is a multiset of matrix
indices. An assignment `z` satisfies the system when `Σ_i c_i · ∘_{j ∈ S_i} M_j z = 0`, with `∘`
the entrywise product. A repeated index in `S_i` is a repeated factor, and an empty `S_i` is the
constant `c_i` in every row. The largest multiset size gives the system's degree.

For each term and row, `expand_within` counts the product of the selected row lengths before
cancellation. An empty multiset contributes one product. A multiset containing an empty matrix
row contributes zero, wherever that factor appears. If the total exceeds `max_products` or
cannot fit in `usize`, expansion returns `CcsError::Limit`.

Columns follow the R1CS convention above: column 0 is the constant one and column `i > 0` is
variable `i − 1`. The paper lays `z` out as `(w, 1, x)`; that is the same set of systems with the
columns in another order. `Ccs::from_r1cs` is R1CS as the special case `M = (A, B, C)` with terms
`+1·(A∘B)` and `−1·C`. `evaluate_assignment` computes the residuals straight from the matrices.
`expand` returns the same `Expansion` that `R1cs::expand` does, under the same `ImportLimits`, so
whatever takes an R1CS expansion takes this one too.

```rust
use zeebra::{
    ccs::{Ccs, SparseMatrix, Term},
    fields::Zp32003,
    FiniteField, MultivariatePolynomial, One, Zero,
};

// x^3 = y over z = (1, x, y): one matrix picks x, one picks y, and x's appears three times.
let one = Zp32003::one();
let x = SparseMatrix::new(3, vec![vec![(1, one)]]).unwrap();
let y = SparseMatrix::new(3, vec![vec![(2, one)]]).unwrap();
let cube = Term { coefficient: one, matrices: vec![0, 0, 0] };
let minus_y = Term { coefficient: -one, matrices: vec![1] };
let ccs = Ccs::new(1, 3, vec![x, y], vec![cube, minus_y]).unwrap();
assert_eq!(ccs.degree(), 3);

let z = [one, Zp32003::new(2), Zp32003::new(8)];
assert!(ccs.evaluate_assignment(&z).unwrap().iter().all(Zero::is_zero));
let system = ccs.expand::<2>().unwrap();
let expected = MultivariatePolynomial::<2, Zp32003>::parse("x^3-y", ["x", "y"]).unwrap();
assert_eq!(system.polynomials, vec![expected]);
```

Plonkish per-row selectors fit by folding them into the matrices. For a gate
`q_L·a + q_R·b + q_O·c + q_M·a·b + q_C = 0`, one matrix holds each row's linear part
`q_L·a + q_R·b + q_O·c + q_C·1`, and the product term is `(q_M·a) ∘ b`. The module's tests lower a
two-gate circuit that way.

## Noir circuits

`zeebra::acir::Acir` reads the text `nargo compile --print-acir` prints, and lowers the `main` circuit
to a `Ccs`. It was written against Noir 1.0.0.

```sh
nargo compile --print-acir > circuit.acir
```

This circuit returns 1 if `x` is zero and 0 otherwise, and computes `1/x` in an unconstrained
function. It forgets the second constraint that makes that sound:

```rust
use zeebra::{
    acir::Acir, fields::Bn254Fr, grobner::f4, r1cs::ImportLimits, FiniteField, MonomialOrder,
    MultivariatePolynomial,
};

let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/acir/is_zero_bug.acir"));
let circuit = Acir::<Bn254Fr>::parse(text, &ImportLimits::default()).unwrap();
assert_eq!(circuit.private_parameters(), &[0]); // x
assert_eq!(circuit.return_values(), &[1]);
assert_eq!(circuit.hint_outputs(), &[2]);

// Fix x = 7. A sound circuit would now force the output: the basis would contain `out`.
let names = ["x", "out", "inverse"];
let mut system = circuit.ccs().expand::<3>().unwrap().polynomials;
system.push(MultivariatePolynomial::parse("x-7", names).unwrap());
let basis = f4(&system, MonomialOrder::GradedReverseLexicographic).unwrap();
let out = MultivariatePolynomial::<3, Bn254Fr>::parse("out", names).unwrap();
assert!(!basis.contains(&out)); // any output has a witness

let sound = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/acir/is_zero.acir"));
let circuit = Acir::<Bn254Fr>::parse(sound, &ImportLimits::default()).unwrap();
let names = ["x", "out", "inverse", "t"];
let mut system = circuit.ccs().expand::<4>().unwrap().polynomials;
system.push(MultivariatePolynomial::parse("x-7", names).unwrap());
let basis = f4(&system, MonomialOrder::GradedReverseLexicographic).unwrap();
assert!(basis.contains(&MultivariatePolynomial::parse("out", names).unwrap()));
```

| Opcode | Lowering |
|---|---|
| `ASSERT` | One row |
| `BLACKBOX::RANGE` | The input's bits as new columns, each 0 or 1, and one row for their sum. Nothing, at a width that holds every residue |
| `BLACKBOX::AND`, `XOR` | Both operands' bits, one row per output bit, and one row for the output. Refused at a width as wide as the field |
| `BRILLIG CALL` | No row: an unconstrained hint. Its outputs are columns, listed by `hint_outputs` |
| `INIT` | No row: it names the block's cells |
| `READ`, `WRITE` | One selector column per cell, 1 at the cell the index names, with one row each and one for their sum; then one row per cell. A `WRITE` also adds one new column per cell |
| `INIT CALLDATA`, `INIT RETURNDATA`, `CALL`, other black boxes | Refused with `UnsupportedOpcode` |

- **The field is the caller's choice.** The text does not name it. Noir's default is the BN254 scalar
  field. An integer at or above the modulus is refused, but a wrong larger field is not detected.
- **Columns.** Column 0 is the constant one, then each witness the circuit mentions, in increasing
  order, then the introduced columns. `columns` says which is which, and `row_lines` gives the line each row
  came from.
- **Checking an assignment.** `assignment` takes the witness values and fills in the introduced columns, ready for
  `Ccs::evaluate_assignment`. A value outside its range, or an index past the end of its block,
  leaves a nonzero residual.
- **Scope.** Reading stops after `main`. Text holding a second program is refused.

A range check adds one variable per bit, and a memory access up to two per cell, so `max_wires` is
the limit most circuits reach first. Accesses that share an index witness and a block length share
their selectors. The survey of the other formats is in
[`constraint-formats.md`](../research/constraint-formats.md).

## Plonky3 AIRs

`zeebra::air::Air` reads the JSON that Plonky3's symbolic constraints serialize to, and lowers it to a
`Ccs` over a trace of fixed height. It was written against Plonky3 `0d803737`. The producing side
needs a few lines of Rust. `tests/fixtures/air/export.rs` is a whole exporter, and its core is:

```text
let captured = p3_air::capture_symbolic_constraints::<F, F>(layout, |builder| air.eval(builder));
serde_json::to_string(captured.base_constraints())
```

This AIR has columns `a` and `b`, and three public values: the first `a`, the first `b` and the last
`b`.

```rust
use zeebra::{
    air::{Air, ConstantForm, TraceShape}, fields::BabyBear, r1cs::ImportLimits, FiniteField, One,
    Zero,
};

let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/air/fibonacci.json"));
let limits = ImportLimits::default();
let air = Air::<BabyBear>::parse(text, ConstantForm::Montgomery32, &limits).unwrap();
let shape = TraceShape {
    height: 4, width: 2, public_values: 3, preprocessed: vec![], periodic: vec![],
};
let system = air.lower(&shape, &limits).unwrap();

// One, the public values, then the trace row by row.
let z = [1, 0, 1, 3, 0, 1, 1, 1, 1, 2, 2, 3].map(BabyBear::new);
let residuals = system.ccs().evaluate_assignment(&z).unwrap();
assert!(residuals.iter().all(Zero::is_zero));
assert_eq!(system.rows()[8], (3, 4)); // system row 8 is constraint 4 on the last trace row
```

- **Constants.** The file does not say how it writes them. `BabyBear` and `KoalaBear` write
  Montgomery form (`ConstantForm::Montgomery32`), and `Mersenne31` and `Goldilocks` write the residue
  (`ConstantForm::Canonical`). The wrong choice gives a different system, and nothing detects it.
- **What the file leaves out.** The trace height, the preprocessed rows, the periodic columns and the
  number of public values come from `TraceShape`. Public values that an AIR declares through
  `public_boundary_io` are not constraints, so they are missing too, and leaving them out admits more
  traces.
- **Selectors.** They are 0 and 1, and the row after the last is the first, as in Plonky3's
  `check_constraints`. The prover's selectors differ from these by nonzero factors. That changes
  nothing for a constraint that is a selector times an expression, as `when_first_row` and the others
  produce. It can change one that adds a selector to something else.
- **Not read.** Extension-field constraints, so lookup and permutation arguments. A file with such
  leaves is refused.
- **Size.** There is one variable per public value and trace cell, and each constraint is expanded on
  each row. Only short traces fit the default limits. One row of Plonky3's own Poseidon2 AIR (width 16
  over BabyBear, 282 constraints over 298 cells) needs a larger `max_wires`,
  `max_products` and `max_expanded_terms`.

## halo2 circuits

`zeebra::halo2::Halo2` reads the two JSON files that halo2 (zcash) renders for a circuit, and lowers
the circuit to a `Ccs`. It was written against halo2 `2e58ffaf`, where the files are behind the
`unstable-circuit-fixtures` feature. The producing side needs a few lines of Rust.
`tests/fixtures/halo2/export.rs` is a whole exporter, and its core is:

```text
let mut meta = ConstraintSystem::default();
let config = C::configure(&mut meta);
let mut recorder = CircuitFixtureRecorder::default();
C::FloorPlanner::synthesize(&mut recorder, &circuit, config, meta.lean_dump_constants())?;
let system = recorder.render_cs_json(&meta, 1 << k);
let layout = recorder.render_layout_json(&meta, k, &[]); // the filled table columns, in order
```

This is the `is_zero` circuit again, with its output public:

```rust
use zeebra::{
    fields::PallasFq, halo2::{Cell, Column, Halo2}, r1cs::ImportLimits, FiniteField, Zero,
};

let system = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/halo2/is_zero.cs.json"));
let layout = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/halo2/is_zero.layout.json"));
let circuit = Halo2::<PallasFq>::parse(system, layout, &ImportLimits::default()).unwrap();

let public = Cell::Instance { column: 0, row: 0 };
let [x, inverse, out] = [0, 1, 2].map(|column| Cell::Advice { column, row: 0 });
assert_eq!(circuit.columns(),
    &[Column::One, Column::Cell(public), Column::Cell(x), Column::Cell(inverse)]);
assert_eq!(circuit.column_of(out), Some(1)); // a copy of the public input

let seven = PallasFq::new(7);
let z = circuit.assignment(|cell| Some(match cell {
    c if c == x => seven,
    c if c == inverse => seven.inverse(),
    _ => PallasFq::zero(),
})).unwrap();
assert!(circuit.ccs().evaluate_assignment(&z).unwrap().iter().all(Zero::is_zero));
```

- **The field is the caller's choice.** The files do not name it. halo2's `pallas::Base` is
  `PallasFq`. A constant at or above the modulus is refused, but a wrong larger field is not detected.
- **Columns.** Fixed cells are substituted, and a cell shares one column with its copies, named by a
  public input if one is among them. Cells that nothing reads or copies have no column.
- **Gates** hold on every row, the blinding rows too, with rotations that wrap around. `rows` says
  which gate and row, or which lookup and row, each system row came from.
- **Lookups** hold on the usable rows. The constant inputs first pick the table rows that can match,
  so a lookup that a selector turns off costs nothing.

  | What is left of the table | Lowering |
  |---|---|
  | No row | A row that nothing satisfies |
  | One row | One equation per input |
  | One input, whose values are `0..2^b` | `b` bits, each 0 or 1, and one row for their sum |
  | Anything else | One selector per table row, with one row per input, and one row for their sum |

  A table that depends on advice or public inputs is refused with `UnsupportedLookup`.
- **Checking an assignment.** `assignment` takes the cell values, fills in the bits and selectors, and
  refuses values that break a copy. halo2 gives an unassigned cell the value zero.
- **Size.** A selector lookup into a table of 1,024 rows adds 1,024 variables for each row that uses
  it. Only small circuits fit the default limits. halo2_gadgets' Poseidon chip, hashing two words, needs
  a larger `max_wires`.

## Witness uniqueness

`zeebra::uniqueness` (#1368) asks whether a circuit's inputs force one of its wires. If they do not
force an output, the circuit is under-constrained. It takes an `Expansion`, so R1CS, CCS, ACIR and AIR
are all served. Wires are numbered as `variable_to_wire` numbers them.

The [compiled Noir cubic](../../tests/acir.rs) illustrates how the choice of fixed wires matters.
For every private input `x`, both the intermediate square and the public value `y = x³ + x + 5`
are forced. In the reverse direction, `y = 35` forces `x = 3` over BN254's scalar field.
At `y = 5`, both zero and a square root of −1 satisfy the circuit. Multiple preimages here
follow from the intended equation.

For the [halo2 Poseidon export](../../tests/halo2.rs), fixing just the two message words in
the fixture lets affine elimination reconstruct all 141 variables, including the public digest.
The test compares the entire result with the exported assignment. This check covers the
fixture's input pair.

```rust
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    acir::Acir, fields::Bn254Fr, grobner::{F4Options, SolveOptions}, r1cs::ImportLimits,
    uniqueness::{unique_at, unique_everywhere, Uniqueness}, FiniteField, Zero,
};

let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/acir/is_zero.acir"));
let sound = Acir::<Bn254Fr>::parse(text, &ImportLimits::default()).unwrap();
let sound = sound.ccs().expand::<4>().unwrap();
// Wire 1 is the input x and wire 2 the output. This is a proof for every x.
assert_eq!(unique_everywhere::<4, 8, _>(&sound, &[1], 2, &F4Options::default()), Ok(true));

let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/acir/is_zero_bug.acir"));
let bug = Acir::<Bn254Fr>::parse(text, &ImportLimits::default()).unwrap();
let bug = bug.ccs().expand::<3>().unwrap();
// The honest witness at x = 7: out = 0, inverse = 1/7. Is there another output?
let x = Bn254Fr::new(7);
let witness = [x, Bn254Fr::zero(), x.inverse()];
let (options, mut rng) = (SolveOptions::default(), StdRng::seed_from_u64(1));
let found = unique_at::<3, 4, _, _>(&bug, &[1], 2, &witness, &options, &mut rng).unwrap();
assert!(matches!(found, Uniqueness::Another([a, out, _]) if a == x && !out.is_zero()));
```

| Function | Question | Width `M` |
|---|---|---|
| `unique_at` | At one known witness, with the inputs held at its values: can the wire take another value? | `N + 1`, and `N` exactly the variable count |
| `unique_everywhere` | For every input at once | At least `2·variables − inputs + 1` |
| `forced_wires` | Which wires do the inputs force by propagation alone? | — |

Both answers are about solutions, so a double root counts as one value. `unique_at` returns one of
four answers:

- **`Forced`**: no other value exists, even over an extension field.
- **`ForcedOverField`**: another value exists only over an extension.
- **`Another`**: a second witness, checked against every polynomial.
- **`Undecided`**: infinitely many other solutions exist over the algebraic closure, and eight random
  slices held none over the field. This is neither a proof nor a counterexample.

`unique_everywhere` returns `true` as a proof. `false` means two solutions over the algebraic closure
agree on the inputs and differ on the wire, and they need not lie in the field. For a concrete
counterexample, use `unique_at`. A crossed budget is an error from either function, never an answer.

Before any Gröbner basis, both functions propagate what the inputs force (#2745), and
`forced_wires` returns that set. A wire is forced when a polynomial defines it as a constant
multiple of itself plus terms in forced wires. The bits of a sum `Σ c·2^(e_i)·b_i` are forced when
each has its own `b_i² − b_i` constraint and `Σ 2^(e_i)` is below the characteristic. That bound is
what makes them unique: 31 bits over BabyBear can wrap, and there the question goes to the basis.
When those rules stall, the rows whose unforced terms are all constant multiples of single unforced
wires are solved together (#2763): a wire left alone in a row of their reduced echelon form is
forced. A coefficient that is a forced wire is not a constant, so such a row waits until its term
is forced outright. This carries halo2's Poseidon gadget, whose partial rounds mix three unknown
state words in three rows, from the message to the digest.
Range checks and bit decompositions, which stopped a single basis at 8 to 16 bits
([#2742's comparison with cvc5](../research/2742-cvc5-finite-fields.md)), are usually decided
this way. A wire that propagation leaves out may still be forced, and the basis decides.
