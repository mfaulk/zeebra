//! The halo2 reader against circuits halo2 (zcash) serialized (`tests/fixtures/halo2`).

use std::collections::BTreeMap;

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{Gf256, PallasFq, Zp7},
    grobner::{
        transform::{eliminate_affine, Specialization},
        F4Options, SolveOptions,
    },
    halo2::{Cell, Column, Halo2, Halo2Error, Source},
    r1cs::ImportLimits,
    uniqueness::{forced_wires, unique_at, unique_everywhere, Uniqueness},
    FiniteField, KnownOrder, One, Zero,
};

macro_rules! fixture {
    ($name:literal) => {
        (
            include_str!(concat!("fixtures/halo2/", $name, ".cs.json")),
            include_str!(concat!("fixtures/halo2/", $name, ".layout.json")),
        )
    };
}

fn parse<F: KnownOrder>((system, layout): (&str, &str)) -> Result<Halo2<F>, Halo2Error> {
    Halo2::parse(system, layout, &ImportLimits::default())
}

const fn advice(column: usize, row: usize) -> Cell {
    Cell::Advice { column, row }
}

const fn instance(column: usize, row: usize) -> Cell {
    Cell::Instance { column, row }
}

/// The rows these cells fail, every other cell zero.
fn failing<F: KnownOrder>(circuit: &Halo2<F>, cells: &BTreeMap<Cell, F>) -> Vec<Source> {
    let value = |cell| Some(cells.get(&cell).copied().unwrap_or(F::zero()));
    let z = circuit.assignment(value).unwrap();
    let residuals = circuit.ccs().evaluate_assignment(&z).unwrap();
    let failed = residuals.iter().zip(circuit.rows());
    failed
        .filter(|(r, _)| !r.is_zero())
        .map(|(_, row)| *row)
        .collect()
}

#[test]
fn test_gates_copies_and_public_inputs() {
    let circuit = parse::<PallasFq>(fixture!("is_zero")).unwrap();
    assert_eq!(
        circuit.columns(),
        &[
            Column::One,
            Column::Cell(instance(0, 0)),
            Column::Cell(advice(0, 0)),
            Column::Cell(advice(1, 0)),
        ]
    );
    // The output's advice cell is a copy of the public input.
    assert_eq!(circuit.column_of(advice(2, 0)), Some(1));
    assert_eq!(circuit.column_of(advice(2, 1)), None);
    let gate = |gate| Source::Gate { gate, row: 0 };
    assert_eq!(circuit.rows(), &[gate(0), gate(1)]);

    let seven = PallasFq::new(7);
    let mut cells = BTreeMap::from([(advice(0, 0), seven), (advice(1, 0), seven.inverse())]);
    assert_eq!(failing(&circuit, &cells), []);
    cells.insert(advice(0, 0), PallasFq::one());
    assert_eq!(failing(&circuit, &cells), [gate(0)]);
    cells.insert(advice(0, 0), seven);
    for cell in [instance(0, 0), advice(2, 0)] {
        cells.insert(cell, PallasFq::one());
        let value = |cell| Some(cells.get(&cell).copied().unwrap_or(PallasFq::zero()));
        let broken = circuit.assignment(value);
        if cell == instance(0, 0) {
            assert_eq!(
                broken,
                Err(Halo2Error::BrokenCopy {
                    cell: advice(2, 0),
                    copy: instance(0, 0)
                })
            );
        } else {
            assert!(broken.is_ok());
        }
    }
    assert_eq!(failing(&circuit, &cells), [gate(0), gate(1)]);
    assert_eq!(
        circuit.assignment(|cell| (cell != advice(1, 0)).then(PallasFq::zero)),
        Err(Halo2Error::MissingCell(advice(1, 0)))
    );
}

#[test]
fn test_the_missing_constraint_shows_as_a_second_output() {
    let unique = |files| {
        let circuit = parse::<PallasFq>(files).unwrap();
        let expansion = circuit.ccs().expand::<3>().unwrap();
        let seven = PallasFq::new(7);
        let wire = |cell| circuit.column_of(cell).unwrap() as u32;
        // out, x, inverse
        unique_at::<3, 4, _, _>(
            &expansion,
            &[wire(advice(0, 0))],
            wire(instance(0, 0)),
            &[PallasFq::zero(), seven, seven.inverse()],
            &SolveOptions {
                f4: F4Options::default(),
                ..SolveOptions::default()
            },
            &mut StdRng::seed_from_u64(1368),
        )
        .unwrap()
    };
    assert_eq!(unique(fixture!("is_zero")), Uniqueness::Forced);
    assert!(matches!(
        unique(fixture!("is_zero_bug")),
        Uniqueness::Another(_)
    ));
}

/// `c = a ^ b` by a table of three columns, and `a + 4c` in a four-bit table, which holds for every
/// two-bit `a` and `c`.
#[test]
fn test_lookups_agree_with_their_tables() {
    let circuit = parse::<PallasFq>(fixture!("lookups")).unwrap();
    let count = |column| circuit.columns().iter().filter(|c| **c == column).count();
    assert_eq!(count(Column::Selector), 16);
    assert_eq!(count(Column::Bit), 4);
    for (a, b, c) in (0..125).map(|i| (i / 25, i / 5 % 5, i % 5)) {
        let cells = [
            (advice(0, 0), a),
            (advice(1, 0), b),
            (advice(2, 0), c),
            (advice(0, 1), a),
            (advice(2, 1), c),
        ];
        let cells = cells.map(|(cell, v)| (cell, PallasFq::new(v)));
        let failed = failing(&circuit, &BTreeMap::from(cells));
        let at = |lookup, row| Source::Lookup { lookup, row };
        let in_table = a < 4 && b < 4 && c == a ^ b;
        assert_eq!(!failed.contains(&at(0, 0)), in_table, "{a} {b} {c}");
        assert_eq!(!failed.contains(&at(1, 1)), a + 4 * c < 16, "{a} {b} {c}");
        assert!(failed.iter().all(|s| [at(0, 0), at(1, 1)].contains(s)));
    }
}

/// halo2_gadgets' own Poseidon chip, over its whole trace.
#[test]
fn test_the_poseidon_gadget_accepts_its_witness_only() {
    let (system, layout) = fixture!("poseidon");
    let limits = ImportLimits {
        max_wires: 1_000,
        ..ImportLimits::default()
    };
    let circuit = Halo2::<PallasFq>::parse(system, layout, &limits).unwrap();
    let mut cells = BTreeMap::new();
    let mut is_advice = true;
    for line in include_str!("fixtures/halo2/poseidon.witness.txt").lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let [column, row, value] = fields[..] else {
            is_advice = line == "advice";
            continue;
        };
        let (column, row) = (column.parse().unwrap(), row.parse().unwrap());
        let cell = if is_advice { advice } else { instance }(column, row);
        cells.insert(cell, PallasFq::from_str(value).unwrap());
    }
    assert_eq!(failing(&circuit, &cells), []);
    let expansion = circuit.ccs().expand_within::<141>(&limits).unwrap();
    let variable = |cell| circuit.column_of(cell).unwrap() - 1;
    let message = [advice(0, 0), advice(1, 0)].map(|cell| (variable(cell), cells[&cell]));
    let input = Specialization::new(&message).unwrap();
    let (_, elimination) = eliminate_affine(&input.apply(&expansion.polynomials));
    // Specialization pins the message words. No other witness coordinates
    // are supplied to the elimination, including the public digest.
    assert!(elimination.kept().is_empty());
    let recovered = elimination.reconstruct(&[PallasFq::zero(); 141]);
    let witness = circuit
        .assignment(|cell| Some(cells.get(&cell).copied().unwrap_or_default()))
        .unwrap();
    assert_eq!(recovered.as_slice(), &witness[1..]);
    assert_eq!(recovered[variable(instance(0, 0))], cells[&instance(0, 0)]);
    // The partial rounds' linear rows, solved three at a time, carry the message to the digest
    // without a Gröbner basis (#2763).
    let wire = |cell| circuit.column_of(cell).unwrap() as u32;
    let (words, digest) = (
        [wire(advice(0, 0)), wire(advice(1, 0))],
        wire(instance(0, 0)),
    );
    assert_eq!(forced_wires(&expansion, &words).unwrap().len(), 141);
    let witness: [PallasFq; 141] = witness[1..].try_into().unwrap();
    let options = SolveOptions::default();
    let mut rng = StdRng::seed_from_u64(2763);
    let at = unique_at::<141, 142, _, _>(&expansion, &words, digest, &witness, &options, &mut rng);
    assert_eq!(at, Ok(Uniqueness::Forced));
    let everywhere = unique_everywhere::<141, 281, _>(&expansion, &words, digest, &options.f4);
    assert_eq!(everywhere, Ok(true));
    // One state word in the middle of the permutation.
    *cells.get_mut(&advice(1, 20)).unwrap() += PallasFq::one();
    assert!(!failing(&circuit, &cells).is_empty());
}

// === small systems written here, over GF(7) ===

/// Two advice columns, two fixed columns and one instance column, each queried on its own row, then
/// the first advice column on the next and the previous row. Eight rows, of which two are usable.
fn system(gates: &str, lookups: &str) -> String {
    format!(
        r#"{{"adviceQueryLayout":[[0,0],[1,0],[0,1],[0,-1]],"fixedQueryLayout":[[0,0],[1,0]],
"gates":[{gates}],"instanceQueryLayout":[[0,0]],"lookups":[{lookups}],"numAdviceColumns":2,
"numFixedColumns":2,"numInstanceColumns":1,"numSelectors":0}}"#
    )
}

fn layout(fixed: &str, copies: &str) -> String {
    format!(
        r#"{{"constants":[],"copyList":[{copies}],"fixed":[{fixed}],"k":3,"n":8,
"permColumns":[["advice",0],["advice",1],["fixed",1],["instance",0]],"regions":[],"sigma":[]}}"#
    )
}

fn small(gates: &str, lookups: &str, fixed: &str, copies: &str) -> Result<Halo2<Zp7>, Halo2Error> {
    parse::<Zp7>((&system(gates, lookups), &layout(fixed, copies)))
}

/// Gates hold on every row, the rows past the usable ones too, and rotations wrap around.
#[test]
fn test_rotations_wrap_and_gates_cover_every_row() {
    let gate = r#"["+",["a",2],["neg",["+",["a",0],["f",0]]]]"#;
    let circuit = small(gate, "", "[0,7,1]", "").unwrap();
    assert_eq!(circuit.rows().len(), 8);
    let cells: BTreeMap<_, _> = (0..8).map(|r| (advice(0, r), Zp7::new(3))).collect();
    assert_eq!(
        failing(&circuit, &cells),
        [Source::Gate { gate: 0, row: 7 }]
    );
    let previous = r#"["*",["f",0],["+",["a",3],["s",["i",0],"2"]]]"#;
    let circuit = small(previous, "", "[0,0,1]", "").unwrap();
    assert_eq!(
        circuit.columns(),
        &[
            Column::One,
            Column::Cell(instance(0, 0)),
            Column::Cell(advice(0, 7))
        ]
    );
}

#[test]
fn test_copies_of_fixed_cells_are_constants() {
    // a0 at row 0 is a copy of the fixed 5.
    let gate = r#"["*",["f",0],["+",["a",0],["neg",["a",1]]]]"#;
    let circuit = small(gate, "", "[0,0,1],[1,1,5]", "[0,0,2,1]").unwrap();
    assert_eq!(circuit.column_of(advice(0, 0)), None);
    let cells = |x, y| BTreeMap::from([(advice(0, 0), Zp7::new(x)), (advice(1, 0), Zp7::new(y))]);
    assert_eq!(failing(&circuit, &cells(5, 5)), []);
    assert_eq!(failing(&circuit, &cells(5, 4)).len(), 1);
    let four = cells(4, 4);
    assert!(matches!(
        circuit.assignment(|c| Some(four.get(&c).copied().unwrap_or(Zp7::zero()))),
        Err(Halo2Error::BrokenCopy { .. })
    ));
    // Two unequal fixed cells in one class: no witness.
    let circuit = small("", "", "[1,0,5],[1,1,4]", "[0,0,2,0],[0,0,2,1]").unwrap();
    assert_eq!(circuit.rows(), &[Source::Copy]);
    assert!(!circuit.ccs().evaluate_assignment(&[Zp7::one()]).unwrap()[0].is_zero());
}

/// The table is the fixed columns on the usable rows: (1, 2) and (3, 4).
#[test]
fn test_lookup_cases() {
    let fixed = "[0,0,1],[1,0,2],[0,1,3],[1,1,4]";
    let accepted = |inputs: &str, tables: &str, fixed: &str| {
        let lookup = format!(r#"{{"inputs":[{inputs}],"tables":[{tables}]}}"#);
        let circuit = small("", &lookup, fixed, "").unwrap();
        let accepted = (0..49u64).filter(|i| {
            let cells = (0..8).flat_map(|r| {
                [
                    (advice(0, r), Zp7::new(i / 7)),
                    (advice(1, r), Zp7::new(i % 7)),
                ]
            });
            failing(&circuit, &cells.collect()).is_empty()
        });
        (
            accepted.map(|i| (i / 7, i % 7)).collect::<Vec<_>>(),
            circuit,
        )
    };
    let both = r#"["f",0],["f",1]"#;
    let (found, circuit) = accepted(r#"["a",0],["a",1]"#, both, fixed);
    assert_eq!(found, [(1, 2), (3, 4)]);
    let selectors = circuit.columns().iter();
    assert_eq!(selectors.filter(|c| **c == Column::Selector).count(), 4);

    // A constant input column picks the table's rows, and one row left needs no selector.
    let (found, circuit) = accepted(r#"["c","3"],["a",1]"#, both, fixed);
    assert!(found.iter().all(|(_, b)| *b == 4) && found.len() == 7);
    assert!(!circuit.columns().contains(&Column::Selector));

    // No row left, and a constant input that is not in the table: no witness.
    assert_eq!(accepted(r#"["c","2"],["a",1]"#, both, fixed).0, []);
    assert_eq!(accepted(r#"["c","1"],["c","4"]"#, both, fixed).0, []);
    assert_eq!(accepted(r#"["c","1"],["c","2"]"#, both, fixed).0.len(), 49);

    // {0, 1}, in either order, is a one-bit range.
    let (found, circuit) = accepted(r#"["a",0]"#, r#"["f",0]"#, "[0,0,1]");
    assert!(found.iter().all(|(a, _)| *a < 2) && found.len() == 14);
    assert!(circuit.columns().contains(&Column::Bit));

    let dynamic = r#"{"inputs":[["a",0]],"tables":[["a",1]]}"#;
    assert_eq!(
        small("", dynamic, fixed, "").map(|_| ()),
        Err(Halo2Error::UnsupportedLookup { lookup: 0 })
    );
}

#[test]
fn test_malformed_files_are_refused() {
    let refused = |gates: &str, lookups: &str, fixed: &str, copies: &str| {
        let found = small(gates, lookups, fixed, copies).map(|_| ());
        assert!(
            matches!(
                found,
                Err(Halo2Error::System(_) | Halo2Error::Layout(_) | Halo2Error::Syntax { .. })
            ),
            "{gates} {lookups} {fixed} {copies}: {found:?}"
        );
    };
    for gate in [
        r#"["a",4]"#,
        r#"["a",-1]"#,
        r#"["f",2]"#,
        r#"["i",1]"#,
        r#"["sel",0]"#,
        r#"["pow",["a",0],2]"#,
        r#"["+",["a",0]]"#,
        r#"["c",1]"#,
        r#"["c","x"]"#,
        r#"["c","-1"]"#,
        r#""a""#,
        "[]",
        "null",
    ] {
        refused(gate, "", "", "");
    }
    refused("", r#"{"inputs":[["a",0]],"tables":[]}"#, "", "");
    refused("", r#"{"inputs":[["a",0]]}"#, "", "");
    for fixed in ["[2,0,1]", "[0,8,1]", "[0,0]", r#"[0,0,"1"]"#] {
        refused("", "", fixed, "");
    }
    // A column that is not there, and a row the permutation does not cover.
    for copies in ["[4,0,0,0]", "[0,0,0,2]", "[0,0,0]"] {
        refused("", "", "", copies);
    }
    let (good, plain) = (system("", ""), layout("", ""));
    assert!(parse::<Zp7>((&good, &plain)).is_ok());
    for bad in [
        plain.replace(r#""k":3"#, r#""k":4"#),
        plain.replace(r#""k":3"#, r#""k":99"#),
        plain.replace(r#""k":3,"n":8"#, r#""k":2,"n":4"#),
        plain.replace(r#"["advice",0]"#, r#"["advice",2]"#),
        plain.replace(r#"["advice",0]"#, r#"["table",0]"#),
        plain.replace(r#""copyList""#, r#""copies""#),
    ] {
        assert!(
            matches!(
                parse::<Zp7>((&good, &bad)).map(|_| ()),
                Err(Halo2Error::Layout(_))
            ),
            "{bad}"
        );
    }
    let outside = good.replace("[0,-1]", "[2,0]");
    assert!(parse::<Zp7>((&outside, &plain)).is_err());

    assert_eq!(
        small(r#"["c","7"]"#, "", "", "").map(|_| ()),
        Err(Halo2Error::ConstantRange)
    );
    assert_eq!(
        small("", "", "[0,0,7]", "").map(|_| ()),
        Err(Halo2Error::ConstantRange)
    );
    assert!(matches!(
        parse::<Gf256>((&good, &plain)),
        Err(Halo2Error::NonPrimeField)
    ));
}

#[test]
fn test_the_limits_hold() {
    let (system, layout) = fixture!("lookups");
    let default = ImportLimits::default;
    let cases: [(&str, ImportLimits); 5] = [
        (
            "input bytes",
            ImportLimits {
                max_input_bytes: 1_000,
                ..default()
            },
        ),
        (
            "columns",
            ImportLimits {
                max_wires: 20,
                ..default()
            },
        ),
        (
            "system rows",
            ImportLimits {
                max_constraints: 20,
                ..default()
            },
        ),
        (
            "products",
            ImportLimits {
                max_products: 20,
                ..default()
            },
        ),
        (
            "expanded terms",
            ImportLimits {
                max_expanded_terms: 20,
                ..default()
            },
        ),
    ];
    for (resource, limits) in cases {
        match Halo2::<PallasFq>::parse(system, layout, &limits) {
            Err(Halo2Error::Limit {
                resource: found, ..
            }) => assert_eq!(found, resource),
            other => panic!("{resource}: {other:?}"),
        }
    }
}
