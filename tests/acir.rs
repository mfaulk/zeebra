//! The ACIR reader against circuits `nargo` 1.0.0 compiled (`tests/fixtures/acir`).

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    acir::{Acir, AcirError, Column},
    fields::{Bn254Fr, Gf256, Zp32003, Zp7},
    grobner::{solve_zero_dimensional, F4Options, SolveOptions},
    r1cs::ImportLimits,
    uniqueness::{unique_at, unique_everywhere, Uniqueness},
    FiniteField, KnownOrder, MultivariatePolynomial, One, Zero,
};

fn parse<F: KnownOrder>(text: &str) -> Result<Acir<F>, AcirError> {
    Acir::parse(text, &ImportLimits::default())
}

macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!("fixtures/acir/", $name, ".acir"))
    };
}

/// A circuit with no parameters and these opcodes.
fn circuit(opcodes: &str) -> String {
    format!("private parameters: []\npublic parameters: []\nreturn values: []\n{opcodes}\n")
}

fn satisfied<F: KnownOrder>(circuit: &Acir<F>, witnesses: &[u64]) -> bool {
    let z = circuit
        .assignment(|w| witnesses.get(w as usize).map(|v| F::new(*v)))
        .unwrap();
    let residuals = circuit.ccs().evaluate_assignment(&z).unwrap();
    residuals.iter().all(Zero::is_zero)
}

#[test]
fn test_a_compiled_circuit_keeps_its_interface_and_lines() {
    let circuit = parse::<Bn254Fr>(fixture!("cubic")).unwrap();
    assert_eq!(circuit.private_parameters(), &[0]);
    assert_eq!(circuit.public_parameters(), &[1]);
    assert!(circuit.return_values().is_empty());
    assert_eq!(circuit.row_lines(), &[6, 7]);
    assert_eq!(
        circuit.columns(),
        &[
            Column::One,
            Column::Witness(0),
            Column::Witness(1),
            Column::Witness(2)
        ]
    );
    assert_eq!(circuit.column_of(1), Some(2));

    // x = 3: x² = 9, x³ + x + 5 = 35.
    assert!(satisfied(&circuit, &[3, 35, 9]));
    assert!(!satisfied(&circuit, &[3, 36, 9]));
    let system = circuit.ccs().expand::<3>().unwrap();
    let wire = |w| circuit.column_of(w).unwrap() as u32;
    // For every x, both the public y and the intermediate square are forced.
    for target in [1, 2] {
        assert_eq!(
            unique_everywhere::<3, 6, _>(&system, &[wire(0)], wire(target), &F4Options::default()),
            Ok(true)
        );
    }
    assert_eq!(
        circuit.assignment(|w| (w != 2).then(Bn254Fr::one)),
        Err(AcirError::MissingWitness(2))
    );

    let names = ["x", "y", "s"];
    let expected = ["x^2-s", "x*s+x+5-y"]
        .map(|p| MultivariatePolynomial::<3, Bn254Fr>::parse(p, names).unwrap());
    for (found, expected) in system.polynomials.iter().zip(&expected) {
        assert!(found == expected || *found == -expected.clone());
    }
}

#[test]
fn test_public_cubic_value_can_have_one_or_several_private_witnesses() {
    let circuit = parse::<Bn254Fr>(fixture!("cubic")).unwrap();
    let system = circuit.ccs().expand::<3>().unwrap();
    let wire = |w| circuit.column_of(w).unwrap() as u32;
    let alternative = |point: [u64; 3]| {
        unique_at::<3, 4, _, _>(
            &system,
            &[wire(1)],
            wire(0),
            &point.map(Bn254Fr::new),
            &SolveOptions::default(),
            &mut StdRng::seed_from_u64(1368),
        )
        .unwrap()
    };

    // At y = 35 the remaining quadratic x² + 3x + 10 has no root in this field.
    assert_eq!(alternative([3, 35, 9]), Uniqueness::ForcedOverField);
    // At y = 5 the equation factors as x(x² + 1). Check the returned
    // alternative against the original matrices, including the square wire.
    let Uniqueness::Another([x, y, square]) = alternative([0, 5, 0]) else {
        panic!("expected a second private input");
    };
    assert_eq!(y, Bn254Fr::new(5));
    assert_eq!(square, -Bn254Fr::one());
    assert_eq!(x * x, square);
    assert!(circuit
        .ccs()
        .evaluate_assignment(&[Bn254Fr::one(), x, y, square])
        .unwrap()
        .iter()
        .all(Zero::is_zero));
}

/// The analysis the importer exists for: at `x = 4`, `is_zero` admits one output, and the variant
/// that trusts its hint admits every one.
#[test]
fn test_the_missing_constraint_shows_as_a_second_output() {
    let outputs = |text: &str| {
        let circuit = parse::<Zp7>(text).unwrap();
        assert_eq!(circuit.hint_outputs(), &[2]);
        let columns = circuit.columns().len() - 1;
        let mut found = Vec::new();
        for index in 0..7u64.pow(columns as u32 - 1) {
            let digit = |i: u32| index / 7u64.pow(i) % 7;
            // w0 = 4, then every value of the others.
            let witnesses = [
                4,
                digit(0),
                digit(1),
                if columns == 4 { digit(2) } else { 0 },
            ];
            if satisfied(&circuit, &witnesses) {
                found.push(witnesses[1]);
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    };
    assert_eq!(outputs(fixture!("is_zero")), [0]);
    assert_eq!(outputs(fixture!("is_zero_bug")), [0, 1, 2, 3, 4, 5, 6]);
}

#[test]
fn test_ranges_and_bitwise_gates_agree_with_the_program() {
    let logic = parse::<Zp32003>(fixture!("logic")).unwrap();
    let sum = parse::<Zp32003>(fixture!("sum")).unwrap();
    for x in (0..256u64).step_by(3) {
        for y in (0..256u64).step_by(7) {
            let (xor, and) = (x ^ y, (x ^ y) & 0x35);
            // w3, w4 = (x + 240) divmod 256, the hint for x < 16.
            let (q, r) = ((x + 240) / 256, (x + 240) % 256);
            assert_eq!(
                satisfied(&logic, &[x, y, and, q, r, xor, and]),
                x < 16,
                "{x} {y}"
            );
            assert!(!satisfied(&logic, &[x, y, and ^ 1, q, r, xor, and ^ 1]));
            assert_eq!(satisfied(&sum, &[x, y, x + y, x + y]), x + y < 256);
        }
    }
    assert!(!satisfied(&sum, &[256, 0, 256, 256]));
}

/// The lowered gates have exactly the solutions the gate has: no operand out of range, and one
/// output for each pair.
#[test]
fn test_the_gates_are_not_under_constrained() {
    for (name, gate) in [
        ("XOR", (|a, b| a ^ b) as fn(u64, u64) -> u64),
        ("AND", |a, b| a & b),
    ] {
        let text = circuit(&format!(
            "BLACKBOX::{name} lhs: w0, rhs: w1, output: w2, bits: 2"
        ));
        let system = parse::<Zp7>(&text).unwrap().ccs().expand::<9>().unwrap();
        let mut rng = StdRng::seed_from_u64(1368);
        let mut found: Vec<[u64; 3]> = solve_zero_dimensional(&system.polynomials, &mut rng)
            .unwrap()
            .iter()
            .map(|z| [0, 1, 2].map(|i| z[i].to_string().parse().unwrap()))
            .collect();
        found.sort_unstable();
        let expected: Vec<_> = (0..4)
            .flat_map(|a| (0..4).map(move |b| [a, b, gate(a, b)]))
            .collect();
        assert_eq!(found, expected, "{name}");
    }
}

#[test]
fn test_constant_operands_and_widths() {
    for (name, constant, gate) in [
        ("XOR", 2, (|a| a ^ 2) as fn(u64) -> u64),
        ("XOR", 3, |a| a ^ 3),
        ("AND", 1, |a| a & 1),
        ("AND", 0, |_| 0),
    ] {
        let text = circuit(&format!(
            "BLACKBOX::{name} lhs: {constant}, rhs: w0, output: w1, bits: 2"
        ));
        let circuit = parse::<Zp7>(&text).unwrap();
        for a in 0..7 {
            for c in 0..7 {
                let expected = a < 4 && c == gate(a);
                assert_eq!(
                    satisfied(&circuit, &[a, c]),
                    expected,
                    "{name} {constant} {a} {c}"
                );
            }
        }
    }
    // One bit, and zero bits, need no new column.
    for (bits, admitted) in [(0, 1), (1, 2), (2, 4), (3, 7), (64, 7)] {
        let text = circuit(&format!(
            "BLACKBOX::RANGE input: w0, bits: {bits}\nASSERT 0 = 0*w0"
        ));
        let circuit = parse::<Zp7>(&text).unwrap();
        let count = (0..7).filter(|v| satisfied(&circuit, &[*v])).count();
        assert_eq!(count, admitted, "{bits} bits");
    }
    for text in [
        "BLACKBOX::XOR lhs: w0, rhs: w1, output: w2, bits: 3",
        "BLACKBOX::AND lhs: 4, rhs: w1, output: w2, bits: 2",
        "BLACKBOX::RANGE input: 4, bits: 2",
    ] {
        let found = parse::<Zp7>(&circuit(text)).unwrap_err();
        assert_eq!(found, AcirError::BitWidth { line: 4 }, "{text}");
    }
}

/// Every value of the parameters, against the program: one output, and none at an index past the
/// array's end.
#[test]
fn test_memory_agrees_with_the_program() {
    let read = parse::<Zp7>(fixture!("memory")).unwrap();
    for i in 0..7 {
        for out in 0..7 {
            let a = [5, 1, 4];
            let expected = a.get(i as usize) == Some(&out);
            let [a, b, c] = a;
            assert_eq!(satisfied(&read, &[a, b, c, i, out, out]), expected);
        }
    }
    let write = parse::<Zp7>(fixture!("memory_write")).unwrap();
    for (i, j) in (0..7).flat_map(|i| (0..7).map(move |j| (i, j))) {
        let mut a = [5, 1, 4];
        let [a0, a1, a2] = a;
        if let Some(cell) = a.get_mut(i as usize) {
            *cell = 6;
        }
        for out in 0..7 {
            let expected = i < 3 && a.get(j as usize) == Some(&out);
            let witnesses = [a0, a1, a2, i, 6, j, out, out];
            assert_eq!(satisfied(&write, &witnesses), expected, "{i} {j} {out}");
        }
    }
}

/// The introduced columns add no solution and lose none.
#[test]
fn test_memory_is_not_under_constrained() {
    let text = circuit(
        "INIT b0 = [w0, w1]\nWRITE b0[w2] = w3\nREAD w4 = b0[w5]\n\
         ASSERT w0 = 5\nASSERT w1 = 1\nASSERT w3 = 6",
    );
    let circuit = parse::<Zp7>(&text).unwrap();
    assert_eq!(
        circuit.columns()[7..],
        [
            Column::Selector,
            Column::Selector,
            Column::Cell,
            Column::Cell,
            Column::Selector,
            Column::Selector
        ]
    );
    let system = circuit.ccs().expand::<12>().unwrap();
    let mut rng = StdRng::seed_from_u64(1368);
    let mut found: Vec<[u64; 3]> = solve_zero_dimensional(&system.polynomials, &mut rng)
        .unwrap()
        .iter()
        .map(|z| [2, 5, 4].map(|i| z[i].to_string().parse().unwrap()))
        .collect();
    found.sort_unstable();
    // (written index, read index, value read)
    assert_eq!(found, [[0, 0, 6], [0, 1, 1], [1, 0, 5], [1, 1, 6]]);
}

#[test]
fn test_memory_blocks_and_indices() {
    // Two blocks, each with its own cells. One index into both shares its selectors.
    let text = "INIT b0 = [w0, w1]\nINIT b7 = [w1, w0]\nWRITE b0[w2] = w3\n\
                READ w4 = b0[w2]\nREAD w5 = b7[w2]";
    let two = parse::<Zp7>(&circuit(text)).unwrap();
    assert!(satisfied(&two, &[5, 1, 1, 6, 6, 5]));
    assert!(!satisfied(&two, &[5, 1, 1, 6, 1, 5]));
    assert!(!satisfied(&two, &[5, 1, 1, 6, 6, 1]));
    let count = |column| two.columns().iter().filter(|c| **c == column).count();
    assert_eq!((count(Column::Selector), count(Column::Cell)), (2, 2));

    // No index reaches a cell past the modulus: 7 is 0 in this field.
    let cells: Vec<String> = (0..9).map(|i| format!("w{i}")).collect();
    let text = format!("INIT b0 = [{}]\nREAD w10 = b0[w9]", cells.join(", "));
    let long = parse::<Zp7>(&circuit(&text)).unwrap();
    for out in 0..7 {
        let witnesses = [1, 0, 0, 0, 0, 0, 0, 5, 0, 0, out];
        assert_eq!(satisfied(&long, &witnesses), out == 1);
    }

    // An empty block is legal, and any access to it fails.
    let empty = parse::<Zp7>(&circuit("INIT b0 = []\nREAD w1 = b0[w0]")).unwrap();
    assert!((0..7).all(|i| !satisfied(&empty, &[i, 0])));

    for opcodes in [
        "READ w1 = b0[w0]",
        "WRITE b0[w0] = w1",
        "INIT b0 = [w0]\nREAD w1 = b1[w0]",
        "INIT b0 = [w0]\nINIT b0 = [w0]",
        "INIT b0 = [w0",
        "INIT w0 = [w0]",
        "INIT b0 = [w0]\nREAD w1 = b0[0]",
        "INIT b0 = [w0]\nWRITE b0[w0] = 1",
    ] {
        let line = 3 + opcodes.lines().count();
        match parse::<Zp7>(&circuit(opcodes)) {
            Err(AcirError::Syntax { line: found, .. }) => assert_eq!(found, line, "{opcodes}"),
            other => panic!("{opcodes}: {other:?}"),
        }
    }
}

/// Signs, in every place the printer or the upstream grammar puts one.
#[test]
fn test_signs_and_repeated_terms() {
    for (text, value) in [
        ("ASSERT w0 = 5", 5),
        ("ASSERT 0 = w0 - 5", 5),
        ("ASSERT -w0 = -5", 5),
        ("ASSERT -2*w0 + 3 = 0", 5),
        ("ASSERT w0 + -3 = 2", 5),
        ("ASSERT w0 + w0 = w0 + 005 // a message: ASSERT", 5),
    ] {
        let circuit = parse::<Zp7>(&circuit(text)).unwrap();
        let found: Vec<_> = (0..7).filter(|v| satisfied(&circuit, &[*v])).collect();
        assert_eq!(found, [value], "{text}");
    }
    // Several products in one row.
    let circuit = parse::<Zp7>(&circuit("ASSERT w2 = 2*w0*w1 - w0*w0 + 3")).unwrap();
    for (a, b) in [(1, 2), (3, 6), (0, 5)] {
        let c = (2 * a * b + 6 * a * a + 3) % 7;
        assert!(satisfied(&circuit, &[a, b, c]));
        assert!(!satisfied(&circuit, &[a, b, (c + 1) % 7]));
    }
}

#[test]
fn test_what_is_not_lowered_is_refused() {
    let unsupported = |line, opcode: &str| AcirError::UnsupportedOpcode {
        line,
        opcode: opcode.to_owned(),
    };
    let refused = |text: &str| parse::<Zp7>(text).unwrap_err();
    for (text, opcode) in [
        ("INIT CALLDATA 0 b0 = [w0]", "INIT CALLDATA"),
        ("INIT RETURNDATA b0 = [w0]", "INIT RETURNDATA"),
    ] {
        assert_eq!(refused(&circuit(text)), unsupported(4, opcode));
    }
    assert_eq!(
        refused(&circuit(
            "BLACKBOX::POSEIDON2_PERMUTATION inputs: [w0], outputs: [w1]"
        )),
        unsupported(4, "BLACKBOX::POSEIDON2_PERMUTATION")
    );
    assert_eq!(
        refused(&circuit(
            "CALL func: 1, predicate: 1, inputs: [w0], outputs: [w1]"
        )),
        unsupported(4, "CALL")
    );
    assert_eq!(
        refused(&format!("{}{}", fixture!("cubic"), fixture!("cubic"))),
        AcirError::SecondProgram { line: 10 }
    );
    // After an unconstrained function's body.
    assert!(matches!(
        refused(&format!("{}{}", fixture!("is_zero"), fixture!("cubic"))),
        AcirError::SecondProgram { .. }
    ));
    assert_eq!(
        refused(&circuit("ASSERT w0 = 7")),
        AcirError::IntegerRange { line: 4 }
    );
    assert_eq!(
        Acir::<Gf256>::parse(fixture!("cubic"), &ImportLimits::default()).unwrap_err(),
        AcirError::NonPrimeField
    );
}

#[test]
fn test_malformed_text_is_an_error_at_its_line() {
    for (line, opcode) in [
        (4, "ASSERT"),
        (4, "ASSERT w0"),
        (4, "ASSERT w0 ="),
        (4, "ASSERT w0 = 1 1"),
        (4, "ASSERT w0 = w0*w1*w2"),
        (4, "ASSERT w0 = 1*2"),
        (4, "ASSERT w0 = w"),
        (4, "ASSERT w0 = w99999999999"),
        (4, "ASSERT w0 = é"),
        (4, "ASSUME w0 = 1"),
        (4, "BLACKBOX::RANGE input: w0"),
        (4, "BLACKBOX::RANGE input: w0, bits: -1"),
        (4, "BRILLIG CALL func: 0, predicate: 1, inputs: [w0]"),
        (
            4,
            "BRILLIG CALL func: 0, predicate: 1, inputs: [], outputs: [w0",
        ),
        (5, "ASSERT w0 = 1\n0: @21 = const u32 1"),
    ] {
        match parse::<Zp7>(&circuit(opcode)) {
            Err(AcirError::Syntax { line: found, .. }) => assert_eq!(found, line, "{opcode}"),
            other => panic!("{opcode}: {other:?}"),
        }
    }
    for text in [
        "",
        "Compiled ACIR for main:\n",
        "func 0\nprivate parameters: [w0]\n",
        "func 1\n",
    ] {
        let found = parse::<Zp7>(text);
        assert!(matches!(found, Err(AcirError::Syntax { .. })), "{text:?}");
    }
}

#[test]
fn test_the_limits_hold() {
    let text = fixture!("sum");
    let default = ImportLimits::default;
    for (limits, resource, limit) in [
        (
            ImportLimits {
                max_input_bytes: 10,
                ..default()
            },
            "input bytes",
            10,
        ),
        (
            ImportLimits {
                max_wires: 4,
                ..default()
            },
            "wires",
            4,
        ),
        (
            ImportLimits {
                max_wires: 12,
                ..default()
            },
            "wires",
            12,
        ),
        (
            ImportLimits {
                max_constraints: 4,
                ..default()
            },
            "constraints",
            4,
        ),
        (
            ImportLimits {
                max_constraints: 20,
                ..default()
            },
            "constraints",
            20,
        ),
    ] {
        assert_eq!(
            Acir::<Zp32003>::parse(text, &limits).unwrap_err(),
            AcirError::Limit { resource, limit }
        );
    }
}
