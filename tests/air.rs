//! The AIR reader against constraints Plonky3 serialized (`tests/fixtures/air`).

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    air::{Air, AirError, AirSystem, ConstantForm, TraceShape},
    fields::{BabyBear, Bn254Fr, Gf256, Mersenne31},
    grobner::{F4Options, SolveOptions},
    r1cs::ImportLimits,
    uniqueness::{unique_at, unique_everywhere, Uniqueness},
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial, One, Zero,
};

const MONTGOMERY: ConstantForm = ConstantForm::Montgomery32;

macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!("fixtures/air/", $name, ".json"))
    };
}

fn parse<F: KnownOrder>(text: &str, form: ConstantForm) -> Result<Air<F>, AirError> {
    Air::parse(text, form, &ImportLimits::default())
}

fn shape<F>(height: usize, width: usize, public_values: usize) -> TraceShape<F> {
    TraceShape {
        height,
        width,
        public_values,
        preprocessed: vec![],
        periodic: vec![],
    }
}

/// The system rows that these public values and this row-major trace fail.
fn failing<F: KnownOrder>(system: &AirSystem<F>, values: &[u64]) -> Vec<(usize, usize)> {
    let mut z = vec![F::one()];
    z.extend(values.iter().map(|v| F::new(*v)));
    let residuals = system.ccs().evaluate_assignment(&z).unwrap();
    let failed = residuals.iter().zip(system.rows());
    failed
        .filter(|(r, _)| !r.is_zero())
        .map(|(_, row)| *row)
        .collect()
}

#[test]
fn test_selectors_public_values_and_the_next_row() {
    let air = parse::<BabyBear>(fixture!("fibonacci"), MONTGOMERY).unwrap();
    assert_eq!(air.constraints(), 5);
    let system = air
        .lower(&shape(4, 2, 3), &ImportLimits::default())
        .unwrap();
    // Two constraints on the first row, two transitions on three rows, one on the last.
    let expected = [
        (0, 0),
        (0, 1),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 3),
        (2, 2),
        (2, 3),
        (3, 4),
    ];
    assert_eq!(system.rows(), expected);
    assert_eq!((system.public_column(2), system.main_column(1, 1)), (3, 7));

    let trace = [0, 1, 3, /* trace */ 0, 1, 1, 1, 1, 2, 2, 3];
    assert!(failing(&system, &trace).is_empty());
    let mut wrong = trace;
    wrong[2] = 4; // the claimed last value
    assert_eq!(failing(&system, &wrong), [(3, 4)]);
    let mut wrong = trace;
    wrong[5] = 2; // a on row 1: its own transition, and the sum after it
    assert_eq!(failing(&system, &wrong), [(0, 2), (1, 3)]);
}

/// The rounds AIR, x' = s(x + k)^3 + 5(1 - s), recomputed here.
fn check_rounds<F: KnownOrder>(text: &str, form: ConstantForm) {
    let air = parse::<F>(text, form).unwrap();
    let (s, k) = ([1u64, 0, 1, 1], [2u64, 9]);
    let shape = TraceShape {
        preprocessed: s.iter().map(|s| vec![F::new(*s)]).collect(),
        periodic: vec![k.iter().map(|k| F::new(*k)).collect()],
        ..shape(4, 1, 0)
    };
    let system = air.lower(&shape, &ImportLimits::default()).unwrap();
    assert_eq!(system.rows(), [(0, 0), (1, 0), (2, 0)]);
    assert_eq!(system.ccs().degree(), 3);

    let mut x = F::new(3);
    let mut z = vec![F::one(), x];
    for row in 0..3 {
        let sum = x + F::new(k[row % 2]);
        x = if s[row] == 1 {
            sum * sum * sum
        } else {
            F::new(5)
        };
        z.push(x);
    }
    let residuals = system.ccs().evaluate_assignment(&z).unwrap();
    assert!(residuals.iter().all(Zero::is_zero));
    for cell in 1..=4 {
        let mut wrong = z.clone();
        wrong[cell] += F::one();
        let residuals = system.ccs().evaluate_assignment(&wrong).unwrap();
        assert!(!residuals.iter().all(Zero::is_zero), "cell {cell}");
    }
    // The expansion is the same system.
    let expansion = system.ccs().expand::<4>().unwrap();
    let point = [F::new(8), F::new(1), F::new(6), F::new(7)];
    let z = [F::one(), point[0], point[1], point[2], point[3]];
    let direct = system.ccs().evaluate_assignment(&z).unwrap();
    let expanded: Vec<F> = expansion
        .polynomials
        .iter()
        .map(|p| p.eval(&point))
        .collect();
    assert_eq!(direct, expanded);
}

#[test]
fn test_both_constant_forms_preprocessed_and_periodic_columns() {
    check_rounds::<BabyBear>(fixture!("rounds_baby_bear"), MONTGOMERY);
    check_rounds::<Mersenne31>(fixture!("rounds_mersenne31"), ConstantForm::Canonical);
}

#[test]
fn test_an_under_constrained_air_shows_as_a_second_output() {
    let lower = |text| {
        let air = parse::<BabyBear>(text, MONTGOMERY).unwrap();
        let system = air
            .lower(&shape(1, 3, 0), &ImportLimits::default())
            .unwrap();
        system.ccs().expand::<3>().unwrap()
    };
    // Wires 1, 2, 3 are x, inverse, out.
    let (sound, bug) = (lower(fixture!("is_zero")), lower(fixture!("is_zero_bug")));
    let options = F4Options::default();
    assert_eq!(
        unique_everywhere::<3, 6, _>(&sound, &[1], 3, &options),
        Ok(true)
    );
    assert_eq!(
        unique_everywhere::<3, 6, _>(&bug, &[1], 3, &options),
        Ok(false)
    );
    let x = BabyBear::new(7);
    let witness = [x, x.inverse(), BabyBear::zero()];
    let mut rng = StdRng::seed_from_u64(1);
    let options = SolveOptions::default();
    let found = unique_at::<3, 4, _, _>(&bug, &[1], 3, &witness, &options, &mut rng).unwrap();
    assert!(matches!(found, Uniqueness::Another([a, _, out]) if a == x && !out.is_zero()));
}

/// Plonky3's Poseidon2 AIR over BabyBear, as deployed: one permutation's trace is accepted, and it
/// is rejected with any one of every tenth cell changed.
#[test]
#[ignore = "reads the 3.6 MB export that tests/fixtures/air/README.md describes"]
fn test_the_poseidon2_air_accepts_its_trace_only() {
    let directory = std::env::var("ZEEBRA_POSEIDON2_AIR").expect("ZEEBRA_POSEIDON2_AIR");
    let read = |name| std::fs::read_to_string(format!("{directory}/{name}")).unwrap();
    let limits = ImportLimits {
        max_wires: 1_000,
        max_products: 1_000_000,
        max_expanded_terms: 1_000_000,
        ..ImportLimits::default()
    };
    let air = Air::<BabyBear>::parse(&read("poseidon2.json"), MONTGOMERY, &limits).unwrap();
    let mut trace: Vec<u64> = read("poseidon2.trace.txt")
        .lines()
        .map(|v| v.parse().unwrap())
        .collect();
    assert_eq!((air.constraints(), trace.len()), (282, 298));
    let system = air.lower(&shape(1, trace.len(), 0), &limits).unwrap();
    assert_eq!(system.ccs().degree(), 3);
    assert!(failing(&system, &trace).is_empty());
    // Pin the input words, then solve only equations with one remaining linear term.
    // Every substitution is a constant, so polynomial sizes cannot grow.
    const WIDTH: usize = 298;
    const INPUTS: usize = 16;
    let mut polynomials = system
        .ccs()
        .expand_within::<WIDTH>(&limits)
        .unwrap()
        .polynomials;
    let substitute =
        |polynomials: &mut [MultivariatePolynomial<WIDTH, BabyBear>], variable, value| {
            for polynomial in polynomials {
                if polynomial.degree_in(variable) != 0 {
                    *polynomial = polynomial.substitute(variable, value);
                }
            }
        };
    for (variable, &value) in trace[..INPUTS].iter().enumerate() {
        substitute(&mut polynomials, variable, BabyBear::new(value));
    }
    for _ in INPUTS..WIDTH {
        let (variable, value) = polynomials
            .iter()
            .find_map(|polynomial| {
                if polynomial.degree() != 1 {
                    return None;
                }
                let mut linear_terms = polynomial
                    .terms()
                    .iter()
                    .filter(|(term, _)| term.degree() == 1);
                let (term, coefficient) = linear_terms.next()?;
                if linear_terms.next().is_some() {
                    return None;
                }
                let variable = term
                    .exponents()
                    .iter()
                    .position(|&power| power == 1)
                    .unwrap();
                let constant = polynomial
                    .terms()
                    .get(&Monomial::one())
                    .copied()
                    .unwrap_or_default();
                Some((variable, -constant * coefficient.inverse()))
            })
            .expect("an affine equation forces the next trace cell");
        assert_eq!(value, BabyBear::new(trace[variable]));
        substitute(&mut polynomials, variable, value);
    }
    assert!(polynomials.iter().all(|polynomial| polynomial.is_zero()));
    for cell in (0..trace.len()).step_by(10) {
        trace[cell] += 1;
        assert!(!failing(&system, &trace).is_empty(), "cell {cell}");
        trace[cell] -= 1;
    }
}

#[test]
#[ignore = "reads the coupled Poseidon2 export described in tests/fixtures/air/README.md"]
fn test_poseidon2_chain_couples_valid_rows_even_with_free_public_values() {
    const WIDTH: usize = 298;
    const PUBLIC: usize = 16;
    const PERMUTATION_CONSTRAINTS: usize = 282;
    let directory = std::env::var("ZEEBRA_POSEIDON2_AIR").expect("ZEEBRA_POSEIDON2_AIR");
    let read = |name| std::fs::read_to_string(format!("{directory}/{name}")).unwrap();
    let limits = ImportLimits {
        max_wires: 1_300,
        max_constraints: 1_300,
        max_products: 4_000_000,
        max_expanded_terms: 4_000_000,
        ..ImportLimits::default()
    };
    let air = Air::<BabyBear>::parse(&read("poseidon2_chain.json"), MONTGOMERY, &limits).unwrap();
    let trace: Vec<u64> = read("poseidon2_chain.trace.txt")
        .lines()
        .map(|v| v.parse().unwrap())
        .collect();
    assert_eq!(trace.len(), 4 * WIDTH);
    for height in [1, 2, 3, 4] {
        let system = air.lower(&shape(height, WIDTH, PUBLIC), &limits).unwrap();
        assert_eq!(system.ccs().degree(), 3);
        assert_eq!(
            system.rows().len(),
            PERMUTATION_CONSTRAINTS * height + PUBLIC * height
        );
        let assignment = [&trace[..PUBLIC], &trace[..height * WIDTH]].concat();
        assert!(failing(&system, &assignment).is_empty(), "height {height}");

        let mut wrong_public = assignment;
        wrong_public[0] += 1;
        assert_eq!(
            failing(&system, &wrong_public),
            [(0, PERMUTATION_CONSTRAINTS)]
        );
    }

    let two = air.lower(&shape(2, WIDTH, PUBLIC), &limits).unwrap();
    // The public values are free here. A suffix with a different public seed is valid.
    let suffix = [&trace[WIDTH..WIDTH + PUBLIC], &trace[WIDTH..3 * WIDTH]].concat();
    assert_ne!(suffix[..PUBLIC], trace[..PUBLIC]);
    assert!(failing(&two, &suffix).is_empty());

    // Both rows of this splice are individually valid, including the first-row public relation.
    // Only the transition constraints distinguish the splice from a chain.
    let repeated = [&trace[..PUBLIC], &trace[..WIDTH], &trace[..WIDTH]].concat();
    let failed = failing(&two, &repeated);
    assert_eq!(failed.len(), PUBLIC);
    assert!(failed.iter().all(|&(row, constraint)| {
        row == 0 && constraint >= PERMUTATION_CONSTRAINTS && constraint % 2 == 1
    }));
    assert!(failing(&two, &[0; PUBLIC + 2 * WIDTH])
        .iter()
        .any(|&(_, constraint)| constraint < PERMUTATION_CONSTRAINTS));
}

#[test]
fn test_malformed_files_are_refused() {
    let canonical = ConstantForm::Canonical;
    let leaf = r#"{"Leaf":{"Constant":1}}"#;
    for text in [
        "",
        "[",
        "[[]",
        "{}",
        "[[]]",
        "[[1]]",
        "[[-1]]",
        "[[null]]",
        "[] []",
        "[[\"a\\\"\"]]",
        "[99999999999999999999]",
        &"[".repeat(100_000),
        r#"[[{"Pow":{"x":0}}]]"#,
        r#"[[{"Leaf":"IsMiddleRow"}]]"#,
        r#"[[{"Leaf":{"Constant":[1,2]}}]]"#,
        r#"[[{"Leaf":{"Variable":{"entry":{"Main":{"offset":2}},"index":0}}}]]"#,
        r#"[[{"Leaf":{"Variable":{"entry":{"Permutation":{"offset":0}},"index":0}}}]]"#,
        r#"[[{"Leaf":{"Variable":{"entry":"Challenge","index":0}}}]]"#,
        r#"[[{"Leaf":{"Variable":{"entry":"Public"}}}]]"#,
        // An operand that is not an earlier node.
        r#"[[{"Neg":{"x":0}}]]"#,
        &format!(r#"[[{leaf},{{"Add":{{"x":0,"y":1}}}}]]"#),
    ] {
        let refused = matches!(
            parse::<Mersenne31>(text, canonical),
            Err(AirError::Syntax { .. } | AirError::Node { .. })
        );
        assert!(refused, "{}", &text[..text.len().min(80)]);
    }
    let modulus = r#"[[{"Leaf":{"Constant":2147483647}}]]"#;
    assert_eq!(
        parse::<Mersenne31>(modulus, canonical).map(|_| ()),
        Err(AirError::ConstantRange {
            constraint: 0,
            node: 0
        })
    );
    assert!(matches!(
        parse::<Gf256>("[]", canonical),
        Err(AirError::UnsupportedField)
    ));
    assert!(matches!(
        parse::<Bn254Fr>("[]", canonical),
        Err(AirError::UnsupportedField)
    ));
}

#[test]
fn test_shapes_and_limits_are_checked() {
    let air = parse::<BabyBear>(fixture!("rounds_baby_bear"), MONTGOMERY).unwrap();
    let one = BabyBear::one();
    let limits = ImportLimits::default();
    let good = TraceShape {
        preprocessed: vec![vec![one]; 4],
        periodic: vec![vec![one; 2]],
        ..shape(4, 1, 0)
    };
    let lower = |shape: TraceShape<BabyBear>, limits: &ImportLimits| {
        air.lower(&shape, limits).map(|system| system.rows().len())
    };
    assert_eq!(lower(good.clone(), &limits), Ok(3));
    for bad in [
        TraceShape {
            height: 0,
            ..good.clone()
        },
        TraceShape {
            preprocessed: vec![vec![one]; 3],
            ..good.clone()
        },
        TraceShape {
            periodic: vec![vec![one; 3]],
            ..good.clone()
        },
        TraceShape {
            periodic: vec![vec![]],
            ..good.clone()
        },
    ] {
        assert!(matches!(lower(bad, &limits), Err(AirError::Shape(_))));
    }
    for missing in [
        TraceShape {
            width: 0,
            ..good.clone()
        },
        TraceShape {
            preprocessed: vec![],
            ..good.clone()
        },
        TraceShape {
            periodic: vec![],
            ..good.clone()
        },
    ] {
        assert!(matches!(
            lower(missing, &limits),
            Err(AirError::MissingColumn { .. })
        ));
    }
    for (resource, tight) in [
        (
            "columns",
            ImportLimits {
                max_wires: 4,
                ..limits
            },
        ),
        (
            "system rows",
            ImportLimits {
                max_constraints: 3,
                ..limits
            },
        ),
        (
            "products",
            ImportLimits {
                max_products: 5,
                ..limits
            },
        ),
        (
            "expanded terms",
            ImportLimits {
                max_expanded_terms: 5,
                ..limits
            },
        ),
    ] {
        match lower(good.clone(), &tight) {
            Err(AirError::Limit {
                resource: found, ..
            }) => assert_eq!(found, resource),
            other => panic!("{resource}: {other:?}"),
        }
    }
}
