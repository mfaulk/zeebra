//! `PolynomialRing`, its elements and its ideals (#2393), behind the `runtime-ring` feature.
//!
//! An integration test and not a module of the library: the façade's functions are not generic,
//! so a test of them in the library's harness would compile every engine at every (field, width)
//! into it (#2167).

use std::collections::{BTreeMap, BTreeSet};

use zeebra::grobner::differential::polynomial_to_string;
use zeebra::grobner::{RadicalError, SolveError};
use zeebra::runtime_ring::{
    with_ring, Field, NameProblem, PolynomialRing, PolynomialRingError, RingElement, RingError,
    RingIdeal, RingJob, ServedField,
};
use zeebra::{BlockOrder, BlockOrderKind, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const BN254_FR: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";

fn ring(field: Field, names: &[&str], order: MonomialOrder) -> PolynomialRing {
    PolynomialRing::new(field, names, order).unwrap()
}

fn texts(elements: &[RingElement]) -> Vec<String> {
    elements.iter().map(|e| e.to_string()).collect()
}

fn ideal(ring: &PolynomialRing, generators: &[&str]) -> RingIdeal {
    let generators: Vec<_> = generators.iter().map(|g| ring.parse(g).unwrap()).collect();
    ring.ideal(&generators).unwrap()
}

#[test]
fn test_a_ring_refuses_what_it_cannot_be() {
    let new = |field, names: &[&str], order| PolynomialRing::new(field, names, order);
    for name in ["", "1x", "x-y", "x y", "x_y", "x__1", "x1a", "é"] {
        assert!(
            matches!(
                new(Field::Prime(7), &["a", name], GREVLEX),
                Err(PolynomialRingError::Name { name: found, problem: NameProblem::Malformed })
                    if found == name
            ),
            "{name:?}"
        );
    }
    assert!(matches!(
        new(Field::Prime(7), &["x", "y", "x"], GREVLEX),
        Err(PolynomialRingError::Name { name, problem: NameProblem::Repeated }) if name == "x"
    ));
    for name in ["x", "X", "xy", "x1", "x_1", "x_", "Var12"] {
        assert!(new(Field::Prime(7), &[name], GREVLEX).is_ok(), "{name:?}");
    }

    assert!(matches!(
        new(Field::Prime(7), &[], GREVLEX),
        Err(PolynomialRingError::Ring(RingError::Width {
            width: 0,
            limit: 14
        }))
    ));
    let eleven: Vec<String> = (0..11).map(|i| format!("x{i}")).collect();
    let eleven: Vec<&str> = eleven.iter().map(String::as_str).collect();
    assert!(new(Field::Prime(7), &eleven, GREVLEX).is_ok());
    assert!(matches!(
        new(Field::Bn254Fr, &eleven, GREVLEX),
        Err(PolynomialRingError::Ring(RingError::Width {
            width: 11,
            limit: 10
        }))
    ));
    for composite in [0, 1, 9, 65535] {
        assert!(
            matches!(
                new(Field::Prime(composite), &["x"], GREVLEX),
                Err(PolynomialRingError::Ring(RingError::Modulus(_)))
            ),
            "{composite}"
        );
    }

    let grevlex = BlockOrderKind::GradedReverseLexicographic;
    let block = MonomialOrder::Block(BlockOrder::checked(3, 1, grevlex, grevlex).unwrap());
    assert!(new(Field::Prime(7), &["x", "y", "z"], block).is_ok());
    assert!(matches!(
        new(Field::Prime(7), &["x", "y"], block),
        Err(PolynomialRingError::Order { width: 2, order: 3 })
    ));
}

#[test]
fn test_parsing_and_printing_use_the_ring_s_names() {
    let r = ring(Field::Prime(65521), &["x", "y", "z"], GREVLEX);
    assert_eq!(r.field(), Field::Prime(65521));
    assert_eq!(r.names(), ["x", "y", "z"]);
    assert_eq!(r.order(), GREVLEX);

    let f = r.parse("z - 1 + 3*y*z + x^2").unwrap();
    assert_eq!(f.to_string(), "x^2+3*y*z+z+65520");
    assert_eq!(r.parse(&f.to_string()).unwrap(), f);
    assert_eq!(r.parse("x - x").unwrap().to_string(), "0");
    assert_eq!(r.parse("65522").unwrap().to_string(), "1");
    assert_eq!(r.zero().to_string(), "0");
    assert_eq!(r.constant(65521 + 5).unwrap().to_string(), "5");
    assert_eq!(r.variable("y").unwrap(), r.parse("y").unwrap());

    // The same text under another order and other names.
    let lex = ring(Field::Prime(65521), &["z", "y", "x"], LEX);
    assert_eq!(
        lex.parse("z - 1 + 3*y*z + x^2").unwrap().to_string(),
        "3*z*y+z+x^2+65520"
    );

    assert!(matches!(
        r.parse("x + w"),
        Err(PolynomialRingError::Parse { text, .. }) if text == "x + w"
    ));
    assert!(matches!(
        r.parse("x +"),
        Err(PolynomialRingError::Parse { .. })
    ));
    assert!(matches!(
        r.variable("w"),
        Err(PolynomialRingError::UnknownVariable(name)) if name == "w"
    ));
}

/// The text the library's printer gives the same polynomial.
struct Printed<'a>(&'a [&'a str], &'a str, MonomialOrder);

impl RingJob for Printed<'_> {
    type Output = String;

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> String {
        let names: [&str; N] = std::array::from_fn(|i| self.0[i]);
        let polynomial = MultivariatePolynomial::<N, F>::parse(self.1, names).unwrap();
        polynomial_to_string(&polynomial, self.0, self.2)
    }
}

#[test]
fn test_an_element_prints_as_the_library_prints_its_polynomial() {
    let names = ["a", "b_2", "c"];
    let text = "0 - 5*a^3*b_2 + c^2*b_2 - c + 7*a - 1 + b_2^4 + 123456789012345678901234567890*a*c";
    let grevlex = BlockOrderKind::GradedReverseLexicographic;
    let block = MonomialOrder::Block(BlockOrder::checked(3, 2, grevlex, grevlex).unwrap());
    for field in [
        Field::Prime(2),
        Field::Prime(3),
        Field::Prime(2147483629),
        Field::Goldilocks,
        Field::Bn254Fr,
        Field::Bls12_381Fr,
    ] {
        for order in [GREVLEX, LEX, MonomialOrder::GradedLexicographic, block] {
            let element = ring(field, &names, order).parse(text).unwrap();
            let expected = with_ring(field, 3, Printed(&names, text, order)).unwrap();
            assert_eq!(element.to_string(), expected, "{field:?} {order:?}");
        }
    }
}

#[test]
fn test_arithmetic() {
    let r = ring(Field::Prime(101), &["x", "y"], GREVLEX);
    let p = |text: &str| r.parse(text).unwrap();
    let (f, g) = (p("x^2 + 3*y - 1"), p("x - y"));

    assert_eq!(f.add(&g).unwrap(), p("x^2 + x + 2*y - 1"));
    assert_eq!(f.sub(&g).unwrap(), p("x^2 - x + 4*y - 1"));
    assert_eq!(f.mul(&g).unwrap(), p("x^3 - x^2*y + 3*x*y - 3*y^2 - x + y"));
    assert_eq!(f.neg().unwrap(), p("100*x^2 + 98*y + 1"));
    assert_eq!(f.add(&f.neg().unwrap()).unwrap(), r.zero());
    assert_eq!(g.pow(0).unwrap(), p("1"));
    assert_eq!(g.pow(1).unwrap(), g);
    assert_eq!(g.pow(3).unwrap(), p("x^3 - 3*x^2*y + 3*x*y^2 - y^3"));
    // The Frobenius map: (x - y)^101 = x^101 - y^101 over GF(101).
    assert_eq!(g.pow(101).unwrap(), p("x^101 - y^101"));
    assert_eq!(r.zero().pow(0).unwrap(), p("1"));

    assert!(r.zero().is_zero() && r.zero().is_constant());
    assert!(!f.is_zero() && !f.is_constant() && p("7").is_constant());
    assert_eq!(f.total_degree(), Some(2));
    assert_eq!(p("5").total_degree(), Some(0));
    assert_eq!(r.zero().total_degree(), None);
    assert_eq!(p("3*x*y^2 + x^2").leading_term(), Some(p("3*x*y^2")));
    assert_eq!(r.zero().leading_term(), None);
    let lex = ring(Field::Prime(101), &["x", "y"], LEX);
    assert_eq!(
        lex.parse("3*x*y^2 + x^2").unwrap().leading_term(),
        Some(lex.parse("x^2").unwrap())
    );
    let terms: Vec<(Vec<u32>, Vec<u64>)> = p("3*x*y^2 + x^2 + 100")
        .terms()
        .map(|(e, c)| (e.to_vec(), c.to_vec()))
        .collect();
    assert_eq!(
        terms,
        [
            (vec![1, 2], vec![3]),
            (vec![2, 0], vec![1]),
            (vec![0, 0], vec![100])
        ]
    );

    assert_eq!(f.substitute("x", &p("y + 1")).unwrap(), p("y^2 + 5*y"));
    assert_eq!(f.substitute("y", &p("x*y")).unwrap(), p("x^2 + 3*x*y - 1"));
    assert_eq!(
        f.evaluate(&[p("5"), p("102")]).unwrap(),
        p("27"),
        "25 + 3 - 1, the second coordinate reduced"
    );
    assert_eq!(f.evaluate(&[r.zero(), p("34")]).unwrap(), r.zero());
    assert!(matches!(
        f.evaluate(&[p("5")]),
        Err(PolynomialRingError::PointLength {
            expected: 2,
            found: 1
        })
    ));
    assert!(matches!(
        f.evaluate(&[p("5"), p("y")]),
        Err(PolynomialRingError::NotConstant)
    ));
    assert!(matches!(
        f.substitute("z", &g),
        Err(PolynomialRingError::UnknownVariable(_))
    ));
}

#[test]
fn test_elements_of_two_rings_do_not_mix() {
    let first = ring(Field::Prime(101), &["x", "y"], GREVLEX);
    let again = ring(Field::Prime(101), &["x", "y"], GREVLEX);
    assert_eq!(first, again);
    assert_eq!(first.parse("x + y").unwrap(), again.parse("y + x").unwrap());
    assert!(first
        .parse("x")
        .unwrap()
        .add(&again.parse("y").unwrap())
        .is_ok());

    let others = [
        ring(Field::Prime(103), &["x", "y"], GREVLEX),
        ring(Field::Prime(101), &["x", "z"], GREVLEX),
        ring(Field::Prime(101), &["x", "y"], LEX),
        ring(Field::Prime(101), &["x", "y", "z"], GREVLEX),
    ];
    let x = first.parse("x").unwrap();
    for other in &others {
        assert_ne!(first, *other);
        let foreign = other.parse("x").unwrap();
        assert_ne!(x, foreign);
        let mixed = |result: Result<RingElement, PolynomialRingError>| {
            matches!(result, Err(PolynomialRingError::DifferentRings))
        };
        assert!(mixed(x.add(&foreign)));
        assert!(mixed(x.sub(&foreign)));
        assert!(mixed(x.mul(&foreign)));
        assert!(mixed(x.substitute("x", &foreign)));
        assert!(mixed(x.evaluate(&[foreign.clone(), foreign.clone()])));
        assert!(matches!(
            first.ideal(&[x.clone(), foreign.clone()]),
            Err(PolynomialRingError::DifferentRings)
        ));
        let here = first.ideal(std::slice::from_ref(&x)).unwrap();
        let there = other.ideal(std::slice::from_ref(&foreign)).unwrap();
        assert!(matches!(
            here.contains(&foreign),
            Err(PolynomialRingError::DifferentRings)
        ));
        assert!(matches!(
            here.normal_form(&foreign),
            Err(PolynomialRingError::DifferentRings)
        ));
        assert!(matches!(
            here.saturate(&foreign),
            Err(PolynomialRingError::DifferentRings)
        ));
        assert!(matches!(
            here.quotient(&foreign),
            Err(PolynomialRingError::DifferentRings)
        ));
        assert!(matches!(
            here.intersect(&there),
            Err(PolynomialRingError::DifferentRings)
        ));
    }
}

#[test]
fn test_rings_over_two_primes_are_live_at_once() {
    let small = ring(Field::Prime(7), &["x", "y"], GREVLEX);
    let large = ring(Field::Prime(2147483629), &["x", "y"], GREVLEX);
    let mut a = small.parse("x + y + 3").unwrap();
    let mut b = large.parse("x + y + 3").unwrap();
    let (step_a, step_b) = (a.clone(), b.clone());
    // Alternately: each product changes the runtime modulus under the other ring's elements.
    for _ in 0..3 {
        a = a.mul(&step_a).unwrap();
        b = b.mul(&step_b).unwrap();
    }
    assert_eq!(a, step_a.pow(4).unwrap());
    assert_eq!(b, step_b.pow(4).unwrap());
    // (x + y + 3)^4 has constant term 81, which is 4 modulo 7.
    assert!(a.to_string().ends_with("+4"), "{a}");
    assert!(b.to_string().ends_with("+81"), "{b}");
    assert_eq!(
        a.to_string(),
        small.parse(&a.to_string()).unwrap().to_string()
    );

    let basis = |r: &PolynomialRing| {
        texts(
            &ideal(r, &["x^2 + y^2 - 2", "x*y - 1"])
                .groebner_basis()
                .unwrap(),
        )
    };
    assert_eq!(basis(&small), ["y^3+x+5*y", "x^2+y^2+5", "x*y+6"]);
    assert_eq!(
        basis(&large),
        ["y^3+x+2147483627*y", "x^2+y^2+2147483627", "x*y+2147483628"]
    );
    assert_eq!(basis(&small), ["y^3+x+5*y", "x^2+y^2+5", "x*y+6"]);
}

#[test]
fn test_rings_are_used_from_several_threads() {
    let fields = [
        Field::Prime(7),
        Field::Prime(32003),
        Field::Prime(7),
        Field::Goldilocks,
        Field::Prime(2147483629),
        Field::Bn254Fr,
    ];
    let shared = ring(Field::Prime(32003), &["x", "y", "z"], GREVLEX);
    let cube = shared.parse("x + 2*y + 3*z + 1").unwrap().pow(3).unwrap();
    std::thread::scope(|scope| {
        for (worker, field) in fields.into_iter().enumerate() {
            let (shared, cube) = (&shared, &cube);
            scope.spawn(move || {
                let own = ring(field, &["x", "y", "z"], GREVLEX);
                let base = own.parse("x + 2*y + 3*z + 1").unwrap();
                for round in 0..20 {
                    let power = base.mul(&base).unwrap().mul(&base).unwrap();
                    assert_eq!(power, base.pow(3).unwrap(), "{worker} {round}");
                    // One ring and one element, shared by every thread.
                    let again = shared.parse("x + 2*y + 3*z + 1").unwrap().pow(3).unwrap();
                    assert_eq!(again, *cube, "{worker} {round}");
                    let cyclic = ideal(&own, &["x + y + z", "x*y + y*z + z*x", "x*y*z - 1"]);
                    assert_eq!(cyclic.dimension().unwrap(), Some(0));
                    assert!(cyclic.contains(&own.parse("z^3 - 1").unwrap()).unwrap());
                }
            });
        }
    });
}

#[test]
fn test_ideal_operations() {
    let r = ring(Field::Prime(101), &["x", "y", "z"], GREVLEX);
    let p = |text: &str| r.parse(text).unwrap();

    let twisted = ideal(&r, &["y - x^2", "z - x^3"]);
    assert_eq!(texts(&twisted.generators()), ["100*x^2+y", "100*x^3+z"]);
    assert_eq!(
        texts(&twisted.groebner_basis().unwrap()),
        ["x^2+100*y", "x*y+100*z", "y^2+100*x*z"]
    );
    assert_eq!(twisted.dimension().unwrap(), Some(1));
    assert!(twisted.contains(&p("y^3 - z^2")).unwrap());
    assert!(!twisted.contains(&p("y^3 - z")).unwrap());
    assert_eq!(
        twisted.normal_form(&p("x^3 + x^2 + 1")).unwrap(),
        p("y + z + 1")
    );
    assert_eq!(twisted.normal_form(&p("y^3 - z^2")).unwrap(), r.zero());
    assert_eq!(
        texts(&twisted.eliminate(&["x"]).unwrap().generators()),
        ["y^3+100*z^2"]
    );
    assert_eq!(
        texts(&twisted.eliminate(&["x", "y", "z"]).unwrap().generators()),
        Vec::<String>::new()
    );
    assert_eq!(
        texts(&twisted.eliminate(&[]).unwrap().groebner_basis().unwrap()),
        texts(&twisted.groebner_basis().unwrap())
    );
    assert!(matches!(
        twisted.eliminate(&["w"]),
        Err(PolynomialRingError::UnknownVariable(name)) if name == "w"
    ));
    assert!(matches!(
        twisted.eliminate(&["x", "x"]),
        Err(PolynomialRingError::RepeatedVariable(name)) if name == "x"
    ));
    assert!(matches!(
        twisted.radical(),
        Err(PolynomialRingError::Radical(
            RadicalError::PositiveDimensional
        ))
    ));
    assert!(matches!(
        twisted.solve(),
        Err(PolynomialRingError::Solve(SolveError::PositiveDimensional))
    ));

    // (x*y, x*z) = (x) ∩ (y, z).
    let union = ideal(&r, &["x*y", "x*z"]);
    assert_eq!(
        texts(&union.saturate(&p("x")).unwrap().generators()),
        ["y", "z"]
    );
    assert_eq!(texts(&union.quotient(&p("y")).unwrap().generators()), ["x"]);
    assert_eq!(
        texts(
            &ideal(&r, &["x"])
                .intersect(&ideal(&r, &["y", "z"]))
                .unwrap()
                .generators()
        ),
        ["x*y", "x*z"]
    );
    assert_eq!(union.dimension().unwrap(), Some(2));
    assert_eq!(ideal(&r, &["x", "x + 1"]).dimension().unwrap(), None);
    // 1 - 2t^2 + t^3 over (1 - t)^3: the plane and the line.
    assert_eq!(union.hilbert_series().unwrap().numerator(), [1, 0, -2, 1]);
    assert_eq!(
        ideal(&r, &["x^2 - 1", "y", "z"])
            .affine_hilbert_series()
            .unwrap()
            .numerator(),
        union_of_two_points()
    );

    let fat = ideal(&r, &["x^2", "y^3 - y^2", "z - 1"]);
    assert_eq!(
        texts(&fat.radical().unwrap().groebner_basis().unwrap()),
        ["y^2+100*y", "x", "z+100"]
    );
    let points: BTreeSet<String> = fat
        .solve()
        .unwrap()
        .iter()
        .map(|point| texts(point).join(","))
        .collect();
    assert_eq!(
        points,
        BTreeSet::from(["0,0,1".to_string(), "0,1,1".to_string()])
    );
    for point in fat.solve().unwrap() {
        for generator in fat.generators() {
            assert!(generator.evaluate(&point).unwrap().is_zero());
        }
    }
    assert!(ideal(&r, &["x", "x - 1", "y", "z"])
        .solve()
        .unwrap()
        .is_empty());
}

/// The affine Hilbert series of two points in three variables: `(1 + t) / (1 - t)`, written
/// over `(1 - t)^4`.
fn union_of_two_points() -> Vec<i128> {
    vec![1, -2, 0, 2, -1]
}

#[test]
fn test_a_wide_field_keeps_its_residues() {
    let r = ring(Field::Bn254Fr, &["x", "y"], LEX);
    let minus_one = r.parse("0 - 1").unwrap();
    let modulus_less_one =
        "21888242871839275222246405745257275088548364400416034343698204186575808495616";
    assert_eq!(minus_one.to_string(), modulus_less_one);
    assert_eq!(r.parse(BN254_FR).unwrap(), r.zero());
    assert_eq!(minus_one.mul(&minus_one).unwrap().to_string(), "1");
    let (_, residue) = minus_one.terms().next().unwrap();
    assert_eq!(residue.len(), 4, "four limbs");

    let line = ideal(&r, &["x + y", "y^2 - 4"]);
    let points: BTreeSet<String> = line
        .solve()
        .unwrap()
        .iter()
        .map(|point| texts(point).join(","))
        .collect();
    let minus_two = "21888242871839275222246405745257275088548364400416034343698204186575808495615";
    assert_eq!(
        points,
        BTreeSet::from([format!("{minus_two},2"), format!("2,{minus_two}")])
    );
}

/// Sage's answers, from `tools/reference/2393-runtime-ring.py`.
const REFERENCE: &str = include_str!("fixtures/runtime_ring/2393-sage.txt");

/// The reduced basis of the ideal `generators` span, as a set of texts: equal for equal ideals.
fn canonical(ideal: &RingIdeal) -> BTreeSet<String> {
    texts(&ideal.groebner_basis().unwrap())
        .into_iter()
        .collect()
}

/// The numerator without its trailing zeros.
fn trimmed(mut numerator: Vec<i128>) -> Vec<i128> {
    while numerator.last() == Some(&0) {
        numerator.pop();
    }
    numerator
}

/// The field a reference file names: a prime in decimal, or `p:m0,m1,...` for `GF(p)[a] / (m)`
/// with the modulus's coefficients from the constant term to the leading one.
fn named_field(token: &str) -> Field {
    match token.split_once(':') {
        None => Field::from_decimal(token).unwrap(),
        Some((p, modulus)) => {
            let modulus: Vec<u64> = modulus.split(',').map(|c| c.parse().unwrap()).collect();
            Field::extension_modulo(p.parse().unwrap(), &modulus).unwrap()
        }
    }
}

/// Checks every record of the reference for `modulus`, and returns how many there were of each
/// operation.
fn check_reference(modulus: &str) -> BTreeMap<String, usize> {
    check_records(REFERENCE, modulus)
}

/// Checks every record of `reference` in a ring over the field `key` names, and returns how
/// many there were of each operation.
fn check_records(reference: &str, key: &str) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    let mut current: Option<PolynomialRing> = None;
    for line in reference.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split('\t').collect();
        if fields[0] == "ring" {
            current = (fields[1] == key).then(|| {
                let order = match fields[2] {
                    "grevlex" => GREVLEX,
                    "lex" => LEX,
                    "grlex" => MonomialOrder::GradedLexicographic,
                    other => panic!("order {other}"),
                };
                let names: Vec<&str> = fields[3].split(',').collect();
                ring(named_field(key), &names, order)
            });
            continue;
        }
        let Some(r) = &current else { continue };
        *counts.entry(fields[0].to_string()).or_insert(0) += 1;
        let p = |text: &str| r.parse(text).unwrap_or_else(|e| panic!("{line}: {e}"));
        let system = |text: &str| {
            let generators: Vec<_> = text.split(';').map(p).collect();
            r.ideal(&generators).unwrap()
        };
        let numerator = |text: &str| -> Vec<i128> {
            trimmed(text.split(',').map(|c| c.parse().unwrap()).collect())
        };
        match fields[0] {
            "add" => assert_eq!(
                p(fields[1]).add(&p(fields[2])).unwrap(),
                p(fields[3]),
                "{line}"
            ),
            "sub" => assert_eq!(
                p(fields[1]).sub(&p(fields[2])).unwrap(),
                p(fields[3]),
                "{line}"
            ),
            "mul" => assert_eq!(
                p(fields[1]).mul(&p(fields[2])).unwrap(),
                p(fields[3]),
                "{line}"
            ),
            "neg" => assert_eq!(p(fields[1]).neg().unwrap(), p(fields[2]), "{line}"),
            "pow" => assert_eq!(
                p(fields[1]).pow(fields[2].parse().unwrap()).unwrap(),
                p(fields[3]),
                "{line}"
            ),
            "subs" => assert_eq!(
                p(fields[1]).substitute(fields[2], &p(fields[3])).unwrap(),
                p(fields[4]),
                "{line}"
            ),
            "eval" => {
                let point: Vec<_> = fields[2].split(',').map(p).collect();
                assert_eq!(
                    p(fields[1]).evaluate(&point).unwrap(),
                    p(fields[3]),
                    "{line}"
                );
            }
            "deg" => {
                let degree = p(fields[1]).total_degree().map_or(-1, |d| d as i64);
                assert_eq!(degree, fields[2].parse::<i64>().unwrap(), "{line}");
            }
            "lt" => {
                let leading = p(fields[1]).leading_term().unwrap_or_else(|| r.zero());
                assert_eq!(leading, p(fields[2]), "{line}");
            }
            "gb" => {
                // Sage writes the zero ideal's basis as [0], and this crate as the empty list.
                let expected: BTreeSet<String> = fields[2]
                    .split(';')
                    .map(|g| p(g).to_string())
                    .filter(|g| g != "0")
                    .collect();
                assert_eq!(canonical(&system(fields[1])), expected, "{line}");
            }
            "nf" => assert_eq!(
                system(fields[1]).normal_form(&p(fields[2])).unwrap(),
                p(fields[3]),
                "{line}"
            ),
            "in" => assert_eq!(
                system(fields[1]).contains(&p(fields[2])).unwrap(),
                fields[3] == "1",
                "{line}"
            ),
            "elim" => {
                let variables: Vec<&str> = fields[2].split(',').collect();
                let kept = system(fields[1]).eliminate(&variables).unwrap();
                for generator in kept.generators() {
                    let free = generator.terms().all(|(exponents, _)| {
                        variables
                            .iter()
                            .all(|v| exponents[r.names().iter().position(|n| n == v).unwrap()] == 0)
                    });
                    assert!(free, "{line}: {generator}");
                }
                assert_eq!(canonical(&kept), canonical(&system(fields[3])), "{line}");
            }
            "sat" => assert_eq!(
                canonical(&system(fields[1]).saturate(&p(fields[2])).unwrap()),
                canonical(&system(fields[3])),
                "{line}"
            ),
            "quo" => assert_eq!(
                canonical(&system(fields[1]).quotient(&p(fields[2])).unwrap()),
                canonical(&system(fields[3])),
                "{line}"
            ),
            "cap" => assert_eq!(
                canonical(&system(fields[1]).intersect(&system(fields[2])).unwrap()),
                canonical(&system(fields[3])),
                "{line}"
            ),
            "dim" => {
                let dimension = system(fields[1])
                    .dimension()
                    .unwrap()
                    .map_or(-1, |d| d as i64);
                assert_eq!(dimension, fields[2].parse::<i64>().unwrap(), "{line}");
            }
            "hs" => assert_eq!(
                trimmed(
                    system(fields[1])
                        .hilbert_series()
                        .unwrap()
                        .numerator()
                        .to_vec()
                ),
                numerator(fields[2]),
                "{line}"
            ),
            "ahs" => assert_eq!(
                trimmed(
                    system(fields[1])
                        .affine_hilbert_series()
                        .unwrap()
                        .numerator()
                        .to_vec()
                ),
                numerator(fields[2]),
                "{line}"
            ),
            "rad" => assert_eq!(
                canonical(&system(fields[1]).radical().unwrap()),
                canonical(&system(fields[2])),
                "{line}"
            ),
            "sol" => {
                let points: BTreeSet<String> = system(fields[1])
                    .solve()
                    .unwrap()
                    .iter()
                    .map(|point| texts(point).join(","))
                    .collect();
                let expected: BTreeSet<String> = fields[2]
                    .split(';')
                    .filter(|point| *point != "-")
                    .map(|point| {
                        let coordinates: Vec<_> = point.split(',').map(p).collect();
                        texts(&coordinates).join(",")
                    })
                    .collect();
                assert_eq!(points, expected, "{line}");
            }
            "embed" => {
                let names: Vec<&str> = r.names().iter().map(String::as_str).collect();
                let subring = ring(named_field(fields[1]), &names, r.order());
                let source = subring.parse(fields[2]).unwrap();
                assert_eq!(r.embed(&source).unwrap(), p(fields[3]), "{line}");
            }
            other => panic!("unknown record {other}"),
        }
    }
    counts
}

#[test]
fn test_reference_gf2() {
    assert_eq!(check_reference("2").values().sum::<usize>(), 989);
}

#[test]
fn test_reference_small_prime() {
    assert_eq!(check_reference("101").values().sum::<usize>(), 987);
}

#[test]
fn test_reference_31_bit_prime() {
    assert_eq!(check_reference("2147483629").values().sum::<usize>(), 972);
}

#[test]
fn test_reference_goldilocks() {
    assert_eq!(
        check_reference("18446744069414584321")
            .values()
            .sum::<usize>(),
        973
    );
}

#[test]
fn test_reference_bn254_fr() {
    assert_eq!(check_reference(BN254_FR).values().sum::<usize>(), 973);
}

fn gf(p: u32, k: usize) -> Field {
    Field::extension(p, k).unwrap()
}

#[test]
fn test_an_extension_ring_reads_and_writes_its_generator() {
    // GF(9) = GF(3)[a] / (a^2 + 2a + 2), the Conway polynomial.
    let r = ring(gf(3, 2), &["x", "y"], GREVLEX);
    assert_eq!(r.field().extension_modulus(), Some(vec![2, 2, 1]));
    assert_eq!(r.generator_name(), Some("a"));
    let p = |text: &str| r.parse(text).unwrap();

    assert_eq!(p("a").to_string(), "a");
    assert_eq!(r.generator().unwrap(), p("a"));
    // a^2 = -2a - 2 = a + 1.
    assert_eq!(p("a^2").to_string(), "a+1");
    assert_eq!(p("a^8").to_string(), "1");
    // An integer is its image, and not the element at that index.
    assert_eq!(p("5").to_string(), "2");
    assert_eq!(p("3*x"), r.zero());
    assert_eq!(r.constant(4).unwrap().to_string(), "1");

    let f = p("(a + 1)*x*y + a*x - 2*a*y + y + a + 2");
    assert_eq!(f.to_string(), "(a+1)*x*y+a*x+(a+1)*y+a+2");
    assert_eq!(p(&f.to_string()), f);
    assert_eq!(
        p("x*(a + 1)*y + (y + 1)*(a + 2) + a*(x - 2*y) - (a + 1)*y"),
        f
    );
    assert_eq!(p("(x + a)^2").to_string(), "x^2+2*a*x+a+1");
    assert_eq!(p("2*a*x").to_string(), "2*a*x");
    assert_eq!(p("-(x - a)").to_string(), "2*x+a");
    // The words are the coefficient's coordinates over the generator, constant first.
    let terms: Vec<(Vec<u32>, Vec<u64>)> = p("(a + 2)*x + a")
        .terms()
        .map(|(e, c)| (e.to_vec(), c.to_vec()))
        .collect();
    assert_eq!(terms, [(vec![1, 0], vec![2, 1]), (vec![0, 0], vec![0, 1])]);

    for bad in [
        "x + b",
        "(x + 1",
        "x +",
        "x^a",
        "x^99999999999",
        "2 3",
        "x*)",
        "",
    ] {
        assert!(
            matches!(r.parse(bad), Err(PolynomialRingError::Parse { .. })),
            "{bad:?}"
        );
    }

    // Another name for the generator, and the names it cannot take.
    let named = PolynomialRing::with_generator(gf(3, 2), "w", &["a", "b"], LEX).unwrap();
    assert_eq!(
        named.parse("(w + 1)*a*b + w").unwrap().to_string(),
        "(w+1)*a*b+w"
    );
    assert_ne!(named, ring(gf(3, 2), &["x", "b"], LEX));
    assert!(matches!(
        PolynomialRing::new(gf(3, 2), &["x", "a"], GREVLEX),
        Err(PolynomialRingError::Name { name, problem: NameProblem::Repeated }) if name == "a"
    ));
    assert!(matches!(
        PolynomialRing::with_generator(gf(3, 2), "1w", &["x"], GREVLEX),
        Err(PolynomialRingError::Name {
            problem: NameProblem::Malformed,
            ..
        })
    ));
    assert!(matches!(
        PolynomialRing::with_generator(Field::Prime(7), "w", &["x"], GREVLEX),
        Err(PolynomialRingError::NoGenerator)
    ));
    assert!(matches!(
        ring(Field::Prime(7), &["x"], GREVLEX).generator(),
        Err(PolynomialRingError::NoGenerator)
    ));

    // A prime ring reads the same grammar, parentheses included.
    let prime = ring(Field::Prime(7), &["x", "y"], GREVLEX);
    assert_eq!(
        prime.parse("(x + 3)^2*(y - 1)").unwrap().to_string(),
        "x^2*y+6*x^2+6*x*y+x+2*y+5"
    );
}

#[test]
fn test_an_extension_the_dispatch_refuses() {
    // x^2 + 1 = (x + 1)^2 over GF(2).
    let reducible = Field::extension_modulo(2, &[1, 0, 1]).unwrap();
    assert!(matches!(
        PolynomialRing::new(reducible, &["x"], GREVLEX),
        Err(PolynomialRingError::Ring(RingError::Extension(_)))
    ));
    assert!(matches!(
        PolynomialRing::new(
            Field::extension_modulo(9, &[1, 1, 1]).unwrap(),
            &["x"],
            GREVLEX
        ),
        Err(PolynomialRingError::Ring(RingError::Extension(_)))
    ));
    assert!(Field::extension(2, 9).is_err());
    assert!(Field::extension(2, 0).is_err());
    assert!(Field::extension(4, 2).is_err());
    assert!(Field::extension_modulo(3, &[1, 1, 2]).is_err(), "not monic");
    assert!(
        Field::extension_modulo(3, &[3, 1, 1]).is_err(),
        "a coefficient out of range"
    );
    assert!(Field::extension_modulo(3, &[1]).is_err());
    let eleven: Vec<String> = (0..11).map(|i| format!("x{i}")).collect();
    let eleven: Vec<&str> = eleven.iter().map(String::as_str).collect();
    assert!(matches!(
        PolynomialRing::new(gf(2, 8), &eleven, GREVLEX),
        Err(PolynomialRingError::Ring(RingError::Width {
            width: 11,
            limit: 10
        }))
    ));
    assert_eq!(gf(2, 8).name(), "GF(2^8)");
    assert_eq!(gf(2, 8).decimal(), "2");
    assert_eq!(Field::Prime(7).extension_modulus(), None);
}

#[test]
fn test_an_extension_ring_and_a_prime_ring_are_live_at_once() {
    let big = ring(gf(65521, 2), &["x", "y"], GREVLEX);
    let small = ring(gf(2, 8), &["x", "y"], GREVLEX);
    let prime = ring(Field::Prime(65521), &["x", "y"], GREVLEX);
    let text = "x + (a + 1)*y + a";
    let (b, s) = (big.parse(text).unwrap(), small.parse(text).unwrap());
    let q = prime.parse("x + 2*y + 3").unwrap();
    let (mut bb, mut ss, mut qq) = (b.clone(), s.clone(), q.clone());
    // Alternately: each product over one extension replaces the field under the other's elements.
    for _ in 0..3 {
        bb = bb.mul(&b).unwrap();
        qq = qq.mul(&q).unwrap();
        ss = ss.mul(&s).unwrap();
    }
    assert_eq!(bb, b.pow(4).unwrap());
    assert_eq!(ss, s.pow(4).unwrap());
    assert_eq!(qq, q.pow(4).unwrap());
    // Characteristic two: the fourth power of a sum is the sum of the fourth powers.
    assert_eq!(ss.to_string(), "x^4+(a^4+1)*y^4+a^4");
    assert!(matches!(
        b.add(&s),
        Err(PolynomialRingError::DifferentRings)
    ));
    assert!(matches!(
        b.add(&q),
        Err(PolynomialRingError::DifferentRings)
    ));

    std::thread::scope(|scope| {
        for r in [&big, &small, &prime, &big, &small] {
            scope.spawn(move || {
                let base = r.parse("x + 2*y + 3").unwrap();
                for _ in 0..20 {
                    assert_eq!(base.mul(&base).unwrap(), base.pow(2).unwrap());
                    let line = ideal(r, &["x + y", "y^2 + y + 1"]);
                    assert_eq!(line.dimension().unwrap(), Some(0));
                }
            });
        }
    });
}

#[test]
fn test_ideals_over_an_extension() {
    // Over GF(4) = GF(2)[a] / (a^2 + a + 1) the polynomial y^2 + y + 1 splits; over GF(2) it
    // does not.
    let r = ring(gf(2, 2), &["x", "y"], LEX);
    let p = |text: &str| r.parse(text).unwrap();
    let line = ideal(&r, &["x + a*y", "y^2 + y + 1"]);
    assert_eq!(texts(&line.groebner_basis().unwrap()), ["x+a*y", "y^2+y+1"]);
    assert_eq!(line.dimension().unwrap(), Some(0));
    assert!(line.contains(&p("x^2 + (a + 1)*y + a + 1")).unwrap());
    assert_eq!(line.normal_form(&p("x*y + a")).unwrap(), p("a*y"));
    let points: BTreeSet<String> = line
        .solve()
        .unwrap()
        .iter()
        .map(|point| texts(point).join(","))
        .collect();
    // y = a gives x = a^2 = a + 1; y = a + 1 gives x = a^2 + a = 1.
    assert_eq!(
        points,
        BTreeSet::from(["a+1,a".to_string(), "1,a+1".to_string()])
    );
    for point in line.solve().unwrap() {
        for generator in line.generators() {
            assert!(generator.evaluate(&point).unwrap().is_zero());
        }
    }
    assert!(ideal(
        &ring(Field::Prime(2), &["x", "y"], LEX),
        &["x + y", "y^2 + y + 1"]
    )
    .solve()
    .unwrap()
    .is_empty());
    assert_eq!(
        texts(&line.eliminate(&["x"]).unwrap().generators()),
        ["y^2+y+1"]
    );
    assert_eq!(
        texts(
            &ideal(&r, &["x*y", "a*x*x"])
                .saturate(&p("x"))
                .unwrap()
                .generators()
        ),
        ["1"]
    );
    assert_eq!(
        texts(
            &ideal(&r, &["(y + a)^2", "x + 1"])
                .radical()
                .unwrap()
                .groebner_basis()
                .unwrap()
        ),
        ["x+1", "y+a"]
    );
}

#[test]
fn test_embeddings_of_subfields() {
    let names = ["x", "y"];
    let prime = ring(Field::Prime(3), &names, GREVLEX);
    let nine = ring(gf(3, 2), &names, GREVLEX);
    let eighty_one = ring(gf(3, 4), &names, GREVLEX);

    let f = prime.parse("2*x*y + x + 1").unwrap();
    assert_eq!(
        nine.embed(&f).unwrap(),
        nine.parse("2*x*y + x + 1").unwrap()
    );
    assert_eq!(
        eighty_one.embed(&f).unwrap(),
        eighty_one.parse("2*x*y + x + 1").unwrap()
    );
    assert_eq!(
        nine.embed(&nine.embed(&f).unwrap()).unwrap(),
        nine.embed(&f).unwrap()
    );

    // The generator of GF(9) goes to the tenth power of GF(81)'s: (81 - 1) / (9 - 1).
    let a = nine.generator().unwrap();
    let image = eighty_one.embed(&a).unwrap();
    assert_eq!(image, eighty_one.generator().unwrap().pow(10).unwrap());
    // It is a root of GF(9)'s modulus a^2 + 2a + 2, and the map is a ring homomorphism.
    let two = eighty_one.constant(2).unwrap();
    let value = image
        .mul(&image)
        .unwrap()
        .add(&two.mul(&image).unwrap())
        .unwrap()
        .add(&two)
        .unwrap();
    assert!(value.is_zero());
    let (g, h) = (
        nine.parse("(a + 1)*x*y + a*x + 2").unwrap(),
        nine.parse("a*y^2 + (2*a + 1)*x").unwrap(),
    );
    let embed = |e: &RingElement| eighty_one.embed(e).unwrap();
    assert_eq!(
        embed(&g.mul(&h).unwrap()),
        embed(&g).mul(&embed(&h)).unwrap()
    );
    assert_eq!(
        embed(&g.add(&h).unwrap()),
        embed(&g).add(&embed(&h)).unwrap()
    );

    let refused = |result: Result<RingElement, PolynomialRingError>| {
        matches!(result, Err(PolynomialRingError::NoEmbedding))
    };
    // Downwards, across characteristics, a degree that does not divide, a modulus that is not
    // Conway's, and into a prime field.
    assert!(refused(nine.embed(&eighty_one.generator().unwrap())));
    assert!(refused(nine.embed(
        &ring(Field::Prime(5), &names, GREVLEX).parse("x").unwrap()
    )));
    assert!(refused(ring(gf(3, 3), &names, GREVLEX).embed(&a)));
    let other_nine = ring(
        Field::extension_modulo(3, &[1, 0, 1]).unwrap(),
        &names,
        GREVLEX,
    );
    assert!(refused(eighty_one.embed(&other_nine.generator().unwrap())));
    assert!(refused(prime.embed(&a)));
    assert!(matches!(
        eighty_one.embed(&ring(gf(3, 2), &["x", "z"], GREVLEX).parse("x").unwrap()),
        Err(PolynomialRingError::DifferentRings)
    ));
}

/// Sage's answers over extension fields, from `tools/reference/2395-extension-ring.py`.
const EXTENSION_REFERENCE: &str = include_str!("fixtures/runtime_ring/2395-sage.txt");

#[test]
fn test_reference_gf256() {
    let counts = check_records(EXTENSION_REFERENCE, "2:1,0,1,1,1,0,0,0,1");
    assert_eq!(counts.values().sum::<usize>(), 638);
    assert!(counts["embed"] > 0 && counts["sol"] > 0 && counts["gb"] > 0);
}

#[test]
fn test_reference_gf243() {
    let counts = check_records(EXTENSION_REFERENCE, "3:1,2,0,0,0,1");
    assert_eq!(counts.values().sum::<usize>(), 599);
    assert!(counts["embed"] > 0 && counts["sol"] > 0 && counts["gb"] > 0);
}

#[test]
fn test_reference_gf65521_squared() {
    let counts = check_records(EXTENSION_REFERENCE, "65521:17,65518,1");
    assert_eq!(counts.values().sum::<usize>(), 607);
    assert!(counts["embed"] > 0 && counts["sol"] > 0 && counts["gb"] > 0);
}

/// The Rust half of the Python package's agreement check over an extension field (#2396), as
/// `tests/python_agreement.rs` is over prime fields.
///
/// `bindings/python/tests/agreement/<case>.ring` names a ring and the arguments of the ideal
/// operations: the variables, the characteristic, then `modulus` (the coefficients from the
/// constant term to the leading one), `order`, `ideal`, `by`, `second`, `polynomial` and
/// `eliminate` lines. Its `.ring.answer` is one `name: value` line for each operation, an ideal
/// written as its reduced basis, sorted as text. `bindings/python/tests/test_rings.py` holds the
/// ring objects to the same file. To write a new case, run with `ZEEBRA_WRITE_AGREEMENT=1`.
#[test]
fn test_the_python_packages_recorded_ring_case_is_the_facades() {
    let case = "gf9";
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("bindings/python/tests/agreement");
    let text = std::fs::read_to_string(root.join(format!("{case}.ring"))).expect("the case");
    let mut lines = text.lines();
    let names: Vec<&str> = lines.next().unwrap().split(',').collect();
    let p: u32 = lines.next().unwrap().parse().unwrap();
    let rows: BTreeMap<&str, &str> = lines.map(|line| line.split_once(": ").unwrap()).collect();
    let modulus: Vec<u64> = rows["modulus"]
        .split(',')
        .map(|c| c.parse().unwrap())
        .collect();
    let order = match rows["order"] {
        "lex" => LEX,
        _ => GREVLEX,
    };
    let r = ring(Field::extension_modulo(p, &modulus).unwrap(), &names, order);
    let parsed = |key: &str| -> Vec<_> {
        rows[key]
            .split(", ")
            .map(|text| r.parse(text).unwrap())
            .collect()
    };
    let ideal = r.ideal(&parsed("ideal")).unwrap();
    let second = r.ideal(&parsed("second")).unwrap();
    let (by, polynomial) = (&parsed("by")[0], &parsed("polynomial")[0]);
    let eliminated: Vec<&str> = rows["eliminate"].split(", ").collect();
    let shown = |ideal: &zeebra::runtime_ring::RingIdeal| {
        let mut basis = texts(&ideal.groebner_basis().unwrap());
        basis.sort();
        if basis.is_empty() {
            "0".to_string()
        } else {
            basis.join(", ")
        }
    };
    let mut points: Vec<String> = ideal
        .solve()
        .unwrap()
        .iter()
        .map(|point| format!("({})", texts(point).join(", ")))
        .collect();
    points.sort();
    let dimension = |d: Option<usize>| d.map_or("none".to_string(), |d| d.to_string());
    let answers = [
        ("groebner_basis", shown(&ideal)),
        ("solutions", points.join("; ")),
        ("reduce", ideal.normal_form(polynomial).unwrap().to_string()),
        ("contains", ideal.contains(polynomial).unwrap().to_string()),
        ("saturate", shown(&ideal.saturate(by).unwrap())),
        ("quotient", shown(&ideal.quotient(by).unwrap())),
        ("intersect", shown(&ideal.intersect(&second).unwrap())),
        ("eliminate", shown(&ideal.eliminate(&eliminated).unwrap())),
        ("dimension", dimension(ideal.dimension().unwrap())),
        ("second_dimension", dimension(second.dimension().unwrap())),
        ("radical", shown(&ideal.radical().unwrap())),
        (
            "hilbert_series",
            ideal.hilbert_series().unwrap().to_string(),
        ),
    ];
    let answer: String = answers
        .iter()
        .map(|(name, value)| format!("{name}: {value}\n"))
        .collect();
    let path = root.join(format!("{case}.ring.answer"));
    if std::env::var_os("ZEEBRA_WRITE_AGREEMENT").is_some() {
        std::fs::write(&path, &answer).unwrap();
    }
    let recorded = std::fs::read_to_string(&path).expect("the case's recorded answer");
    assert_eq!(recorded, answer, "{case}");
}

/// Every method of the façade is inline in an optimized build (#2420). One that is not is
/// compiled into the library with its job, at every (field, width) pair, and a crate with jobs of
/// its own then holds each engine twice: `docs/research/2420-facade-instantiations.md`.
#[test]
fn test_the_facades_methods_are_inline() {
    for source in [
        include_str!("../src/runtime_ring/ring.rs"),
        include_str!("../src/runtime_ring/ideal.rs"),
    ] {
        let mut inherent = false;
        let mut previous = "";
        let mut methods = 0;
        for line in source.lines() {
            if line.starts_with("impl") {
                inherent = ["PolynomialRing", "RingElement", "RingIdeal"]
                    .iter()
                    .any(|name| line == format!("impl {name} {{"));
            }
            let declares = line.starts_with("    fn ")
                || line.starts_with("    pub fn ")
                || line.starts_with("    pub(super) fn ");
            if inherent && declares {
                methods += 1;
                assert_eq!(
                    previous.trim(),
                    "#[cfg_attr(not(debug_assertions), inline)]",
                    "{line}"
                );
            }
            previous = line;
        }
        assert!(
            methods >= 20,
            "{methods} methods found: has the layout changed?"
        );
    }
}
