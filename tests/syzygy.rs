//! Syzygies and cofactors (#2357) over every kind of field, and against Singular.
//!
//! The vectors in `tests/fixtures/grobner/2357-syzygy.txt` come from
//! `tools/reference/2357-syzygy.sage`, which documents them. CI has neither tool, so the file is
//! committed and this test only reads it.
//!
//! These tests are here and not beside the code because they name many rings, and each is a
//! copy of F4: in the library's own test binary that takes its build past CI's memory limit
//! (#2167).

use proptest::prelude::*;
use zeebra::{
    fields::{Bn254Fr, Gf13Pow4, Gf256, Zp18446744069414584321, Zp2, Zp32003, Zp7},
    grobner::{lift, submodule_contains, syzygies, F4Error, F4Options, SyzygyError},
    FiniteField, Monomial, MultivariatePolynomial, One,
};

const NAMES: [&str; 3] = ["x", "y", "z"];

type Poly<const N: usize, F> = MultivariatePolynomial<N, F>;

fn parse<const N: usize, F: FiniteField>(text: &str) -> Poly<N, F> {
    Poly::parse(text, std::array::from_fn::<_, N, _>(|i| NAMES[i])).unwrap()
}

fn list<const N: usize, F: FiniteField>(text: &str) -> Vec<Poly<N, F>> {
    text.split(", ").map(parse).collect()
}

fn combination<const N: usize, F: FiniteField>(
    coefficients: &[Poly<N, F>],
    generators: &[Poly<N, F>],
) -> Poly<N, F> {
    assert_eq!(coefficients.len(), generators.len());
    coefficients
        .iter()
        .zip(generators)
        .fold(Poly::zero(), |sum, (c, g)| sum + c * g)
}

/// Whether the two sets of vectors span the same submodule: each reduces the other to zero.
fn same_module<const N: usize, const M: usize, F: FiniteField>(
    first: &[Vec<Poly<N, F>>],
    second: &[Vec<Poly<N, F>>],
) -> bool {
    let inside = |module: &[Vec<Poly<N, F>>], vectors: &[Vec<Poly<N, F>>]| {
        vectors
            .iter()
            .all(|v| submodule_contains::<N, M, F>(module, v, &F4Options::default()).unwrap())
    };
    inside(first, second) && inside(second, first)
}

/// One case of the reference file.
#[derive(Default)]
struct Case {
    field: String,
    variables: usize,
    generators: String,
    syzygies: Vec<String>,
    member: String,
    cofactors: String,
    nonmember: Option<String>,
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for block in include_str!("fixtures/grobner/2357-syzygy.txt")
        .split("\n\n")
        .skip(1)
    {
        let mut case = Case::default();
        for line in block.lines() {
            let (key, value) = line.split_once(" = ").expect("key = value");
            match key {
                "field" => case.field = value.to_owned(),
                "variables" => case.variables = value.split(", ").count(),
                "generators" => case.generators = value.to_owned(),
                "syzygies" if value == "none" => {}
                "syzygies" => case.syzygies = value.split(" ; ").map(str::to_owned).collect(),
                "member" => case.member = value.to_owned(),
                "cofactors" => case.cofactors = value.to_owned(),
                "nonmember" => case.nonmember = Some(value.to_owned()),
                "shape" => {}
                other => panic!("unknown key {}", other),
            }
        }
        cases.push(case);
    }
    cases
}

/// Zeebra's syzygy module and Singular's reduce each other to zero, Zeebra's cofactors combine
/// to the member and differ from Singular's by a syzygy, and the polynomial outside the ideal
/// has no cofactors.
fn replay<const N: usize, const M: usize, F: FiniteField>(case: &Case) {
    let options = F4Options::default();
    let generators = list::<N, F>(&case.generators);
    let expected: Vec<Vec<Poly<N, F>>> = case.syzygies.iter().map(|row| list(row)).collect();
    for row in &expected {
        assert!(
            combination(row, &generators).is_zero(),
            "{}",
            case.generators
        );
    }
    let found = syzygies::<N, M, F>(&generators, &options).unwrap();
    for row in &found {
        assert!(
            combination(row, &generators).is_zero(),
            "{}",
            case.generators
        );
    }
    assert_eq!(found.is_empty(), expected.is_empty(), "{}", case.generators);
    assert!(
        same_module::<N, M, F>(&found, &expected),
        "{} {}",
        case.field,
        case.generators
    );

    let member = parse::<N, F>(&case.member);
    let theirs = list::<N, F>(&case.cofactors);
    assert_eq!(combination(&theirs, &generators), member);
    let ours = lift::<N, M, F>(&generators, &member, &options)
        .unwrap()
        .expect("a member has cofactors");
    assert_eq!(
        combination(&ours, &generators),
        member,
        "{}",
        case.generators
    );
    let difference: Vec<_> = ours.iter().zip(&theirs).map(|(a, b)| a - b).collect();
    assert!(submodule_contains::<N, M, F>(&found, &difference, &options).unwrap());

    if let Some(outside) = &case.nonmember {
        assert_eq!(
            lift::<N, M, F>(&generators, &parse(outside), &options),
            Ok(None),
            "{}",
            case.generators
        );
    }
}

/// Singular 4.4.1's `syz` and `lift` through Sage 10.10; `tools/reference/2357-syzygy.sage`
/// wrote the file.
#[test]
fn test_syzygies_and_cofactors_agree_with_singular() {
    let cases = cases();
    assert_eq!(cases.len(), 50);
    for case in &cases {
        match (case.field.as_str(), case.variables) {
            ("2", 2) => replay::<2, 7, Zp2>(case),
            ("2", 3) => replay::<3, 8, Zp2>(case),
            ("7", 2) => replay::<2, 7, Zp7>(case),
            ("7", 3) => replay::<3, 8, Zp7>(case),
            ("32003", 2) => replay::<2, 7, Zp32003>(case),
            ("32003", 3) => replay::<3, 8, Zp32003>(case),
            ("18446744069414584321", 2) => replay::<2, 7, Zp18446744069414584321>(case),
            ("2^8", 2) => replay::<2, 7, Gf256>(case),
            ("13^4", 2) => replay::<2, 7, Gf13Pow4>(case),
            (bn254, 2) if bn254.len() == 77 => replay::<2, 7, Bn254Fr>(case),
            other => panic!("no ring for {:?}", other),
        }
    }
}

#[test]
fn test_the_syzygies_of_two_coprime_polynomials_are_the_koszul_relation() {
    let generators = list::<2, Zp32003>("x^2+y, x*y-1");
    let found = syzygies::<2, 7, _>(&generators, &F4Options::default()).unwrap();
    let koszul = vec![vec![generators[1].clone(), -generators[0].clone()]];
    assert!(same_module::<2, 7, _>(&found, &koszul));
    assert_eq!(found.len(), 1);
}

/// The twisted cubic's three quadrics have two linear syzygies, the rows of the 2×3 matrix whose
/// minors they are, and the Koszul relations are combinations of those.
#[test]
fn test_the_twisted_cubic_has_two_linear_syzygies() {
    let names = ["w", "x", "y", "z"];
    let parse = |text: &str| Poly::<4, Zp32003>::parse(text, names).unwrap();
    let generators = [parse("x*z-y^2"), parse("w*z-x*y"), parse("w*y-x^2")];
    let found = syzygies::<4, 8, _>(&generators, &F4Options::default()).unwrap();
    let linear = vec![
        vec![parse("w"), parse("-x"), parse("y")],
        vec![parse("x"), parse("-y"), parse("z")],
    ];
    assert!(same_module::<4, 8, _>(&found, &linear));
    let koszul = [generators[1].clone(), -generators[0].clone(), parse("0")];
    assert!(submodule_contains::<4, 8, _>(&linear, &koszul, &F4Options::default()).unwrap());
}

/// Ten generators: the cubes of the maximal ideal in three variables, whose syzygy module is
/// generated by its 15 linear relations (the resolution is linear, with Betti numbers 10, 15, 6).
#[test]
fn test_ten_generators_in_a_working_ring_of_fourteen_variables() {
    let options = F4Options::default();
    let mut generators = Vec::new();
    for a in 0..=3u32 {
        for b in 0..=3 - a {
            let m = Monomial::<3>::new(&[a, b, 3 - a - b]);
            generators.push(Poly::<3, Zp32003>::new(&[(m, Zp32003::one())]));
        }
    }
    assert_eq!(generators.len(), 10);
    let found = syzygies::<3, 14, _>(&generators, &options).unwrap();
    let linear: Vec<_> = found
        .iter()
        .filter(|row| row.iter().all(|c| c.degree() <= 1))
        .cloned()
        .collect();
    assert_eq!(linear.len(), 15);
    assert!(same_module::<3, 14, _>(&found, &linear));
    let f = parse::<3, Zp32003>("x^2*y^2*z-3*x*z^4+y^5");
    let cofactors = lift::<3, 14, _>(&generators, &f, &options)
        .unwrap()
        .unwrap();
    assert_eq!(combination(&cofactors, &generators), f);
    assert_eq!(
        lift::<3, 14, _>(&generators, &parse("x^2+y*z"), &options),
        Ok(None)
    );
}

#[test]
fn test_zero_and_repeated_generators_and_the_empty_list() {
    let options = F4Options::default();
    let generators = list::<2, Zp7>("x, 0, x");
    let found = syzygies::<2, 7, _>(&generators, &options).unwrap();
    let expected = vec![list::<2, Zp7>("0, 1, 0"), list::<2, Zp7>("1, 0, 6")];
    assert!(same_module::<2, 7, _>(&found, &expected));
    let cofactors = lift::<2, 7, _>(&generators, &parse("x*y"), &options)
        .unwrap()
        .unwrap();
    assert_eq!(combination(&cofactors, &generators), parse("x*y"));

    assert_eq!(syzygies::<2, 7, Zp7>(&[], &options), Ok(vec![]));
    assert_eq!(
        lift::<2, 7, Zp7>(&[], &parse("0"), &options),
        Ok(Some(vec![]))
    );
    assert_eq!(lift::<2, 7, Zp7>(&[], &parse("x"), &options), Ok(None));
    // A principal ideal over a domain has no syzygy.
    assert_eq!(syzygies::<2, 7, Zp7>(&list("x^2+y"), &options), Ok(vec![]));
    // The zero polynomial lifts to zero cofactors, and a unit ideal lifts everything.
    let unit = list::<2, Zp7>("x, x+1");
    let cofactors = lift::<2, 7, _>(&unit, &parse("y^3"), &options)
        .unwrap()
        .unwrap();
    assert_eq!(combination(&cofactors, &unit), parse("y^3"));
    let zero = lift::<2, 7, _>(&unit, &parse("0"), &options)
        .unwrap()
        .unwrap();
    assert!(zero.iter().all(|c| c.is_zero()));
}

#[test]
fn test_too_narrow_a_working_ring_and_a_budget_are_typed_errors() {
    let options = F4Options::default();
    let generators = list::<2, Zp7>("x, y, x+y");
    let narrow = SyzygyError::TooFewTagVariables {
        variables: 2,
        positions: 4,
        working_variables: 5,
    };
    assert_eq!(syzygies::<2, 5, _>(&generators, &options), Err(narrow));
    assert_eq!(
        lift::<2, 5, _>(&generators, &parse("x"), &options),
        Err(narrow)
    );
    assert!(syzygies::<2, 6, _>(&generators, &options).is_ok());
    assert!(narrow.to_string().contains("6 variables"));

    let ragged = [list::<2, Zp7>("x, y"), list::<2, Zp7>("x")];
    assert_eq!(
        submodule_contains::<2, 7, _>(&ragged, &list("x, y"), &options),
        Err(SyzygyError::ComponentCount {
            expected: 2,
            found: 1
        })
    );
    assert_eq!(
        submodule_contains::<2, 3, _>(&[list::<2, Zp7>("x, y")], &list("x, y"), &options),
        Err(SyzygyError::TooFewTagVariables {
            variables: 2,
            positions: 2,
            working_variables: 3
        })
    );

    let starved = F4Options::default().configured(|o| o.limits.max_matrix_columns = 1);
    let stopped = syzygies::<2, 7, _>(&list::<2, Zp7>("x^2+y, x*y-1, y^3-x"), &starved);
    assert_eq!(
        stopped,
        Err(SyzygyError::F4(F4Error::TooManyColumns { limit: 1 }))
    );
}

type Terms = Vec<([u32; 2], u64)>;

fn build<F: FiniteField>(terms: &Terms) -> Poly<2, F> {
    let terms: Vec<(Monomial<2>, F)> = terms
        .iter()
        .map(|(exponents, c)| {
            let c = (0..*c).fold(F::zero(), |sum, _| sum + F::one());
            (Monomial::new(exponents), c)
        })
        .collect();
    Poly::new(&terms)
}

/// `Σ s_i·g_i == 0` for every syzygy returned, `Σ c_i·g_i == f` for the cofactors of a
/// combination `f` of the generators, and the Koszul relations lie in the module returned.
fn identities<F: FiniteField>(generators: &[Terms], multipliers: &[Terms]) -> Result<(), String> {
    let options = F4Options::default();
    let generators: Vec<Poly<2, F>> = generators.iter().map(build).collect();
    let fail = |what: &str| Err(format!("{} for {:?}", what, generators));
    let module = syzygies::<2, 6, F>(&generators, &options).unwrap();
    if !module.iter().all(|s| combination(s, &generators).is_zero()) {
        return fail("a vector that is not a syzygy");
    }
    for i in 0..generators.len() {
        for j in 0..i {
            let mut koszul = vec![Poly::zero(); generators.len()];
            koszul[i] = generators[j].clone();
            koszul[j] = &koszul[j] - &generators[i];
            if submodule_contains::<2, 6, F>(&module, &koszul, &options) != Ok(true) {
                return fail("a Koszul relation outside the module");
            }
        }
    }
    let f = generators
        .iter()
        .zip(multipliers.iter().cycle())
        .fold(Poly::zero(), |sum, (g, m)| sum + build::<F>(m) * g);
    match lift::<2, 6, F>(&generators, &f, &options) {
        Ok(Some(cofactors)) if combination(&cofactors, &generators) == f => Ok(()),
        _ => fail("no cofactors for a member"),
    }
}

fn polynomials(count: std::ops::Range<usize>) -> impl Strategy<Value = Vec<Terms>> {
    let polynomial = proptest::collection::vec((proptest::array::uniform2(0u32..3), 0u64..6), 1..4);
    proptest::collection::vec(polynomial, count)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    /// #2357: the identities over a small prime, GF(2), a 64-bit prime, a 4-limb prime and two
    /// extension fields.
    #[test]
    fn test_the_identities_hold_over_every_kind_of_field(
        generators in polynomials(1..4),
        multipliers in polynomials(1..3),
    ) {
        let results = [
            identities::<Zp7>(&generators, &multipliers),
            identities::<Zp2>(&generators, &multipliers),
            identities::<Zp18446744069414584321>(&generators, &multipliers),
            identities::<Bn254Fr>(&generators, &multipliers),
            identities::<Gf256>(&generators, &multipliers),
            identities::<Gf13Pow4>(&generators, &multipliers),
        ];
        for result in results {
            prop_assert_eq!(result, Ok(()));
        }
    }
}
