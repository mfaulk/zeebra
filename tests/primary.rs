//! The primary decomposition of a zero-dimensional ideal (#2355) over every kind of field, and
//! against Singular and Sage.
//!
//! The vectors in `tests/fixtures/grobner/2355-primary.txt` come from
//! `tools/reference/2355-primary.sage`, which documents them. CI has neither tool, so the file is
//! committed and this test only reads it.
//!
//! These tests are here and not beside the code because they name many rings, and each is a
//! copy of F4 and of the quotient algebra: in the library's own test binary that takes its build
//! past CI's memory limit (#2167).

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{
        Bn254Fr, Gf13Pow4, Gf256, PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp32003, Zp7,
    },
    grobner::{
        f4, ideals_equal, intersect, minimal_primes_zero_dimensional,
        primary_decomposition_zero_dimensional, radical_zero_dimensional, F4Options, FglmOptions,
        PrimaryComponent, PrimaryDecomposition, PrimaryOptions, PrimaryRoute, QuotientAlgebra,
        QuotientBasis, RadicalOptions, SpectralOptions,
    },
    is_irreducible, FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
    Polynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

type Zp3 = PrimeFieldElement32<3>;
type Poly<const N: usize, F> = MultivariatePolynomial<N, F>;

const NAMES: [&str; 3] = ["x", "y", "z"];

/// `text` as a polynomial, or as the product of its factors where it has ` * ` between them:
/// the parser takes no parentheses.
fn parse<const N: usize, F: FiniteField>(text: &str) -> Poly<N, F> {
    let names = std::array::from_fn::<_, N, _>(|i| NAMES[i]);
    text.split(" * ")
        .map(|factor| MultivariatePolynomial::parse(factor, names).unwrap())
        .fold(MultivariatePolynomial::one(), |product, factor| {
            &product * &factor
        })
}

fn ideal<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<Poly<N, F>> {
    texts.iter().map(|t| parse(t)).collect()
}

fn basis<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<Poly<N, F>> {
    f4(&ideal::<N, F>(texts), GREVLEX).unwrap()
}

fn decompose_seeded<const N: usize, F: KnownOrder>(
    generators: &[Poly<N, F>],
    seed: u64,
    options: &PrimaryOptions,
) -> PrimaryDecomposition<N, F> {
    let mut rng = StdRng::seed_from_u64(seed);
    primary_decomposition_zero_dimensional(generators, GREVLEX, &mut rng, options).unwrap()
}

fn decompose<const N: usize, F: KnownOrder>(
    generators: &[Poly<N, F>],
) -> Vec<PrimaryComponent<N, F>> {
    decompose_seeded(generators, 2355, &PrimaryOptions::default()).components
}

fn quotient_dimension<const N: usize, F: FiniteField>(basis: &[Poly<N, F>]) -> usize {
    QuotientBasis::new(basis, GREVLEX, usize::MAX)
        .unwrap()
        .dimension()
}

// Every `(N, F)` pair named here is one more copy of the engines to compile, and the checks that
// intersect or adjoin a variable need the ring one variable wider as well. So those run over the
// fields listed at their callers, and the comparison with the reference file over all of them.

/// `P` is prime by the certificate the issue names, which is not the one the code uses: some
/// element of `k[x]/P` has an irreducible minimal polynomial of full degree, so the quotient is
/// the field that polynomial defines. The element is a random combination of the standard
/// monomials, and its minimal polynomial is read from the ideal `P + <t − u>` in one more
/// variable `t`. `M` is `N + 1`.
fn assert_is_prime<const N: usize, const M: usize, F: KnownOrder>(prime: &[Poly<N, F>]) {
    let widen = |p: &Poly<N, F>| -> Poly<M, F> {
        let terms: Vec<_> = p
            .terms()
            .iter()
            .map(|(m, c)| {
                let mut exponents = m.exponents().to_vec();
                exponents.push(0);
                (Monomial::<M>::new(&exponents), *c)
            })
            .collect();
        MultivariatePolynomial::new(&terms)
    };
    let standard = QuotientBasis::new(prime, GREVLEX, usize::MAX).unwrap();
    let degree = standard.dimension();
    let t = MultivariatePolynomial::new(&[(Monomial::<M>::univariate(N, 1), F::one())]);
    let mut rng = StdRng::seed_from_u64(7);
    let found = (0..64).any(|_| {
        let terms: Vec<_> = standard
            .monomials()
            .iter()
            .map(|m| (*m, F::random(&mut rng)))
            .collect();
        let element = widen(&MultivariatePolynomial::new(&terms));
        let mut wider: Vec<Poly<M, F>> = prime.iter().map(widen).collect();
        wider.push(t.clone() - element);
        let wider = f4(&wider, GREVLEX).unwrap();
        let algebra = QuotientAlgebra::new(&wider, GREVLEX, &FglmOptions::default()).unwrap();
        assert_eq!(algebra.dimension(), degree);
        let (minimal, _) = algebra
            .variable_minimal_polynomial(N, &SpectralOptions::default())
            .unwrap();
        minimal.degree() as usize == degree && is_irreducible(&minimal)
    });
    assert!(
        found,
        "no generator of a field found in the quotient by {:?}",
        prime
    );
}

/// What the definition asks of each component alone, short of primality.
fn assert_components_are_consistent<const N: usize, F: KnownOrder>(
    generators: &[Poly<N, F>],
    components: &[PrimaryComponent<N, F>],
) {
    let grevlex = f4(generators, GREVLEX).unwrap();
    let multiplicities: usize = components.iter().map(|c| c.multiplicity).sum();
    assert_eq!(multiplicities, quotient_dimension(&grevlex));
    for (i, c) in components.iter().enumerate() {
        assert_eq!(c.multiplicity, quotient_dimension(&c.primary));
        assert_eq!(c.residue_degree, quotient_dimension(&c.prime));
        assert_eq!(c.multiplicity % c.residue_degree, 0);
        let radical = radical_zero_dimensional(&c.primary, GREVLEX, &RadicalOptions::default());
        assert_eq!(radical.as_ref(), Ok(&c.prime), "the prime is the radical");
        // A maximal ideal decomposes into itself.
        let again = decompose(&c.prime);
        assert_eq!(again.len(), 1);
        assert_eq!((&again[0].primary, &again[0].prime), (&c.prime, &c.prime));
        assert!(components[..i].iter().all(|other| other.prime != c.prime));
    }
    let primes: Vec<_> = components.iter().map(|c| c.prime.clone()).collect();
    let mut rng = StdRng::seed_from_u64(11);
    let minimal =
        minimal_primes_zero_dimensional(generators, GREVLEX, &mut rng, &PrimaryOptions::default());
    let mut minimal = minimal.unwrap();
    assert_eq!(minimal.len(), primes.len());
    minimal.retain(|p| !primes.contains(p));
    assert!(minimal.is_empty(), "the minimal primes are the primes");
}

/// The whole definition: the components intersect to the ideal, each prime is prime, and the
/// rest of [`assert_components_are_consistent`]. `M` is `N + 1`.
fn assert_is_the_decomposition<const N: usize, const M: usize, F: KnownOrder>(
    generators: &[Poly<N, F>],
    components: &[PrimaryComponent<N, F>],
) {
    assert_components_are_consistent(generators, components);
    let options = F4Options::default();
    let mut meet = vec![MultivariatePolynomial::one()];
    for c in components {
        meet = intersect::<N, M, F>(&meet, &c.primary, GREVLEX, &options).unwrap();
        assert_is_prime::<N, M, F>(&c.prime);
    }
    assert_eq!(ideals_equal(&meet, generators, &options), Ok(true));
}

fn primes_of<const N: usize, F: KnownOrder>(
    components: &[PrimaryComponent<N, F>],
) -> Vec<Vec<Poly<N, F>>> {
    components.iter().map(|c| c.prime.clone()).collect()
}

#[test]
fn test_points_with_multiplicity_over_a_large_prime() {
    // x = 0 doubled, and x = 1 with y = ±1: the origin carries y^4.
    let generators = ideal::<2, Zp32003>(&["x^3-x^2", "y^2-x"]);
    let found = decompose(&generators);
    assert_is_the_decomposition::<2, 3, _>(&generators, &found);
    let origin = found.iter().find(|c| c.multiplicity == 4).unwrap();
    assert_eq!(origin.primary, basis(&["x^2", "y^2-x"]));
    assert_eq!(origin.prime, basis(&["x", "y"]));
    assert_eq!(origin.residue_degree, 1);
    let mut primes = primes_of(&found);
    primes.retain(|p| *p != origin.prime);
    assert!(primes.contains(&basis(&["x-1", "y-1"])));
    assert!(primes.contains(&basis(&["x-1", "y+1"])));
}

#[test]
fn test_a_primary_ideal_is_its_own_decomposition() {
    // <x^2, x*y, y^2> is primary and is not a power of a variable's ideal plus the rest.
    let generators = ideal::<2, Zp32003>(&["x^2", "x*y", "y^2"]);
    let found = decompose(&generators);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].primary, basis(&["x^2", "x*y", "y^2"]));
    assert_eq!(found[0].prime, basis(&["x", "y"]));
    assert_eq!((found[0].multiplicity, found[0].residue_degree), (3, 1));
    // A field extension of degree 6 over GF(2), with multiplicity two.
    let generators = ideal::<2, Zp2>(&["x^2+x+1 * x^2+x+1", "y^3+y+1"]);
    let found = decompose(&generators);
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].multiplicity, found[0].residue_degree), (12, 6));
    assert_is_the_decomposition::<2, 3, _>(&generators, &found);
}

#[test]
fn test_small_fields_where_no_linear_form_is_in_general_position() {
    // Every point of GF(2)^3 and of GF(3)^2: a form over GF(q) takes q values.
    let cube = ideal::<3, Zp2>(&["x^2+x", "y^2+y", "z^2+z"]);
    let found = decompose_seeded(&cube, 1, &PrimaryOptions::default());
    assert_eq!(found.components.len(), 8);
    assert!(matches!(found.route, PrimaryRoute::Splitting { .. }));
    assert_components_are_consistent(&cube, &found.components);

    let plane = ideal::<2, Zp3>(&["x^3-x * x^3-x", "y^3-y"]);
    let found = decompose_seeded(&plane, 1, &PrimaryOptions::default());
    assert_eq!(found.components.len(), 9);
    assert!(matches!(found.route, PrimaryRoute::Splitting { .. }));
    assert!(found.components.iter().all(|c| c.multiplicity == 2));
    assert_components_are_consistent(&plane, &found.components);

    // Rational points beside conjugate ones that share a residue field: x and y in GF(4) \ GF(2),
    // with y = x or y = x + 1, doubled in x.
    let mixed = ideal::<2, Zp2>(&["x^2+x * x^2+x+1 * x^2+x+1", "y^2+y * y^2+y+1"]);
    let found = decompose(&mixed);
    assert_is_the_decomposition::<2, 3, _>(&mixed, &found);
    let shape: Vec<_> = found
        .iter()
        .map(|c| (c.residue_degree, c.multiplicity))
        .collect();
    // Sixteen points over the closure: x(x+1) and y(y+1) vanish at four of GF(2)^2, eight have
    // one coordinate in GF(2), and four have neither, in two conjugate pairs.
    assert_eq!(shape.iter().map(|s| s.1).sum::<usize>(), 24);
    assert_eq!(shape.iter().filter(|s| s.0 == 1).count(), 4);
    assert_eq!(shape.iter().filter(|s| s.0 == 2).count(), 6);
}

#[test]
fn test_the_components_do_not_depend_on_the_draws_or_the_route() {
    let options = PrimaryOptions::default();
    let no_forms = PrimaryOptions {
        max_form_draws: 0,
        ..PrimaryOptions::default()
    };
    let large = ideal::<2, Zp32003>(&["x^2-2 * x^2-2 * x-1", "y^2-x * y-3"]);
    let small = ideal::<2, Zp2>(&["x^2+x+1 * x^2+x+1 * x", "y^3+y+1 * y^2+y+1"]);
    let first = decompose_seeded(&large, 0, &options);
    assert!(matches!(first.route, PrimaryRoute::GeneralPosition { .. }));
    assert_is_the_decomposition::<2, 3, _>(&large, &first.components);
    for seed in 1..6 {
        assert_eq!(
            decompose_seeded(&large, seed, &options).components,
            first.components
        );
    }
    let split = decompose_seeded(&large, 0, &no_forms);
    assert!(matches!(
        split.route,
        PrimaryRoute::Splitting { form_draws: 0, .. }
    ));
    assert_eq!(split.components, first.components);

    let first = decompose_seeded(&small, 0, &options);
    assert_is_the_decomposition::<2, 3, _>(&small, &first.components);
    for seed in 1..6 {
        assert_eq!(
            decompose_seeded(&small, seed, &options).components,
            first.components
        );
        assert_eq!(
            decompose_seeded(&small, seed, &no_forms).components,
            first.components
        );
    }
}

#[test]
fn test_the_bases_come_back_under_the_order_asked_for() {
    let lex = MonomialOrder::Lexicographic;
    let generators = ideal::<2, Zp32003>(&["x^3-x^2", "y^2-x"]);
    let mut rng = StdRng::seed_from_u64(3);
    let options = PrimaryOptions::default();
    let under_lex = primary_decomposition_zero_dimensional(&generators, lex, &mut rng, &options);
    let under_lex = under_lex.unwrap().components;
    let mut expected = decompose(&generators);
    for c in &mut expected {
        c.primary = f4(&c.primary, lex).unwrap();
        c.prime = f4(&c.prime, lex).unwrap();
    }
    assert_eq!(under_lex.len(), 3);
    assert!(under_lex.iter().all(|c| expected.contains(c)));
    let primes = minimal_primes_zero_dimensional(&generators, lex, &mut rng, &options).unwrap();
    assert_eq!(primes, primes_of(&under_lex));
}

/// One case of the reference file: the ideal and its `(primary, prime, multiplicity)` triples.
#[derive(Default)]
struct Case {
    field: String,
    variables: usize,
    ideal: Vec<String>,
    dimension: usize,
    components: Vec<(Vec<String>, Vec<String>, usize)>,
}

fn cases() -> Vec<Case> {
    let list = |value: &str| value.split(", ").map(str::to_owned).collect::<Vec<_>>();
    let mut cases = Vec::new();
    for block in include_str!("fixtures/grobner/2355-primary.txt")
        .split("\n\n")
        .skip(1)
    {
        let mut case = Case::default();
        for line in block.lines() {
            let (key, value) = line.split_once(" = ").expect("key = value");
            match key {
                "field" => case.field = value.to_owned(),
                "variables" => case.variables = list(value).len(),
                "ideal" => case.ideal = list(value),
                "dimension" => case.dimension = value.parse().unwrap(),
                "primary" => case.components.push((list(value), Vec::new(), 0)),
                "prime" => case.components.last_mut().unwrap().1 = list(value),
                "multiplicity" => case.components.last_mut().unwrap().2 = value.parse().unwrap(),
                "shape" | "oracle" => {}
                other => panic!("unknown key {}", other),
            }
        }
        cases.push(case);
    }
    cases
}

fn replay<const N: usize, F: KnownOrder>(case: &Case) -> [Vec<PrimaryComponent<N, F>>; 1] {
    let texts = |list: &[String]| list.iter().map(|t| parse::<N, F>(t)).collect::<Vec<_>>();
    let generators = texts(&case.ideal);
    let options = PrimaryOptions {
        spectral: SpectralOptions {
            max_dimension: 512,
            ..SpectralOptions::default()
        },
        ..PrimaryOptions::default()
    };
    let found = decompose_seeded(&generators, 2355, &options).components;
    let label = format!("{} {:?}", case.field, case.ideal);
    assert_eq!(found.len(), case.components.len(), "{}", label);
    assert_eq!(
        found.iter().map(|c| c.multiplicity).sum::<usize>(),
        case.dimension
    );
    for (primary, prime, multiplicity) in &case.components {
        let primary = f4(&texts(primary), GREVLEX).unwrap();
        let prime = f4(&texts(prime), GREVLEX).unwrap();
        let ours = found.iter().find(|c| c.primary == primary);
        let ours = ours.unwrap_or_else(|| panic!("{}: no component {:?}", label, primary));
        assert_eq!(ours.prime, prime, "{}", label);
        assert_eq!(ours.multiplicity, *multiplicity, "{}", label);
    }
    let mut rng = StdRng::seed_from_u64(5);
    let primes = minimal_primes_zero_dimensional(&generators, GREVLEX, &mut rng, &options);
    assert_eq!(primes.unwrap(), primes_of(&found), "{}", label);
    [found]
}

/// [`replay`], and the definition checked on what it found. `M` is `N + 1`.
fn replay_with_definition<const N: usize, const M: usize, F: KnownOrder>(case: &Case) {
    let [found] = replay::<N, F>(case);
    let generators: Vec<_> = case.ideal.iter().map(|t| parse::<N, F>(t)).collect();
    assert_is_the_decomposition::<N, M, F>(&generators, &found);
}

/// Singular's `primdecGTZ` through Sage 10.10, and over the two primes `primdec.lib` refuses a
/// decomposition by a checked linear form in Sage; `tools/reference/2355-primary.sage` wrote the
/// file.
#[test]
fn test_decompositions_agree_with_singular_and_sage() {
    let cases = cases();
    assert_eq!(cases.len(), CASES);
    let mut fields = std::collections::BTreeSet::new();
    for case in &cases {
        fields.insert(case.field.as_str());
        match (case.field.as_str(), case.variables) {
            ("2", 2) => replay_with_definition::<2, 3, Zp2>(case),
            ("2", 3) => drop(replay::<3, Zp2>(case)),
            ("3", 2) => drop(replay::<2, Zp3>(case)),
            ("7", 2) => drop(replay::<2, Zp7>(case)),
            ("32003", 2) => replay_with_definition::<2, 3, Zp32003>(case),
            ("32003", 3) => drop(replay::<3, Zp32003>(case)),
            ("18446744069414584321", 2) => drop(replay::<2, Zp18446744069414584321>(case)),
            ("2^8", 2) => drop(replay::<2, Gf256>(case)),
            ("13^4", 2) => drop(replay::<2, Gf13Pow4>(case)),
            (bn254, 2) if bn254.len() == 77 => drop(replay::<2, Bn254Fr>(case)),
            other => panic!("no ring for {:?}", other),
        }
    }
    assert_eq!(fields.len(), 8);
    assert!(cases.iter().any(|case| case.components.len() > 3));
    assert!(cases.iter().any(|case| case.components.len() == 1));
}

/// The number of cases `tools/reference/2355-primary.sage` writes.
const CASES: usize = 46;
