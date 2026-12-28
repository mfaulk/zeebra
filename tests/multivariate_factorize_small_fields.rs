//! Factoring multivariate polynomials over small fields, where the coefficient field has no
//! usable evaluation point and the factorization goes through an extension of it, and
//! `is_absolutely_irreducible`, against SageMath (#2370); and the two routes of the factorization
//! against SageMath and each other, in three and four variables (#2371).
//!
//! The values in `tests/fixtures/poly/2370-small-fields.txt` come from
//! `tools/reference/2370-small-fields.py`, which also documents the format, and those in
//! `tests/fixtures/poly/2371-bivariate-image.txt` from `tools/reference/2371-bivariate-image.py`.
//! CI has no Sage, so the files are committed and this test only reads them. Every field type
//! the checks need is instantiated here and not in the library's own test binary.

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::{
        BinaryFieldElement, Bn254Fr, ExtensionFieldElement, Gf13Pow4, Gf256, IrreduciblePolynomial,
        PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp32003, Zp7,
    },
    FactorizeBudget, FactorizeRoute, FiniteField, KnownOrder, Monomial, MonomialOrder,
    MultivariateFactorizeError, MultivariatePolynomial,
};

type Zp3 = PrimeFieldElement32<3>;
type Zp5 = PrimeFieldElement32<5>;
type Goldilocks = Zp18446744069414584321;

/// GF(4) over the modulus x^2 + x + 1.
type Gf4 = BinaryFieldElement<0b111>;

/// x^2 + 1, irreducible over GF(3).
struct X2Plus1;

impl IrreduciblePolynomial<3, 2> for X2Plus1 {
    const COEFFICIENTS: [u64; 2] = [1, 0];
}

type Gf9 = ExtensionFieldElement<3, 2, X2Plus1>;

const REFERENCE: &str = include_str!("fixtures/poly/2370-small-fields.txt");
const ROUTES: &str = include_str!("fixtures/poly/2371-bivariate-image.txt");

/// What one field's section of the reference was checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    /// The cases with a factorization in the reference, all of which must factor and agree.
    factored: usize,
    /// How many of those are refused when the factorization is kept inside the coefficient field.
    through_an_extension: usize,
    /// The cases the reference says are absolutely irreducible, and are not.
    absolute: usize,
    not_absolute: usize,
}

fn parse_terms<'a, const N: usize, F: FiniteField>(
    tokens: impl Iterator<Item = &'a str>,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = tokens
        .map(|token| {
            let mut parts = token.split(':');
            let coefficient = parts.next().unwrap();
            let coefficient = F::from_str(coefficient)
                .unwrap_or_else(|_| panic!("bad coefficient {coefficient}"));
            let exponents: Vec<u32> = parts.map(|e| e.parse().unwrap()).collect();
            (Monomial::new(&exponents), coefficient)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

fn monic<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
) -> MultivariatePolynomial<N, F> {
    p.scale(
        &p.leading_coefficient(MonomialOrder::Lexicographic)
            .inverse(),
    )
}

/// Check the `N`-variable cases of the section `field <name>` against the reference.
fn check_reference<const N: usize, F: KnownOrder>(name: &str, tally: &mut Tally) {
    let mut rng = StdRng::seed_from_u64(0x2370);
    let inside = FactorizeBudget::default().with_extension_degree(1);
    let reference = FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage);
    let mut in_section = false;
    let mut in_case = false;
    let mut context = String::new();
    let mut f: Option<MultivariatePolynomial<N, F>> = None;
    let mut unit: Option<F> = None;
    let mut expected: Vec<(MultivariatePolynomial<N, F>, u32)> = Vec::new();
    let mut absolute: Option<bool> = None;

    for line in REFERENCE.lines().filter(|line| !line.starts_with('#')) {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        if record == "field" {
            in_section = tokens.next() == Some(name);
            continue;
        }
        if !in_section {
            continue;
        }
        match record {
            "case" => {
                let index = tokens.next().unwrap();
                let variables: usize = tokens.next().unwrap().parse().unwrap();
                in_case = variables == N;
                context = format!("{name} case {index} ({})", tokens.next().unwrap());
                (unit, absolute) = (None, None);
                expected.clear();
            }
            _ if !in_case => {}
            "f" => f = Some(parse_terms(tokens)),
            "unit" => unit = Some(F::from_str(tokens.next().unwrap()).ok().unwrap()),
            "factor" => {
                let multiplicity = tokens.next().unwrap().parse().unwrap();
                expected.push((monic(&parse_terms(tokens)), multiplicity));
            }
            "absolute" => absolute = Some(tokens.next() == Some("1")),
            "end" => {
                let f = f.take().unwrap();
                if unit.is_some() {
                    let factorization = f
                        .factorize(&mut rng)
                        .unwrap_or_else(|error| panic!("{context}: {error}"));
                    assert_eq!(factorization.expand(), f, "{context}");
                    let found = factorization.factors();
                    assert!(
                        found.len() == expected.len()
                            && expected.iter().all(|factor| found.contains(factor)),
                        "{context}: {f} factored into {found:?}, the reference has {expected:?}"
                    );
                    tally.factored += 1;
                    let by_the_reference_route = f
                        .factorize_with_budget(&reference, &mut rng)
                        .unwrap_or_else(|error| panic!("{context}: {error}"));
                    assert!(
                        by_the_reference_route.factors().len() == found.len()
                            && found
                                .iter()
                                .all(|factor| by_the_reference_route.factors().contains(factor)),
                        "{context}: the factors differ by the reference route"
                    );
                    match f.factorize_with_budget(&inside, &mut rng) {
                        Ok(within) => assert!(
                            within.factors().len() == found.len()
                                && found.iter().all(|factor| within.factors().contains(factor)),
                            "{context}: the factors differ inside the field"
                        ),
                        Err(MultivariateFactorizeError::FieldTooSmall { .. }) => {
                            tally.through_an_extension += 1;
                        }
                        Err(error) => panic!("{context}: {error}"),
                    }
                }
                if let Some(absolute) = absolute {
                    assert_eq!(
                        f.is_absolutely_irreducible(&mut rng),
                        Ok(absolute),
                        "{context}: {f}"
                    );
                    if absolute {
                        tally.absolute += 1;
                    } else {
                        tally.not_absolute += 1;
                    }
                }
            }
            other => panic!("unknown record {other}"),
        }
    }
}

/// `(factored, through an extension, absolutely irreducible, not absolutely irreducible)`.
fn check_field<F: KnownOrder>(name: &str) -> (usize, usize, usize, usize) {
    let mut tally = Tally::default();
    check_reference::<2, F>(name, &mut tally);
    check_reference::<3, F>(name, &mut tally);
    (
        tally.factored,
        tally.through_an_extension,
        tally.absolute,
        tally.not_absolute,
    )
}

/// The number of `N`-variable cases of the section `field <name>` of the #2371 reference, each
/// of which factors by both routes into the reference's factors.
fn check_routes<const N: usize, F: KnownOrder>(name: &str) -> usize {
    let mut rng = StdRng::seed_from_u64(0x2371);
    let mut in_section = false;
    let mut in_case = false;
    let mut context = String::new();
    let mut f: Option<MultivariatePolynomial<N, F>> = None;
    let mut unit: Option<F> = None;
    let mut expected: Vec<(MultivariatePolynomial<N, F>, u32)> = Vec::new();
    let mut cases = 0;

    for line in ROUTES.lines().filter(|line| !line.starts_with('#')) {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        if record == "field" {
            in_section = tokens.next() == Some(name);
            continue;
        }
        if !in_section {
            continue;
        }
        match record {
            "case" => {
                let index = tokens.next().unwrap();
                let variables: usize = tokens.next().unwrap().parse().unwrap();
                in_case = variables == N;
                context = format!("{name} case {index} ({})", tokens.next().unwrap());
                expected.clear();
            }
            _ if !in_case => {}
            "f" => f = Some(parse_terms(tokens)),
            "unit" => unit = Some(F::from_str(tokens.next().unwrap()).ok().unwrap()),
            "factor" => {
                let multiplicity = tokens.next().unwrap().parse().unwrap();
                expected.push((parse_terms(tokens), multiplicity));
            }
            "end" => {
                let f = f.take().unwrap();
                let reference_unit = expected.iter().fold(unit.take().unwrap(), |u, (g, m)| {
                    u * g
                        .leading_coefficient(MonomialOrder::Lexicographic)
                        .pow(u128::from(*m))
                });
                // The default route with and without sparse lifting (#2409), and the reference.
                for (route, sparse_lifting) in [
                    (FactorizeRoute::UnivariateImage, false),
                    (FactorizeRoute::BivariateImage, true),
                    (FactorizeRoute::BivariateImage, false),
                ] {
                    let budget = FactorizeBudget::default()
                        .with_route(route)
                        .with_sparse_lifting(sparse_lifting);
                    let route = format!("{route:?}, sparse lifting {sparse_lifting}");
                    let factorization = f
                        .factorize_with_budget(&budget, &mut rng)
                        .unwrap_or_else(|error| panic!("{context}, {route:?}: {error}"));
                    assert_eq!(factorization.expand(), f, "{context}, {route:?}");
                    assert_eq!(factorization.unit(), reference_unit, "{context}, {route:?}");
                    let found = factorization.factors();
                    assert!(
                        found.len() == expected.len()
                            && expected.iter().all(|(factor, multiplicity)| found
                                .contains(&(monic(factor), *multiplicity))),
                        "{context}, {route:?}: {f} factored into {found:?}, the reference has \
                         {expected:?}"
                    );
                }
                cases += 1;
            }
            other => panic!("unknown record {other}"),
        }
    }
    cases
}

/// The cases in three and in four variables.
fn check_routes_of<F: KnownOrder>(name: &str) -> (usize, usize) {
    (check_routes::<3, F>(name), check_routes::<4, F>(name))
}

#[test]
fn test_routes_gf2() {
    assert_eq!(check_routes_of::<Zp2>("gf2"), (10, 4));
}

#[test]
fn test_routes_zp3() {
    assert_eq!(check_routes_of::<Zp3>("zp3"), (15, 6));
}

#[test]
fn test_routes_zp7() {
    assert_eq!(check_routes_of::<Zp7>("zp7"), (12, 6));
}

#[test]
fn test_routes_zp32003() {
    assert_eq!(check_routes_of::<Zp32003>("zp32003"), (9, 6));
}

#[test]
fn test_routes_goldilocks() {
    assert_eq!(check_routes_of::<Goldilocks>("goldilocks"), (4, 4));
}

#[test]
fn test_routes_bn254_fr() {
    assert_eq!(check_routes_of::<Bn254Fr>("bn254_fr"), (4, 4));
}

#[test]
fn test_routes_gf13pow4() {
    assert_eq!(check_routes_of::<Gf13Pow4>("gf13pow4"), (6, 6));
}

#[test]
fn test_routes_gf256() {
    assert_eq!(check_routes_of::<Gf256>("gf256"), (4, 4));
}

/// Of the 20 cases GF(2) has no squarefree image for, two are answered inside the field by the
/// lift of powers, which needs none (#2412).
#[test]
fn test_reference_gf2() {
    assert_eq!(check_field::<Zp2>("gf2"), (140, 18, 9, 31));
}

/// One of GF(3)'s 11 is answered inside the field too.
#[test]
fn test_reference_zp3() {
    assert_eq!(check_field::<Zp3>("zp3"), (90, 10, 9, 23));
}

/// And one of GF(4)'s 8.
#[test]
fn test_reference_gf4() {
    assert_eq!(check_field::<Gf4>("gf4"), (68, 7, 10, 14));
}

#[test]
fn test_reference_zp5() {
    assert_eq!(check_field::<Zp5>("zp5"), (36, 6, 0, 0));
}

#[test]
fn test_reference_zp7() {
    assert_eq!(check_field::<Zp7>("zp7"), (32, 0, 14, 18));
}

#[test]
fn test_reference_gf9() {
    assert_eq!(check_field::<Gf9>("gf9"), (48, 0, 9, 15));
}

#[test]
fn test_reference_zp32003() {
    assert_eq!(check_field::<Zp32003>("zp32003"), (24, 0, 12, 12));
}

#[test]
fn test_reference_gf256() {
    assert_eq!(check_field::<Gf256>("gf256"), (24, 0, 12, 12));
}

#[test]
fn test_reference_gf13pow4() {
    assert_eq!(check_field::<Gf13Pow4>("gf13pow4"), (16, 0, 7, 9));
}

#[test]
fn test_reference_goldilocks() {
    assert_eq!(check_field::<Goldilocks>("goldilocks"), (0, 0, 8, 16));
}

#[test]
fn test_reference_bn254_fr() {
    assert_eq!(check_field::<Bn254Fr>("bn254_fr"), (0, 0, 6, 12));
}

/// The shapes `route_timings` reads, built from the public API alone.
mod shapes {
    use zeebra::{KnownOrder, Monomial, MultivariatePolynomial};

    pub type Poly<const N: usize, F> = MultivariatePolynomial<N, F>;

    /// A sum of terms in `x`, `y`, `z` and `w`.
    pub fn p<const N: usize, F: KnownOrder>(s: &str) -> Poly<N, F> {
        Poly::parse(
            s,
            std::array::from_fn(|i| ["x", "y", "z", "w", "u", "v"][i]),
        )
        .unwrap()
    }

    pub fn product<const N: usize, F: KnownOrder>(factors: &[Poly<N, F>]) -> Poly<N, F> {
        factors.iter().fold(Poly::one(), |product, f| &product * f)
    }

    /// `x^4 - 2*(2*h + 1)*x^2 + 1`, the minimal polynomial of `sqrt(h) + sqrt(h + 1)`.
    pub fn quartic<const N: usize, F: KnownOrder>(h: &str) -> Poly<N, F> {
        let middle = &(&p::<N, F>(h).scale(&F::new(4)) + &p("2")) * &p("x^2");
        &(&p::<N, F>("x^4") - &middle) + &p("1")
    }

    /// The polynomial whose roots in `x` are the sums `± sqrt(c_1) ± ... ± sqrt(c_k)` over the
    /// `radicands` `c_i`, which are free of `x`: of degree `2^k`, irreducible when no product of
    /// the radicands is a square, with every univariate image a product of factors of degree at
    /// most two.
    pub fn sum_of_square_roots<const N: usize, F: KnownOrder>(radicands: &[&str]) -> Poly<N, F> {
        let mut minimal = p::<N, F>("x");
        for radicand in radicands {
            // P(x + r) = E + r*O with r^2 = c, and P(x + r)*P(x - r) = E^2 - c*O^2.
            let c = p::<N, F>(radicand);
            let (mut even, mut odd) = (Poly::zero(), Poly::zero());
            let mut power = Poly::<N, F>::one();
            for j in 0..=minimal.degree_in(0) {
                let part = &hasse_derivative(&minimal, j) * &power;
                if j % 2 == 0 {
                    even = &even + &part;
                } else {
                    odd = &odd + &part;
                    power = &power * &c;
                }
            }
            minimal = &(&even * &even) - &(&c * &(&odd * &odd));
        }
        minimal
    }

    /// The coefficient of `t^j` in `f(x + t)`.
    fn hasse_derivative<const N: usize, F: KnownOrder>(f: &Poly<N, F>, j: u32) -> Poly<N, F> {
        let terms: Vec<(Monomial<N>, F)> = f
            .terms()
            .iter()
            .filter(|(monomial, _)| monomial.exponents()[0] >= j)
            .map(|(monomial, coefficient)| {
                let mut exponents = [0u32; N];
                exponents.copy_from_slice(monomial.exponents());
                let e = u64::from(exponents[0]);
                let binomial = (0..u64::from(j)).fold(1u64, |b, i| b * (e - i) / (i + 1));
                exponents[0] -= j;
                (Monomial::new(&exponents), *coefficient * F::new(binomial))
            })
            .collect();
        Poly::new(&terms)
    }
}

/// One row of the table of `docs/research/2371-bivariate-image-route.md`: the median of three
/// reads of each route and of the squarefree decomposition the reference begins with, or a
/// single read of whichever takes more than two seconds.
fn time_routes<const N: usize, F: KnownOrder>(
    shape: &str,
    field: &str,
    f: &MultivariatePolynomial<N, F>,
) {
    use std::time::Instant;

    /// The median of up to three reads in milliseconds, and how many were taken.
    fn read(mut once: impl FnMut() -> f64) -> (f64, usize) {
        let mut reads = vec![once()];
        if reads[0] < 2e3 {
            reads.extend([once(), once()]);
            reads.sort_by(f64::total_cmp);
        }
        (reads[reads.len() / 2], reads.len())
    }

    let mut rng = StdRng::seed_from_u64(0x2371);
    let (squarefree, _) = read(|| {
        let start = Instant::now();
        std::hint::black_box(f.squarefree_decomposition().unwrap());
        start.elapsed().as_secs_f64() * 1e3
    });
    let mut factors = Vec::new();
    let [(reference, reference_reads), (grouped, grouped_reads)] = [
        FactorizeRoute::UnivariateImage,
        FactorizeRoute::BivariateImage,
    ]
    .map(|route| {
        let budget = FactorizeBudget::default().with_route(route);
        read(|| {
            let start = Instant::now();
            let factorization = f.factorize_with_budget(&budget, &mut rng).unwrap();
            let elapsed = start.elapsed().as_secs_f64() * 1e3;
            let mut found = factorization.into_factors();
            found.sort_by_key(|(factor, _)| format!("{factor}"));
            factors.push(found);
            elapsed
        })
    });
    assert!(factors.iter().all(|found| found == &factors[0]), "{shape}");
    println!(
        "| {shape} | {field} | {N} | {} | {} | {} | {squarefree:.2} | {reference:.2} ({reference_reads}) | \
         {grouped:.2} ({grouped_reads}) | {:.3} |",
        f.terms().len(),
        f.degree(),
        factors[0].len(),
        grouped / reference
    );
}

fn time_field<F: KnownOrder>(field: &str) {
    use shapes::{p, product, quartic, sum_of_square_roots};

    time_routes::<2, F>("quartic-2", field, &quartic("y"));
    time_routes::<3, F>(
        "quartic-pair-3",
        field,
        &product(&[quartic("y + z"), quartic("y + z^2 + 3")]),
    );
    time_routes::<4, F>(
        "quartic-pair-4",
        field,
        &product(&[
            quartic("y + z*w"),
            quartic("z + y*w + 2"),
            p("x^2 + y*z + w"),
        ]),
    );
    time_routes::<3, F>(
        "roots-8-3",
        field,
        &sum_of_square_roots(&["y", "y + 1", "y + z"]),
    );
    time_routes::<4, F>(
        "roots-8-4",
        field,
        &sum_of_square_roots(&["y", "z + 1", "w + y*z"]),
    );
    time_routes::<3, F>(
        "roots-16-3",
        field,
        &sum_of_square_roots(&["y", "y + 1", "z", "y + z + 2"]),
    );
    time_routes::<3, F>(
        "sparse-3",
        field,
        &product(&[
            p("x^5 + 2*y^3*z^2 + 3*z + 1"),
            p("x^4*y + z^5 + 2*y^2 + x + 5"),
            p("x^3 + y*z^4 + 5*y^3 + z + 2"),
        ]),
    );
    time_routes::<3, F>(
        "sparse-3-no-constant",
        field,
        &product(&[
            p("x^5 + 2*y^3*z^2 + 3*z"),
            p("x^4*y + z^5 + 2*y^2 + x"),
            p("x^3 + y*z^4 + 5*y^3 + z"),
        ]),
    );
    time_routes::<4, F>(
        "sparse-4",
        field,
        &product(&[
            p("x^3 + y*z*w + 2*w^2 + 1"),
            p("x^2*y + z^3 + w + 3"),
            p("x^3*w + y^2*z + 5"),
        ]),
    );
    time_routes::<4, F>(
        "sparse-4-no-constant",
        field,
        &product(&[
            p("x^3 + y*z*w + 2*w^2"),
            p("x^2*y + z^3 + w"),
            p("x^3*w + y^2*z + z"),
        ]),
    );
    time_routes::<3, F>(
        "repeated-3",
        field,
        &product(&[
            p("x^2*y + z^3 + 1"),
            p("x^2*y + z^3 + 1"),
            p("x*z + y^2 + 2"),
            p("x*z + y^2 + 2"),
            p("x*z + y^2 + 2"),
            p("x^3 + y + z"),
        ]),
    );
}

/// The development figures of `docs/research/2371-bivariate-image-route.md`:
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 route_timings
/// ```
#[test]
#[ignore = "a timing harness for the research note of #2371, not a check"]
fn route_timings() {
    println!(
        "| shape | field | variables | terms | degree | factors | squarefree ms | \
         univariate image ms (reads) | bivariate image ms (reads) | ratio |"
    );
    println!("|---|---|---|---|---|---|---|---|---|---|");
    time_field::<Zp32003>("GF(32003)");
    time_field::<Goldilocks>("Goldilocks");
    time_field::<Bn254Fr>("BN254 Fr");
}

/// One row of the table of `docs/research/2411-trial-division-filter.md`: each route with every
/// candidate of the subset search divided, and with the candidates filtered at a point first.
/// The median of three reads, or a single read of whichever takes more than two seconds.
fn time_filter<const N: usize, F: KnownOrder>(
    shape: &str,
    field: &str,
    f: &MultivariatePolynomial<N, F>,
) {
    use std::time::Instant;

    let mut factors = Vec::new();
    let mut cells = Vec::new();
    for route in [
        FactorizeRoute::UnivariateImage,
        FactorizeRoute::BivariateImage,
    ] {
        // Both arms of a read start from one seed, so they draw the same evaluation points and
        // search the same lifted factors; the points differ from read to read.
        let mut once = |filter: bool, seed: u64| {
            let budget = FactorizeBudget::default()
                .with_route(route)
                .with_trial_filter(filter);
            let mut rng = StdRng::seed_from_u64(seed);
            let start = Instant::now();
            let factorization = f.factorize_with_budget(&budget, &mut rng).unwrap();
            let elapsed = start.elapsed().as_secs_f64() * 1e3;
            let mut found = factorization.into_factors();
            found.sort_by_key(|(factor, _)| format!("{factor}"));
            factors.push(found);
            elapsed
        };
        let mut reads = vec![(once(false, 0x2411), once(true, 0x2411))];
        if reads[0].0 < 2e3 {
            reads.extend((1..3).map(|k| (once(false, 0x2411 + k), once(true, 0x2411 + k))));
        }
        let median = |mut column: Vec<f64>| {
            column.sort_by(f64::total_cmp);
            column[column.len() / 2]
        };
        cells.push((median(reads.iter().map(|r| r.0).collect()), reads.len()));
        cells.push((median(reads.iter().map(|r| r.1).collect()), reads.len()));
    }
    assert!(factors.iter().all(|found| found == &factors[0]), "{shape}");
    let cell = |(ms, reads): (f64, usize)| format!("{ms:.2} ({reads})");
    println!(
        "| {shape} | {field} | {N} | {} | {} | {} | {} | {:.3} | {} | {} | {:.3} |",
        f.terms().len(),
        factors[0].len(),
        cell(cells[0]),
        cell(cells[1]),
        cells[1].0 / cells[0].0,
        cell(cells[2]),
        cell(cells[3]),
        cells[3].0 / cells[2].0
    );
}

fn time_filter_field<F: KnownOrder>(field: &str) {
    use shapes::{p, product, quartic, sum_of_square_roots};

    time_filter::<2, F>("quartic-2", field, &quartic("y"));
    time_filter::<3, F>(
        "quartic-pair-3",
        field,
        &product(&[quartic("y + z"), quartic("y + z^2 + 3")]),
    );
    time_filter::<4, F>(
        "quartic-pair-4",
        field,
        &product(&[
            quartic("y + z*w"),
            quartic("z + y*w + 2"),
            p("x^2 + y*z + w"),
        ]),
    );
    time_filter::<2, F>(
        "roots-8-2",
        field,
        &sum_of_square_roots(&["y", "y + 1", "y + 2"]),
    );
    time_filter::<3, F>(
        "roots-8-3",
        field,
        &sum_of_square_roots(&["y", "y + 1", "y + z"]),
    );
    time_filter::<4, F>(
        "roots-8-4",
        field,
        &sum_of_square_roots(&["y", "z + 1", "w + y*z"]),
    );
    time_filter::<2, F>(
        "roots-16-2",
        field,
        &sum_of_square_roots(&["y", "y + 1", "y + 2", "y + 3"]),
    );
    time_filter::<3, F>(
        "roots-16-3",
        field,
        &sum_of_square_roots(&["y", "y + 1", "z", "y + z + 2"]),
    );
    time_filter::<4, F>(
        "sparse-4",
        field,
        &product(&[
            p("x^3 + y*z*w + 2*w^2 + 1"),
            p("x^2*y + z^3 + w + 3"),
            p("x^3*w + y^2*z + 5"),
        ]),
    );
}

/// The development figures of `docs/research/2411-trial-division-filter.md`:
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 trial_filter_timings
/// ```
#[test]
#[ignore = "a timing harness for the research note of #2411, not a check"]
fn trial_filter_timings() {
    println!(
        "| shape | field | variables | terms | factors | univariate image, every candidate \
         divided, ms (reads) | filtered, ms (reads) | ratio | bivariate image, every candidate \
         divided, ms (reads) | filtered, ms (reads) | ratio |"
    );
    println!("|---|---|---|---|---|---|---|---|---|---|---|");
    time_filter_field::<Zp32003>("GF(32003)");
    time_filter_field::<Goldilocks>("Goldilocks");
    time_filter_field::<Bn254Fr>("BN254 Fr");
}

/// A product of powers of `factors`.
fn powers<const N: usize, F: KnownOrder>(factors: &[(&str, u32)]) -> MultivariatePolynomial<N, F> {
    let mut product = MultivariatePolynomial::one();
    for (factor, multiplicity) in factors {
        let factor = shapes::p::<N, F>(factor);
        for _ in 0..*multiplicity {
            product = &product * &factor;
        }
    }
    product
}

fn time_powers<F: KnownOrder>(field: &str) {
    time_routes::<2, F>(
        "repeated-2",
        field,
        &powers(&[
            ("x^3 + y^2 + 1", 2),
            ("x*y + x + 2", 3),
            ("x^2 + y^3 + y", 1),
        ]),
    );
    time_routes::<3, F>(
        "repeated-3",
        field,
        &powers(&[
            ("x^2*y + z^3 + 1", 2),
            ("x*z + y^2 + 2", 3),
            ("x^3 + y + z", 1),
        ]),
    );
    time_routes::<3, F>(
        "repeated-3-high",
        field,
        &powers(&[("x^2 + y*z + 1", 5), ("x + y + z^2", 4)]),
    );
    time_routes::<3, F>(
        "repeated-3-sparse",
        field,
        &powers(&[
            ("x^5 + 2*y^3*z^2 + 3*z + 1", 2),
            ("x^3 + y*z^4 + 5*y^3 + z + 2", 2),
        ]),
    );
    time_routes::<4, F>(
        "repeated-4",
        field,
        &powers(&[("x^2 + y*z + w", 2), ("x*w + y^2 + z + 1", 3)]),
    );
    time_routes::<4, F>(
        "repeated-4-no-constant",
        field,
        &powers(&[("x^3 + y*z*w + 2*w^2", 2), ("x^2*y + z^3 + w", 2)]),
    );
}

/// The development figures of `docs/research/2412-multiplicities-from-one-lift.md`: polynomials
/// with a repeated factor in every variable, by the reference route and by the default.
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 power_timings
/// ```
#[test]
#[ignore = "a timing harness for the research note of #2412, not a check"]
fn power_timings() {
    println!(
        "| shape | field | variables | terms | degree | factors | squarefree ms | \
         univariate image ms (reads) | bivariate image ms (reads) | ratio |"
    );
    println!("|---|---|---|---|---|---|---|---|---|---|");
    time_powers::<Zp32003>("GF(32003)");
    time_powers::<Goldilocks>("Goldilocks");
    time_powers::<Bn254Fr>("BN254 Fr");
}

/// The development figures of #2437: the content in `x` of a product of eight polynomials monic
/// in `x`, which is one, and the factorization that begins with it.
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 content_timings
/// ```
#[test]
#[ignore = "a timing harness for #2437, not a check"]
fn content_timings() {
    let factors = [
        "x + y*z + w + 1",
        "x + y^2 + z*w + 2",
        "x + z^2 + y*w + 3",
        "x + w^2 + y*z + 4",
        "x + y + z^2*w + 5",
        "x + y*w + z + 6",
        "x + z*w + y^2 + 7",
        "x + w + y*z^2 + 8",
    ];
    let f: MultivariatePolynomial<4, Zp32003> = shapes::product(&factors.map(shapes::p));
    for index in 0..4 {
        let start = std::time::Instant::now();
        let content = f.content(index);
        println!(
            "content({index}): {:.3} ms",
            start.elapsed().as_secs_f64() * 1e3
        );
        assert!(content.is_constant());
    }
    let mut rng = StdRng::seed_from_u64(0x2437);
    let start = std::time::Instant::now();
    let found = f.factorize(&mut rng).unwrap();
    println!("factorize: {:.3} ms", start.elapsed().as_secs_f64() * 1e3);
    assert_eq!(found.factors().len(), 8);
}

/// One row of the table of `docs/research/2409-sparse-evaluation-points.md`: the default route
/// with every coordinate of a sampled point random, and with sparse points first. The median of
/// three reads.
fn time_lift<const N: usize, F: KnownOrder>(shape: &str, field: &str, factors: &[&str]) {
    let f: MultivariatePolynomial<N, F> =
        shapes::product(&factors.iter().map(|g| shapes::p(g)).collect::<Vec<_>>());
    let mut rng = StdRng::seed_from_u64(0x2409);
    let [dense, sparse] = [false, true].map(|sparse_points| {
        let budget = FactorizeBudget::default().with_sparse_points(sparse_points);
        let mut reads: Vec<f64> = (0..3)
            .map(|_| {
                let start = std::time::Instant::now();
                let found = f.factorize_with_budget(&budget, &mut rng).unwrap();
                let elapsed = start.elapsed().as_secs_f64() * 1e3;
                assert_eq!(found.factors().len(), factors.len(), "{shape}");
                elapsed
            })
            .collect();
        reads.sort_by(f64::total_cmp);
        reads[1]
    });
    println!(
        "| {shape} | {field} | {N} | {} | {} | {} | {dense:.2} | {sparse:.2} | {:.3} |",
        f.terms().len(),
        f.degree(),
        factors.len(),
        sparse / dense
    );
}

fn time_lift_field<F: KnownOrder>(field: &str) {
    time_lift::<4, F>(
        "constant-4",
        field,
        &[
            "x^3 + y*z*w + 2*w^2 + 1",
            "x^2*y + z^3 + w + 3",
            "x^3*w + y^2*z + 5",
        ],
    );
    time_lift::<4, F>(
        "no-constant-4",
        field,
        &[
            "x^3 + y*z*w + 2*w^2",
            "x^2*y + z^3 + w",
            "x^3*w + y^2*z + z",
        ],
    );
    time_lift::<5, F>(
        "constant-5",
        field,
        &[
            "x^3 + y*z*w + 2*u^2 + 1",
            "x^2*y + z^3 + w*u + 3",
            "x^3*w + y^2*z + u + 5",
        ],
    );
    time_lift::<5, F>(
        "no-constant-5",
        field,
        &[
            "x^3 + y*z*w + 2*u^2",
            "x^2*y + z^3 + w*u",
            "x^3*w + y^2*z + u",
        ],
    );
    time_lift::<6, F>(
        "constant-6",
        field,
        &[
            "x^3 + y*z*w + 2*u^2*v + 1",
            "x^2*y + z^3 + w*u + v + 3",
            "x^3*w + y^2*z + u*v + 5",
        ],
    );
    time_lift::<6, F>(
        "no-constant-6",
        field,
        &[
            "x^3 + y*z*w + 2*u^2*v",
            "x^2*y + z^3 + w*u + v",
            "x^3*w + y^2*z + u*v",
        ],
    );
    time_lift::<6, F>(
        "no-constant-6-high",
        field,
        &[
            "x^4 + y^2*z*w + 2*u^3*v",
            "x^3*y + z^4 + w*u + v^2",
            "x^3*w + y^3*z + u*v^3",
        ],
    );
    time_lift::<6, F>(
        "shifted-6",
        field,
        &[
            "x^3 + 3*x^2 + 3*x + 1 + y*z*w + 2*u^2*v",
            "x^2*y + 2*x^2 + z^3 + w*u + v",
            "x^3*w + y^2*z + u*v + x",
        ],
    );
}

/// The development figures of `docs/research/2409-sparse-evaluation-points.md`:
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 lift_timings
/// ```
#[test]
#[ignore = "a timing harness for the research note of #2409, not a check"]
fn lift_timings() {
    println!(
        "| shape | field | variables | terms | degree | factors | every coordinate random, ms | \
         sparse points first, ms | ratio |"
    );
    println!("|---|---|---|---|---|---|---|---|---|");
    time_lift_field::<Zp32003>("GF(32003)");
    time_lift_field::<Goldilocks>("Goldilocks");
    time_lift_field::<Bn254Fr>("BN254 Fr");
}

/// A product of `factors`, in `x`, `a`, `b`, `c`, `d`, `e`, `g` and `h`.
fn wide_product<const N: usize, F: KnownOrder>(factors: &[&str]) -> MultivariatePolynomial<N, F> {
    let names = ["x", "a", "b", "c", "d", "e", "g", "h"];
    factors
        .iter()
        .fold(MultivariatePolynomial::one(), |product, factor| {
            let factor =
                MultivariatePolynomial::parse(factor, std::array::from_fn(|i| names[i])).unwrap();
            &product * &factor
        })
}

/// One row of the table of `docs/research/2409-sparse-lifting.md`: the default route with the
/// dense lift alone and with sparse lifting. The median of three reads.
fn time_sparse_lift<const N: usize, F: KnownOrder>(
    shape: &str,
    field: &str,
    f: &MultivariatePolynomial<N, F>,
    count: usize,
) {
    let mut rng = StdRng::seed_from_u64(0x2409);
    let [dense, sparse] = [false, true].map(|sparse_lifting| {
        let budget = FactorizeBudget::default().with_sparse_lifting(sparse_lifting);
        let mut reads: Vec<f64> = (0..3)
            .map(|_| {
                let start = std::time::Instant::now();
                let found = f.factorize_with_budget(&budget, &mut rng).unwrap();
                let elapsed = start.elapsed().as_secs_f64() * 1e3;
                assert_eq!(found.factors().len(), count, "{shape}");
                elapsed
            })
            .collect();
        reads.sort_by(f64::total_cmp);
        reads[1]
    });
    println!(
        "| {shape} | {field} | {N} | {} | {} | {dense:.2} | {sparse:.2} | {:.3} |",
        f.terms().len(),
        f.degree(),
        sparse / dense
    );
}

/// Sparse products of three factors in six to eight variables, drawn at random for #2409, on
/// which the sparsest good point the dense lift finds has three to five nonzero coordinates.
const WIDE_SHAPES: [(&str, usize, [&str; 3]); 6] = [
    (
        "random-6a",
        6,
        [
            "x^3 + 22*x^2*b^2*e + 15*x*c^2*a^2 + 38*x^2*b + 84*c*a^2*b + 71*e*c^2*d^2",
            "x^3*e + 60*x^2*a^2*c^2 + 71*x*c^2*d*b^2 + 38*x^2*c*a^2*b + 21*b^2*e^2*d + 16*d^2*a*c",
            "x^3 + 74*x^2*b*c + 52*x*b*a*d + 41*x^2*b^2*e^2*d^2 + 44*b*d*c + 37*e^2*d^2*a",
        ],
    ),
    (
        "random-6b",
        6,
        [
            "x^3 + 19*x^2*a^2 + 16*x*a*b*c + 76*x*e*c*b + 58*a^2*b^2*d^2 + 48*e^2*a*c^2",
            "x^3*c + 39*x^2*e^2*c*a^2 + 10*x^2*d^2*a^2*c + 20*x^2*e^2*d^2 + 78*e^2*d^2*b + 57*a*b^2*c^2",
            "x^3 + 31*x*b*a*c^2 + 87*x*c^2*d^2 + 52*x^2*e^2*b*a^2 + 28*e^2*c^2*a + 88*a*d*c^2",
        ],
    ),
    (
        "random-7a",
        7,
        [
            "x^3 + 66*x^2*c^2 + 88*x^2*d*g + 34*x*e^2 + 99*x*b*e*a^2 + 58*b*c*a^2*d + 65*c*a^2*b*d",
            "x^3*g + 85*x*e + x^2*d^2 + 25*x^2*c + 80*x*d*a*b^2 + 14*b*a*d*e + 34*a^2*b^2*d^2*c^2",
            "x^3 + 95*x^2*g*b*c*e + 61*x*c^2*a*d^2 + 62*x^2*c^2*g*a^2*b^2 + 82*x*g*e + 65*a*g^2*d^2*e^2 + 80*d^2*a*e*b^2",
        ],
    ),
    (
        "random-7b",
        7,
        [
            "x^3 + 16*x^2*g*e^2*d^2 + 90*x^2*a^2*b^2 + 80*x*e^2*g^2*d*a^2 + 96*a*b*g*c + 93*b^2*e^2*d^2*c^2",
            "x^3*e + 78*x^2*a*e^2*d^2*b^2 + 64*x^2*a^2*e*d^2*b + 30*x*a^2*b + 15*b*g*c*d + 63*c*g^2*e^2*a",
            "x^3 + 29*x^2*c^2 + 96*x^2*d^2 + 94*x^2*c^2*a^2 + 87*a*e*d^2*b^2 + 69*g*c^2*b*a^2",
        ],
    ),
    (
        "random-8a",
        8,
        [
            "x^3 + 52*x^2*b*h + 88*x*e*g^2 + 95*x*h^2 + 83*d*b*h^2*c + 27*c^2*b*d*h",
            "x^3*c + 71*x^2*b^2*e^2*g^2*d^2 + 58*x*d^2*h*c*e + 70*x^2*d^2*e*a^2*h + 41*c*a^2*g^2*d^2 + 66*b^2*g*d*a^2",
            "x^3 + 80*x^2*h + 2*x*a*e + 48*x^2*g + 9*d*b^2*g^2*e^2 + 72*c^2*e^2*g^2*a",
        ],
    ),
    (
        "random-8b",
        8,
        [
            "x^4 + 83*x*g*e*h + 48*x^2*b*d^2*e^2*a + 25*x*h*b^2 + 90*e^2*b*a^2*d^2 + 51*b^2*e*a*h",
            "x^4*d + 65*x^3*e*h*b + 38*x*d*g^2*b^2*e^2 + 15*x^3*d*c^2*e*a + 12*c*e*a^2*h + 79*c*a^2*h*d^2",
            "x^4 + 64*x^3*c^2 + 53*x*e + 11*x^2*b*d^2*a^2 + 50*g^2*d^2*e^2*h^2 + 97*b*h*d*e",
        ],
    ),
];

fn time_sparse_lift_field<F: KnownOrder>(field: &str) {
    for (shape, factors) in LIFT_SHAPES_4 {
        time_sparse_lift::<4, F>(shape, field, &lift_product(&factors), 3);
    }
    for (shape, factors) in LIFT_SHAPES_5 {
        time_sparse_lift::<5, F>(shape, field, &lift_product(&factors), 3);
    }
    for (shape, factors) in LIFT_SHAPES_6 {
        time_sparse_lift::<6, F>(shape, field, &lift_product(&factors), 3);
    }
    for (shape, variables, factors) in WIDE_SHAPES {
        match variables {
            6 => time_sparse_lift::<6, F>(shape, field, &wide_product(&factors), 3),
            7 => time_sparse_lift::<7, F>(shape, field, &wide_product(&factors), 3),
            _ => time_sparse_lift::<8, F>(shape, field, &wide_product(&factors), 3),
        }
    }
}

fn lift_product<const N: usize, F: KnownOrder>(factors: &[&str]) -> MultivariatePolynomial<N, F> {
    shapes::product(&factors.iter().map(|g| shapes::p(g)).collect::<Vec<_>>())
}

/// The shapes of `lift_timings`, by number of variables.
const LIFT_SHAPES_4: [(&str, [&str; 3]); 2] = [
    (
        "constant-4",
        [
            "x^3 + y*z*w + 2*w^2 + 1",
            "x^2*y + z^3 + w + 3",
            "x^3*w + y^2*z + 5",
        ],
    ),
    (
        "no-constant-4",
        [
            "x^3 + y*z*w + 2*w^2",
            "x^2*y + z^3 + w",
            "x^3*w + y^2*z + z",
        ],
    ),
];
const LIFT_SHAPES_5: [(&str, [&str; 3]); 2] = [
    (
        "constant-5",
        [
            "x^3 + y*z*w + 2*u^2 + 1",
            "x^2*y + z^3 + w*u + 3",
            "x^3*w + y^2*z + u + 5",
        ],
    ),
    (
        "no-constant-5",
        [
            "x^3 + y*z*w + 2*u^2",
            "x^2*y + z^3 + w*u",
            "x^3*w + y^2*z + u",
        ],
    ),
];
const LIFT_SHAPES_6: [(&str, [&str; 3]); 4] = [
    (
        "constant-6",
        [
            "x^3 + y*z*w + 2*u^2*v + 1",
            "x^2*y + z^3 + w*u + v + 3",
            "x^3*w + y^2*z + u*v + 5",
        ],
    ),
    (
        "no-constant-6",
        [
            "x^3 + y*z*w + 2*u^2*v",
            "x^2*y + z^3 + w*u + v",
            "x^3*w + y^2*z + u*v",
        ],
    ),
    (
        "no-constant-6-high",
        [
            "x^4 + y^2*z*w + 2*u^3*v",
            "x^3*y + z^4 + w*u + v^2",
            "x^3*w + y^3*z + u*v^3",
        ],
    ),
    (
        "shifted-6",
        [
            "x^3 + 3*x^2 + 3*x + 1 + y*z*w + 2*u^2*v",
            "x^2*y + 2*x^2 + z^3 + w*u + v",
            "x^3*w + y^2*z + u*v + x",
        ],
    ),
];

/// The development figures of `docs/research/2409-sparse-lifting.md`:
///
/// ```text
/// cargo test --release --test multivariate_factorize_small_fields -- --ignored --nocapture \
///     --test-threads 1 sparse_lift_timings
/// ```
#[test]
#[ignore = "a timing harness for the research note of #2409, not a check"]
fn sparse_lift_timings() {
    println!(
        "| shape | field | variables | terms | degree | dense lift, ms | sparse lifting, ms | ratio |"
    );
    println!("|---|---|---|---|---|---|---|---|");
    time_sparse_lift_field::<Zp32003>("GF(32003)");
    time_sparse_lift_field::<Goldilocks>("Goldilocks");
    time_sparse_lift_field::<Bn254Fr>("BN254 Fr");
}

/// `count` polynomials of degree `degree` in `x`, each `x^degree` plus four terms of total degree
/// up to `other` in the other variables and a constant.
fn many_factors<const N: usize, F: KnownOrder>(
    count: usize,
    degree: u32,
    other: u32,
) -> Vec<MultivariatePolynomial<N, F>> {
    let names = ["y", "z", "w", "u", "v"];
    (0..count)
        .map(|i| {
            let mut text = format!("x^{degree} + {}", i + 1);
            for term in 0..4usize {
                let first = names[(i + term) % (N - 1)];
                let second = names[(i + 2 * term + 1) % (N - 1)];
                let a = 1 + (i + term) as u32 % other;
                let b = other - a;
                let power = (term as u32) % degree;
                text += &format!(" + {}*x^{power}*{first}^{a}*{second}^{b}", 2 + term + i);
            }
            shapes::p(&text)
        })
        .collect()
}

fn time_many<const N: usize, F: KnownOrder>(field: &str, count: usize, degree: u32, other: u32) {
    let factors = many_factors::<N, F>(count, degree, other);
    let f = shapes::product(&factors);
    let mut times = Vec::new();
    let mut found = 0;
    for _ in 0..3 {
        let mut rng = StdRng::seed_from_u64(0x2410);
        let start = std::time::Instant::now();
        found = f.factorize(&mut rng).unwrap().factors().len();
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    println!(
        "| {count} of degree {degree} in x, {other} in the rest | {field} | {N} | {} | {} | {found} | {:.2} |",
        f.terms().len(),
        f.degree(),
        times[1],
    );
}

fn time_many_field<F: KnownOrder>(field: &str) {
    for count in [8, 12, 24] {
        time_many::<2, F>(field, count, 2, 3);
    }
    for count in [8, 12] {
        time_many::<3, F>(field, count, 2, 3);
    }
    time_many::<3, F>(field, 16, 1, 2);
    time_many::<3, F>(field, 6, 3, 5);
    time_many::<4, F>(field, 6, 2, 3);
    time_many::<4, F>(field, 8, 2, 4);
}

/// Products of many factors, where the linear lift was expected to be the cost and is not
/// (`docs/research/2410-lift-cost.md`).
#[test]
#[ignore = "a timing harness for the research note of #2410, not a check"]
fn lift_cost() {
    println!("| factors | field | variables | terms | degree | factors found | ms |");
    println!("|---|---|---|---|---|---|---|");
    time_many_field::<Zp32003>("GF(32003)");
    time_many_field::<Goldilocks>("Goldilocks");
    time_many_field::<Bn254Fr>("BN254 Fr");
}

/// The radicands of [`shapes::sum_of_square_roots`] for the rows of
/// `docs/research/2411-linear-recombination.md`, by the number of roots.
fn radicands(roots: usize) -> &'static [&'static str] {
    match roots {
        // Squares at the origin, with the signed sums of their roots 1, 2, 4, 8, 16 distinct:
        // the image there in x is squarefree and splits into linear factors.
        4 => &["y + 1", "y + z + 4"],
        8 => &["y + 1", "y + z + 4", "z + 16"],
        16 => &["y + 1", "y + z + 4", "z + 16", "y + 2*z + 64"],
        32 => &[
            "y + 1",
            "y + z + 4",
            "z + 16",
            "y + 2*z + 64",
            "2*y + z + 256",
        ],
        _ => panic!("no shape of {roots} roots"),
    }
}

/// Four radicands in `y` alone, squares at the origin as those of [`radicands`] are.
const BIVARIATE_RADICANDS: &[&str] = &["y + 1", "2*y + 4", "3*y + 16", "5*y + 64"];

/// A polynomial of degree 16 that is irreducible with every image splitting into factors of
/// degree at most two. The subset search on its bivariate image has thousands of candidates to
/// find that none divides; the linear recombination takes none of the budget (#2411).
#[test]
fn test_linear_recombination_answers_inside_a_budget_the_subset_search_exceeds() {
    assert!(FactorizeBudget::default().linear_recombination());
    let f: MultivariatePolynomial<3, Zp32003> = shapes::sum_of_square_roots(radicands(16));
    let budget = FactorizeBudget::default().with_recombinations(100);
    let mut rng = StdRng::seed_from_u64(0x2411);
    let found = f.factorize_with_budget(&budget, &mut rng).unwrap();
    assert_eq!(found.factors().len(), 1);
    assert_eq!(found.expand(), f);
    assert!(matches!(
        f.factorize_with_budget(&budget.with_linear_recombination(false), &mut rng),
        Err(MultivariateFactorizeError::RecombinationBudgetExceeded { budget: 100, .. })
    ));

    // The same of a polynomial in two variables, which is its own bivariate image.
    let h: MultivariatePolynomial<2, Zp32003> = shapes::sum_of_square_roots(BIVARIATE_RADICANDS);
    let found = h.factorize_with_budget(&budget, &mut rng).unwrap();
    assert_eq!(found.factors().len(), 1);
    assert_eq!(found.expand(), h);
    assert!(matches!(
        h.factorize_with_budget(&budget.with_linear_recombination(false), &mut rng),
        Err(MultivariateFactorizeError::RecombinationBudgetExceeded { budget: 100, .. })
    ));

    // Times a second one: two factors of degree 8, sixteen lifted factors.
    let g = &shapes::sum_of_square_roots::<3, Zp32003>(radicands(8))
        * &shapes::sum_of_square_roots(&["z + 9", "y + 3*z + 36", "y + 144"]);
    let found = g.factorize_with_budget(&budget, &mut rng).unwrap();
    assert_eq!(found.factors().len(), 2);
    assert_eq!(found.expand(), g);
    // The subset search finds the same two, in whatever order.
    let reference = FactorizeBudget::default().with_linear_recombination(false);
    let sorted = |factorization: &zeebra::MultivariateFactorization<3, Zp32003>| {
        let mut factors: Vec<String> = factorization
            .factors()
            .iter()
            .map(|(factor, multiplicity)| format!("{multiplicity} {factor}"))
            .collect();
        factors.sort();
        factors
    };
    assert_eq!(
        sorted(&g.factorize_with_budget(&reference, &mut rng).unwrap()),
        sorted(&found)
    );
}

/// One row of the table of `docs/research/2411-linear-recombination.md`: the subset search on
/// the bivariate image, and the linear recombination after a short search. The median of three
/// reads, or the refusal.
fn time_recombination<F: KnownOrder>(
    shape: &str,
    field: &str,
    f: &MultivariatePolynomial<3, F>,
    factors: usize,
) {
    let [subsets, linear] = [false, true].map(|linear| {
        let budget = FactorizeBudget::default().with_linear_recombination(linear);
        let mut reads = Vec::new();
        for _ in 0..3 {
            let mut rng = StdRng::seed_from_u64(0x2411);
            let start = std::time::Instant::now();
            match f.factorize_with_budget(&budget, &mut rng) {
                Ok(found) => assert_eq!(found.factors().len(), factors, "{shape}"),
                Err(MultivariateFactorizeError::RecombinationBudgetExceeded { .. }) => {
                    return format!("refused after {:.0}", start.elapsed().as_secs_f64() * 1e3);
                }
                Err(error) => panic!("{error:?}"),
            }
            reads.push(start.elapsed().as_secs_f64() * 1e3);
        }
        reads.sort_by(f64::total_cmp);
        format!("{:.2}", reads[1])
    });
    println!(
        "| {shape} | {field} | {} | {} | {factors} | {subsets} | {linear} |",
        f.terms().len(),
        f.degree(),
    );
}

fn time_recombination_field<F: KnownOrder>(field: &str) {
    for roots in [4, 8, 16, 32] {
        time_recombination::<F>(
            &format!("roots-{roots}"),
            field,
            &shapes::sum_of_square_roots(radicands(roots)),
            1,
        );
    }
    time_recombination::<F>(
        "roots-16, two variables",
        field,
        &shapes::sum_of_square_roots(BIVARIATE_RADICANDS),
        1,
    );
    time_recombination::<F>(
        "roots-32, two variables",
        field,
        &shapes::sum_of_square_roots(&["y + 1", "2*y + 4", "3*y + 16", "5*y + 64", "7*y + 256"]),
        1,
    );
    time_recombination::<F>(
        "roots-8 x roots-8",
        field,
        &(&shapes::sum_of_square_roots::<3, F>(radicands(8))
            * &shapes::sum_of_square_roots(&["z + 9", "y + 3*z + 36", "y + 144"])),
        2,
    );
    time_recombination::<F>(
        "roots-16 x roots-8",
        field,
        &(&shapes::sum_of_square_roots::<3, F>(radicands(16))
            * &shapes::sum_of_square_roots(&["z + 9", "y + 3*z + 36", "y + 144"])),
        2,
    );
}

/// Irreducible polynomials whose every image splits, where the subset search is exponential
/// (`docs/research/2411-linear-recombination.md`).
#[test]
#[ignore = "a timing harness for the research note of #2411, not a check"]
fn recombination_timings() {
    println!("| shape | field | terms | degree | factors | subset search, ms | linear recombination, ms |");
    println!("|---|---|---|---|---|---|---|");
    time_recombination_field::<Zp32003>("GF(32003)");
    time_recombination_field::<Goldilocks>("Goldilocks");
    time_recombination_field::<Bn254Fr>("BN254 Fr");
}

/// The median of three reads of `run`, in milliseconds.
fn median_ms<T>(mut run: impl FnMut() -> T) -> (f64, T) {
    let mut reads = Vec::new();
    let mut last = None;
    for _ in 0..3 {
        let start = std::time::Instant::now();
        last = Some(run());
        reads.push(start.elapsed().as_secs_f64() * 1e3);
    }
    reads.sort_by(f64::total_cmp);
    (reads[1], last.expect("three reads"))
}

/// One row of the tables of `docs/research/2450-heap-exact-division.md`: a product of `count`
/// polynomials divided by the product of the first `divisor` of them by each route, the same
/// with one added to the dividend so that nothing divides, and the GCD of the products of the
/// first and of the last `count - 1` of them.
fn time_division<const N: usize, F: KnownOrder>(
    field: &str,
    count: usize,
    degree: u32,
    other: u32,
    divisor: usize,
) {
    use zeebra::DivisionRoute;

    let factors = many_factors::<N, F>(count, degree, other);
    let f = shapes::product(&factors);
    let d = shapes::product(&factors[..divisor]);
    let [merge, heap] = [DivisionRoute::Merge, DivisionRoute::Heap].map(|route| {
        let (ms, quotient) = median_ms(|| f.exact_div_with(&d, route).expect("it divides"));
        assert_eq!(&quotient * &d, f);
        ms
    });
    let off = &f + &shapes::p("1");
    let [merge_off, heap_off] = [DivisionRoute::Merge, DivisionRoute::Heap].map(|route| {
        let (ms, quotient) = median_ms(|| off.exact_div_with(&d, route));
        assert!(quotient.is_none());
        ms
    });
    let a = shapes::product(&factors[..count - 1]);
    let b = shapes::product(&factors[1..]);
    let (gcd, common) = median_ms(|| a.gcd(&b));
    assert_eq!(
        common.terms().len(),
        shapes::product(&factors[1..count - 1]).terms().len()
    );
    println!(
        "| {count} of degree {degree} in x, {other} in the rest, by {divisor} | {field} | {N} | {} | {} | {merge:.2} | {heap:.2} | {:.3} | {merge_off:.2} | {heap_off:.2} | {gcd:.2} |",
        f.terms().len(),
        d.terms().len(),
        heap / merge,
    );
}

fn time_division_field<F: KnownOrder>(field: &str) {
    time_division::<2, F>(field, 12, 2, 3, 1);
    time_division::<2, F>(field, 12, 2, 3, 6);
    time_division::<3, F>(field, 8, 2, 3, 1);
    time_division::<3, F>(field, 8, 2, 3, 4);
    time_division::<3, F>(field, 12, 2, 3, 6);
    time_division::<4, F>(field, 6, 2, 3, 1);
    time_division::<4, F>(field, 6, 2, 3, 3);
    time_division::<4, F>(field, 8, 2, 4, 1);
    time_division::<4, F>(field, 8, 2, 4, 4);
}

/// Exact division by the two routes, and a GCD, on the products of `lift_cost`
/// (`docs/research/2450-heap-exact-division.md`).
#[test]
#[ignore = "a timing harness for the research note of #2450, not a check"]
fn division_timings() {
    println!("| shape | field | variables | terms | divisor terms | merge, ms | heap, ms | ratio | not dividing: merge | heap | gcd, ms |");
    println!("|---|---|---|---|---|---|---|---|---|---|---|");
    time_division_field::<Zp32003>("GF(32003)");
    time_division_field::<Goldilocks>("Goldilocks");
    time_division_field::<Bn254Fr>("BN254 Fr");
}

type Zp11 = PrimeFieldElement32<11>;
type Zp13 = PrimeFieldElement32<13>;
type Zp17 = PrimeFieldElement32<17>;
type Zp31 = PrimeFieldElement32<31>;
type Zp101 = PrimeFieldElement32<101>;

/// The smallest recombination budget `f` is factored with, by bisection up to the default one,
/// or `None` if it is refused there too.
fn smallest_budget<const N: usize, F: KnownOrder>(
    f: &MultivariatePolynomial<N, F>,
    linear: bool,
) -> Option<u64> {
    let answers = |recombinations: u64| {
        let budget = FactorizeBudget::default()
            .with_recombinations(recombinations)
            .with_linear_recombination(linear);
        let mut rng = StdRng::seed_from_u64(0x2454);
        match f.factorize_with_budget(&budget, &mut rng) {
            Ok(_) => true,
            Err(MultivariateFactorizeError::RecombinationBudgetExceeded { .. }) => false,
            Err(error) => panic!("{error:?}"),
        }
    };
    let (mut refused, mut answered) = (0, FactorizeBudget::DEFAULT_RECOMBINATIONS);
    if answers(0) {
        return Some(0);
    }
    if !answers(answered) {
        return None;
    }
    while answered - refused > 1 {
        let middle = refused + (answered - refused) / 2;
        if answers(middle) {
            answered = middle;
        } else {
            refused = middle;
        }
    }
    Some(answered)
}

/// One row of the table of `docs/research/2454-small-characteristic.md`: the smallest
/// recombination budget that factors `f`, by the subset search alone and by the default. The
/// linear recombination takes none of the budget, so where it settles the bivariate stage the
/// second is what the search over the groups needs and no more.
fn probe<const N: usize, F: KnownOrder>(
    field: &str,
    shape: &str,
    f: &MultivariatePolynomial<N, F>,
) {
    let show = |budget: Option<u64>| budget.map_or("refused".to_string(), |b| b.to_string());
    let mut rng = StdRng::seed_from_u64(0x2454);
    let factors = f
        .factorize(&mut rng)
        .map(|found| found.factors().len().to_string())
        .unwrap_or_else(|_| "refused".to_string());
    println!(
        "| {shape} | {field} | {N} | {} | {} | {factors} | {} | {} |",
        f.terms().len(),
        f.degree(),
        show(smallest_budget(f, false)),
        show(smallest_budget(f, true)),
    );
}

fn probe_field<F: KnownOrder>(field: &str) {
    let two = &["y + 1", "y + z + 4"];
    let three = &["y + 1", "y + z + 4", "z + 16"];
    let four = &["y + 1", "y + z + 4", "z + 16", "y + 2*z + 64"];
    probe::<3, F>(field, "roots-4", &shapes::sum_of_square_roots(two));
    probe::<3, F>(field, "roots-8", &shapes::sum_of_square_roots(three));
    probe::<3, F>(field, "roots-16", &shapes::sum_of_square_roots(four));
    probe::<2, F>(
        field,
        "roots-4, two variables",
        &shapes::sum_of_square_roots(&["y + 1", "2*y + 4"]),
    );
    probe::<2, F>(
        field,
        "roots-8, two variables",
        &shapes::sum_of_square_roots(&["y + 1", "2*y + 4", "3*y + 16"]),
    );
    probe::<2, F>(
        field,
        "roots-16, two variables",
        &shapes::sum_of_square_roots(BIVARIATE_RADICANDS),
    );
    probe::<2, F>(
        field,
        "roots-32, two variables",
        &shapes::sum_of_square_roots(&["y + 1", "2*y + 4", "3*y + 16", "5*y + 64", "7*y + 256"]),
    );
    probe::<3, F>(
        field,
        "roots-4 x roots-4",
        &(&shapes::sum_of_square_roots::<3, F>(two)
            * &shapes::sum_of_square_roots(&["z + 9", "y + 3*z + 36"])),
    );
    probe::<3, F>(
        field,
        "roots-8 x roots-4",
        &(&shapes::sum_of_square_roots::<3, F>(three)
            * &shapes::sum_of_square_roots(&["z + 9", "y + 3*z + 36"])),
    );
}

/// Whether the linear recombination settles the grouping in a small characteristic
/// (`docs/research/2454-small-characteristic.md`).
#[test]
#[ignore = "a probe for the research note of #2454, not a check"]
fn small_characteristic_recombination() {
    println!("| shape | field | variables | terms | degree | factors | smallest budget, subset search | with the linear recombination |");
    println!("|---|---|---|---|---|---|---|---|");
    probe_field::<Zp3>("GF(3)");
    probe_field::<Zp5>("GF(5)");
    probe_field::<Zp7>("GF(7)");
    probe_field::<Zp11>("GF(11)");
    probe_field::<Zp13>("GF(13)");
    probe_field::<Zp17>("GF(17)");
    probe_field::<Zp31>("GF(31)");
    probe_field::<Zp101>("GF(101)");
    probe_field::<Zp32003>("GF(32003)");
    // Last, and from the largest field down: over GF(5) and GF(3) this shape did not get past
    // the squarefree decomposition's GCD until #2501.
    let deep = radicands(32);
    probe::<3, Zp32003>("GF(32003)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp101>("GF(101)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp31>("GF(31)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp17>("GF(17)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp13>("GF(13)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp11>("GF(11)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp7>("GF(7)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp5>("GF(5)", "roots-32", &shapes::sum_of_square_roots(deep));
    probe::<3, Zp3>("GF(3)", "roots-32", &shapes::sum_of_square_roots(deep));
}

/// The degree-32 shape in three variables over GF(5) and GF(3), where no image over the field
/// is squarefree. The squarefree decomposition's GCD did not return on it; the separability is
/// now certified at a point of an extension, and the decomposition skipped (#2501).
#[test]
fn test_factorize_certifies_separability_over_an_extension_in_a_small_characteristic() {
    fn check<F: KnownOrder>(field: &str) {
        let f: MultivariatePolynomial<3, F> = shapes::sum_of_square_roots(radicands(32));
        let mut rng = StdRng::seed_from_u64(0x2501);
        let found = f
            .factorize(&mut rng)
            .unwrap_or_else(|error| panic!("{field}: {error}"));
        assert_eq!(found.expand(), f, "{field}");
        assert_eq!(found.factors().len(), 1, "{field}: {:?}", found.factors());
        assert_eq!(found.factors()[0].1, 1, "{field}");
    }
    check::<Zp5>("GF(5)");
    check::<Zp3>("GF(3)");
}

/// `f` scaled to a leading coefficient of one under the lexicographic order, as the squarefree
/// decomposition and the GCD return their factors.
fn lex_normalized<const N: usize, F: KnownOrder>(
    f: &MultivariatePolynomial<N, F>,
) -> MultivariatePolynomial<N, F> {
    f.scale(
        &f.leading_coefficient(MonomialOrder::Lexicographic)
            .inverse(),
    )
}

/// Run `work` on a detached thread and wait at most `seconds` for it: a computation that does
/// not return fails the test in bounded time, and its thread dies with the test binary.
fn within<T: Send + 'static>(
    seconds: u64,
    what: &str,
    work: impl FnOnce() -> T + Send + 'static,
) -> T {
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = sender.send(work());
    });
    receiver
        .recv_timeout(std::time::Duration::from_secs(seconds))
        .unwrap_or_else(|_| panic!("{what} did not return within {seconds} s"))
}

/// The squarefree decomposition and the squarefree part of #2501's degree-32 shape, which is
/// squarefree. Their GCD of the shape and its derivative ran the subresultant PRS to operands of
/// hundreds of thousands of terms on an answer of one; images at points of the field, or of an
/// extension of it where the field has too few (GF(3) has none), now show the two coprime
/// (#2552).
#[test]
fn test_the_squarefree_decomposition_of_the_degree_32_shape_is_certified_by_images() {
    fn check<F: KnownOrder + Send + 'static>(field: &str) {
        let f: MultivariatePolynomial<3, F> = shapes::sum_of_square_roots(radicands(32));
        let monic = lex_normalized(&f);
        let (decomposition, part) = within(120, field, move || {
            (
                f.squarefree_decomposition().unwrap(),
                f.squarefree_part().unwrap(),
            )
        });
        assert_eq!(decomposition, vec![(monic.clone(), 1)], "{field}");
        assert_eq!(part, monic, "{field}");
    }
    check::<Zp3>("GF(3)");
    check::<Zp5>("GF(5)");
    check::<Zp7>("GF(7)");
    check::<Zp32003>("GF(32003)");
}

/// In a field with enough points the plain `gcd` takes the images too (#2552).
#[test]
fn test_the_gcd_of_the_degree_32_shape_and_its_derivative_is_certified_by_images() {
    let f: MultivariatePolynomial<3, Zp32003> = shapes::sum_of_square_roots(radicands(32));
    let gcd = within(120, "gcd over GF(32003)", move || f.gcd(&f.derivative(0)));
    assert!(gcd.is_one(), "{gcd}");
}

/// Images prove only coprimality: where the operands share a factor they prove nothing, and the
/// remainder sequence still finds it. A degree-8 shape of a few dozen terms, with a square and a
/// cube planted, decomposes as it did before #2552, over the coefficient field and over fields
/// small enough that the images are tried over an extension.
#[test]
fn test_a_planted_square_and_cube_are_still_found_past_the_images() {
    fn check<F: KnownOrder>(field: &str) {
        let f: MultivariatePolynomial<3, F> = shapes::sum_of_square_roots(radicands(8));
        let g: MultivariatePolynomial<3, F> = shapes::p("x + y*z + 2");
        let h: MultivariatePolynomial<3, F> = shapes::p("x^2 + z + 1");
        let product = &(&f * &(&g * &g)) * &(&h * &(&h * &h));
        let mut decomposition = product.squarefree_decomposition().unwrap();
        decomposition.sort_by_key(|(_, multiplicity)| *multiplicity);
        let mut expected = vec![
            (lex_normalized(&f), 1),
            (lex_normalized(&g), 2),
            (lex_normalized(&h), 3),
        ];
        // Over GF(3) the cube is a p-th power, found by the root and not the ladder.
        expected.sort_by_key(|(_, multiplicity)| *multiplicity);
        assert_eq!(decomposition, expected, "{field}");
        let gcd = product.gcd(&(&f * &h));
        assert_eq!(gcd, lex_normalized(&(&f * &h)), "{field}");
    }
    check::<Zp3>("GF(3)");
    check::<Zp5>("GF(5)");
    check::<Zp32003>("GF(32003)");
}

/// The before and after table of `docs/research/2552-gcd-coprime-images.md`: one operation on
/// #2501's degree-32 shape, named by `ZB_2552_CASE` as `<field>:<operation>`, with the field
/// one of `3`, `5`, `7`, `32003` and the operation one of `gcd`, `decomposition`, `part`,
/// `univariate-image`. One case per process, so that a caller can stop a case that does not
/// return with a timeout.
#[test]
#[ignore = "a probe for the research note of #2552, not a check"]
fn gcd_coprime_images_probe() {
    fn run<F: KnownOrder>(field: &str, operation: &str) {
        use std::time::Instant;
        let f: MultivariatePolynomial<3, F> = shapes::sum_of_square_roots(radicands(32));
        let start = Instant::now();
        let answer = match operation {
            "gcd" => format!("{} terms", f.gcd(&f.derivative(0)).terms().len()),
            "decomposition" => format!("{} factors", f.squarefree_decomposition().unwrap().len()),
            "part" => format!("{} terms", f.squarefree_part().unwrap().terms().len()),
            "univariate-image" => {
                let budget = FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage);
                let mut rng = StdRng::seed_from_u64(0x2552);
                let found = f.factorize_with_budget(&budget, &mut rng).unwrap();
                format!("{} factors", found.factors().len())
            }
            _ => panic!("no operation {operation}"),
        };
        println!(
            "| GF({field}) | {} | {operation} | {:.4} | {answer} |",
            f.terms().len(),
            start.elapsed().as_secs_f64()
        );
    }
    let case = std::env::var("ZB_2552_CASE").expect("ZB_2552_CASE=<field>:<operation>");
    let (field, operation) = case
        .split_once(':')
        .expect("ZB_2552_CASE=<field>:<operation>");
    match field {
        "3" => run::<Zp3>(field, operation),
        "5" => run::<Zp5>(field, operation),
        "7" => run::<Zp7>(field, operation),
        "32003" => run::<Zp32003>(field, operation),
        _ => panic!("no field {field}"),
    }
}
