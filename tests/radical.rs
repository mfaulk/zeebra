//! The radical of a zero-dimensional ideal (#2354) over every kind of field, and against
//! Singular and Sage.
//!
//! The vectors in `tests/fixtures/grobner/2354-radical.txt` come from
//! `tools/reference/2354-radical.sage`, which documents them. CI has neither tool, so the file is
//! committed and this test only reads it.
//!
//! These tests are here and not beside the code because they name many rings, and each is a
//! copy of F4 and of the quotient algebra: in the library's own test binary they took its build
//! past CI's memory limit (#2167).

use zeebra::{
    fields::{
        Bn254Fr, ExtensionFieldElement, Gf13Pow4, Gf16, Gf256, IrreduciblePolynomial,
        PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp32003, Zp7,
    },
    grobner::{
        f4, ideals_equal, is_radical_zero_dimensional, is_subideal, radical_contains,
        radical_zero_dimensional, F4Options, QuotientBasis, RadicalOptions, SpectralOptions,
    },
    FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

type Zp3 = PrimeFieldElement32<3>;

/// x^2 + 1, irreducible over GF(3): the splitting field for the GF(3) point counts.
struct X2Plus1;
impl IrreduciblePolynomial<3, 2> for X2Plus1 {
    const COEFFICIENTS: [u64; 2] = [1, 0];
}
type Gf9 = ExtensionFieldElement<3, 2, X2Plus1>;

const NAMES: [&str; 3] = ["x", "y", "z"];

/// `text` as a polynomial, or as the product of its factors where it has ` * ` between them:
/// the parser takes no parentheses.
fn parse<const N: usize, F: FiniteField>(text: &str) -> MultivariatePolynomial<N, F> {
    let names = std::array::from_fn::<_, N, _>(|i| NAMES[i]);
    text.split(" * ")
        .map(|factor| MultivariatePolynomial::parse(factor, names).unwrap())
        .fold(MultivariatePolynomial::one(), |product, factor| {
            &product * &factor
        })
}

fn ideal<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, F>> {
    texts.iter().map(|t| parse(t)).collect()
}

fn basis<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, F>> {
    f4(&ideal::<N, F>(texts), GREVLEX).unwrap()
}

/// Limits wide enough for every case here; the largest quotient has dimension 351.
fn options() -> RadicalOptions {
    RadicalOptions {
        spectral: SpectralOptions {
            max_dimension: 512,
            ..SpectralOptions::default()
        },
        ..RadicalOptions::default()
    }
}

fn radical<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
) -> Vec<MultivariatePolynomial<N, F>> {
    radical_zero_dimensional(generators, GREVLEX, &options()).unwrap()
}

fn quotient_dimension<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
) -> usize {
    QuotientBasis::new(basis, GREVLEX, usize::MAX)
        .unwrap()
        .dimension()
}

// Every `(N, F)` pair named here is one more copy of the engines to compile. So one-variable
// ideals are written in two variables with `y` adjoined, three variables are used over three
// fields only, and the check that needs a ring one variable wider is kept to the fields listed at
// its callers.

/// What the definition asks of `radical` as the radical of `generators`, short of a power of
/// each member lying in the ideal: it contains the ideal, is radical, and is its own radical.
fn assert_contains_and_is_radical<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    radical: &[MultivariatePolynomial<N, F>],
) {
    let contained = is_subideal(generators, radical, &F4Options::default());
    assert_eq!(contained, Ok(true), "I ⊆ √I");
    assert_eq!(is_radical_zero_dimensional(radical, &options()), Ok(true));
    assert_eq!(self::radical(radical), radical, "the radical is idempotent");
}

/// The rest of the definition, by the Rabinowitsch test of #2353: every element of `radical`
/// has a power in the ideal. `M` is `N + 1`.
fn assert_is_the_radical<const N: usize, const M: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    radical: &[MultivariatePolynomial<N, F>],
) {
    assert_contains_and_is_radical(generators, radical);
    for g in radical {
        let inside = radical_contains::<N, M, F>(generators, g, &F4Options::default());
        assert_eq!(inside, Ok(true), "{} has no power in the ideal", g);
    }
}

/// The number of common zeros of `generators` in `F^2`, by trying every point.
fn points_in_the_plane<F: KnownOrder>(generators: &[MultivariatePolynomial<2, F>]) -> usize {
    let elements: Vec<F> = (0..).map_while(F::element_at).collect();
    elements
        .iter()
        .flat_map(|x| elements.iter().map(move |y| [*x, *y]))
        .filter(|point| generators.iter().all(|g| g.eval(point).is_zero()))
        .count()
}

#[test]
fn test_x_to_the_p_minus_a_is_a_pth_power_of_a_linear_polynomial() {
    // GF(2): x^2 + 1 = (x + 1)^2. GF(3): x^3 - 2 = (x - 2)^3. Both derivatives are zero.
    assert_eq!(
        radical(&ideal::<2, Zp2>(&["x^2+1", "y"])),
        basis(&["x+1", "y"])
    );
    assert_eq!(
        radical(&ideal::<2, Zp3>(&["x^3-2", "y"])),
        basis(&["x-2", "y"])
    );
    assert_eq!(
        radical(&ideal::<2, Zp7>(&["x^7-3", "y"])),
        basis(&["x-3", "y"])
    );
    assert_eq!(
        radical(&ideal::<2, Zp2>(&["x^8+1", "y"])),
        basis(&["x+1", "y"])
    );
}

/// Over an extension the root of `x^p - a` is `a^(q/p)`, which is not `a`.
#[test]
fn test_x_to_the_p_minus_a_takes_the_pth_root_of_a_in_an_extension() {
    fn check<F: KnownOrder>(a: &str, p: u128) {
        let (x, y) = (parse::<2, F>("x"), parse::<2, F>("y"));
        let a = parse::<2, F>(a);
        let power = (1..p).fold(x.clone(), |acc, _| &acc * &x);
        let found = radical(&[power - a.clone(), y.clone()]);
        assert_eq!(found.len(), 2, "{:?}", found);
        assert_eq!(found[1], y);
        let root = x.clone() - found[0].clone();
        assert!(root.is_constant(), "the radical is x - r, y: {}", found[0]);
        assert_ne!(
            root, a,
            "a root that is a itself proves nothing about the p-th root"
        );
        assert_eq!((1..p).fold(root.clone(), |acc, _| &acc * &root), a);
    }
    check::<Gf256>("87", 2);
    check::<Gf13Pow4>("170", 13);
    check::<Gf9>("5", 3);
}

#[test]
fn test_inseparable_looking_inputs_in_small_characteristic() {
    // (x^2 + x + 1)^2 over GF(2), and (x - 1)^6 over GF(3) written in x^3.
    assert_eq!(
        radical(&ideal::<2, Zp2>(&["x^4+x^2+1", "y"])),
        basis(&["x^2+x+1", "y"])
    );
    assert_eq!(
        radical(&ideal::<2, Zp3>(&["x^6+x^3+1", "y"])),
        basis(&["x-1", "y"])
    );
    // x^2*(x + 1)^3 over GF(2): the derivative sees one factor and not the other.
    assert_eq!(
        radical(&ideal::<2, Zp2>(&["x^5+x^4+x^3+x^2", "y"])),
        basis(&["x^2+x", "y"])
    );
    // Frobenius in every generator: (x + y)^2, (y + 1)^4 over GF(2); (x - y)^3, y^3 - 1.
    let two = ideal::<2, Zp2>(&["x^2+y^2", "y^4+1"]);
    assert_eq!(radical(&two), basis(&["x+1", "y+1"]));
    assert_is_the_radical::<2, 3, _>(&two, &radical(&two));
    let three = ideal::<2, Zp3>(&["x^3-y^3", "y^3-1"]);
    assert_eq!(radical(&three), basis(&["x-1", "y-1"]));
    assert_is_the_radical::<2, 3, _>(&three, &radical(&three));
    // The field equations look inseparable and are not: x^p - x has derivative -1.
    let every_point = ideal::<2, Zp3>(&["x^3-x", "y^3-y"]);
    assert_eq!(
        is_radical_zero_dimensional(&every_point, &options()),
        Ok(true)
    );
    assert_eq!(radical(&every_point), basis(&["x^3-x", "y^3-y"]));
}

#[test]
fn test_a_radical_ideal_comes_back_as_the_same_ideal() {
    fn check<const N: usize, F: KnownOrder>(texts: &[&str]) {
        let generators = ideal::<N, F>(texts);
        assert_eq!(
            is_radical_zero_dimensional(&generators, &options()),
            Ok(true),
            "{:?}",
            texts
        );
        let found = radical(&generators);
        assert_eq!(found, basis::<N, F>(texts));
        assert_eq!(
            ideals_equal(&found, &generators, &F4Options::default()),
            Ok(true)
        );
    }
    check::<2, Zp2>(&["x^2+x+1", "y^2+y+x"]);
    check::<2, Zp3>(&["x^2+1", "y^2-x"]);
    check::<3, Zp32003>(&["x^2-2", "y^2-x*y+3", "z-x*y"]);
    check::<2, Zp18446744069414584321>(&["x^3-x-1", "y^2-x"]);
    check::<2, Bn254Fr>(&["x^2-5", "y^3-x*y-7"]);
    check::<2, Gf256>(&["x^2+x+87", "y^3+131*x"]);
    check::<2, Gf13Pow4>(&["x^2-170", "y^2-x-14"]);
}

/// The quotient by the radical has one dimension for each point over the algebraic closure,
/// counted here by enumerating a field every coordinate lies in.
#[test]
fn test_the_quotient_dimension_is_the_number_of_points_over_a_splitting_field() {
    fn check<F: KnownOrder, E: KnownOrder>(
        texts: &[&str],
        points: usize,
    ) -> [Vec<MultivariatePolynomial<2, F>>; 2] {
        let generators = ideal::<2, F>(texts);
        let found = radical(&generators);
        assert_eq!(points_in_the_plane(&ideal::<2, E>(texts)), points);
        assert_eq!(quotient_dimension(&found), points, "{:?}", texts);
        assert!(quotient_dimension(&basis::<2, F>(texts)) > points);
        assert_contains_and_is_radical(&generators, &found);
        [generators, found]
    }
    let with_powers =
        |[generators, found]: [Vec<_>; 2]| assert_is_the_radical::<2, 3, Zp2>(&generators, &found);
    // x in {0, w, w^2} in GF(4); y^2 + y = x has two roots each, in GF(4) or GF(16).
    with_powers(check::<Zp2, Gf16>(
        &["x * x^2+x+1 * x^2+x+1", "y^2+y+x * y^2+y+x"],
        6,
    ));
    // x in {0, 1}; y^4 + y splits over GF(4) and y^4 + y + 1 is irreducible, with roots in GF(16).
    with_powers(check::<Zp2, Gf16>(&["x^4+x^2", "y^8+y^2+x^2"], 8));
    // x in {1, i, -i}; each is a square in GF(9).
    check::<Zp3, Gf9>(&["x-1 * x^6+1", "y^2-x * y^2-x"], 6);
    // (x^3 - x)^3 and (y^2 + y + x)^3: two, one and two roots in y over x = 0, 1, 2.
    check::<Zp3, Gf9>(&["x^9-x^3", "y^6+y^3+x^3"], 5);
    // Coefficients outside the prime field, where the p-th root of a coefficient moves it.
    let [generators, found] = check::<Gf256, Gf256>(&["x^2+87 * x^2+5", "y^2+x * y^2+1"], 4);
    assert_is_the_radical::<2, 3, _>(&generators, &found);
    check::<Gf9, Gf9>(&["x^3-5 * x-1 * x-1", "y^3-x"], 2);
}

#[test]
fn test_the_unit_ideal_is_its_own_radical() {
    let unit = ideal::<2, Zp2>(&["x^2+1", "x+y^2", "y"]);
    assert_eq!(radical(&unit), basis(&["1"]));
    assert_eq!(is_radical_zero_dimensional(&unit, &options()), Ok(true));
}

/// One case of the reference file.
#[derive(Default)]
struct Case {
    field: String,
    variables: usize,
    ideal: Vec<String>,
    radical: Vec<String>,
    is_radical: bool,
    dimension: usize,
    radical_dimension: usize,
}

fn cases() -> Vec<Case> {
    let list = |value: &str| value.split(", ").map(str::to_owned).collect::<Vec<_>>();
    let mut cases = Vec::new();
    for block in include_str!("fixtures/grobner/2354-radical.txt")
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
                "radical" => case.radical = list(value),
                "is-radical" => case.is_radical = value == "1",
                "dimension" => case.dimension = value.parse().unwrap(),
                "radical-dimension" => case.radical_dimension = value.parse().unwrap(),
                "shape" | "oracle" => {}
                other => panic!("unknown key {}", other),
            }
        }
        cases.push(case);
    }
    cases
}

fn replay<const N: usize, F: KnownOrder>(case: &Case) -> [Vec<MultivariatePolynomial<N, F>>; 2] {
    let texts = |list: &[String]| list.iter().map(|t| parse::<N, F>(t)).collect::<Vec<_>>();
    let generators = texts(&case.ideal);
    let expected = f4(&texts(&case.radical), GREVLEX).unwrap();
    let found = radical(&generators);
    assert_eq!(found, expected, "{} {:?}", case.field, case.ideal);
    assert_eq!(
        is_radical_zero_dimensional(&generators, &options()),
        Ok(case.is_radical)
    );
    let grevlex = f4(&generators, GREVLEX).unwrap();
    assert_eq!(quotient_dimension(&grevlex), case.dimension);
    assert_eq!(quotient_dimension(&found), case.radical_dimension);
    assert_contains_and_is_radical(&generators, &found);
    [generators, found]
}

/// [`replay`], and the Rabinowitsch test on what it found. `M` is `N + 1`.
fn replay_with_powers<const N: usize, const M: usize, F: KnownOrder>(case: &Case) {
    let [generators, found] = replay::<N, F>(case);
    assert_is_the_radical::<N, M, F>(&generators, &found);
}

/// Singular's `radical` through Sage 10.10, and Sage's own elimination and squarefree parts
/// over the two primes `primdec.lib` refuses; `tools/reference/2354-radical.sage` wrote the
/// file.
#[test]
fn test_radicals_agree_with_singular_and_sage() {
    let cases = cases();
    assert_eq!(cases.len(), 40);
    let mut fields = std::collections::BTreeSet::new();
    for case in &cases {
        fields.insert(case.field.as_str());
        match (case.field.as_str(), case.variables) {
            ("2", 2) => replay_with_powers::<2, 3, Zp2>(case),
            ("2", 3) => drop(replay::<3, Zp2>(case)),
            ("3", 2) => replay_with_powers::<2, 3, Zp3>(case),
            ("3", 3) => drop(replay::<3, Zp3>(case)),
            ("7", 2) => drop(replay::<2, Zp7>(case)),
            ("32003", 2) => replay_with_powers::<2, 3, Zp32003>(case),
            ("32003", 3) => replay_with_powers::<3, 4, Zp32003>(case),
            ("18446744069414584321", 2) => drop(replay::<2, Zp18446744069414584321>(case)),
            ("2^8", 2) => replay_with_powers::<2, 3, Gf256>(case),
            ("13^4", 2) => drop(replay::<2, Gf13Pow4>(case)),
            (bn254, 2) if bn254.len() == 77 => drop(replay::<2, Bn254Fr>(case)),
            other => panic!("no ring for {:?}", other),
        }
    }
    assert_eq!(fields.len(), 8);
    assert!(cases.iter().any(|case| case.is_radical));
    assert!(cases.iter().any(|case| !case.is_radical));
}
