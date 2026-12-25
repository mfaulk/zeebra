//! `codes::LinearCode` and `codes::BchCode` against SageMath.
//!
//! The vectors in `tests/fixtures/codes/2359-linear-bch.txt` come from
//! `tools/reference/2359-linear-bch.py`, which also documents the format. CI has no Sage, so the
//! file is committed and this test only reads it.
//!
//! What is canonical is compared for equality: the dimension, the systematic generator of a code
//! and of its dual, a syndrome under Sage's parity-check matrix, the weight distribution, the
//! minimum distance, the covering radius and a BCH generator polynomial. A nearest codeword is
//! not canonical where two are equally near, so there the distance to it is compared. Sage builds
//! a Hamming code on another ordering of the same columns, which is an equivalent code: its
//! parameters and weights are compared, not its matrices.

use zeebra::{
    codes::{BchCode, LinearCode, LinearCodeError, SyndromeTable},
    fields::{
        BabyBear, BabyBear4, BinaryTower16, Bn254Fr, ExtensionFieldElement, Gf13Pow4, Gf16, Gf256,
        Gf32, IrreduciblePolynomial, PrimeFieldElement32, Zp13, Zp18446744069414584321, Zp2, Zp7,
    },
    linalg::Matrix,
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

const REFERENCE: &str = include_str!("fixtures/codes/2359-linear-bch.txt");

type Zp3 = PrimeFieldElement32<3>;
type Zp5 = PrimeFieldElement32<5>;
type Goldilocks = Zp18446744069414584321;

/// x^3 + x^2 + 1 over GF(5), the modulus the reference script gives GF(125).
struct Modulus5Pow3;

impl IrreduciblePolynomial<5, 3> for Modulus5Pow3 {
    const COEFFICIENTS: [u64; 3] = [1, 0, 1];
}

type Gf125 = ExtensionFieldElement<5, 3, Modulus5Pow3>;

/// The budget every enumeration in this file is given. The reference script takes a weight
/// distribution over at most `2^17` codewords.
const BUDGET: u64 = 1 << 22;

fn lines() -> impl Iterator<Item = &'static str> {
    REFERENCE.lines().filter(|line| !line.starts_with('#'))
}

fn parse_element<F: FiniteField>(token: &str) -> F {
    F::from_str(token).unwrap_or_else(|_| panic!("bad element {token}"))
}

fn parse_vector<'a, F: FiniteField>(tokens: impl Iterator<Item = &'a str>) -> Vec<F> {
    tokens.map(parse_element).collect()
}

fn parse_matrix<'a, F: FiniteField>(mut tokens: impl Iterator<Item = &'a str>) -> Matrix<F> {
    let mut dimension = || -> usize { tokens.next().unwrap().parse().unwrap() };
    let (num_rows, num_columns) = (dimension(), dimension());
    Matrix::new(num_rows, num_columns, &parse_vector::<F>(tokens))
}

fn parse_counts<'a>(tokens: impl Iterator<Item = &'a str>) -> Vec<u64> {
    tokens.map(|token| token.parse().unwrap()).collect()
}

fn first_weight(distribution: &[u64]) -> Option<usize> {
    (1..distribution.len()).find(|&w| distribution[w] != 0)
}

/// What one field's linear codes were checked on.
#[derive(Debug, Default, PartialEq, Eq)]
struct Tally {
    codes: usize,
    dependent_rows: usize,
    words: usize,
    codewords: usize,
    weight_distributions: usize,
    distances: usize,
    bracketed_distances: usize,
    syndrome_tables: usize,
}

/// One `code` record while its lines are read.
struct Case<F: KnownOrder> {
    code: LinearCode<F>,
    /// The code built from Sage's parity-check matrix, whose syndrome is then Sage's.
    from_checks: Option<LinearCode<F>>,
    table: Option<SyndromeTable<F>>,
    message: Vec<F>,
    word: Vec<F>,
    has_distance: bool,
}

impl<F: KnownOrder> Case<F> {
    fn table(&mut self) -> &SyndromeTable<F> {
        let code = &self.code;
        self.table
            .get_or_insert_with(|| code.syndrome_table(BUDGET).unwrap())
    }
}

/// Check every `code` of the section `field <name>`.
fn check_linear_codes<F: KnownOrder>(name: &str) -> Tally {
    let mut tally = Tally::default();
    let mut in_section = false;
    let mut index = String::new();
    let mut current: Option<Case<F>> = None;

    for line in lines() {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        if record == "field" {
            in_section = tokens.next() == Some(name);
            continue;
        }
        if !in_section {
            continue;
        }
        let context = format!("{name} code {index}, {record}");
        if record == "code" {
            index = tokens.next().unwrap().to_string();
            continue;
        }
        if record == "G" {
            let generator = parse_matrix::<F>(tokens);
            let code = LinearCode::from_generator(&generator);
            tally.codes += 1;
            if code.dimension() < generator.num_rows() {
                tally.dependent_rows += 1;
            } else {
                assert_eq!(code.generator(), &generator, "{context}");
            }
            current = Some(Case {
                code,
                from_checks: None,
                table: None,
                message: Vec::new(),
                word: Vec::new(),
                has_distance: false,
            });
            continue;
        }
        let Some(case) = current.as_mut() else {
            // The family and BCH records that follow the last section are read elsewhere.
            in_section = false;
            continue;
        };
        let code = case.code.clone();
        let (n, k) = (code.length(), code.dimension());
        match record {
            "params" => {
                let expected: Vec<usize> = tokens.map(|t| t.parse().unwrap()).collect();
                assert_eq!(vec![n, k], expected, "{context}");
            }
            "systematic" => {
                assert_eq!(
                    code.systematic_generator(),
                    &parse_matrix(tokens),
                    "{context}"
                );
            }
            "H" => {
                let sage = parse_matrix::<F>(tokens);
                assert_eq!(
                    code.generator() * &sage.transpose(),
                    Matrix::zero(k, n - k),
                    "{context}"
                );
                let from_checks = LinearCode::from_parity_check(&sage);
                assert_eq!(from_checks.parity_check(), &sage, "{context}");
                assert_eq!(
                    from_checks.systematic_generator(),
                    code.systematic_generator(),
                    "{context}"
                );
                // Both are the reduced echelon basis of the kernel, so they are the same matrix.
                assert_eq!(code.parity_check(), &sage, "{context}");
                case.from_checks = Some(from_checks);
            }
            "dual" => {
                let dual = code.dual();
                assert_eq!((dual.length(), dual.dimension()), (n, n - k), "{context}");
                assert_eq!(
                    dual.systematic_generator(),
                    &parse_matrix(tokens),
                    "{context}"
                );
            }
            "message" => case.message = parse_vector(tokens),
            "codeword" => {
                let codeword = parse_vector::<F>(tokens);
                assert_eq!(code.encode(&case.message).unwrap(), codeword, "{context}");
                assert_eq!(code.unencode(&codeword).unwrap(), case.message, "{context}");
                tally.codewords += 1;
            }
            "word" => {
                case.word = parse_vector(tokens);
                tally.words += 1;
            }
            "syndrome" => {
                let from_checks = case.from_checks.as_ref().unwrap();
                let expected = parse_vector::<F>(tokens);
                assert_eq!(
                    from_checks.syndrome(&case.word).unwrap(),
                    expected,
                    "{context}"
                );
            }
            "member" => {
                let member = tokens.next() == Some("1");
                assert_eq!(code.is_codeword(&case.word).unwrap(), member, "{context}");
            }
            "nearest" => {
                let distance: usize = tokens.next().unwrap().parse().unwrap();
                let word = case.word.clone();
                let decoded = case.table().decode_to_nearest(&word).unwrap();
                assert_eq!(decoded.error_positions.len(), distance, "{context}");
                assert!(code.is_codeword(&decoded.codeword).unwrap(), "{context}");
            }
            "weights" => {
                let expected = parse_counts(tokens);
                assert_eq!(
                    code.weight_distribution(BUDGET).unwrap(),
                    expected,
                    "{context}"
                );
                tally.weight_distributions += 1;
            }
            "distance" => {
                let distance: usize = tokens.next().unwrap().parse().unwrap();
                assert_eq!(code.minimum_distance(BUDGET), Ok(distance), "{context}");
                case.has_distance = true;
                tally.distances += 1;
            }
            "covering" => {
                let radius: usize = tokens.next().unwrap().parse().unwrap();
                assert_eq!(case.table().covering_radius(), radius, "{context}");
                tally.syndrome_tables += 1;
            }
            "end" => {
                // A code too large for Sage to walk: the search either settles the distance or
                // brackets it, inside the Singleton bound either way.
                if !case.has_distance {
                    let singleton = n - k + 1;
                    match code.minimum_distance(1_000) {
                        Ok(distance) => assert!((1..=singleton).contains(&distance), "{context}"),
                        Err(LinearCodeError::BudgetExceeded {
                            lower_bound,
                            upper_bound,
                        }) => {
                            assert!(1 <= lower_bound && lower_bound <= upper_bound, "{context}");
                            assert!(upper_bound <= singleton, "{context}");
                        }
                        Err(other) => panic!("{context}: {other}"),
                    }
                    tally.bracketed_distances += 1;
                }
            }
            other => panic!("unknown record {other}"),
        }
        if record == "end" {
            current = None;
        }
    }
    tally
}

/// Check the `hamming` and `simplex` records of the field `name`. Returns how many there were.
fn check_families<F: KnownOrder>(name: &str) -> usize {
    let mut checked = 0;
    for line in lines() {
        let mut tokens = line.split(' ');
        let family = tokens.next().unwrap();
        if !(family == "hamming" || family == "simplex") || tokens.next() != Some(name) {
            continue;
        }
        let mut number = || -> usize { tokens.next().unwrap().parse().unwrap() };
        let (r, n, k) = (number(), number(), number());
        let context = format!("{family} {name} {r}");
        let q = F::order_u128().unwrap() as usize;
        let (code, distance) = if family == "hamming" {
            (LinearCode::<F>::hamming(r).unwrap(), 3)
        } else {
            (LinearCode::<F>::simplex(r).unwrap(), q.pow(r as u32 - 1))
        };
        assert_eq!((code.length(), code.dimension()), (n, k), "{context}");
        assert_eq!(code.minimum_distance(BUDGET), Ok(distance), "{context}");
        let mut rest = tokens.peekable();
        if rest.peek() != Some(&"-") {
            let expected = parse_counts(rest);
            assert_eq!(first_weight(&expected), Some(distance), "{context}");
            assert_eq!(
                code.weight_distribution(BUDGET).unwrap(),
                expected,
                "{context}"
            );
        }
        checked += 1;
    }
    checked
}

/// A word of the symbol field with a spread of nonzero values where the field has them.
fn pattern<F: FiniteField>(length: usize) -> Vec<F> {
    (0..length)
        .map(|i| F::new((i * i + 3 * i + 1) as u64 % 11))
        .collect()
}

/// Decode a codeword of `code` with up to its radius of errors, and with one more.
fn check_bch_decoding<F: KnownOrder, E: KnownOrder>(code: &BchCode<F, E>, context: &str) {
    let (n, k, t) = (code.length(), code.dimension(), code.max_errors());
    let message = pattern::<F>(k);
    let codeword = code.encode(&message).unwrap();
    assert!(code.is_codeword(&codeword).unwrap(), "{context}");
    assert!(
        code.syndromes(&codeword)
            .unwrap()
            .iter()
            .all(|s| s.is_zero()),
        "{context}"
    );

    // t + 1 distinct positions: n / (t + 1) >= 1 because 2t < n.
    let positions: Vec<usize> = (0..=t).map(|i| i * (n / (t + 1))).collect();
    let value = |i: usize| {
        let value = F::new(i as u64 + 1);
        if value.is_zero() {
            F::new(1)
        } else {
            value
        }
    };
    let mut received = codeword.clone();
    for errors in 0..=t {
        let decoded = code.decode(&received).unwrap();
        assert_eq!(decoded.codeword, codeword, "{context}, {errors} errors");
        assert_eq!(decoded.message, message, "{context}, {errors} errors");
        assert_eq!(decoded.error_positions, positions[..errors], "{context}");
        received[positions[errors]] += value(errors);
    }
    // One error past the radius: refused, or another codeword that really is within it.
    match code.decode(&received) {
        Err(reason) => assert_eq!(reason, LinearCodeError::Uncorrectable, "{context}"),
        Ok(decoded) => {
            assert_ne!(decoded.codeword, codeword, "{context}");
            assert!(code.is_codeword(&decoded.codeword).unwrap(), "{context}");
            let moved = (0..n)
                .filter(|&i| decoded.codeword[i] != received[i])
                .count();
            assert!(moved <= t, "{context}");
        }
    }
}

/// Check the `bch` records with symbols in `symbol` and roots in `root`: (codes, codes whose
/// weight distribution Sage gave).
fn check_bch_codes<F: KnownOrder, E: KnownOrder>(symbol: &str, root: &str) -> (usize, usize) {
    let (mut checked, mut with_weights) = (0, 0);
    let mut code: Option<BchCode<F, E>> = None;
    let mut header = Vec::new();
    let mut context = String::new();

    for line in lines() {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        if record == "bch" {
            let fields = [tokens.next().unwrap(), tokens.next().unwrap()];
            header = if fields == [symbol, root] {
                tokens.map(|t| t.parse::<usize>().unwrap()).collect()
            } else {
                Vec::new()
            };
            context = format!("bch {symbol} {root} {header:?}");
            code = None;
            continue;
        }
        if header.is_empty() {
            continue;
        }
        let (n, offset, designed) = (header[0], header[1], header[2]);
        match (record, code.as_ref()) {
            ("root", _) => {
                let root = parse_element::<E>(tokens.next().unwrap());
                let built = BchCode::<F, E>::new(n, root, offset, designed).unwrap();
                assert_eq!(built.root(), root, "{context}");
                assert_eq!(built.length(), n, "{context}");
                assert_eq!(built.designed_distance(), designed, "{context}");
                code = Some(built);
            }
            ("g", Some(code)) => {
                let generator = UnivariatePolynomial::new(&parse_vector::<F>(tokens));
                assert_eq!(code.generator_polynomial(), &generator, "{context}");
                assert_eq!(
                    code.dimension(),
                    n - generator.degree() as usize,
                    "{context}"
                );
            }
            ("k", Some(code)) => {
                let k: usize = tokens.next().unwrap().parse().unwrap();
                assert_eq!(code.dimension(), k, "{context}");
                assert_eq!(code.linear_code().dimension(), k, "{context}");
            }
            ("weights", Some(code)) => {
                let mut rest = tokens.peekable();
                if rest.peek() != Some(&"-") {
                    let expected = parse_counts(rest);
                    let linear = code.linear_code();
                    assert_eq!(
                        linear.weight_distribution(BUDGET).unwrap(),
                        expected,
                        "{context}"
                    );
                    // The BCH bound, and the distance search against the distribution.
                    if let Some(distance) = first_weight(&expected) {
                        assert!(distance >= designed, "{context}");
                        assert_eq!(linear.minimum_distance(BUDGET), Ok(distance), "{context}");
                    }
                    with_weights += 1;
                }
            }
            ("end", Some(code)) => {
                check_bch_decoding(code, &context);
                checked += 1;
                header.clear();
            }
            (other, _) => panic!("{context}: unexpected record {other}"),
        }
    }
    (checked, with_weights)
}

/// The tallies are pinned so that a section that stops being read, or a generator change that
/// stops producing dependent rows or small codes, fails here and does not pass empty.
#[test]
fn test_linear_codes_agree_with_sage() {
    let tally = |codes, dependent_rows, words, codewords, small: [usize; 4]| Tally {
        codes,
        dependent_rows,
        words,
        codewords,
        weight_distributions: small[0],
        distances: small[1],
        bracketed_distances: small[2],
        syndrome_tables: small[3],
    };
    let found = [
        ("gf2", check_linear_codes::<Zp2>("gf2")),
        ("zp7", check_linear_codes::<Zp7>("zp7")),
        ("goldilocks", check_linear_codes::<Goldilocks>("goldilocks")),
        ("bn254_fr", check_linear_codes::<Bn254Fr>("bn254_fr")),
        ("gf13pow4", check_linear_codes::<Gf13Pow4>("gf13pow4")),
        ("gf16", check_linear_codes::<Gf16>("gf16")),
    ];
    let expected = [
        ("gf2", tally(14, 4, 70, 20, [14, 14, 0, 14])),
        ("zp7", tally(10, 3, 50, 14, [10, 10, 0, 9])),
        ("goldilocks", tally(8, 2, 40, 12, [0, 3, 5, 0])),
        ("bn254_fr", tally(6, 2, 30, 8, [0, 3, 3, 0])),
        ("gf13pow4", tally(6, 2, 30, 8, [3, 3, 3, 0])),
        ("gf16", tally(8, 2, 40, 12, [8, 8, 0, 8])),
    ];
    assert_eq!(found, expected);
}

#[test]
fn test_hamming_and_simplex_codes_agree_with_sage() {
    let found = [
        check_families::<Zp2>("gf2"),
        check_families::<Zp3>("gf3"),
        check_families::<Zp7>("zp7"),
        check_families::<Gf16>("gf16"),
    ];
    assert_eq!(found, [8, 4, 4, 2]);
}

#[test]
fn test_bch_codes_agree_with_sage() {
    let found = [
        check_bch_codes::<Zp2, Gf16>("gf2", "gf16"),
        check_bch_codes::<Zp2, Gf32>("gf2", "gf32"),
        check_bch_codes::<Zp2, Gf256>("gf2", "gf256"),
        check_bch_codes::<Zp5, Gf125>("gf5", "gf125"),
        check_bch_codes::<Zp13, Gf13Pow4>("gf13", "gf13pow4"),
        check_bch_codes::<Zp7, Zp7>("zp7", "zp7"),
        check_bch_codes::<Goldilocks, Goldilocks>("goldilocks", "goldilocks"),
        check_bch_codes::<Bn254Fr, Bn254Fr>("bn254_fr", "bn254_fr"),
    ];
    let expected = [
        (11, 11),
        (7, 3),
        (8, 2),
        (8, 0),
        (5, 1),
        (6, 6),
        (4, 0),
        (4, 0),
    ];
    assert_eq!(found, expected);
}

/// Root fields the reference script has no counterpart for: a binary tower, where 257 divides
/// `2^16 - 1` and every minimal polynomial has degree 16, and a binomial extension, where the
/// sixteenth roots of unity already lie in the prime field.
#[test]
fn test_bch_codes_over_the_other_extension_families() {
    use rand::{prelude::StdRng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(2359);

    let root = BinaryTower16::root_of_unity(257, &mut rng);
    let code = BchCode::<Zp2, BinaryTower16>::narrow_sense(257, root, 5).unwrap();
    // The roots are β, β^2, β^3, β^4, in the two classes of β and β^3.
    assert_eq!((code.length(), code.dimension()), (257, 257 - 32));
    check_bch_decoding(&code, "gf2 over a binary tower");

    let root = BabyBear4::two_adic_root_of_unity(4, &mut rng);
    let code = BchCode::<BabyBear, BabyBear4>::new(16, root, 3, 7).unwrap();
    assert_eq!(
        (code.length(), code.dimension(), code.max_errors()),
        (16, 10, 3)
    );
    check_bch_decoding(&code, "BabyBear over its quartic extension");
}
