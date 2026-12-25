//! `fields::RuntimeExtensionField` (#2394): the process-state `GF(p^k)` against the const-generic
//! `ExtensionFieldElement`, against SageMath in fields the crate has no compiled modulus for,
//! and through F4.
//!
//! The field is process-wide, so these tests have a binary of their own and each holds [`LOCK`]
//! from the call that puts its field in force until it has dropped its last element.
//!
//! The vectors in `tests/fixtures/fields/2394-runtime-extension.txt` come from
//! `tools/reference/2394-runtime-extension.py`, which also documents the format. CI has no Sage,
//! so the file is committed and this test only reads it.

use std::{
    sync::{Mutex, MutexGuard},
    time::Instant,
};

use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::{
    fields::{
        absolute_norm, absolute_trace, conjugates, extension_degree, frobenius,
        minimal_polynomial_in, ExtensionFieldElement, ExtensionFieldError, Gf13Pow4,
        IrreduciblePolynomial, Mersenne31, ModulusError, PrimeFieldElement64,
        RuntimeExtensionField, Zp13, Zp2, MAX_RUNTIME_EXTENSION_DEGREE,
    },
    first_irreducible,
    grobner::{f4_with_options, F4Options},
    is_irreducible, FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial, One,
    Polynomial, UnivariatePolynomial, Zero,
};

type R = RuntimeExtensionField;

const REFERENCE: &str = include_str!("fixtures/fields/2394-runtime-extension.txt");
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// Serializes the tests of this binary: one field is in force at a time.
static LOCK: Mutex<()> = Mutex::new(());

/// Put `GF(p)[x] / (modulus)` in force, the modulus constant term first with its leading one.
/// The guard is held while elements of that field are in use.
fn field(p: u64, modulus: &[u64]) -> MutexGuard<'static, ()> {
    let guard = LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: every test takes `LOCK` before it touches the type, so no other thread uses it
    // during the call, and each test makes its elements after its own call.
    unsafe { R::replace_field(p, modulus) }.expect("a field the test names is valid");
    guard
}

macro_rules! modulus {
    ($name:ident, $p:literal, $n:literal, $coefficients:expr) => {
        struct $name;
        impl IrreduciblePolynomial<$p, $n> for $name {
            const COEFFICIENTS: [u64; $n] = $coefficients;
        }
    };
}

// The moduli of the crate's own test fields, which it does not export.
modulus!(M3Pow2, 3, 2, [1, 0]);
modulus!(M5Pow3, 5, 3, [1, 0, 1]);
modulus!(M13Pow4, 13, 4, [1, 0, 0, 1]);
modulus!(M251Pow4, 251, 4, [1, 0, 0, 15]);
modulus!(M2Pow8, 2, 8, [1, 1, 0, 1, 1, 0, 0, 0]);

fn monic<const N: usize>(low: [u64; N]) -> Vec<u64> {
    let mut modulus = low.to_vec();
    modulus.push(1);
    modulus
}

fn widen(coefficients: &[u32]) -> Vec<u64> {
    coefficients.iter().map(|c| u64::from(*c)).collect()
}

/// Random elements as coefficient lists, with zero, one, the generator, minus one and the
/// all-`p - 1` element first.
fn sample(p: u64, k: usize, count: usize, seed: u64) -> Vec<Vec<u64>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let unit = |i: usize, value: u64| {
        let mut c = vec![0; k];
        c[i] = value;
        c
    };
    let mut elements = vec![
        vec![0; k],
        unit(0, 1),
        unit(k - 1, 1),
        unit(0, p - 1),
        vec![p - 1; k],
    ];
    elements.extend((0..count).map(|_| (0..k).map(|_| rng.gen_range(0..p)).collect()));
    elements
}

/// Every field operation agrees with the const-generic field at the same modulus.
fn check_against_const_generic<const P: u64, const N: usize, M: IrreduciblePolynomial<P, N>>(
    seed: u64,
) {
    type Oracle<const P: u64, const N: usize, M> = ExtensionFieldElement<P, N, M>;
    let _guard = field(P, &monic(M::COEFFICIENTS));
    assert_eq!(R::order_limbs(), Oracle::<P, N, M>::order_limbs());
    assert_eq!(
        R::characteristic_limbs(),
        Oracle::<P, N, M>::characteristic_limbs()
    );
    assert_eq!(extension_degree::<R>() as usize, N);

    let oracle = |c: &[u64]| Oracle::<P, N, M>::new(c.try_into().unwrap());
    let same = |r: R, o: Oracle<P, N, M>, what: &str| {
        assert_eq!(
            widen(r.coefficients()),
            o.coefficients(),
            "GF({P}^{N}): {what}"
        );
    };
    let elements = sample(P, N, 60, seed);
    for a in &elements {
        let (x, u) = (R::from_coefficients(a), oracle(a));
        same(-x, -u, "negation");
        same(x.square(), u.square(), "square");
        same(x.double(), u.double(), "double");
        same(x.pow(1_000_003), u.pow(1_000_003), "power");
        same(frobenius(&x), frobenius(&u), "Frobenius");
        same(absolute_trace(&x), absolute_trace(&u), "trace");
        same(absolute_norm(&x), absolute_norm(&u), "norm");
        assert_eq!(conjugates(&x).len(), conjugates(&u).len());
        assert_eq!(x.to_string(), u.to_string());
        if !x.is_zero() {
            same(x.inverse(), u.inverse(), "inverse");
            assert_eq!(x * x.inverse(), R::one());
        }
        for b in elements.iter().step_by(3) {
            let (y, v) = (R::from_coefficients(b), oracle(b));
            same(x + y, u + v, "sum");
            same(x - y, u - v, "difference");
            same(x * y, u * v, "product");
            if !y.is_zero() {
                same(x / y, u / v, "quotient");
            }
        }
    }
    // The enumeration and the integer embedding are the const-generic field's too.
    for index in [
        0u128,
        1,
        P as u128 - 1,
        P as u128,
        (P as u128).pow(N as u32) - 1,
    ] {
        let (x, u) = (
            R::element_at(index).unwrap(),
            Oracle::<P, N, M>::element_at(index).unwrap(),
        );
        same(x, u, "element_at");
        assert_eq!(R::from_str(&index.to_string()), Ok(x));
    }
    assert_eq!(R::element_at((P as u128).pow(N as u32)), None);
    same(
        R::new(P + 3),
        <Oracle<P, N, M> as FiniteField>::new(P + 3),
        "new",
    );
}

#[test]
fn test_arithmetic_agrees_with_the_const_generic_extension_fields() {
    check_against_const_generic::<3, 2, M3Pow2>(1);
    check_against_const_generic::<5, 3, M5Pow3>(2);
    check_against_const_generic::<13, 4, M13Pow4>(3);
    check_against_const_generic::<251, 4, M251Pow4>(4);
    check_against_const_generic::<2, 8, M2Pow8>(5);
}

/// Dense quadrics in `N` variables: for each equation, the coefficient lists of its monomials.
fn quadrics<const N: usize>(
    equations: usize,
    p: u64,
    k: usize,
    seed: u64,
) -> Vec<Vec<(Vec<u32>, Vec<u64>)>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut monomials = vec![vec![0u32; N]];
    for i in 0..N {
        let mut e = vec![0; N];
        e[i] = 1;
        monomials.push(e);
        for j in i..N {
            let mut e = vec![0; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(e);
        }
    }
    (0..equations)
        .map(|_| {
            monomials
                .iter()
                .map(|m| (m.clone(), (0..k).map(|_| rng.gen_range(0..p)).collect()))
                .collect()
        })
        .collect()
}

fn build<const N: usize, F: FiniteField>(
    system: &[Vec<(Vec<u32>, Vec<u64>)>],
    element: impl Fn(&[u64]) -> F,
) -> Vec<MultivariatePolynomial<N, F>> {
    system
        .iter()
        .map(|terms| {
            let terms: Vec<(Monomial<N>, F)> = terms
                .iter()
                .map(|(m, c)| (Monomial::new(m), element(c)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// A basis as sorted lists of (exponents, coefficient list), so two fields compare.
fn canonical<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    coefficients: impl Fn(&F) -> Vec<u64>,
) -> Vec<Vec<(Vec<u32>, Vec<u64>)>> {
    let mut all: Vec<_> = basis
        .iter()
        .map(|p| {
            let mut terms: Vec<_> = p
                .terms()
                .iter()
                .map(|(m, c)| (m.exponents().to_vec(), coefficients(c)))
                .collect();
            terms.sort();
            terms
        })
        .collect();
    all.sort();
    all
}

/// F4's reduced grevlex basis over the runtime field is the const-generic field's, term for
/// term. Returns the basis size and the best of `repeats` wall times, runtime then const-generic.
fn check_f4<const P: u64, const K: usize, const N: usize, M: IrreduciblePolynomial<P, K>>(
    equations: usize,
    seed: u64,
    repeats: usize,
) -> (usize, [f64; 2]) {
    let _guard = field(P, &monic(M::COEFFICIENTS));
    let raw = quadrics::<N>(equations, P, K, seed);
    let runtime: Vec<MultivariatePolynomial<N, R>> = build(&raw, R::from_coefficients);
    let fixed: Vec<MultivariatePolynomial<N, ExtensionFieldElement<P, K, M>>> =
        build(&raw, |c| ExtensionFieldElement::new(c.try_into().unwrap()));
    let options = F4Options::default();
    let mut seconds = [f64::MAX; 2];
    let mut bases = (Vec::new(), Vec::new());
    for _ in 0..repeats {
        let clock = Instant::now();
        bases.0 = f4_with_options(&runtime, GREVLEX, &options).unwrap().0;
        seconds[0] = seconds[0].min(clock.elapsed().as_secs_f64());
        let clock = Instant::now();
        bases.1 = f4_with_options(&fixed, GREVLEX, &options).unwrap().0;
        seconds[1] = seconds[1].min(clock.elapsed().as_secs_f64());
    }
    assert_eq!(
        canonical(&bases.0, |c| widen(c.coefficients())),
        canonical(&bases.1, |c| c.coefficients().to_vec()),
        "GF({P}^{K}), {equations} equations in {N} variables"
    );
    (bases.0.len(), seconds)
}

#[test]
fn test_f4_agrees_with_the_const_generic_extension_fields() {
    // As many equations as variables gives a zero-dimensional basis; one more, the unit ideal.
    assert!(check_f4::<3, 2, 4, M3Pow2>(4, 11, 1).0 > 1);
    assert!(check_f4::<5, 3, 4, M5Pow3>(4, 12, 1).0 > 1);
    assert!(check_f4::<13, 4, 4, M13Pow4>(4, 13, 1).0 > 1);
    assert_eq!(check_f4::<13, 4, 4, M13Pow4>(5, 14, 1).0, 1);
    assert!(check_f4::<251, 4, 4, M251Pow4>(4, 15, 1).0 > 1);
    assert!(check_f4::<2, 8, 4, M2Pow8>(4, 16, 1).0 > 1);
}

/// A development timing, not a measurement: `cargo test --release --test runtime_extension --
/// --ignored --nocapture`.
#[test]
#[ignore = "prints a development timing"]
fn development_timing_of_f4_against_the_const_generic_field() {
    for (equations, seed) in [(6, 2358), (7, 2358)] {
        let (basis, [runtime, fixed]) = check_f4::<13, 4, 6, M13Pow4>(equations, seed, 5);
        println!(
            "GF(13^4), {equations} dense quadrics in 6 variables, basis of {basis}: runtime \
             {:.2} ms, const-generic {:.2} ms, ratio {:.2}",
            runtime * 1e3,
            fixed * 1e3,
            runtime / fixed
        );
    }
    let (basis, [runtime, fixed]) = check_f4::<2, 8, 6, M2Pow8>(6, 2358, 5);
    println!(
        "GF(2^8), 6 dense quadrics in 6 variables, basis of {basis}: runtime {:.2} ms, \
         const-generic {:.2} ms, ratio {:.2}",
        runtime * 1e3,
        fixed * 1e3,
        runtime / fixed
    );
    println!(
        "element bytes: runtime {}, GF(13^4) const-generic {}",
        std::mem::size_of::<R>(),
        std::mem::size_of::<Gf13Pow4>()
    );
}

fn numbers<'a>(tokens: impl Iterator<Item = &'a str>) -> Vec<u64> {
    tokens.map(|token| token.parse().unwrap()).collect()
}

/// Sage's records in fields the crate has no compiled modulus for.
#[test]
fn test_arithmetic_and_the_element_algebra_agree_with_sage() {
    let mut guard = None;
    let mut k = 0;
    let mut tally = [0usize; 7];
    for line in REFERENCE.lines().filter(|line| !line.starts_with('#')) {
        let mut tokens = line.split(' ');
        let record = tokens.next().unwrap();
        let values = numbers(tokens);
        let element = |i: usize| R::from_coefficients(&values[i * k..(i + 1) * k]);
        match record {
            "default" => {}
            "field" => {
                // Release the previous field's guard before taking the lock again.
                drop(guard.take());
                k = values[1] as usize;
                guard = Some(field(values[0], &values[2..]));
                assert_eq!(R::modulus(), Some(&values[2..]));
                assert_eq!(R::degree(), Some(k));
                tally[0] += 1;
            }
            "mul" => {
                assert_eq!(element(0) * element(1), element(2), "{line}");
                assert_eq!(element(1) * element(0), element(2), "{line}");
                tally[1] += 1;
            }
            "inv" => {
                assert_eq!(element(0).inverse(), element(1), "{line}");
                assert_eq!(R::one() / element(0), element(1), "{line}");
                tally[2] += 1;
            }
            "frobenius" => {
                assert_eq!(frobenius(&element(0)), element(1), "{line}");
                tally[3] += 1;
            }
            "trace" => {
                assert_eq!(absolute_trace(&element(0)), R::new(values[k]), "{line}");
                tally[4] += 1;
            }
            "norm" => {
                assert_eq!(absolute_norm(&element(0)), R::new(values[k]), "{line}");
                tally[5] += 1;
            }
            "minpoly" => {
                let ours: Vec<u64> = minimal_polynomial_in(&element(0))
                    .coefficients()
                    .iter()
                    .map(|c| {
                        let residue = c.prime_subfield_residue().expect("a prime-field element");
                        residue.first().copied().unwrap_or(0)
                    })
                    .collect();
                assert_eq!(ours, &values[k..], "{line}");
                tally[6] += 1;
            }
            other => panic!("unknown record {other}"),
        }
    }
    // Seven fields of 44 elements each; zero has no inverse.
    assert_eq!(tally, [7, 308, 301, 308, 308, 308, 308]);
}

#[test]
fn test_the_default_modulus_is_sages() {
    let mut defaults = 0;
    for line in REFERENCE
        .lines()
        .filter(|line| line.starts_with("default "))
    {
        let values = numbers(line.split(' ').skip(1));
        let (p, k) = (values[0], values[1] as usize);
        assert_eq!(
            R::default_modulus(p, k).as_deref(),
            Ok(&values[2..]),
            "{line}"
        );
        defaults += 1;
    }
    assert_eq!(defaults, 35);

    // Outside the Conway table the default is the crate's own `first_irreducible`, also where
    // Sage's search does not finish: no binomial of degree 5 is irreducible over GF(2^31 - 1).
    fn first<F: KnownOrder>(degree: usize) -> Vec<u64> {
        first_irreducible::<F>(degree as u32)
            .unwrap()
            .coefficients()
            .iter()
            .map(|c| c.word_residue().unwrap())
            .collect()
    }
    for degree in [1, 2, 4, 5, 6, 8] {
        assert_eq!(
            R::default_modulus(2_147_483_647, degree).unwrap(),
            first::<Mersenne31>(degree)
        );
    }
    type Zp101 = PrimeFieldElement64<101>;
    for degree in 1..=MAX_RUNTIME_EXTENSION_DEGREE {
        assert_eq!(
            R::default_modulus(101, degree).unwrap(),
            first::<Zp101>(degree)
        );
    }

    // Every default is accepted as a field.
    for (p, degree) in [
        (2, 8),
        (101, 5),
        (65537, 8),
        (2_147_483_647, 5),
        (2_147_483_647, 8),
    ] {
        let modulus = R::default_modulus(p, degree).unwrap();
        let _guard = field(p, &modulus);
        assert_eq!(R::characteristic(), Some(p as u32));
        let x = R::generator();
        assert_eq!(x * x.inverse(), R::one());
    }
    assert_eq!(
        R::default_modulus(4, 2),
        Err(ExtensionFieldError::Characteristic(ModulusError::NotPrime(
            4
        )))
    );
    assert_eq!(
        R::default_modulus(7, 0),
        Err(ExtensionFieldError::DegreeOutOfRange(0))
    );
    assert_eq!(
        R::default_modulus(7, 9),
        Err(ExtensionFieldError::DegreeOutOfRange(9))
    );
}

/// The modulus check accepts exactly the polynomials `is_irreducible` accepts.
#[test]
fn test_the_irreducibility_check_agrees_with_the_polynomial_layer() {
    fn check<F: KnownOrder>(p: u64, seed: u64, draws: usize) -> usize {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut irreducible = 0;
        for draw in 0..draws {
            let degree = 1 + draw % MAX_RUNTIME_EXTENSION_DEGREE;
            let mut modulus: Vec<u64> = (0..degree).map(|_| rng.gen_range(0..p)).collect();
            modulus.push(1);
            let coefficients: Vec<F> = modulus.iter().map(|c| F::new(*c)).collect();
            let expected = is_irreducible(&UnivariatePolynomial::new(&coefficients));
            let guard = LOCK.lock().unwrap_or_else(|e| e.into_inner());
            // SAFETY: the lock is held and no element is alive.
            let found = unsafe { R::replace_field(p, &modulus) };
            drop(guard);
            match found {
                Ok(()) => assert!(expected, "{modulus:?} over GF({p}) was accepted"),
                Err(error) => {
                    assert_eq!(error, ExtensionFieldError::NotIrreducible);
                    assert!(!expected, "{modulus:?} over GF({p}) was refused");
                }
            }
            irreducible += usize::from(expected);
        }
        irreducible
    }
    // About one monic polynomial in `degree` is irreducible, so both answers are well covered.
    assert!(check::<Zp2>(2, 1, 400) > 40);
    assert!(check::<PrimeFieldElement64<3>>(3, 2, 400) > 40);
    assert!(check::<Zp13>(13, 3, 400) > 40);
    assert!(check::<Mersenne31>(2_147_483_647, 4, 200) > 20);
}

#[test]
fn test_a_field_that_is_not_one_is_a_typed_error() {
    let _guard = field(13, &[1, 0, 0, 1, 1]);
    // SAFETY: the lock is held; a refused field writes nothing, and the one accepted call below
    // names the field already in force.
    let set = |p, modulus: &[u64]| unsafe { R::set_field(p, modulus) };
    let replace = |p, modulus: &[u64]| unsafe { R::replace_field(p, modulus) };

    for p in [0, 1, 1 << 31, 1 << 40] {
        let error = ExtensionFieldError::Characteristic(ModulusError::OutOfRange(p));
        assert_eq!(set(p, &[1, 0, 1]), Err(error.clone()));
        assert_eq!(replace(p, &[1, 0, 1]), Err(error));
    }
    assert_eq!(
        replace(15, &[1, 0, 1]),
        Err(ExtensionFieldError::Characteristic(ModulusError::NotPrime(
            15
        )))
    );
    assert_eq!(
        replace(13, &[]),
        Err(ExtensionFieldError::DegreeOutOfRange(0))
    );
    assert_eq!(
        replace(13, &[1]),
        Err(ExtensionFieldError::DegreeOutOfRange(0))
    );
    assert_eq!(
        replace(13, &[1, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        Err(ExtensionFieldError::DegreeOutOfRange(9))
    );
    assert_eq!(replace(13, &[1, 0, 2]), Err(ExtensionFieldError::NotMonic));
    assert_eq!(
        replace(13, &[1, 13, 1]),
        Err(ExtensionFieldError::CoefficientOutOfRange {
            index: 1,
            value: 13
        })
    );
    // x^2 - 1 = (x - 1)(x + 1), and x^4 + 4 = (x^2 + 2x + 2)(x^2 - 2x + 2) with no root.
    assert_eq!(
        replace(13, &[12, 0, 1]),
        Err(ExtensionFieldError::NotIrreducible)
    );
    assert_eq!(
        replace(13, &[4, 0, 0, 0, 1]),
        Err(ExtensionFieldError::NotIrreducible)
    );
    // A square of an irreducible quadratic: x^(p^k) = x fails, though it has no root.
    assert_eq!(
        replace(3, &[1, 0, 2, 0, 1]),
        Err(ExtensionFieldError::NotIrreducible)
    );

    // Every refusal left the field in force, and `set_field` accepts that field and no other.
    assert_eq!(R::characteristic(), Some(13));
    assert_eq!(R::modulus(), Some(&[1, 0, 0, 1, 1][..]));
    assert_eq!(set(13, &[1, 0, 0, 1, 1]), Ok(()));
    let already = ExtensionFieldError::AlreadySet {
        characteristic: 13,
        modulus: vec![1, 0, 0, 1, 1],
    };
    // The same characteristic and degree with another modulus is another field.
    let other = R::default_modulus(13, 4).unwrap();
    assert_ne!(other, [1, 0, 0, 1, 1]);
    assert_eq!(set(13, &other), Err(already.clone()));
    assert_eq!(set(7, &[3, 6, 1]), Err(already.clone()));
    assert!(already.to_string().contains("GF(13^4)"));
}

#[test]
fn test_text_forms_and_serialization() {
    let _guard = field(13, &[1, 0, 0, 1, 1]);
    let a = R::from_coefficients(&[5, 1, 0, 3]);
    assert_eq!(a.coefficients(), [5, 1, 0, 3]);
    assert_eq!(
        R::from_coefficients(&[18, 14]),
        R::from_coefficients(&[5, 1, 0, 0])
    );

    // The bracketed list, which `from_str` reads back, and a bare decimal index.
    assert_eq!(a.to_string(), "[5, 1, 0, 3]");
    assert_eq!(R::from_str("[5, 1, 0, 3]"), Ok(a));
    assert_eq!(R::from_str(" [18,14 , 0,16] "), Ok(a));
    assert!(R::from_str("[5, 1, 0]").is_err());
    assert!(R::from_str("[5, 1, 0, 3, 0]").is_err());
    assert!(R::from_str("[5, 1, 0, 3").is_err());
    assert_eq!(R::from_str("7"), Ok(R::new(7)));
    // 5 + 1*13 + 0*169 + 3*2197 = 6609; 13^4 = 28561 is past the field.
    assert_eq!(R::from_str("6609"), Ok(a));
    assert_eq!(R::element_at(6609), Some(a));
    assert!(R::from_str("28561").is_err());
    assert!(R::from_str("12a").is_err());
    assert!(R::from_str("").is_err());
    let mut rng = StdRng::seed_from_u64(7);
    for _ in 0..200 {
        let x = R::random(&mut rng);
        assert_eq!(R::from_str(&x.to_string()), Ok(x));
        assert_eq!(
            R::from_polynomial_str(&x.to_polynomial_string("a"), "a"),
            Ok(x)
        );
        assert_eq!(
            R::from_polynomial_str(&x.to_polynomial_string("zeta"), "zeta"),
            Ok(x)
        );
    }

    // A polynomial in a named generator.
    assert_eq!(a.to_polynomial_string("a"), "3*a^3 + a + 5");
    assert_eq!(R::zero().to_polynomial_string("a"), "0");
    assert_eq!(R::generator().to_polynomial_string("t"), "t");
    assert_eq!(
        R::from_coefficients(&[0, 0, 1]).to_polynomial_string("t"),
        "t^2"
    );
    let parse = |text| R::from_polynomial_str(text, "a");
    assert_eq!(parse("3*a^3 + a + 5"), Ok(a));
    assert_eq!(parse("5+a+3*a^3"), Ok(a));
    assert_eq!(parse("-8 + 14*a - 10*a^3"), Ok(a));
    assert_eq!(parse("0"), Ok(R::zero()));
    assert_eq!(parse("-a"), Ok(-R::generator()));
    // a^4 = -a^3 - 1, by the modulus.
    assert_eq!(parse("a^4"), Ok(R::from_coefficients(&[12, 0, 0, 12])));
    assert_eq!(parse("a^28560"), Ok(R::one()));
    // A coefficient wider than a word is reduced: this one is 1 modulo 13.
    assert_eq!(
        parse("123456789012345678901234567891*a"),
        Ok(R::generator())
    );
    for bad in ["", "+", "a+", "3*", "3**a", "a^", "b", "3a", "a a", "a^x"] {
        assert!(parse(bad).is_err(), "{bad:?} was read");
    }

    // The wire format is the eight residues, and anything a constructor would not make is
    // refused.
    let bytes = bincode::serialize(&a).unwrap();
    assert_eq!(
        bytes,
        bincode::serialize(&[5u32, 1, 0, 3, 0, 0, 0, 0]).unwrap()
    );
    assert_eq!(bincode::deserialize::<R>(&bytes).unwrap(), a);
    let unreduced = bincode::serialize(&[5u32, 13, 0, 3, 0, 0, 0, 0]).unwrap();
    assert!(bincode::deserialize::<R>(&unreduced).is_err());
    let too_long = bincode::serialize(&[5u32, 1, 0, 3, 1, 0, 0, 0]).unwrap();
    assert!(bincode::deserialize::<R>(&too_long).is_err());
}

#[test]
fn test_the_prime_subfield_and_the_orders() {
    let _guard = field(65537, &[3, 0, 0, 0, 0, 0, 0, 0, 1]);
    // 65537^8 is past a u128: the order is three limbs.
    assert_eq!(R::order_u128(), None);
    assert_eq!(R::order_limbs().len(), 3);
    assert_eq!(R::characteristic_u128(), Some(65537));
    assert_eq!(extension_degree::<R>(), 8);
    assert_eq!(R::new(65537 + 9).prime_subfield_residue(), Some(vec![9]));
    assert_eq!(R::zero().prime_subfield_residue(), Some(vec![]));
    assert_eq!(R::generator().prime_subfield_residue(), None);
    // The generator is a root of the modulus x^8 + 3.
    assert_eq!(R::generator().pow(8), -R::new(3));
    assert_eq!(conjugates(&R::generator()).len(), 8);
    let mut rng = StdRng::seed_from_u64(9);
    for _ in 0..50 {
        let x = R::random(&mut rng);
        if !x.is_zero() {
            assert_eq!(x * x.inverse(), R::one());
        }
        assert_eq!(
            absolute_trace(&x)
                .prime_subfield_residue()
                .map(|r| r.len() <= 1),
            Some(true)
        );
    }

    // Degree one is the prime field, with the generator the residue the modulus names.
    drop(_guard);
    let _guard = field(101, &[98, 1]);
    assert_eq!(R::order_u128(), Some(101));
    assert_eq!(R::generator(), R::new(3));
    assert_eq!(R::new(50) * R::new(3), R::new(49));
    assert_eq!(R::new(3).inverse(), R::new(34));
}
