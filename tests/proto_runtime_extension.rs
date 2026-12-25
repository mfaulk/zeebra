//! PROTOTYPE for #2358: a process-state `GF(p^k)` through F4 unchanged, against the const-generic
//! `ExtensionFieldElement`.

use std::time::Instant;

use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::fields::runtime_extension::RuntimeExtensionField;
use zeebra::fields::Gf13Pow4;
use zeebra::grobner::{f4_with_options, F4Options};
use zeebra::{FiniteField, Monomial, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const N: usize = 6;

/// Dense quadrics in `N` variables with seeded coefficients, as coefficient vectors.
fn system(equations: usize) -> Vec<Vec<(Vec<u32>, [u32; 4])>> {
    let mut rng = StdRng::seed_from_u64(2358);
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
                .map(|m| (m.clone(), std::array::from_fn(|_| rng.gen_range(0..13))))
                .collect()
        })
        .collect()
}

fn build<F: FiniteField>(
    system: &[Vec<(Vec<u32>, [u32; 4])>],
    element: impl Fn([u32; 4]) -> F,
) -> Vec<MultivariatePolynomial<N, F>> {
    system
        .iter()
        .map(|terms| {
            let terms: Vec<(Monomial<N>, F)> = terms
                .iter()
                .map(|(m, c)| (Monomial::new(m), element(*c)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn canonical<F: FiniteField>(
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

#[test]
fn test_f4_over_a_runtime_extension_agrees_with_the_const_generic_one() {
    // x^4 + x^3 + 1 over GF(13), `Modulus13Pow4`.
    // SAFETY: this test binary has one test, and it sets the field before using it.
    unsafe { RuntimeExtensionField::replace_field(13, &[1, 0, 0, 1]) };

    let mut rng = StdRng::seed_from_u64(1);
    for _ in 0..2000 {
        let (a, b): ([u32; 4], [u32; 4]) = (
            std::array::from_fn(|_| rng.gen_range(0..13)),
            std::array::from_fn(|_| rng.gen_range(0..13)),
        );
        let (x, y) = (
            RuntimeExtensionField::from_coefficients(&a),
            RuntimeExtensionField::from_coefficients(&b),
        );
        let (u, v) = (Gf13Pow4::new(a.map(u64::from)), Gf13Pow4::new(b.map(u64::from)));
        let same = |r: RuntimeExtensionField, c: Gf13Pow4| {
            r.coefficients()[..4].iter().map(|&w| u64::from(w)).eq(c.coefficients().iter().copied())
        };
        assert!(same(x + y, u + v) && same(x - y, u - v) && same(x * y, u * v));
        if b != [0; 4] {
            assert!(same(x / y, u / v));
        }
    }

    let options = F4Options::default();
    for equations in [N, N + 1] {
        let raw = system(equations);
        let runtime = build(&raw, |c| RuntimeExtensionField::from_coefficients(&c));
        let fixed = build(&raw, |c| Gf13Pow4::new(c.map(u64::from)));
        let mut seconds = [f64::MAX; 2];
        let mut bases = (Vec::new(), Vec::new());
        for _ in 0..3 {
            let clock = Instant::now();
            bases.0 = f4_with_options(&runtime, GREVLEX, &options).unwrap().0;
            seconds[0] = seconds[0].min(clock.elapsed().as_secs_f64());
            let clock = Instant::now();
            bases.1 = f4_with_options(&fixed, GREVLEX, &options).unwrap().0;
            seconds[1] = seconds[1].min(clock.elapsed().as_secs_f64());
        }
        assert_eq!(
            canonical(&bases.0, |c| c.coefficients()[..4].iter().map(|&w| u64::from(w)).collect()),
            canonical(&bases.1, |c| c.coefficients().to_vec()),
        );
        println!(
            "PROTO-EXT equations={} basis={} runtime={:.4}s const_generic={:.4}s ratio={:.2} element_bytes={}/{}",
            equations,
            bases.0.len(),
            seconds[0],
            seconds[1],
            seconds[0] / seconds[1],
            std::mem::size_of::<RuntimeExtensionField>(),
            std::mem::size_of::<Gf13Pow4>(),
        );
    }
}
