//! #1987. prepare.py appends the unchanged #1850 generators.
use rand::{rngs::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{BinaryFieldElement, Gf256Mq, KnownOrder, Zp31 as F},
    grobner::{
        benchmark_systems::{bilinear, BilinearSpec},
        sigf4::{sig_f4_reported, SigF4Options},
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

fn run<const N: usize, K: FiniteField>(system: Vec<MultivariatePolynomial<N, K>>, k: usize) {
    println!("input {N} {k}");
    for p in &system {
        println!("poly");
        let mut terms: Vec<_> = p.terms().iter().collect();
        terms.sort_by_key(|(m, _)| **m);
        for (m, c) in terms {
            println!("t {c} {:?}", m.exponents());
        }
    }
    let (basis, stats) = sig_f4_reported(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        &SigF4Options::default(),
    );
    let basis = basis.unwrap();
    println!(
        "end {} {} {} {}",
        basis.len(),
        stats.zero_rows,
        stats.products_on_zero_rows,
        stats.coefficient_products
    );
}

fn balanced<const N: usize>(k: usize, affine: bool) {
    let spec = BilinearSpec {
        x_variables: k,
        equations: if affine { N } else { N - 2 },
        affine,
        support_per_mille: 1000,
        perturbation: 0,
        planted: affine,
        seed: 1,
    };
    run(bilinear::<N, F>(&spec).generators, k);
}

fn main() {
    let name = std::env::args().nth(1).unwrap();
    let affine = name.ends_with("-a");
    match name.as_str() {
        "5x5-a" | "5x5-h" => balanced::<10>(5, affine),
        "6x6-a" | "6x6-h" => balanced::<12>(6, affine),
        "7x7-a" | "7x7-h" => balanced::<14>(7, affine),
        "4x12-a" | "4x12-h" => balanced::<16>(4, affine),
        "ks-m6-n6-k5-r3-s1-gf16" => {
            run(
                kipnis_shamir::<14, BinaryFieldElement<0b1_0011>>(6, 6, 5, 3, 1).0,
                5,
            );
        }
        "ks-m6-n6-k5-r3-s1-gf256" => {
            run(kipnis_shamir::<14, Gf256Mq>(6, 6, 5, 3, 1).0, 5);
        }
        "mq" => run(dense_mq::<10, F>(20, 1).0, 5),
        _ => {
            let v: Vec<usize> = name
                .split('-')
                .skip(1)
                .map(|x| x[1..].parse().unwrap())
                .collect();
            let [m, n, k, r, seed] = v.try_into().unwrap();
            macro_rules! ks {
                ($($d:literal),*)=>{match k+r*(n-r){
                    $($d=>run(kipnis_shamir::<$d,F>(m,n,k,r,seed as u64).0,k),)*
                    _=>panic!("unexpected dimension"),
                }}
            }
            ks!(8, 10, 14, 16, 19, 20, 21)
        }
    }
}
