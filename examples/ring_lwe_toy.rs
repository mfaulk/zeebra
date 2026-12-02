//! A toy ring-LWE instance in `Z_q[x]/(x^n + 1)`, recovered by solving a polynomial system (#1372).
//!
//! Ring-LWE publishes samples `(a, b = a·s + e)` with a secret `s` and errors `e` whose
//! coefficients are small. Here they lie in `{-1, 0, 1}`, so each coefficient `L_i(s)` of
//! `b - a·s` is a root of `t^3 - t`. That makes one cubic equation in the unknown coefficients of
//! `s` per coefficient of every sample, as in Arora and Ge's linearization. The secret's own
//! coefficients satisfy the same cubic. The system is zero-dimensional, and the true secret is
//! among its points.
//!
//! The products `a·s` go through ML-KEM's transform (`q = 3329`, `leaf = 2`). The matrix of
//! multiplication by `a` is read off it, one unit vector at a time. `n = 4` keeps the system to
//! four unknowns, far below any real parameter set: the example shows the modelling and makes no
//! claim about attacking one.
//!
//! ```text
//! cargo run --release --example ring_lwe_toy
//! ```

use std::sync::Arc;

use rand::{rngs::StdRng, RngCore, SeedableRng};

use zeebra::{
    fields::Zp3329, grobner::solve_zero_dimensional, FiniteField, MultivariatePolynomial,
    NegacyclicDomain, NegacyclicPolynomial,
};

type F = Zp3329;
const N: usize = 4;
const SAMPLES: usize = 2;
const NAMES: [&str; N] = ["s0", "s1", "s2", "s3"];

/// A coefficient drawn from `{-1, 0, 1}`.
fn small(rng: &mut StdRng) -> F {
    F::new(rng.next_u64() % 3) - F::new(1)
}

/// `t^3 - t` at `t`: zero exactly when `t` is in `{-1, 0, 1}`.
fn ternary(t: &MultivariatePolynomial<N, F>) -> MultivariatePolynomial<N, F> {
    &(t * &(t * t)) - t
}

/// The secret and the points of the system built from its samples.
fn recover(seed: u64) -> ([F; N], Vec<[F; N]>) {
    let mut rng = StdRng::seed_from_u64(seed);
    // Leaves of width 2 need a root of order 2n / 2 = 4; 17 has order 256 modulo 3329.
    let ring = Arc::new(NegacyclicDomain::new(F::new(17).pow(64), N, 2).expect("order 4"));
    let element = |coefficients: Vec<F>| NegacyclicPolynomial::new(ring.clone(), coefficients);
    let secret: Vec<F> = (0..N).map(|_| small(&mut rng)).collect();
    let s = element(secret.clone());

    let variable = |k: usize| MultivariatePolynomial::<N, F>::parse(NAMES[k], NAMES).unwrap();
    let mut system: Vec<MultivariatePolynomial<N, F>> =
        (0..N).map(|k| ternary(&variable(k))).collect();
    for _ in 0..SAMPLES {
        let a = element((0..N).map(|_| F::new(rng.next_u64())).collect());
        let e = element((0..N).map(|_| small(&mut rng)).collect());
        let b = &(&a * &s) + &e;
        // Column k of the matrix of multiplication by a is a · x^k.
        let columns: Vec<NegacyclicPolynomial<F>> = (0..N)
            .map(|k| {
                let mut unit = vec![F::new(0); N];
                unit[k] = F::new(1);
                &a * &element(unit)
            })
            .collect();
        for i in 0..N {
            // L_i(s) = b_i - sum_k (a · x^k)_i s_k, which is e_i at the secret.
            let mut l =
                MultivariatePolynomial::<N, F>::parse(&b.coefficients()[i].to_string(), NAMES)
                    .unwrap();
            for (k, column) in columns.iter().enumerate() {
                l = &l - &(&variable(k) * column.coefficients()[i]);
            }
            system.push(ternary(&l));
        }
    }
    let points = solve_zero_dimensional(&system, &mut rng).expect("the system is zero-dimensional");
    (secret.try_into().unwrap(), points)
}

fn main() {
    let (secret, points) = recover(1372);
    println!("secret coefficients: {:?}", secret.map(|c| c.to_string()));
    println!("points of the system: {}", points.len());
    for point in &points {
        let marker = if *point == secret {
            "  <- the secret"
        } else {
            ""
        };
        println!("  {:?}{}", point.map(|c| c.to_string()), marker);
    }
    assert!(points.contains(&secret), "the secret solves the system");
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_the_secret_is_a_point_of_the_system() {
        for seed in 0..4 {
            let (secret, points) = super::recover(seed);
            assert!(points.contains(&secret), "seed {seed}");
        }
    }
}
