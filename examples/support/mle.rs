//! #1370. Inputs are immutable for both arms. Include the copy needed for Zeebra's
//! in-place folds, just as ark-poly's fix_variables copies the input table.
use super::{random_vec, row, z, zs, FromLimbs, LARGE, LARGE_ROUNDS, ROUNDS};
use ark_ff::PrimeField;
use ark_poly::{DenseMultilinearExtension as Ark, MultilinearExtension, Polynomial};
use rand::{rngs::StdRng, SeedableRng};
use std::hint::black_box;
use zeebra::{
    eq_table, hypercube_product_sum, sumcheck_fold, sumcheck_round,
    DenseMultilinearExtension as Zb, UnivariatePolynomial,
};

// ark-poly provides the tables and fixing/evaluation. These three operations
// have no direct ark-poly API, so use explicit arithmetic on ark-ff elements.
fn weights<A: PrimeField>(point: &[A]) -> Vec<A> {
    let mut table = Vec::with_capacity(1 << point.len());
    table.push(A::ONE);
    for &r in point {
        for i in 0..table.len() {
            let high = r * table[i];
            table[i] -= high;
            table.push(high);
        }
    }
    table
}

fn product_sum<A: PrimeField>([f, g]: &[Ark<A>; 2]) -> A {
    f.iter().zip(g.iter()).map(|(&x, &y)| x * y).sum()
}

// Sum (a + bX)(c + dX) over the remaining Boolean variables.
fn quadratic<A: PrimeField>([f, g]: &[Ark<A>; 2]) -> [A; 3] {
    let mut coeff = [A::ZERO; 3];
    for (x, y) in f
        .evaluations
        .as_chunks::<2>()
        .0
        .iter()
        .zip(g.evaluations.as_chunks::<2>().0)
    {
        let (a, b) = (x[0], x[1] - x[0]);
        let (c, d) = (y[0], y[1] - y[0]);
        coeff[0] += a * c;
        coeff[1] += a * d + b * c;
        coeff[2] += b * d;
    }
    coeff
}

pub(super) fn compare<Z: FromLimbs, A: PrimeField>(field: &str, k: u32, timed: bool) {
    let n = k as usize;
    let mut rng = StdRng::seed_from_u64(1370 + u64::from(k));
    let ark: [Ark<A>; 2] =
        std::array::from_fn(|_| Ark::from_evaluations_vec(n, random_vec(1 << n, &mut rng)));
    let zb = ark
        .each_ref()
        .map(|f| Zb::<Z>::from_evaluations(zs(&f.evaluations)).unwrap());
    let point = random_vec::<A>(n, &mut rng);
    let challenge = zs::<Z, _>(&point);
    let convert_table = |v: Vec<A>| zs::<Z, _>(&v);
    let prefix = n.div_ceil(2);
    let size = format!("2^{k}");
    let rounds = if k >= LARGE { LARGE_ROUNDS } else { ROUNDS };

    // Use exactly the same expressions for checks and timing. Conversion of
    // the oracle output to canonical Zeebra elements is outside both timers.
    macro_rules! compare_row {
        ($name:literal, $left:expr, $right:expr, $convert:expr) => {{
            let left = || $left;
            let right = || $right;
            assert_eq!(left(), ($convert)(right()), "{} {} {}", field, $name, size);
            if timed {
                row(
                    field,
                    $name,
                    &size,
                    rounds,
                    1,
                    || {
                        black_box(left());
                    },
                    || {
                        black_box(right());
                    },
                );
            }
        }};
    }
    compare_row!(
        "mle_eval",
        black_box(&zb[0]).evaluate(&challenge),
        black_box(&ark[0]).evaluate(&point),
        z::<Z, A>
    );
    compare_row!(
        "mle_fix",
        {
            let mut f = black_box(&zb[0]).clone();
            f.fix_variables(&challenge[..prefix]);
            f.into_evaluations()
        },
        black_box(&ark[0])
            .fix_variables(&point[..prefix])
            .evaluations,
        convert_table
    );
    compare_row!(
        "mle_eq",
        eq_table(black_box(&challenge)),
        weights(black_box(&point)),
        convert_table
    );
    compare_row!(
        "mle_product_sum",
        hypercube_product_sum(black_box(&zb)),
        product_sum(black_box(&ark)),
        z::<Z, A>
    );
    compare_row!(
        "mle_round",
        sumcheck_round(black_box(&zb)),
        quadratic(black_box(&ark)),
        |c: [A; 3]| UnivariatePolynomial::<Z>::new(&zs(&c))
    );
    compare_row!(
        "mle_fold",
        {
            let mut factors = black_box(&zb).clone();
            sumcheck_fold(&mut factors, challenge[0]);
            factors.map(Zb::into_evaluations)
        },
        black_box(&ark)
            .each_ref()
            .map(|f| f.fix_variables(&point[..1]).evaluations),
        |tables: [Vec<A>; 2]| tables.map(convert_table)
    );
}

#[cfg(test)]
mod tests {
    use super::super::*;

    #[test]
    fn multilinear_rows_agree_including_the_last_fold() {
        for k in [1, 3, 8] {
            mle::compare::<PrimeFieldElement256<Bn254FrModulus>, ArkBn254Fr>("bn254_fr", k, false);
            mle::compare::<BabyBear, ArkBabyBear>("babybear/fp64", k, false);
            mle::compare::<BabyBear, ArkBabyBearSmall>("babybear/smallfp", k, false);
        }
    }
}
