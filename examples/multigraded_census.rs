//! #1986. Homogeneous controls for the multigraded Hilbert study.
//! Emit one JSON object per system, including the original coefficients, for independent replay.
//! Run with `cargo run --example multigraded_census`.

use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::{
    fields::Zp32003 as F,
    grobner::{
        bilinear_census::bidegree_census,
        planning::{multigrading, BlockSplit},
        F4Options,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

// Two variables per block. Take every monomial of the prescribed multidegree.
fn support(degrees: &[u32]) -> Vec<Vec<u32>> {
    let mut terms = vec![Vec::new()];
    for &d in degrees {
        terms = terms
            .into_iter()
            .flat_map(|prefix| {
                (0..=d).map(move |a| {
                    let mut term = prefix.clone();
                    term.extend([a, d - a]);
                    term
                })
            })
            .collect();
    }
    terms
}

fn run<const N: usize>(degrees: &[u32], equations: usize, seed: u64) {
    assert_eq!(N, 2 * degrees.len());
    let split = BlockSplit::new((0..N).map(|i| i / 2).collect()).unwrap();
    let terms = support(degrees);
    let mut rng = StdRng::seed_from_u64(seed);
    let coefficients: Vec<Vec<u64>> = (0..equations)
        .map(|_| terms.iter().map(|_| rng.gen_range(1..32003)).collect())
        .collect();
    let system: Vec<MultivariatePolynomial<N, F>> = coefficients
        .iter()
        .map(|row| {
            let pairs: Vec<_> = terms
                .iter()
                .zip(row)
                .map(|(e, &c)| (F::new(c), Monomial::new(e)))
                .collect();
            MultivariatePolynomial::new(&pairs)
        })
        .collect();
    let degree: Vec<_> = degrees.iter().copied().map(u64::from).collect();
    assert!(multigrading(&system, &split)
        .unwrap()
        .all_homogeneous_of(&degree));
    let (basis, _, census) =
        bidegree_census(&system, &split, ORDER, &F4Options::conventional()).unwrap();
    let mut leads: Vec<_> = basis
        .iter()
        .map(|p| p.leading_monomial(ORDER).exponents().to_vec())
        .collect();
    leads.sort();
    let mut blocks = Vec::new();
    for (i, batch) in census.batches().iter().enumerate() {
        assert!(batch.block_diagonal());
        assert_eq!(
            batch.rows,
            batch.blocks.iter().map(|b| b.rows).sum::<usize>()
        );
        assert_eq!(
            batch.nonzeros,
            batch.blocks.iter().map(|b| b.nonzeros).sum::<usize>()
        );
        for block in &batch.blocks {
            let mut row = vec![
                i as u64,
                batch.degree,
                block.rows as u64,
                block.columns as u64,
            ];
            row.extend(&block.multidegree);
            blocks.push(row);
        }
    }
    println!(
        "{{\"seed\":{seed},\"degree\":{degrees:?},\"terms\":{terms:?},\"coefficients\":{coefficients:?},\"leads\":{leads:?},\"blocks\":{blocks:?}}}"
    );
}

fn main() {
    for seed in 1..=3 {
        run::<4>(&[1, 1], 3, seed);
        run::<4>(&[2, 1], 3, seed);
        run::<6>(&[1, 1, 1], 4, seed);
        run::<8>(&[1, 1, 1, 1], 5, seed);
    }
}
