//! The coupled Plonky3 Poseidon2 chain, lowered and bound (see tests/fixtures/air/README.md).

use std::{fs, path::Path};
use zeebra::{
    air::{Air, ConstantForm, TraceShape},
    fields::BabyBear,
    r1cs::ImportLimits,
    FiniteField, Monomial, MultivariatePolynomial, One, Zero,
};

pub const WIDTH: usize = 298;
pub const PUBLIC: usize = 16;

/// The bound generators of the chain at `height` and the exported witness they vanish at.
/// `N` is `PUBLIC + height * WIDTH`.
pub fn bound_chain<const N: usize>(
    directory: &Path,
    height: usize,
) -> (Vec<MultivariatePolynomial<N, BabyBear>>, Vec<BabyBear>) {
    assert_eq!(N, PUBLIC + height * WIDTH);
    let limits = ImportLimits {
        max_wires: N + 1,
        max_constraints: 2_600, // 298 rows a height, to height 8
        max_products: 4_000_000,
        max_expanded_terms: 4_000_000,
        timeout: std::time::Duration::from_secs(300),
        ..ImportLimits::default()
    };
    let air = Air::<BabyBear>::parse(
        &fs::read_to_string(directory.join("poseidon2_chain.json")).expect("read the AIR export"),
        ConstantForm::Montgomery32,
        &limits,
    )
    .expect("parse the AIR export");
    let system = air
        .lower(
            &TraceShape {
                height,
                width: WIDTH,
                public_values: PUBLIC,
                preprocessed: vec![],
                periodic: vec![],
            },
            &limits,
        )
        .expect("lower the AIR");
    let trace: Vec<_> = fs::read_to_string(directory.join("poseidon2_chain.trace.txt"))
        .expect("read the Plonky3 trace")
        .lines()
        .map(|line| BabyBear::new(line.parse().expect("a trace cell")))
        .collect();
    // The pinned export has four rows; `export.rs --chain-rows 8` writes the rows heights 5 to 8 need.
    assert!(
        trace.len() >= height * WIDTH,
        "the trace has fewer rows than the height"
    );
    let expected_seed: Vec<_> = (0..PUBLIC as u64).map(BabyBear::new).collect();
    assert_eq!(trace[..PUBLIC], expected_seed);
    let witness = [&trace[..PUBLIC], &trace[..height * WIDTH]].concat();
    let mut polynomials = system
        .ccs()
        .expand_within::<N>(&limits)
        .expect("expand the AIR")
        .polynomials;
    // The first PUBLIC variables are the public values. Keep them in the catalog and bind them.
    for (i, value) in expected_seed.into_iter().enumerate() {
        polynomials.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(i, 1), BabyBear::one()),
            (Monomial::one(), -value),
        ]));
    }
    assert!(polynomials.iter().all(|p| p.eval(&witness).is_zero()));
    (polynomials, witness)
}
