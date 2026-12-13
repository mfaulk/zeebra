//! Lower the coupled Plonky3 fixture (see tests/fixtures/air/README.md).
//! `air_chain DIRECTORY HEIGHT` writes the bound generators in msolve input format.
//! Add `--propagate` to time nine verified searches against the exported trace instead.

use std::{env, fs, path::Path};
use zeebra::{
    air::{Air, ConstantForm, TraceShape},
    fields::BabyBear,
    r1cs::ImportLimits,
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial, One, Zero,
};

const WIDTH: usize = 298;
const PUBLIC: usize = 16;

fn export<const N: usize>(directory: &Path, height: usize, measure: bool) {
    let limits = ImportLimits {
        max_wires: N + 1,
        max_constraints: 1_300,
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
    assert_eq!(trace.len(), 4 * WIDTH);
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
    if measure {
        use rand::{rngs::StdRng, SeedableRng};
        use zeebra::grobner::{first_point::Complete, transform::propagation::propagate};
        let mut rng = StdRng::seed_from_u64(1983);
        for _ in 0..9 {
            let started = std::time::Instant::now();
            let report = propagate(&polynomials, 0, &mut rng);
            let elapsed = started.elapsed();
            let Complete::Found(point) = report.outcome else {
                panic!(
                    "propagation stopped after {} assignments",
                    report.slice.map_or(0, |s| s.len())
                );
            };
            assert_eq!(point.point().as_slice(), witness);
            println!(
                "{N} variables, {} forks, {} ns",
                report.forks,
                elapsed.as_nanos()
            );
        }
        return;
    }
    let variables: Vec<_> = (0..N).map(|i| format!("x_{i}")).collect();
    println!("{}", variables.join(","));
    println!("{}", BabyBear::order_limbs()[0]);
    let generators: Vec<_> = polynomials.iter().map(ToString::to_string).collect();
    println!("{}", generators.join(",\n"));
}

fn main() {
    let mut args: Vec<_> = env::args_os().skip(1).collect();
    let measure = args.last().is_some_and(|arg| arg == "--propagate");
    if measure {
        args.pop();
    }
    let [directory, height] = args.as_slice() else {
        panic!("usage: air_chain DIRECTORY HEIGHT [--propagate]");
    };
    let directory = Path::new(directory);
    match height.to_str() {
        Some("1") => export::<{ PUBLIC + WIDTH }>(directory, 1, measure),
        Some("2") => export::<{ PUBLIC + 2 * WIDTH }>(directory, 2, measure),
        Some("3") => export::<{ PUBLIC + 3 * WIDTH }>(directory, 3, measure),
        Some("4") => export::<{ PUBLIC + 4 * WIDTH }>(directory, 4, measure),
        _ => panic!("height must be 1, 2, 3 or 4"),
    }
}
