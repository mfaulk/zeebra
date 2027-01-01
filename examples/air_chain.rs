//! Lower the coupled Plonky3 fixture (see tests/fixtures/air/README.md).
//! `air_chain DIRECTORY HEIGHT` writes the bound generators in msolve input format.
//! Add `--propagate` to time nine verified searches against the exported trace instead.

use std::{env, path::Path};
use zeebra::{fields::BabyBear, KnownOrder};

#[path = "support/air_chain_system.rs"]
mod air_chain_system;
use air_chain_system::{bound_chain, PUBLIC, WIDTH};

fn export<const N: usize>(directory: &Path, height: usize, measure: bool) {
    let (polynomials, witness) = bound_chain::<N>(directory, height);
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
        // Heights 5 to 8 (#2751) need the trace `export.rs --chain-rows 8` writes.
        Some("5") => export::<{ PUBLIC + 5 * WIDTH }>(directory, 5, measure),
        Some("6") => export::<{ PUBLIC + 6 * WIDTH }>(directory, 6, measure),
        Some("7") => export::<{ PUBLIC + 7 * WIDTH }>(directory, 7, measure),
        Some("8") => export::<{ PUBLIC + 8 * WIDTH }>(directory, 8, measure),
        _ => panic!("height must be 1 to 8"),
    }
}
