//! #2430: Zeebra's bivariate resultant route on the family S/4 CICO-2 pair of *A Better
//! Bivariate Resultant Attack on Round-Reduced Poseidon* (ePrint 2026/1905, ToSC 2026(4),
//! Table 3 row R_P = 4): two dense bivariate polynomials of total degree 729 over
//! `2^31 - 2^24 + 1` with the two base-field points the paper reports. The pair is the same
//! instance `docs/research/2429-dixon-resultants.md` §5 expands; the expansion script is a
//! scratch script, not part of this repository.
//!
//! ```text
//! cargo run --release --features research-work --example bivariate_villard_row -- \
//!     <pair.txt> [--workers W]
//! ```
//!
//! `pair.txt` is flat: the term count of `f`, then `i j c` per term (exponent of x, exponent of
//! y, coefficient), then the same for `g`.
//!
//! Two arms, both with the Euclidean kernel and early termination — the configuration the M47
//! re-cost (`docs/research/2480-resultant-recost.md`) ranks as the best available today:
//! `bivariate_resultant_reference_with` for the eliminant and its stage walls plus its values at
//! the first five field points (the up-to-a-unit comparison against the paper's code), and
//! `resultant_points` for the full route to a point. Development figures: laptop, unpinned.
use std::fs;
use std::time::Instant;

use rand::{prelude::StdRng, SeedableRng};
use zeebra::{
    fields::KoalaBear,
    grobner::resultant::{
        bivariate_resultant_reference_with, resultant_points, DeterminantKernel,
        EarlyTermination, ResultantOptions, ResultantPointOptions, ResultantPoints,
    },
    FiniteField, Monomial, MultivariatePolynomial, Polynomial,
};

type F = KoalaBear;

/// The two points Table 3's paper reports for R_P = 4.
const EXPECTED: [[u64; 2]; 2] = [[43_376_031, 606_202_941], [1_127_778_097, 592_194_703]];

fn main() {
    let mut args = std::env::args().skip(1);
    let path = args.next().expect("pair file path");
    let mut workers = 1;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--workers" => {
                workers = args
                    .next()
                    .and_then(|w| w.parse::<usize>().ok())
                    .expect("a worker count");
            }
            other => panic!("unknown argument {other}"),
        }
    }
    assert!(workers >= 1);

    let text = fs::read_to_string(&path).expect("pair file");
    let mut numbers = text.split_whitespace().map(|t| t.parse::<u64>().expect("integer"));
    let mut read_poly = || -> MultivariatePolynomial<2, F> {
        let count = numbers.next().expect("term count") as usize;
        let mut terms = Vec::with_capacity(count);
        for _ in 0..count {
            let i = numbers.next().expect("x exponent") as u32;
            let j = numbers.next().expect("y exponent") as u32;
            let c = numbers.next().expect("coefficient");
            terms.push((Monomial::<2>::new(&[i, j]), F::new(c)));
        }
        MultivariatePolynomial::new(&terms)
    };
    let pair = vec![read_poly(), read_poly()];
    println!(
        "pair: {} and {} terms, degrees {} and {}",
        pair[0].terms().len(),
        pair[1].terms().len(),
        pair[0].degree(),
        pair[1].degree(),
    );

    let options = ResultantOptions {
        concurrency: workers,
        kernel: DeterminantKernel::Euclidean,
        early_termination: Some(EarlyTermination::default()),
        ..ResultantOptions::default()
    };

    // Arm 1: the eliminant itself, with stage walls and the first five values. The paper's
    // resultant eliminates x, so its eliminant is in y: eliminate variable 0 here.
    let start = Instant::now();
    let (eliminant, stages) =
        bivariate_resultant_reference_with(&pair[0], &pair[1], 0, options).expect("the eliminant");
    let eliminant_wall = start.elapsed();
    println!(
        "eliminant degree: {}, matrix order: {}, samples: {}, workers: {}",
        eliminant.degree(),
        stages.matrix_order,
        stages.samples,
        stages.concurrency
    );
    println!(
        "sampling: {:?}, interpolation: {:?}, validation: {:?}, eliminant wall: {:?}",
        stages.sampling, stages.interpolation, stages.validation, eliminant_wall
    );
    let values: Vec<u64> = (0..5)
        .map(|y| eliminant.eval(&F::new(y as u64)).value() as u64)
        .collect();
    println!("eliminant at y = 0..5: {values:?}");

    // Arm 2: the route to a point.
    let point_options = ResultantPointOptions::default()
        .with_resultant(options)
        .eliminating(1);
    let start = Instant::now();
    let report = resultant_points(&pair, &point_options, &mut StdRng::seed_from_u64(1))
        .expect("the route");
    let wall = start.elapsed();

    match &report.outcome {
        ResultantPoints::Verified(points) => {
            let as_u64: Vec<[u64; 2]> = points
                .iter()
                .map(|p| [p[0].value() as u64, p[1].value() as u64])
                .collect();
            let mut sorted = as_u64.clone();
            sorted.sort_unstable();
            let mut expected = EXPECTED.to_vec();
            expected.sort_unstable();
            println!("points: {sorted:?}");
            println!("match paper's R_P = 4 solutions: {}", sorted == expected);
        }
        other => println!("outcome: {other:?}"),
    }
    if let Some(stages) = &report.stages {
        println!(
            "matrix order: {}, samples: {}, workers: {}",
            stages.matrix_order, stages.samples, stages.concurrency
        );
        println!(
            "sampling: {:?}, interpolation: {:?}, validation: {:?}",
            stages.sampling, stages.interpolation, stages.validation
        );
    }
    println!(
        "roots: {}, empty fibres: {}, candidates: {}, rejected: {}, verified: {}",
        report.counts.roots,
        report.counts.empty_fibres,
        report.counts.candidates,
        report.counts.rejected,
        report.counts.verified
    );
    println!(
        "root finding: {:?}, back-substitution: {:?}, verification: {:?}",
        report.counts.root_finding, report.counts.back_substitution, report.counts.verification
    );
    println!("route wall: {wall:?}");
}
