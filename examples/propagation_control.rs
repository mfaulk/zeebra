//! Measure the cost of an opt-in propagation attempt before a complete solve (#1983).
//! Pass the one-row KoalaBear catalog from the research note.
use rand::{rngs::StdRng, SeedableRng};
use std::{hint::black_box, time::Instant};
use zeebra::{
    fields::KoalaBear as F,
    grobner::{
        benchmark_systems::katsura,
        external::corpus::dense_mq_instance,
        first_point::Complete,
        solve_one_with_options,
        transform::{propagation::propagate, satisfies},
        SolveOptions, SolveStrategy,
    },
    util::Json,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

fn measure<const N: usize>(name: &str, system: &[MultivariatePolynomial<N, F>]) {
    let options = SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm);
    for seed in 0..9 {
        let mut rng = StdRng::seed_from_u64(seed);
        let start = Instant::now();
        for _ in 0..1000 {
            black_box(propagate(black_box(system), 0, &mut rng));
        }
        let probe = start.elapsed().as_nanos() / 1000;
        let report = propagate(system, 0, &mut rng);
        assert!(matches!(report.outcome, Complete::Unknown(_)));
        let fixed = report.slice.unwrap().len();
        let start = Instant::now();
        let (point, _) = solve_one_with_options(system, &mut rng, &options).unwrap();
        let solve = start.elapsed().as_nanos();
        if let Some(point) = point {
            assert!(satisfies(system, &point));
        }
        println!("{name} {seed} {fixed} {probe} {solve}");
    }
}

fn main() {
    let mq = dense_mq_instance(
        6,
        0,
        F::order_limbs()[0],
        MonomialOrder::GradedReverseLexicographic,
        true,
    );
    let vars = std::array::from_fn(|i| mq.variables[i].as_str());
    let system: Vec<_> = mq
        .system
        .iter()
        .map(|p| MultivariatePolynomial::<6, F>::parse(p, vars).unwrap())
        .collect();
    measure("dense-mq", &system);
    measure("katsura", &katsura::<6, F>());
    let raw = std::fs::read_to_string(std::env::args_os().nth(1).expect("catalog")).unwrap();
    let catalog = Json::parse(&raw).unwrap();
    let row = &catalog.items()[0];
    assert_eq!(
        row.get("id").unwrap().as_str(),
        Some("pt-poseidon2-rf2-rp2-s0@koalabear")
    );
    let rounds: Vec<_> = row
        .get("equations")
        .unwrap()
        .items()
        .iter()
        .map(|p| {
            let terms: Vec<_> = p
                .items()
                .iter()
                .map(|t| {
                    let exponents = t.get("exponents").unwrap().items();
                    assert_eq!(exponents.len(), 20);
                    let powers: [u32; 20] = std::array::from_fn(|i| {
                        u32::try_from(exponents[i].as_int().unwrap()).unwrap()
                    });
                    let c = t.get("coefficient").unwrap().items()[0]
                        .as_str()
                        .unwrap()
                        .parse()
                        .unwrap();
                    (Monomial::<20>::new(&powers), F::new(c))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    measure("poseidon2", &rounds);
}
