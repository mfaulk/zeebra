//! Fill-gated affine projection before a point solve, against the untransformed solve (#1978).
//!
//! cargo run --release --example projection_point -- sat REPS
//! cargo run --release --example projection_point -- air DIRECTORY HEIGHT REPS
//! cargo run --release --example projection_point -- control CICO_CATALOG
//!
//! `sat` is `docs/research/sat-and-algebra.md` §4's planted GF(2) rows, with field equations, under
//! the default `SolveOptions`. `air` lowers the coupled Plonky3 chain (`tests/fixtures/air/README.md`)
//! with its public values bound, under grevlex F4 then FGLM. Arms are `plain` (the untransformed
//! solve), `blind` (every affine generator substituted) and `gated` at each growth factor, run in
//! rotating order; every point is checked against the original generators. `sat` adds
//! `s4-projected`, §4's own form: eliminate on the raw system, project, add field equations.
//! `control` times the wrapper's probe against a complete solve on dense MQ and Poseidon2 CICO,
//! which have nothing affine.

use rand::{rngs::StdRng, Rng, SeedableRng};
use std::{env, fs, hint::black_box, path::Path, time::Instant};
use zeebra::{
    air::{Air, ConstantForm, TraceShape},
    fields::{BabyBear, KoalaBear, Zp2},
    grobner::{
        external::corpus::dense_mq_instance,
        field_equations::with_field_equations,
        first_point::Complete,
        solve_one_with_outcome,
        transform::{
            eliminate_affine, has_affine_generator, satisfies, solve_one_projected, FillGate,
        },
        SolveOptions, SolveOutcome, SolveStrategy,
    },
    r1cs::ImportLimits,
    util::Json,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial, One, Zero,
};

const GROWTH: [f64; 3] = [1.0, 1.25, 2.0];

fn ms(d: std::time::Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

/// One timed arm: wall milliseconds and a label for what it returned.
fn arm<const N: usize, F: KnownOrder>(
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    seed: u64,
) -> (f64, String) {
    let mut rng = StdRng::seed_from_u64(seed);
    let start = Instant::now();
    if name == "plain" {
        let outcome = solve_one_with_outcome(system, &mut rng, options);
        let wall = ms(start.elapsed());
        return match outcome {
            Ok((SolveOutcome::Point(p), _)) => {
                assert!(satisfies(system, &p));
                (wall, "point".into())
            }
            Ok((other, _)) => (wall, format!("{other:?}")),
            Err(e) => (wall, format!("refused: {e:?}")),
        };
    }
    let gate = match name {
        "blind" => FillGate::unbounded(),
        _ => FillGate {
            max_growth: name.trim_start_matches("gated-").parse().unwrap(),
        },
    };
    let solved = solve_one_projected(system, &gate, options, &mut rng);
    let wall = ms(start.elapsed());
    let label = match &solved.outcome {
        Complete::Found(p) => {
            assert!(satisfies(system, p.point()));
            "point".to_string()
        }
        Complete::Unknown(_) => format!("refused: {:?}", solved.error),
        other => format!("{other:?}"),
    };
    let routes = solved
        .routes
        .map(|(a, b)| format!(" route {a:?} -> {b:?}"))
        .unwrap_or_default();
    (
        wall,
        format!(
            "{label}; eliminated {}, terms {} -> {}, transform {:.1} ms{routes}",
            solved.eliminated,
            solved.terms_before,
            solved.terms_after,
            ms(solved.transform)
        ),
    )
}

fn arms() -> Vec<String> {
    let mut names = vec!["plain".to_string(), "blind".to_string()];
    names.extend(GROWTH.iter().map(|g| format!("gated-{g}")));
    names
}

/// Run every arm `reps` times in rotating order and print the minimum per arm.
fn compare<const N: usize, F: KnownOrder>(
    label: &str,
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    reps: usize,
) {
    let names = arms();
    let mut best = vec![f64::INFINITY; names.len()];
    let mut notes = vec![String::new(); names.len()];
    for rep in 0..reps {
        for k in 0..names.len() {
            let i = (k + rep) % names.len();
            let (wall, note) = arm(&names[i], system, options, rep as u64);
            best[i] = best[i].min(wall);
            notes[i] = note;
        }
    }
    for (i, name) in names.iter().enumerate() {
        println!(
            "{label} | {name} | {:.1} | {:.3} | {}",
            best[i],
            best[i] / best[0],
            notes[i]
        );
    }
}

/// `sat_algebra`'s planted rows: `n - k` random quadratics and `k` affine forms over GF(2).
/// Returned without field equations.
fn planted<const N: usize>(seed: u64, quadratics: usize) -> Vec<MultivariatePolynomial<N, Zp2>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let bit = |rng: &mut StdRng| {
        if rng.gen_bool(0.5) {
            Zp2::one()
        } else {
            Zp2::zero()
        }
    };
    let plant: [Zp2; N] = std::array::from_fn(|_| bit(&mut rng));
    let mut system = Vec::new();
    for index in 0..N {
        let mut terms = Vec::new();
        for i in 0..N {
            if index >= quadratics {
                if rng.gen_bool(0.5) {
                    terms.push((Monomial::univariate(i, 1), Zp2::one()));
                }
                continue;
            }
            for j in i..N {
                if rng.gen_bool(0.5) {
                    let mut exponents = [0u32; N];
                    exponents[i] += 1;
                    exponents[j] += 1;
                    terms.push((Monomial::new(&exponents), Zp2::one()));
                }
            }
        }
        let mut polynomial = MultivariatePolynomial::new(&terms);
        let value = polynomial.eval(&plant);
        polynomial += MultivariatePolynomial::new(&[(Monomial::one(), Zp2::zero() - value)]);
        system.push(polynomial);
    }
    assert!(satisfies(&system, &plant));
    system
}

/// §4's own blind arm: eliminate on the raw system, project to `M` variables, then add field
/// equations for the survivors only.
fn section4<const N: usize, const M: usize>(label: &str, seed: u64, reps: usize) {
    let raw = planted::<N>(seed, M);
    let closed = with_field_equations(&raw).expect("GF(2) has an order");
    let mut best = f64::INFINITY;
    let mut note = String::new();
    for rep in 0..reps {
        let start = Instant::now();
        let (remaining, record) = eliminate_affine(&raw);
        let projected = record
            .project::<M>(&remaining)
            .expect("one variable per form");
        let projected = with_field_equations(&projected).expect("GF(2) has an order");
        let outcome = solve_one_with_outcome(
            &projected,
            &mut StdRng::seed_from_u64(rep as u64),
            &SolveOptions::default(),
        );
        best = best.min(ms(start.elapsed()));
        note = match outcome {
            Ok((SolveOutcome::Point(p), _)) => {
                assert!(satisfies(&closed, &record.lift(&p).expect("M survivors")));
                "point".into()
            }
            Ok((other, _)) => format!("{other:?}"),
            Err(e) => format!("refused: {e:?}"),
        };
    }
    println!("{label} | s4-projected | {best:.1} | - | {note}");
}

fn sat(reps: usize) {
    let options = SolveOptions::default();
    for seed in 1..=5 {
        let label = format!("n=16 seed {seed}");
        let closed = with_field_equations(&planted::<16>(seed, 12)).expect("GF(2) has an order");
        compare(&label, &closed, &options, reps);
        section4::<16, 12>(&label, seed, reps);
    }
    for seed in 1..=5 {
        let label = format!("n=20 seed {seed}");
        let closed = with_field_equations(&planted::<20>(seed, 15)).expect("GF(2) has an order");
        compare(&label, &closed, &options, reps);
        section4::<20, 15>(&label, seed, reps);
    }
}

const WIDTH: usize = 298;
const PUBLIC: usize = 16;

fn air<const N: usize>(directory: &Path, height: usize, reps: usize) {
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
    let lowered = air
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
    let mut system = lowered
        .ccs()
        .expand_within::<N>(&limits)
        .expect("expand the AIR")
        .polynomials;
    for i in 0..PUBLIC {
        system.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(i, 1), BabyBear::one()),
            (Monomial::one(), -BabyBear::new(i as u64)),
        ]));
    }
    let options = SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm);
    compare(&format!("air chain {height}"), &system, &options, reps);
}

fn control<const N: usize, F: KnownOrder>(name: &str, system: &[MultivariatePolynomial<N, F>]) {
    assert!(!has_affine_generator(system));
    let options = SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm);
    for seed in 0..9 {
        let start = Instant::now();
        for _ in 0..1000 {
            black_box(has_affine_generator(black_box(system)));
            black_box(system.iter().map(|p| p.terms().len()).sum::<usize>());
        }
        let probe = start.elapsed().as_nanos() / 1000;
        let start = Instant::now();
        let solved = solve_one_projected(
            system,
            &FillGate::default(),
            &options,
            &mut StdRng::seed_from_u64(seed),
        );
        let solve = start.elapsed().as_nanos();
        assert_eq!(solved.eliminated, 0);
        if let Complete::Found(p) = solved.outcome {
            assert!(satisfies(system, p.point()));
        }
        println!(
            "{name} | {seed} | {probe} ns | {:.3} ms | {:.4}%",
            solve as f64 / 1e6,
            100.0 * probe as f64 / solve as f64
        );
    }
}

fn controls(catalog: &Path) {
    let mq = dense_mq_instance(
        6,
        0,
        KoalaBear::order_limbs()[0],
        MonomialOrder::GradedReverseLexicographic,
        true,
    );
    let vars = std::array::from_fn(|i| mq.variables[i].as_str());
    let system: Vec<_> = mq
        .system
        .iter()
        .map(|p| MultivariatePolynomial::<6, KoalaBear>::parse(p, vars).unwrap())
        .collect();
    control("dense-mq-6", &system);
    let catalog = Json::parse(&fs::read_to_string(catalog).expect("catalog")).unwrap();
    let row = &catalog.items()[0];
    let cico: Vec<_> = row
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
                    let powers: [u32; 20] = std::array::from_fn(|i| {
                        u32::try_from(exponents[i].as_int().unwrap()).unwrap()
                    });
                    let c = t.get("coefficient").unwrap().items()[0]
                        .as_str()
                        .unwrap()
                        .parse()
                        .unwrap();
                    (Monomial::<20>::new(&powers), KoalaBear::new(c))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    control(row.get("id").unwrap().as_str().unwrap(), &cico);
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage = "usage: projection_point sat REPS | air DIRECTORY HEIGHT REPS | control CATALOG";
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["sat", reps] => sat(reps.parse().expect(usage)),
        ["air", directory, height, reps] => {
            let (directory, reps) = (Path::new(directory), reps.parse().expect(usage));
            match *height {
                "1" => air::<{ PUBLIC + WIDTH }>(directory, 1, reps),
                "2" => air::<{ PUBLIC + 2 * WIDTH }>(directory, 2, reps),
                _ => panic!("height must be 1 or 2"),
            }
        }
        ["control", catalog] => controls(Path::new(catalog)),
        _ => panic!("{usage}"),
    }
}
