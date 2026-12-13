//! Compile once per surviving arity with a generated params.rs.
use rand::{rngs::StdRng, SeedableRng};
use std::{
    fs,
    time::{Duration, Instant},
};
use zeebra::{
    fields::PrimeFieldElement32,
    grobner::{
        f4_with_options,
        fglm::{fglm_to_lex_with_control, FglmControl},
        solve_from_lex_basis, F4Options, F4Parallel, FglmOptions, SolveOptions, SolveOutcome,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial, Zero,
};
include!("params.rs");
type F = PrimeFieldElement32<P>;

fn main() {
    let text = fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let system: Vec<MultivariatePolynomial<N, F>> = text
        .trim()
        .split("\n\n")
        .map(|row| {
            let terms = row
                .lines()
                .map(|line| {
                    let mut items = line.split_whitespace();
                    let c = F::new(items.next().unwrap().parse().unwrap());
                    let mut exp = [0u32; N];
                    for v in items {
                        exp[v.parse::<usize>().unwrap()] += 1;
                    }
                    (Monomial::new(&exp), c)
                })
                .collect::<Vec<_>>();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    let order = MonomialOrder::GradedReverseLexicographic;
    let mut opts = F4Options::conventional().with_live_budget::<F>(8_000_000_000);
    opts.parallel = F4Parallel::baseline();
    opts.limits.max_matrix_columns = 20_000;
    opts.limits.max_matrix_rows = 20_000;
    opts.limits.max_wall_time = Some(Duration::from_secs(15));
    let start = Instant::now();
    let result = f4_with_options(&system, order, &opts);
    println!("basis {}", start.elapsed().as_nanos());
    let (basis, _) = match result {
        Ok(b) => b,
        Err(e) => {
            println!("stop basis {e:?}");
            return;
        }
    };
    let mut options = FglmOptions::recommended();
    options.wiedemann_workers = 1;
    let control = FglmControl::unlimited().with_time_limit(Duration::from_secs(10));
    let start = Instant::now();
    let (result, stats) = fglm_to_lex_with_control(&basis, order, &options, &control);
    println!("convert {}", start.elapsed().as_nanos());
    println!("route {:?}", stats.conversion_route);
    println!("dimension {}", stats.quotient_dimension);
    let lex = match result {
        Ok(b) => b,
        Err(e) => {
            println!("stop conversion {e:?}");
            return;
        }
    };
    let mut rng = StdRng::seed_from_u64(1975);
    let start = Instant::now();
    let result = solve_from_lex_basis(&lex, &system, &SolveOptions::default(), &mut rng);
    println!("extract {}", start.elapsed().as_nanos());
    match result {
        Ok((SolveOutcome::Point(point), _)) => {
            assert!(system.iter().all(|f| f.eval(&point).is_zero()));
            println!("point {:?}", point.map(|x| x.value()));
        }
        Ok((SolveOutcome::NoBaseFieldPoint, _)) => println!("outcome none"),
        Ok((SolveOutcome::Inconsistent, _)) => println!("outcome unit"),
        Err(e) => println!("stop extraction {e:?}"),
    }
}
