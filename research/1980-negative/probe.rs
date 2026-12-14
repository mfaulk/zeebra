use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::{KoalaBear, PrimeFieldElement64, Zp18446744073709551557 as Wide, Zp31},
    grobner::{
        f4_with_options,
        fglm::{screen, FglmStatistics},
        fglm_to_lex_with_control, solve_from_lex_basis, ConversionStrategy, F4Options, F4Parallel,
        FglmControl, FglmOptions, GradedEngine, SolveOptions, SolveOutcome,
    },
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial as Poly,
};

type Gold = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn run<const N: usize, F: KnownOrder>(
    name: &str,
    fast: bool,
    system: Vec<Poly<N, F>>,
) -> (&'static str, &'static str) {
    let mut f4 = F4Options::default();
    f4.parallel = F4Parallel::baseline();
    f4.reduction.graded_engine = GradedEngine::Adaptive;
    let mut options = FglmOptions {
        measure_stages: true,
        conversion_strategy: ConversionStrategy::Wiedemann,
        wiedemann_workers: 1,
        ..FglmOptions::recommended()
    };
    options.border_batch.workers = 1;
    let control = FglmControl::unlimited();
    let start = Instant::now();
    let (basis, _) = f4_with_options(&system, ORDER, &f4).unwrap();
    let basis_ns = start.elapsed().as_nanos();
    let mut stats = FglmStatistics::default();
    let answer = if fast {
        screen(&system, &basis, &options, &control, &mut stats).unwrap()
    } else {
        None
    };
    let mut search = 0;
    let (outcome, route) = match answer {
        Some(SolveOutcome::NoBaseFieldPoint) => (SolveOutcome::NoBaseFieldPoint, "negative"),
        Some(point) => (point, "lift"),
        None => {
            let (lex, full) = fglm_to_lex_with_control(&basis, ORDER, &options, &control);
            stats = full;
            let lex = lex.unwrap();
            let t = Instant::now();
            let (found, _) = solve_from_lex_basis(
                &lex,
                &system,
                &SolveOptions::default(),
                &mut StdRng::seed_from_u64(1189),
            )
            .unwrap();
            search = t.elapsed().as_nanos();
            (found, if fast { "fallback" } else { "full" })
        }
    };
    let total = start.elapsed().as_nanos();
    let result = match outcome {
        SolveOutcome::Point(p) => {
            assert!(system.iter().all(|f| f.eval(&p) == F::ZERO));
            "point"
        }
        SolveOutcome::Inconsistent => "unit",
        SolveOutcome::NoBaseFieldPoint => "none",
    };
    let t = stats.timings;
    let d = stats.quotient_dimension;
    let (operators, sequence, reconstruction, certificate, gate) = (
        (t.quotient_basis + t.operator_construction()).as_nanos(),
        t.scalar_sequence.as_nanos(),
        t.scalar_reconstruction.as_nanos(),
        t.scalar_certificate.as_nanos(),
        t.root_gate.as_nanos(),
    );
    println!(
        r#"{{"name":"{name}","fast":{fast},"route":"{route}","answer":"{result}","d":{d},"total":{total},"basis":{basis_ns},"operators":{operators},"sequence":{sequence},"reconstruction":{reconstruction},"certificate":{certificate},"gate":{gate},"search":{search}}}"#
    );
    (result, route)
}

fn main() {
    let name = std::env::args().nth(1).unwrap();
    if name == "check" {
        for (id, polynomial, answer) in [
            ("extension", "x^2+1", "none"),
            ("repeated", "x^2-6*x+9", "point"),
            ("unit", "1", "unit"),
        ] {
            let system = vec![Poly::<1, Zp31>::parse(polynomial, ["x"]).unwrap()];
            assert_eq!(run(id, false, system.clone()).0, answer);
            let (found, route) = run(id, true, system);
            assert_eq!(found, answer);
            if id == "extension" {
                assert_eq!(route, "negative");
            }
            if id == "repeated" {
                assert_eq!(route, "lift");
            }
        }
        for (id, poly, expected) in [
            ("off_shape", "x^2-1", "point"),
            ("off_empty", "x^2+1", "none"),
        ] {
            let system = [poly, "y"]
                .map(|s| Poly::<2, Zp31>::parse(s, ["x", "y"]).unwrap())
                .to_vec();
            assert_eq!(run(id, false, system.clone()).0, expected);
            assert_eq!(run(id, true, system), (expected, "fallback"));
        }
        // Independent oracle for every monic quadratic, including repeated roots.
        for a in 0..31 {
            for b in 0..31 {
                let f = Poly::<1, Zp31>::new(&[
                    (Monomial::univariate(0, 2), Zp31::new(1)),
                    (Monomial::univariate(0, 1), Zp31::new(a)),
                    (Monomial::one(), Zp31::new(b)),
                ]);
                let any = (0..31).any(|x| (x * x + a * x + b) % 31 == 0);
                let (found, _) = run("quadratic", true, vec![f]);
                assert_eq!(found, if any { "point" } else { "none" }, "a={a} b={b}");
            }
        }
        return;
    }
    let fast = std::env::args().nth(2).unwrap() == "screen";
    include!(env!("SYSTEMS"));
}
