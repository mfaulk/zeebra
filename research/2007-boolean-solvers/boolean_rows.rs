//! #2007: Zeebra's two GF(2) point routes on one ANF fixture, one JSON line a run.
//!
//!     boolean_rows <fixture.anf> <variables> points      # first point by enumeration
//!     boolean_rows <fixture.anf> <variables> points-all  # every point by enumeration
//!     boolean_rows <fixture.anf> <variables> f4          # F4 with field equations, one point
//!
//! The fixture is `fixtures.py`'s text: one equation a line, `x(3)*x(7) + x(1) + 1`. `points` is
//! `BooleanQuadraticSystem` (degree at most two, x^2 = x built in). It walks up to 2^n points, so
//! above `MAX_ENUMERATED` variables it prints `not-attempted` and runs nothing. `f4` is
//! `solve_one` on the system with the field equations appended, at the widths compiled below.
//!
//! The witness is x(0) first. The caller checks it against the fixture; this program's own check
//! is not the study's evidence.
//!
//! Copy into `examples/` to build (see this directory's README).
use std::time::Instant;

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::Zp2,
    grobner::{
        field_equations::with_field_equations, solve_one, BooleanQuadraticSystem, Gf2PointOptions,
    },
    Monomial, MultivariatePolynomial, One,
};

/// The largest variable count the enumeration arms walk: 2^32 points.
const MAX_ENUMERATED: usize = 32;

/// Each equation as its monomials, a monomial as its sorted variable indices.
fn parse(text: &str, variables: usize) -> Vec<Vec<Vec<usize>>> {
    text.lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| {
            let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
            compact
                .split('+')
                .filter(|term| !term.is_empty() && *term != "0")
                .map(|term| {
                    if term == "1" {
                        return Vec::new();
                    }
                    term.split('*')
                        .map(|factor| {
                            let index: usize = factor
                                .strip_prefix("x(")
                                .and_then(|rest| rest.strip_suffix(')'))
                                .and_then(|digits| digits.parse().ok())
                                .unwrap_or_else(|| panic!("not a variable: {factor:?}"));
                            assert!(index < variables, "x({index}) is outside the ring");
                            index
                        })
                        .collect()
                })
                .collect()
        })
        .collect()
}

fn line(arm: &str, status: &str, witness: Option<String>, count: Option<usize>, start: Instant) {
    println!(
        "{{\"arm\":\"{arm}\",\"status\":\"{status}\",\"witness\":{},\"count\":{},\"wall_s\":{:.6}}}",
        witness.map_or("null".to_string(), |w| format!("\"{w}\"")),
        count.map_or("null".to_string(), |c| c.to_string()),
        start.elapsed().as_secs_f64(),
    );
}

fn bit_string(point: u64, variables: usize) -> String {
    (0..variables)
        .map(|i| if point >> i & 1 == 1 { '1' } else { '0' })
        .collect()
}

fn points(system: &[Vec<Vec<usize>>], variables: usize, all: bool) {
    let arm = if all { "points-all" } else { "points" };
    let start = Instant::now();
    if variables > MAX_ENUMERATED {
        return line(arm, "not-attempted", None, None, start);
    }
    let masks: Vec<Vec<u64>> = system
        .iter()
        .map(|equation| {
            equation
                .iter()
                .map(|monomial| monomial.iter().fold(0u64, |mask, v| mask | 1 << v))
                .collect()
        })
        .collect();
    let boolean = match BooleanQuadraticSystem::from_monomial_masks(variables, &masks) {
        Ok(boolean) => boolean,
        Err(_) => return line(arm, "unsupported", None, None, start),
    };
    let options = Gf2PointOptions::default();
    if all {
        let (found, _) = boolean
            .all_points(&options)
            .expect("exhaustive has no budget");
        let status = if found.is_empty() { "unsat" } else { "sat" };
        let first = found.first().map(|x| bit_string(*x, variables));
        line(arm, status, first, Some(found.len()), start);
    } else {
        let (found, _) = boolean
            .solve_one(&options)
            .expect("exhaustive has no budget");
        match found {
            Some(x) => line(arm, "sat", Some(bit_string(x, variables)), None, start),
            None => line(arm, "unsat", None, None, start),
        }
    }
}

fn f4<const N: usize>(system: &[Vec<Vec<usize>>]) {
    let start = Instant::now();
    let polynomials: Vec<MultivariatePolynomial<N, Zp2>> = system
        .iter()
        .map(|equation| {
            let terms: Vec<(Monomial<N>, Zp2)> = equation
                .iter()
                .map(|monomial| {
                    let mut exponents = [0u32; N];
                    for v in monomial {
                        exponents[*v] = 1;
                    }
                    (Monomial::new(&exponents), Zp2::one())
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    let closed = with_field_equations(&polynomials).expect("GF(2) has an order");
    let mut rng = StdRng::seed_from_u64(2007);
    match solve_one(&closed, &mut rng) {
        Ok(Some(point)) => {
            let witness: String = point
                .iter()
                .map(|x| if *x == Zp2::one() { '1' } else { '0' })
                .collect();
            line("f4", "sat", Some(witness), None, start);
        }
        Ok(None) => line("f4", "unsat", None, None, start),
        Err(error) => {
            eprintln!("{error:?}");
            line("f4", "refused", None, None, start);
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: boolean_rows <fixture.anf> <variables> points|points-all|f4";
    let [path, variables, arm] = args.as_slice() else {
        panic!("{usage}")
    };
    let variables: usize = variables.parse().expect(usage);
    let text = std::fs::read_to_string(path).expect("a readable fixture");
    let system = parse(&text, variables);
    match (arm.as_str(), variables) {
        ("points", _) => points(&system, variables, false),
        ("points-all", _) => points(&system, variables, true),
        ("f4", 16) => f4::<16>(&system),
        ("f4", 20) => f4::<20>(&system),
        ("f4", 24) => f4::<24>(&system),
        ("f4", 27) => f4::<27>(&system),
        ("f4", 48) => f4::<48>(&system),
        ("f4", _) => line("f4", "not-attempted", None, None, Instant::now()),
        _ => panic!("{usage}"),
    }
}
