//! #2600: writes the guard rows as msolve-format inputs for the `zeebra` CLI.
//!
//!     guard_inputs DIR
//!
//! Katsura-11 (12 variables), Cyclic-7, Eco-12, MQ10 (`mq-random-10`) and homogeneous MQ n = 12,
//! seed 0, all over 2^31 - 1. Copy into `examples/` to build.
use std::{fmt::Write as _, path::PathBuf};

use zeebra::{
    fields::Zp2147483647 as F,
    grobner::{
        benchmark_systems::{cyclic, eco, homogeneous_mq::homogeneous_mq, katsura},
        differential::text::polynomial_to_string,
        external::corpus::instance,
    },
    MonomialOrder, MultivariatePolynomial,
};

const P: u64 = 2_147_483_647;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn text<const N: usize>(system: &[MultivariatePolynomial<N, F>]) -> String {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let generators: Vec<String> = system
        .iter()
        .map(|p| polynomial_to_string(p, &refs, ORDER))
        .collect();
    ms(&names, &generators)
}

fn ms(variables: &[String], generators: &[String]) -> String {
    let mut out = String::new();
    writeln!(out, "{}", variables.join(",")).unwrap();
    writeln!(out, "{P}").unwrap();
    writeln!(out, "{}", generators.join(",\n")).unwrap();
    out
}

fn main() {
    let dir = PathBuf::from(std::env::args().nth(1).expect("usage: guard_inputs DIR"));
    std::fs::create_dir_all(&dir).unwrap();
    let mq10 = instance("mq-random-10", P, ORDER).expect("mq-random-10");
    let rows = [
        ("katsura-11", text(&katsura::<12, F>())),
        ("cyclic-7", text(&cyclic::<7, F>())),
        ("eco-12", text(&eco::<12, F>())),
        ("mq10", ms(&mq10.variables, &mq10.system)),
        ("hmq-12-s0", text(&homogeneous_mq::<12, F>(0))),
    ];
    for (name, body) in rows {
        std::fs::write(dir.join(format!("{name}.ms")), body).unwrap();
    }
}
