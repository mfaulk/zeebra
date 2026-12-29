//! #2603: writes the overshoot rows in #2010's fixture format, for `extfield_arm --engine zeebra-f4`
//! (the `zeebra` CLI serves 2^31 - 1 only to 14 variables).
//!
//!     overshoot_inputs DIR
//!
//! #945's dense MQ (2n full-density quadratics in n variables, planted, seed 0) at n = 18 and 20,
//! and Katsura-12 (13 variables), all over 2^31 - 1. Copy into `examples/` to build.
use std::{fmt::Write as _, path::PathBuf};

use zeebra::{
    fields::Zp2147483647 as F,
    grobner::{
        benchmark_systems::katsura, differential::text::polynomial_to_string,
        external::corpus::dense_mq_instance,
    },
    MonomialOrder, MultivariatePolynomial,
};

const P: u64 = 2_147_483_647;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn text<const N: usize>(row: &str, system: &[MultivariatePolynomial<N, F>]) -> String {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let generators: Vec<String> = system
        .iter()
        .map(|p| polynomial_to_string(p, &refs, ORDER))
        .collect();
    fixture(row, &names, &generators)
}

fn fixture(row: &str, variables: &[String], generators: &[String]) -> String {
    let mut out = String::new();
    writeln!(out, "row {row}").unwrap();
    writeln!(out, "field p{P} {P} 1").unwrap();
    writeln!(out, "variables {}", variables.join(" ")).unwrap();
    for generator in generators {
        writeln!(out, "g {generator}").unwrap();
    }
    out
}

fn main() {
    let dir = PathBuf::from(std::env::args().nth(1).expect("usage: overshoot_inputs DIR"));
    std::fs::create_dir_all(&dir).unwrap();
    let mq = |row: &str, n| {
        let instance = dense_mq_instance(n, 0, P, ORDER, true);
        fixture(row, &instance.variables, &instance.system)
    };
    let rows = [
        ("dense-mq-18", mq("dense-mq-18", 18)),
        ("dense-mq-20", mq("dense-mq-20", 20)),
        ("katsura-12", text("katsura-12", &katsura::<13, F>())),
    ];
    for (name, body) in rows {
        std::fs::write(dir.join(format!("{name}@p31.sys")), body).unwrap();
    }
}
