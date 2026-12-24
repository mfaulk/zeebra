//! #2275: #1858's seeded sparse bilinear rows as generator text, for a catalog record.
//!
//!     sparse_rows bilinear-7x7-s4-m17-d100 [ROW ...]
//!
//! One JSON line a row, the fields `sig_f4_study --input-only` prints. A row is built exactly as
//! `research/1858-sparse-bilinear/rows.rs` builds it: `benchmark_systems::bilinear` at BabyBear,
//! affine and planted, `-m<m>` equations at `-d<per mille>` support.
use zeebra::{
    fields::BabyBear,
    grobner::{
        benchmark_systems::{bilinear, BilinearSpec},
        differential::polynomial_to_string,
        external::{FieldSpec, Instance},
    },
    MonomialOrder,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const MODULUS: u64 = 2013265921;

fn spec(name: &str) -> (usize, BilinearSpec) {
    let rest = name.strip_prefix("bilinear-").expect("bilinear-<x>x<y>-...");
    let mut parts = rest.split('-');
    let (x, y) = parts.next().unwrap().split_once('x').expect("<x>x<y>");
    let (x, y): (usize, usize) = (x.parse().unwrap(), y.parse().unwrap());
    let (mut seed, mut equations, mut support) = (1, x + y, 1000);
    for part in parts {
        match part.split_at(1) {
            ("s", v) => seed = v.parse().unwrap(),
            ("m", v) => equations = v.parse().unwrap(),
            ("d", v) => support = v.parse().unwrap(),
            _ => panic!("unknown part {part}"),
        }
    }
    let spec = BilinearSpec {
        x_variables: x,
        equations,
        affine: true,
        support_per_mille: support,
        perturbation: 0,
        planted: true,
        seed,
    };
    (x + y, spec)
}

fn line<const N: usize>(name: &str, spec: &BilinearSpec) -> String {
    let system = bilinear::<N, BabyBear>(spec).generators;
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let text: Vec<String> = system
        .iter()
        .map(|p| polynomial_to_string(p, &refs, ORDER))
        .collect();
    let quoted = |v: &[String]| {
        let items: Vec<String> = v.iter().map(|s| format!("\"{s}\"")).collect();
        format!("[{}]", items.join(","))
    };
    let instance = Instance::new(
        name,
        "bilinear",
        FieldSpec::prime(MODULUS),
        names.clone(),
        text.clone(),
        ORDER,
    );
    format!(
        "{{\"field\":\"babybear\",\"name\":\"{name}\",\"modulus\":\"{MODULUS}\",\"digest\":\"{}\",\
         \"variables\":{},\"generators\":{},\"transformation\":null}}",
        instance.digest(),
        quoted(&names),
        quoted(&text)
    )
}

fn main() {
    for name in std::env::args().skip(1) {
        let (n, spec) = spec(&name);
        let row = match n {
            14 => line::<14>(&name, &spec),
            16 => line::<16>(&name, &spec),
            _ => panic!("{name}: only 14 and 16 variables are read"),
        };
        println!("{row}");
    }
}
