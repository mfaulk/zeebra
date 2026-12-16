//! Per-batch F4 work at small primes, for setting beside msolve's counted rounds (#1352).
//!
//! ```text
//! small_prime_work --field gf32003|m31 (--name ROW | --input FILE.ms) [--write-input PATH]
//!                  [--raise-matrix-caps] [--faugere-lachartre] [--fewest-terms]
//!                  [--head-control | --complete-forward] [--promote-first] [--dense-quadratic]
//! ```
//!
//! `--name` builds `katsura-N`, `cyclic-N`, `mq-random-N` or `mq-planted-N` from the published
//! corpus (any `mq-random-N`, seeded n as the ladder is) and `eco-N` or `noon-N` from
//! `benchmark_systems`; `--input` reads an msolve input file
//! (variables, characteristic, generators), which is how rows without a Rust generator arrive.
//! `--write-input` writes msolve's input for the same system and exits. A run that stops on a
//! limit reports the stop; `--raise-matrix-caps` raises the row and column caps tenfold.
//! `--faugere-lachartre` selects `BatchOrder::FaugereLachartre` in place of the default order, and
//! `--fewest-terms` selects `ReducerSelection::FewestTerms` (#997) in place of the first divisor.
//! `--complete-forward` replaces each batch's elimination with #1558's forward pass, which also
//! reduces a new pivot right of its lead against every pivot known at the time, and
//! `--head-control` with the same harness's rewrite of the default pass, which must reproduce the
//! default's counts. Either arm checks its basis against the default's. `--promote-first` sets
//! #1423's `promote_first`, which reorders pair rows before either pass sees them.
//! `--dense-quadratic` sets #997's `dense_quadratic_fewest_fl`, and every record says whether its
//! rule admits the row.
//!
//! Default F4 runs serially under `linalg::work::measure`, so the counts are the shipping
//! conventional route's and depend on neither the machine nor thread timing. One JSON line out.
use std::{env, fs};
#[path = "support/complete_forward.rs"]
mod complete_forward;
use complete_forward::{Forward, Observer};
use zeebra::{
    fields::{Zp2147483647, Zp32003},
    grobner::{
        benchmark_systems::{eco, noon},
        differential::polynomial_to_string,
        external::{corpus, msolve, FieldSpec, Instance},
        f4_observed_reported, f4_reported, BatchOrder, F4Options, F4Parallel, F4Reduction,
        ReducerSelection,
    },
    linalg::work::{measure, MatrixWork, PhaseWork},
    util::Json,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The options a run departs from the default in.
#[derive(Clone, Copy)]
struct Arm {
    raise_caps: bool,
    fl: bool,
    fewest: bool,
    forward: Option<Forward>,
    promote: bool,
    dense_quadratic: bool,
}

fn render<const N: usize, F: FiniteField>(
    name: &str,
    family: &str,
    system: &[MultivariatePolynomial<N, F>],
    p: u64,
) -> Instance {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let text = system
        .iter()
        .map(|f| polynomial_to_string(f, &refs, ORDER))
        .collect();
    Instance::new(name, family, FieldSpec::prime(p), names, text, ORDER)
}

fn generated<F: FiniteField>(name: &str, p: u64) -> Option<Instance> {
    let (family, n) = name.rsplit_once('-')?;
    let n: usize = n.parse().ok()?;
    if family == "mq-random" {
        // The ladder's rule, seed = n, at sizes the published corpus does not list.
        return Some(corpus::random_mq_instance(n, n as u64, p, ORDER));
    }
    macro_rules! sized {
        ($($k:literal)*) => {
            match (family, n) {
                $(("eco", $k) => Some(render(name, family, &eco::<$k, F>(), p)),
                  ("noon", $k) => Some(render(name, family, &noon::<$k, F>(), p)),)*
                _ => None,
            }
        };
    }
    sized!(4 5 6 7 8 9 10 11 12 13 14 15 16)
}

/// An msolve input file: variables, characteristic, then the generators separated by commas.
fn read_input(path: &str) -> Instance {
    let text = fs::read_to_string(path).expect("readable input");
    let mut lines = text.lines();
    let variables: Vec<String> = lines
        .next()
        .expect("variables line")
        .split(',')
        .map(|v| v.trim().to_string())
        .collect();
    let p: u64 = lines
        .next()
        .expect("characteristic line")
        .trim()
        .parse()
        .unwrap();
    let rest: String = lines.collect::<Vec<_>>().join("");
    let system = rest
        .split(',')
        .map(|g| g.trim().to_string())
        .filter(|g| !g.is_empty())
        .collect();
    let name = std::path::Path::new(path)
        .file_stem()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    Instance::new(name, "file", FieldSpec::prime(p), variables, system, ORDER)
}

fn phase(work: &PhaseWork) -> Json {
    Json::object([
        ("apps", Json::size(work.pivot_applications)),
        ("products", Json::size(work.coefficient_products)),
        ("rows_zero", Json::size(work.rows_zero)),
    ])
}

fn matrix(work: &MatrixWork) -> Json {
    Json::object([
        ("completed", Json::Bool(work.completed)),
        ("degree", Json::int(work.degree)),
        ("pairs", Json::size(work.pairs)),
        ("rows", Json::size(work.rows)),
        ("reducer_rows", Json::size(work.reducer_rows)),
        ("columns", Json::size(work.columns)),
        ("initial_entries", Json::size(work.initial_entries)),
        ("rank", Json::size(work.rank)),
        ("zero_rows", Json::size(work.zero_rows)),
        ("forward", phase(&work.forward)),
        ("backward", phase(&work.backward)),
    ])
}

fn run<const N: usize, F: FiniteField>(input: &Instance, arm: Arm) -> Json {
    let Arm {
        raise_caps,
        fl,
        fewest,
        forward,
        promote,
        dense_quadratic,
    } = arm;
    let names: [&str; N] = std::array::from_fn(|i| input.variables[i].as_str());
    let system: Vec<MultivariatePolynomial<N, F>> = input
        .system
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).expect("generator parses"))
        .collect();
    let mut options = (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel::baseline();
    });
    if fl {
        // The opt-in pass order whose pair rows never meet before the reducer columns are gone.
        options.reduction.batch_order = BatchOrder::FaugereLachartre;
    }
    if fewest {
        // #997's candidate rule: the sparsest divisor is the reducer row added.
        options.reduction.reducer_selection = ReducerSelection::FewestTerms;
    }
    if promote {
        // #1423: the first pair row at each lead no reducer holds becomes its pivot unreduced.
        options.reduction.promote_first = true;
    }
    if dense_quadratic {
        // #997: fewest-terms + FL where the dense-quadratic rule admits the input.
        options.reduction.dense_quadratic_fewest_fl = true;
    }
    if raise_caps {
        // Ten times the default row and column caps, the signature engine's scaling (#1186).
        options.limits.max_matrix_rows *= 10;
        options.limits.max_matrix_columns *= 10;
    }
    let ((basis, statistics), work) = match forward {
        None => measure(|| f4_reported(&system, ORDER, &options)),
        Some(forward) => {
            let mut observer = Observer { forward };
            measure(|| f4_observed_reported(&system, ORDER, &options, &mut observer))
        }
    };
    if forward.is_some() {
        if let Ok(basis) = &basis {
            // Only the work may change: the candidates are one row space's reduced rows.
            let reference = f4_reported(&system, ORDER, &options).0;
            assert_eq!(Ok(basis), reference.as_ref(), "the arm changed the basis");
        }
    }
    let basis = match basis {
        Ok(basis) => basis,
        Err(stop) => {
            return Json::object([
                ("row", Json::string(&input.name)),
                ("digest", Json::string(input.digest())),
                ("stopped", Json::string(format!("{stop:?}"))),
            ])
        }
    };
    Json::object([
        (
            "limits",
            Json::string(if raise_caps {
                "matrix caps x10"
            } else {
                "default"
            }),
        ),
        (
            "reducer_selection",
            Json::string(if fewest {
                "fewest-terms"
            } else {
                "first-applicable"
            }),
        ),
        (
            "batch_order",
            Json::string(match (fl, forward) {
                (true, _) => "faugere-lachartre",
                (false, None) => "forward",
                (false, Some(Forward::Head)) => "forward (harness control)",
                (false, Some(Forward::Complete)) => "complete forward",
            }),
        ),
        ("promote_first", Json::Bool(promote)),
        ("dense_quadratic_fewest_fl", Json::Bool(dense_quadratic)),
        (
            "dense_quadratic_admits",
            Json::Bool(F4Reduction::admits_dense_quadratic(&system, ORDER)),
        ),
        ("row", Json::string(&input.name)),
        ("characteristic", Json::int(input.field.characteristic)),
        ("digest", Json::string(input.digest())),
        ("variables", Json::size(N)),
        ("equations", Json::size(system.len())),
        ("basis", Json::size(basis.len())),
        ("row_operations", Json::size(statistics.row_operations)),
        ("zero_rows", Json::size(statistics.zero_rows)),
        (
            "batches",
            Json::Array(work.batches.iter().map(matrix).collect()),
        ),
        ("outside_batch", matrix(&work.outside_batch)),
    ])
}

fn dispatch<F: FiniteField>(input: &Instance, arm: Arm) -> Json {
    macro_rules! sized {
        ($($k:literal)*) => {
            match input.variables.len() {
                $($k => run::<$k, F>(input, arm),)*
                n => panic!("no instantiation for {n} variables"),
            }
        };
    }
    sized!(2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1).cloned())
    };
    let p: u64 = match value("--field").as_deref() {
        Some("gf32003") => 32003,
        Some("m31") => 2147483647,
        other => panic!("--field gf32003|m31, not {other:?}"),
    };
    let input = match (value("--name"), value("--input")) {
        (Some(name), None) => corpus::instance(&name, p, ORDER)
            .or_else(|| match p {
                32003 => generated::<Zp32003>(&name, p),
                _ => generated::<Zp2147483647>(&name, p),
            })
            .unwrap_or_else(|| panic!("no generator for {name}")),
        (None, Some(path)) => read_input(&path),
        _ => panic!("exactly one of --name and --input"),
    };
    assert_eq!(
        input.field.characteristic, p,
        "the input's characteristic is not --field's"
    );
    if let Some(path) = value("--write-input") {
        fs::write(&path, msolve::input_file(&input)).expect("writable path");
        return;
    }
    let flag = |name: &str| args.iter().any(|a| a == name);
    let arm = Arm {
        raise_caps: flag("--raise-matrix-caps"),
        fl: flag("--faugere-lachartre"),
        fewest: flag("--fewest-terms"),
        forward: match (flag("--head-control"), flag("--complete-forward")) {
            (false, false) => None,
            (true, false) => Some(Forward::Head),
            (false, true) => Some(Forward::Complete),
            (true, true) => panic!("at most one of --head-control and --complete-forward"),
        },
        promote: flag("--promote-first"),
        dense_quadratic: flag("--dense-quadratic"),
    };
    assert!(
        !(arm.fl && arm.forward.is_some()),
        "--faugere-lachartre replaces the forward pass the harness rewrites"
    );
    let report = match p {
        32003 => dispatch::<Zp32003>(&input, arm),
        _ => dispatch::<Zp2147483647>(&input, arm),
    };
    println!("{}", report.to_json().replace('\n', ""));
}
