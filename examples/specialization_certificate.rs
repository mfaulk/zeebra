//! #2426: produce and check certificates for the Kudo–Yokoyama one-example criterion (ePrint
//! 2026/3151), the module `grobner::specialization_certificate` from the command line.
//!
//! ```text
//! cargo run --release --example specialization_certificate -- produce \
//!     --field gf31|gf32003|gf65537|m31 --n N --degrees 2,2,... \
//!     (--seed S | --mq-seed S | --system FILE) --name NAME --out CERT.json [--source TEXT] \
//!     [--element-limit K]
//! cargo run --release --example specialization_certificate -- check CERT.json \
//!     [--route s-polynomials|froberg|both] [--report OUT.json] [--msolve BIN] [--f4]
//! ```
//!
//! `produce` builds the system — `--mq-seed` is `benchmark_systems::homogeneous_mq` (the #2479
//! corpus row `mq-homogeneous-N-sS`, `m = n`, every coefficient nonzero), `--seed` is
//! `random_forms` (coefficients uniform, zero included, any degree sequence), `--system` is a
//! JSON file `{"variables": [...], "generators": [...]}` such as the paper's examples converted
//! by `research/2426-specialization-certificates/paper_examples.py` — then runs the cofactor-
//! tracking Buchberger producer and writes the certificate. `check` reads a certificate and
//! prints the report; its exit status is 0 when the certificate certifies, 1 when a step fails,
//! 2 when a step could not run. `--msolve BIN` also runs msolve on the certified system and says
//! whether its reduced grevlex basis is the certified one, element for element; `--f4` does the
//! same with this crate's F4. Both are corroboration, not part of the certificate.
//!
//! Every wall time printed is a development figure.

use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, ExitCode},
    time::Instant,
};

use zeebra::{
    fields::{KnownOrder, Zp2147483647, Zp31, Zp32003, Zp65537_32},
    grobner::{
        benchmark_systems::homogeneous_mq,
        differential::polynomial_to_string,
        f4,
        specialization_certificate::{
            check, produce, random_forms, report_json, Certificate, CheckOptions, GrobnerRoute,
            ORDER,
        },
    },
    util::Json,
    FiniteField, MultivariatePolynomial,
};

const USAGE: &str =
    "usage: specialization_certificate produce|check ... (see the file's doc comment)";

struct Args {
    command: String,
    positional: Vec<String>,
    flags: Vec<(String, Option<String>)>,
}

impl Args {
    fn parse() -> Option<Self> {
        let mut raw = std::env::args().skip(1);
        let command = raw.next()?;
        let mut positional = Vec::new();
        let mut flags: Vec<(String, Option<String>)> = Vec::new();
        let mut pending: Option<String> = None;
        for arg in raw {
            if let Some(name) = arg.strip_prefix("--") {
                if let Some(flag) = pending.take() {
                    flags.push((flag, None));
                }
                pending = Some(name.to_string());
            } else if let Some(flag) = pending.take() {
                flags.push((flag, Some(arg)));
            } else {
                positional.push(arg);
            }
        }
        if let Some(flag) = pending {
            flags.push((flag, None));
        }
        Some(Self {
            command,
            positional,
            flags,
        })
    }

    fn value(&self, name: &str) -> Option<&str> {
        self.flags
            .iter()
            .find(|(k, _)| k == name)
            .and_then(|(_, v)| v.as_deref())
    }

    fn present(&self, name: &str) -> bool {
        self.flags.iter().any(|(k, _)| k == name)
    }
}

fn main() -> ExitCode {
    let Some(args) = Args::parse() else {
        eprintln!("{USAGE}");
        return ExitCode::from(64);
    };
    let result = match args.command.as_str() {
        "produce" => run_produce(&args),
        "check" => run_check(&args),
        _ => Err(USAGE.to_string()),
    };
    match result {
        Ok(code) => code,
        Err(message) => {
            eprintln!("specialization_certificate: {message}");
            ExitCode::from(2)
        }
    }
}

/// The field and the variable count, read from the arguments or from a certificate's header.
fn dispatch<R>(
    field: &str,
    n: usize,
    run: impl FnOnce(FieldTag, usize) -> Result<R, String>,
) -> Result<R, String> {
    let tag = match field {
        "gf31" | "31" => FieldTag::Gf31,
        "gf32003" | "32003" => FieldTag::Gf32003,
        "gf65537" | "65537" => FieldTag::Gf65537,
        "m31" | "2147483647" => FieldTag::M31,
        other => {
            return Err(format!(
                "unknown field {other}; gf31, gf32003, gf65537 or m31"
            ))
        }
    };
    if !(2..=16).contains(&n) {
        return Err(format!("n = {n} is outside 2..=16"));
    }
    run(tag, n)
}

#[derive(Clone, Copy)]
enum FieldTag {
    Gf31,
    Gf32003,
    Gf65537,
    M31,
}

/// Call `$body` with the const `N` and the field type set from runtime values.
macro_rules! with_n_and_field {
    ($tag:expr, $n:expr, |$N:ident, $F:ident| $body:block) => {{
        macro_rules! with_n {
            ($F2:ty) => {{
                type $F = $F2;
                match $n {
                    2 => {
                        const $N: usize = 2;
                        $body
                    }
                    3 => {
                        const $N: usize = 3;
                        $body
                    }
                    4 => {
                        const $N: usize = 4;
                        $body
                    }
                    5 => {
                        const $N: usize = 5;
                        $body
                    }
                    6 => {
                        const $N: usize = 6;
                        $body
                    }
                    7 => {
                        const $N: usize = 7;
                        $body
                    }
                    8 => {
                        const $N: usize = 8;
                        $body
                    }
                    9 => {
                        const $N: usize = 9;
                        $body
                    }
                    10 => {
                        const $N: usize = 10;
                        $body
                    }
                    11 => {
                        const $N: usize = 11;
                        $body
                    }
                    12 => {
                        const $N: usize = 12;
                        $body
                    }
                    13 => {
                        const $N: usize = 13;
                        $body
                    }
                    14 => {
                        const $N: usize = 14;
                        $body
                    }
                    15 => {
                        const $N: usize = 15;
                        $body
                    }
                    16 => {
                        const $N: usize = 16;
                        $body
                    }
                    _ => unreachable!("dispatch checked the range"),
                }
            }};
        }
        match $tag {
            FieldTag::Gf31 => with_n!(Zp31),
            FieldTag::Gf32003 => with_n!(Zp32003),
            FieldTag::Gf65537 => with_n!(Zp65537_32),
            FieldTag::M31 => with_n!(Zp2147483647),
        }
    }};
}

fn names(n: usize) -> Vec<String> {
    (1..=n).map(|i| format!("x{i}")).collect()
}

fn run_produce(args: &Args) -> Result<ExitCode, String> {
    let field = args.value("field").ok_or("--field is required")?;
    let name = args.value("name").ok_or("--name is required")?.to_string();
    let out = args.value("out").ok_or("--out is required")?.to_string();
    let element_limit: usize = args
        .value("element-limit")
        .map_or(Ok(100_000), str::parse)
        .map_err(|e| format!("--element-limit: {e}"))?;

    // The system's source decides n and the degrees.
    let system_file = args.value("system").map(|p| {
        let text = fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?;
        let json = Json::parse(&text).map_err(|e| format!("{p}: {e}"))?;
        let variables: Vec<String> = json
            .get("variables")
            .ok_or("system file: no variables")?
            .items()
            .iter()
            .map(|v| {
                v.as_str()
                    .map(str::to_string)
                    .ok_or("system file: a variable is not a string")
            })
            .collect::<Result<_, _>>()?;
        let generators: Vec<String> = json
            .get("generators")
            .ok_or("system file: no generators")?
            .items()
            .iter()
            .map(|v| {
                v.as_str()
                    .map(str::to_string)
                    .ok_or("system file: a generator is not a string")
            })
            .collect::<Result<_, _>>()?;
        if let Some(c) = json.get("characteristic").and_then(Json::as_int) {
            if field.parse::<i128>().ok() != Some(c) && !matches_field(field, c) {
                return Err(format!(
                    "system file is over characteristic {c}, --field says {field}"
                ));
            }
        }
        let source = json
            .get("source")
            .and_then(Json::as_str)
            .map(str::to_string)
            .unwrap_or_else(|| {
                format!(
                    "system file {}",
                    Path::new(p)
                        .file_name()
                        .unwrap_or_default()
                        .to_string_lossy()
                )
            });
        Ok::<_, String>((variables, generators, source))
    });
    let n: usize = match (&system_file, args.value("n")) {
        (Some(Ok((variables, _, _))), _) => variables.len(),
        (Some(Err(e)), _) => return Err(e.clone()),
        (None, Some(n)) => n.parse().map_err(|e| format!("--n: {e}"))?,
        (None, None) => return Err("--n is required without --system".to_string()),
    };
    let degrees: Option<Vec<u64>> = match args.value("degrees") {
        Some(text) => Some(
            text.split(',')
                .map(|d| {
                    d.trim()
                        .parse::<u64>()
                        .map_err(|e| format!("--degrees: {e}"))
                })
                .collect::<Result<_, _>>()?,
        ),
        None => None,
    };
    let source_text = args.value("source").map(str::to_string);

    dispatch(field, n, |tag, n| {
        with_n_and_field!(tag, n, |N, F| {
            let variable_names: Vec<String> = match &system_file {
                Some(Ok((variables, _, _))) => variables.clone(),
                _ => names(N),
            };
            let refs: Vec<&str> = variable_names.iter().map(String::as_str).collect();
            let array: [&str; N] = refs.as_slice().try_into().map_err(|_| "variable count")?;
            let (system, degrees, source): (Vec<MultivariatePolynomial<N, F>>, Vec<u64>, String) =
                if let Some(Ok((_, generators, file_source))) = &system_file {
                    let system: Vec<MultivariatePolynomial<N, F>> = generators
                        .iter()
                        .map(|g| {
                            MultivariatePolynomial::parse(g, array)
                                .map_err(|e| format!("generator `{g}`: {e}"))
                        })
                        .collect::<Result<_, _>>()?;
                    let degrees = degrees
                        .clone()
                        .unwrap_or_else(|| system.iter().map(|f| f.degree()).collect());
                    (
                        system,
                        degrees,
                        source_text.clone().unwrap_or_else(|| file_source.clone()),
                    )
                } else if let Some(seed) = args.value("mq-seed") {
                    let seed: u64 = seed.parse().map_err(|e| format!("--mq-seed: {e}"))?;
                    (
                        homogeneous_mq::<N, F>(seed),
                        vec![2; N],
                        source_text.clone().unwrap_or_else(|| {
                            format!("benchmark_systems::homogeneous_mq (#2479), seed {seed}, m = n = {N}")
                        }),
                    )
                } else if let Some(seed) = args.value("seed") {
                    let seed: u64 = seed.parse().map_err(|e| format!("--seed: {e}"))?;
                    let degrees = degrees.clone().ok_or("--degrees is required with --seed")?;
                    (
                        random_forms::<N, F>(&degrees, seed),
                        degrees.clone(),
                        source_text.clone().unwrap_or_else(|| {
                            format!("specialization_certificate::random_forms, seed {seed}, degrees {degrees:?}")
                        }),
                    )
                } else {
                    return Err("one of --system, --mq-seed or --seed is required".to_string());
                };

            let started = Instant::now();
            let certificate = produce(name.clone(), source, &system, &degrees, element_limit)
                .map_err(|e| format!("produce: {e}"))?;
            let produce_s = started.elapsed().as_secs_f64();
            let json = certificate.to_json(&refs);
            fs::write(&out, json.to_json() + "\n").map_err(|e| format!("{out}: {e}"))?;
            eprintln!(
                "produced {}: {} basis elements, max degree {}, {:.1} s (development figure)",
                out,
                certificate.basis.len(),
                certificate
                    .basis
                    .iter()
                    .map(|g| g.degree())
                    .max()
                    .unwrap_or(0),
                produce_s
            );
            Ok(ExitCode::SUCCESS)
        })
    })
}

fn matches_field(field: &str, characteristic: i128) -> bool {
    matches!(
        (field, characteristic),
        ("gf31", 31) | ("gf32003", 32003) | ("gf65537", 65537) | ("m31", 2147483647)
    )
}

fn run_check(args: &Args) -> Result<ExitCode, String> {
    let path = args
        .positional
        .first()
        .ok_or("check needs the certificate path")?;
    let text = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let json = Json::parse(&text).map_err(|e| format!("{path}: {e}"))?;
    let characteristic = json
        .get("characteristic")
        .and_then(Json::as_int)
        .ok_or("certificate: no characteristic")?;
    let n = json
        .get("variables")
        .ok_or("certificate: no variables")?
        .items()
        .len();
    let route = match args.value("route").unwrap_or("both") {
        "s-polynomials" => GrobnerRoute::SPolynomials,
        "froberg" => GrobnerRoute::FrobergInequality,
        "both" => GrobnerRoute::Both,
        other => return Err(format!("--route {other}: s-polynomials, froberg or both")),
    };
    let options = CheckOptions {
        route,
        ..CheckOptions::default()
    };

    dispatch(&characteristic.to_string(), n, |tag, n| {
        with_n_and_field!(tag, n, |N, F| {
            let certificate =
                Certificate::<N, F>::from_json(&json).map_err(|e| format!("{path}: {e}"))?;
            let variable_names: Vec<String> = json
                .get("variables")
                .unwrap()
                .items()
                .iter()
                .map(|v| v.as_str().unwrap_or("?").to_string())
                .collect();
            let refs: Vec<&str> = variable_names.iter().map(String::as_str).collect();

            let started = Instant::now();
            let report = check(&certificate, &options).map_err(|e| format!("check: {e}"))?;
            let check_s = started.elapsed().as_secs_f64();

            let mut record = report_json(&report, &refs);
            let mut extra: Vec<(String, Json)> = vec![
                ("name".to_string(), Json::string(certificate.name.as_str())),
                (
                    "source".to_string(),
                    Json::string(certificate.source.as_str()),
                ),
                ("characteristic".to_string(), Json::int(characteristic)),
                ("n".to_string(), Json::size(N)),
                (
                    "degrees".to_string(),
                    Json::Array(certificate.degrees.iter().map(|d| Json::int(*d)).collect()),
                ),
                (
                    "basis_elements".to_string(),
                    Json::size(certificate.basis.len()),
                ),
                (
                    "basis_max_degree".to_string(),
                    Json::int(
                        certificate
                            .basis
                            .iter()
                            .map(|g| g.degree())
                            .max()
                            .unwrap_or(0),
                    ),
                ),
                (
                    "check_wall_ms_development_figure".to_string(),
                    Json::int((check_s * 1000.0) as i128),
                ),
            ];

            if args.present("f4") {
                let started = Instant::now();
                let theirs = f4(&certificate.system, ORDER).map_err(|e| format!("f4: {e}"))?;
                let agree = same_basis(&certificate.basis, &theirs);
                extra.push((
                    "f4_agrees".to_string(),
                    Json::object([
                        ("agrees", Json::Bool(agree)),
                        ("elements", Json::size(theirs.len())),
                        (
                            "wall_ms_development_figure",
                            Json::int((started.elapsed().as_secs_f64() * 1000.0) as i128),
                        ),
                    ]),
                ));
            }
            if let Some(msolve) = args.value("msolve") {
                let outcome =
                    msolve_basis::<N, F>(msolve, &certificate.system, &refs, characteristic)?;
                extra.push((
                    "msolve_agrees".to_string(),
                    match outcome {
                        Ok(theirs) => Json::object([
                            (
                                "agrees",
                                Json::Bool(same_basis(&certificate.basis, &theirs)),
                            ),
                            ("elements", Json::size(theirs.len())),
                            ("binary", Json::string(msolve)),
                        ]),
                        Err(status) => Json::object([("status", Json::string(status))]),
                    },
                ));
            }

            if let Json::Object(fields) = &mut record {
                fields.splice(1..1, extra);
            }
            let rendered = record.to_json();
            if let Some(out) = args.value("report") {
                fs::write(out, rendered.clone() + "\n").map_err(|e| format!("{out}: {e}"))?;
            }
            println!("{rendered}");
            Ok(if report.certifies() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            })
        })
    })
}

/// Set equality of two bases after making the second monic.
fn same_basis<const N: usize, F: FiniteField>(
    ours: &[MultivariatePolynomial<N, F>],
    theirs: &[MultivariatePolynomial<N, F>],
) -> bool {
    let mut a: Vec<String> = ours.iter().map(|p| format!("{p:?}")).collect();
    let mut b: Vec<String> = theirs
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| format!("{:?}", p.scale(&p.leading_coefficient(ORDER).inverse())))
        .collect();
    a.sort();
    b.sort();
    a == b
}

/// msolve's reduced grevlex basis (`-g 2`) of `system`, or why there is none.
#[allow(clippy::type_complexity)]
fn msolve_basis<const N: usize, F: FiniteField + KnownOrder>(
    binary: &str,
    system: &[MultivariatePolynomial<N, F>],
    variables: &[&str],
    characteristic: i128,
) -> Result<Result<Vec<MultivariatePolynomial<N, F>>, String>, String> {
    if characteristic >= (1i128 << 31) {
        return Ok(Err("characteristic not supported by msolve".to_string()));
    }
    let dir = std::env::temp_dir().join(format!("zeebra-2426-{}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let input = dir.join("in.ms");
    let output = dir.join("out.ms");
    {
        let mut file = fs::File::create(&input).map_err(|e| e.to_string())?;
        writeln!(file, "{}", variables.join(",")).map_err(|e| e.to_string())?;
        writeln!(file, "{characteristic}").map_err(|e| e.to_string())?;
        let rendered: Vec<String> = system
            .iter()
            .map(|f| polynomial_to_string(f, variables, ORDER))
            .collect();
        writeln!(file, "{}", rendered.join(",\n")).map_err(|e| e.to_string())?;
    }
    let status = Command::new(binary)
        .args([
            "-f",
            &input.to_string_lossy(),
            "-o",
            &output.to_string_lossy(),
            "-g",
            "2",
        ])
        .status()
        .map_err(|e| format!("running {binary}: {e}"))?;
    if !status.success() {
        return Ok(Err(format!("msolve exited with {status}")));
    }
    let text = fs::read_to_string(&output).map_err(|e| e.to_string())?;
    let _ = fs::remove_dir_all(&dir);
    parse_msolve_basis::<N, F>(&text, variables).map(Ok)
}

/// `[ p1, p2, ... ]:` as msolve writes it, each polynomial parsed in this crate's syntax.
fn parse_msolve_basis<const N: usize, F: FiniteField>(
    text: &str,
    variables: &[&str],
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    let open = text.find('[').ok_or("msolve output has no `[`")?;
    let close = text.rfind(']').ok_or("msolve output has no `]`")?;
    let body: String = text[open + 1..close]
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let array: [&str; N] = variables.try_into().map_err(|_| "variable count")?;
    body.split(',')
        .filter(|t| !t.is_empty())
        .map(|t| {
            MultivariatePolynomial::parse(t, array)
                .map_err(|e| format!("msolve element `{t}`: {e}"))
        })
        .collect()
}
