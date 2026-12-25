//! The `zeebra` binary end to end: msolve input in, an answer the library agrees with out.
//!
//! The live msolve comparison is `#[ignore]`d; run it with msolve on `PATH` or `ZEEBRA_MSOLVE`:
//!
//! ```text
//! cargo test --test cli -- --ignored
//! ```

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use zeebra::fields::{FiniteField, PrimeFieldElement64, Zp32003};
use zeebra::grobner::external::corpus::SMALL_PRIME_CHARACTERISTIC;
use zeebra::grobner::external::{
    instance, msolve::input_file, FieldSpec, Instance, REFERENCE_CHARACTERISTIC,
};
use zeebra::grobner::{f4, solve_zero_dimensional};
use zeebra::{MonomialOrder, MultivariatePolynomial, Zero};

type Reference = PrimeFieldElement64<REFERENCE_CHARACTERISTIC>;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("zeebra-cli-{}-{}", tag, std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch directory");
    dir
}

fn write_input(dir: &Path, instance: &Instance) -> PathBuf {
    let path = dir.join(format!("{}.ms", instance.name));
    std::fs::write(&path, input_file(instance)).expect("input file");
    path
}

fn zeebra(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_zeebra"))
        .args(arguments)
        .output()
        .expect("the zeebra binary runs")
}

/// The built binary carries the build-profile stamp `tools/bench-job` reads, without printing it.
#[test]
fn test_the_binary_embeds_its_build_profile_stamp() {
    let binary = std::fs::read(env!("CARGO_BIN_EXE_zeebra")).expect("the zeebra binary");
    // Assembled at run time so this test binary does not itself contain the marker it looks for.
    let marker = ["zeebra", "build", "profile: profile="].join("-");
    let at = binary
        .windows(marker.len())
        .position(|window| window == marker.as_bytes())
        .expect("no build-profile stamp in the binary; `#[used]` did not keep it");
    let line: Vec<u8> = binary[at..]
        .iter()
        .copied()
        .take_while(|&byte| byte != b'\n')
        .collect();
    let line = String::from_utf8(line).expect("the stamp is text");
    assert!(
        line.contains("; lto=") && line.contains("; codegen-units="),
        "{line}"
    );
}

fn stdout(output: &Output) -> String {
    assert!(
        output.status.success(),
        "zeebra failed with {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout.clone()).expect("UTF-8 output")
}

/// The elements of the bracketed `]:`-terminated list after the header.
fn listed(output: &str) -> Vec<String> {
    let (_, body) = output.split_once("#---\n[").expect("a header and a list");
    let (_, body) = body.split_once("#---\n[").unwrap_or(("", body));
    let (inside, _) = body.split_once("]:").expect("the closing ]:");
    inside.split(",\n").map(str::to_string).collect()
}

fn parsed<const N: usize, F: FiniteField>(
    output: &str,
    names: [&str; N],
) -> Vec<MultivariatePolynomial<N, F>> {
    listed(output)
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names).expect("the output parses"))
        .collect()
}

fn generators<const N: usize, F: FiniteField>(
    instance: &Instance,
) -> (Vec<MultivariatePolynomial<N, F>>, [String; N]) {
    let names: [String; N] = instance.variables.clone().try_into().expect("width");
    let refs: [&str; N] = std::array::from_fn(|i| names[i].as_str());
    let system = instance
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, refs).expect("corpus parses"))
        .collect();
    (system, names)
}

/// The binary's basis under `task` is the library's reduced basis under `order`, as a set.
fn assert_basis_agrees<const N: usize, F: FiniteField>(
    instance: &Instance,
    task: &str,
    order: MonomialOrder,
) {
    assert_basis_agrees_with::<N, F>(instance, task, order, &[]);
}

/// As [`assert_basis_agrees`], with `extra` on the command line.
fn assert_basis_agrees_with<const N: usize, F: FiniteField>(
    instance: &Instance,
    task: &str,
    order: MonomialOrder,
    extra: &[&str],
) {
    let dir = scratch(&format!("{}-{}{}", instance.name, task, extra.join("")));
    let path = write_input(&dir, instance);
    let mut arguments = vec!["-f", path.to_str().unwrap(), "--task", task];
    arguments.extend_from_slice(extra);
    let out = stdout(&zeebra(&arguments));
    let (system, names) = generators::<N, F>(instance);
    let refs: [&str; N] = std::array::from_fn(|i| names[i].as_str());

    let mut ours: Vec<String> = parsed::<N, F>(&out, refs)
        .iter()
        .map(|p| format!("{:?}", p))
        .collect();
    let mut library: Vec<String> = f4(&system, order)
        .expect("library basis")
        .iter()
        .map(|p| format!("{:?}", p))
        .collect();
    ours.sort();
    library.sort();
    assert_eq!(ours, library, "{} --task {}", instance.name, task);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn test_grevlex_bases_agree_with_the_library() {
    for name in ["katsura-4", "cyclic-4"] {
        let rung = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
        assert_basis_agrees::<4, Reference>(&rung, "gb", GREVLEX);
    }
    let rung = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    assert_basis_agrees::<5, Reference>(&rung, "gb", GREVLEX);
    let rung = instance("katsura-5", SMALL_PRIME_CHARACTERISTIC, GREVLEX).expect("corpus");
    assert_basis_agrees::<5, Zp32003>(&rung, "gb", GREVLEX);
}

// #1354: --engine f4 still selects conventional F4, which returns the library's basis.
#[test]
fn test_the_conventional_engine_agrees_with_the_library() {
    let conventional = ["--engine", "f4", "--threads", "1"];
    let rung = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    assert_basis_agrees_with::<5, Reference>(&rung, "gb", GREVLEX, &conventional);
}

// #1566: the dispatcher returns the library's basis at a built-in prime and at a runtime one.
#[test]
fn test_the_dispatcher_engine_agrees_with_the_library() {
    type Gf65521 = PrimeFieldElement64<65521>;
    let adaptive = ["--engine", "adaptive", "--threads", "1"];
    let rung = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    assert_basis_agrees_with::<5, Reference>(&rung, "gb", GREVLEX, &adaptive);
    assert_basis_agrees_with::<3, Gf65521>(&quadrics(65521), "gb", GREVLEX, &adaptive);
    assert_basis_agrees_with::<3, Gf65521>(
        &quadrics(65521),
        "lex",
        MonomialOrder::Lexicographic,
        &adaptive,
    );
}

// #1336: --probabilistic writes the exact run's answer with the guarantee in the header, and an
// exact run's header says nothing about one.
#[test]
fn test_a_probabilistic_answer_states_its_bound_and_seed() {
    let rung = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    let dir = scratch("probabilistic");
    let path = write_input(&dir, &rung);
    let file = path.to_str().unwrap();
    for task in ["gb", "lex", "eliminant"] {
        let exact = stdout(&zeebra(&["-f", file, "--task", task]));
        assert!(!exact.contains("#answer:"), "{}", task);
        let screened = stdout(&zeebra(&[
            "-f",
            file,
            "--task",
            task,
            "--probabilistic",
            "--error-bound",
            "1e-12",
            "--seed",
            "7",
        ]));
        for line in [
            "#answer:               probabilistic\n",
            "#error bound:          2^-40\n",
            "#seed:                 7 (given)\n",
        ] {
            assert!(
                screened.contains(line),
                "{} lacks {:?}:\n{}",
                task,
                line,
                screened
            );
        }
        assert_eq!(listed(&screened), listed(&exact), "{}", task);
    }
    let point = zeebra(&["-f", file, "--task", "solutions", "--probabilistic"]);
    assert_eq!(point.status.code(), Some(1), "solutions is always exact");
    let _ = std::fs::remove_dir_all(dir);
}

// A reduced lex basis is unique, so the FGLM route must match lex F4 run directly.
#[test]
fn test_the_lex_basis_agrees_with_direct_lex_f4() {
    let rung = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    assert_basis_agrees::<4, Reference>(&rung, "lex", MonomialOrder::Lexicographic);
}

#[test]
fn test_solutions_are_the_librarys_and_satisfy_the_system() {
    let rung = instance("katsura-4", SMALL_PRIME_CHARACTERISTIC, GREVLEX).expect("corpus");
    let dir = scratch("solutions");
    let path = write_input(&dir, &rung);
    let out = stdout(&zeebra(&[
        "-f",
        path.to_str().unwrap(),
        "--task",
        "solutions",
    ]));
    let (system, _) = generators::<4, Zp32003>(&rung);

    let mut ours: Vec<Vec<u64>> = if out.contains("\n[]:") {
        Vec::new()
    } else {
        listed(&out)
            .iter()
            .map(|point| {
                point
                    .trim_matches(|c| c == '[' || c == ']')
                    .split(", ")
                    .map(|value| value.parse().expect("a residue"))
                    .collect()
            })
            .collect()
    };
    for point in &ours {
        let values: [Zp32003; 4] =
            std::array::from_fn(|i| Zp32003::from_str(&point[i].to_string()).expect("residue"));
        for generator in &system {
            assert!(
                generator.eval(&values).is_zero(),
                "{:?} is not a zero",
                point
            );
        }
    }
    let mut library: Vec<Vec<u64>> = solve_zero_dimensional(&system, &mut rand::rngs::OsRng)
        .expect("library solutions")
        .iter()
        .map(|point| {
            point
                .iter()
                .map(|v| v.to_string().parse().unwrap())
                .collect()
        })
        .collect();
    ours.sort();
    library.sort();
    assert!(!library.is_empty(), "katsura-4 has points over GF(32003)");
    assert_eq!(ours, library);
    let _ = std::fs::remove_dir_all(dir);
}

/// Three generic quadrics in three variables over `GF(p)`: zero-dimensional, with points over most
/// primes. Written with canonical residues, which is all the library's parser accepts.
fn quadrics(p: u64) -> Instance {
    let system = vec![
        format!("x^2+y*z+{}", p - 3),
        format!("y^2+{}*x*z+1", p - 1),
        format!("z^2+x*y+{}*x+5", p - 2),
    ];
    Instance::new(
        format!("quadrics-{}", p),
        "quadrics",
        FieldSpec::prime(p),
        ["x", "y", "z"].map(String::from).to_vec(),
        system,
        GREVLEX,
    )
}

// Primes that no compiled pair serves, at a width the built-in primes do not compile (#1315).
#[test]
fn test_primes_outside_the_built_in_pairs_are_served() {
    type Gf65521 = PrimeFieldElement64<65521>;
    type Gf7919 = PrimeFieldElement64<7919>;
    assert_basis_agrees::<3, Gf65521>(&quadrics(65521), "gb", GREVLEX);
    assert_basis_agrees::<3, Gf65521>(&quadrics(65521), "lex", MonomialOrder::Lexicographic);
    // Below the small lane's ceiling, so the other elimination kernel is exercised too.
    assert_basis_agrees::<3, Gf7919>(&quadrics(7919), "gb", GREVLEX);
    // The issue's example: a built-in prime at a width it does not compile.
    assert_basis_agrees::<3, Reference>(&quadrics(REFERENCE_CHARACTERISTIC), "gb", GREVLEX);
}

#[test]
fn test_runtime_prime_solutions_satisfy_the_system() {
    type Gf7919 = PrimeFieldElement64<7919>;
    let rung = quadrics(7919);
    let dir = scratch("runtime-solutions");
    let path = write_input(&dir, &rung);
    let out = stdout(&zeebra(&[
        "-f",
        path.to_str().unwrap(),
        "--task",
        "solutions",
    ]));
    let (system, _) = generators::<3, Gf7919>(&rung);
    let mut ours: Vec<Vec<u64>> = if out.contains("\n[]:") {
        Vec::new()
    } else {
        listed(&out)
            .iter()
            .map(|point| {
                point
                    .trim_matches(|c| c == '[' || c == ']')
                    .split(", ")
                    .map(|value| value.parse().expect("a residue"))
                    .collect()
            })
            .collect()
    };
    let mut library: Vec<Vec<u64>> = solve_zero_dimensional(&system, &mut rand::rngs::OsRng)
        .expect("library solutions")
        .iter()
        .map(|point| {
            point
                .iter()
                .map(|v| v.to_string().parse().unwrap())
                .collect()
        })
        .collect();
    ours.sort();
    library.sort();
    assert!(
        !library.is_empty(),
        "the quadrics have points over GF(7919)"
    );
    assert_eq!(ours, library);
    let _ = std::fs::remove_dir_all(dir);
}

// The acceptance criterion: an arbitrary prime below 2^31 at every width from 1 to 14.
#[test]
fn test_every_width_from_one_to_fourteen_is_served() {
    let dir = scratch("widths");
    for width in 1..=14usize {
        let names: Vec<String> = (1..=width).map(|i| format!("v{}", i)).collect();
        // v_i - i, plus a redundant product, whose reduced basis is the linear part alone.
        let mut system: Vec<String> = (1..=width).map(|i| format!("v{}-{}", i, i)).collect();
        system.push(format!("v1*v{}-{}", width, width));
        let path = dir.join(format!("w{}.ms", width));
        std::fs::write(
            &path,
            format!("{}\n65521\n{}\n", names.join(","), system.join(",\n")),
        )
        .unwrap();
        let out = stdout(&zeebra(&["-f", path.to_str().unwrap()]));
        assert_eq!(listed(&out).len(), width, "width {}: {}", width, out);
    }
    let _ = std::fs::remove_dir_all(dir);
}

// #1316: the board's subprocess adapter drives this binary, reads its answer with msolve's parser,
// and agrees with the in-process adapter on the basis and its leading monomials.
#[test]
fn test_the_subprocess_adapter_agrees_with_the_in_process_one() {
    use std::time::Duration;
    use zeebra::grobner::external::{
        ExternalSolver, Limits, RunStatus, Task, ZeebraCliSolver, ZeebraSolver,
    };
    let dir = scratch("adapter");
    let mut cli = ZeebraCliSolver::new(env!("CARGO_BIN_EXE_zeebra"), &dir);
    let version = cli.probe_version().expect("zeebra -V");
    assert_eq!(version.version, env!("CARGO_PKG_VERSION"));
    let limits = Limits::wall(Duration::from_secs(60)).with_workers(2);
    for name in ["katsura-4", "cyclic-4"] {
        let rung = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
        let report = cli.run(&rung, Task::ReducedGrobnerBasis, &limits);
        assert_eq!(report.solver, "zeebra-cli");
        let RunStatus::Complete(theirs) = report.status else {
            panic!("{}: {:?}", name, report.status)
        };
        let RunStatus::Complete(ours) = ZeebraSolver::new()
            .run(&rung, Task::ReducedGrobnerBasis, &limits)
            .status
        else {
            panic!("{}: the in-process adapter failed", name)
        };
        let (mut theirs_leading, mut ours_leading) = (
            theirs.invariants.leading_monomials.clone().unwrap(),
            ours.invariants.leading_monomials.clone().unwrap(),
        );
        theirs_leading.sort();
        ours_leading.sort();
        assert_eq!(theirs_leading, ours_leading, "{}", name);
        let (system, names) = generators::<4, Reference>(&rung);
        let refs: [&str; 4] = std::array::from_fn(|i| names[i].as_str());
        let mut parsed: Vec<String> = theirs
            .basis
            .unwrap()
            .iter()
            .map(|t| {
                format!(
                    "{:?}",
                    MultivariatePolynomial::<4, Reference>::parse(t, refs).unwrap()
                )
            })
            .collect();
        let mut library: Vec<String> = f4(&system, GREVLEX)
            .unwrap()
            .iter()
            .map(|p| format!("{:?}", p))
            .collect();
        parsed.sort();
        library.sort();
        assert_eq!(parsed, library, "{}", name);
    }
    // The binary's own time limit is a wall-clock stop, not a failure.
    let hard = instance("katsura-9", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    let report = cli.run(
        &hard,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_millis(1)),
    );
    assert!(
        matches!(report.status, RunStatus::StoppedByLimit(_)),
        "{:?}",
        report.status
    );
    let _ = std::fs::remove_dir_all(dir);
}

// #1357: the elimination and dimension tasks, on ideals whose answers are known.
#[test]
fn test_eliminate_and_dimension_answer_known_ideals() {
    let dir = scratch("derived");
    let file = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_string()
    };
    let run = |path: &str, task: &[&str]| {
        let mut arguments = vec!["-f", path, "--task"];
        arguments.extend_from_slice(task);
        stdout(&zeebra(&arguments))
    };

    // x = y^2 and x*z = 1: substituting gives y^2*z = 1.
    let curve = file("curve.ms", "x,y,z\n32003\nx-y^2,x*z-1\n");
    let out = run(&curve, &["eliminate", "--eliminate", "1"]);
    assert!(out.contains("#variable order:       y, z\n"), "{}", out);
    assert!(out.contains("#eliminated variables: x\n"), "{}", out);
    assert_eq!(listed(&out), vec!["1*y^2*z^1+32002"]);

    // The twisted cubic (t, t^2, t^3): eliminating t leaves its three quadrics, and the curve has
    // dimension 1 and degree 3.
    let cubic = file("cubic.ms", "t,x,y,z\n32003\nx-t,y-t^2,z-t^3\n");
    let out = run(&cubic, &["eliminate", "--eliminate", "1"]);
    let mut quadrics = listed(&out);
    quadrics.sort();
    assert_eq!(
        quadrics,
        vec![
            "1*x^1*y^1+32002*z^1",
            "1*x^2+32002*y^1",
            "1*y^2+32002*x^1*z^1"
        ],
        "{}",
        out
    );
    let image = file("image.ms", "x,y,z\n32003\nx^2-y,x*y-z,y^2-x*z\n");
    let out = run(&image, &["dimension"]);
    assert!(out.contains("#krull dimension:      1\n"), "{}", out);
    assert!(out.contains("#degree:               3\n"), "{}", out);
    assert!(!out.contains("quotient dimension"), "{}", out);
    assert_eq!(listed(&out), vec!["1, 3"]);

    // Four points, the unit ideal, and x*y = 0, which is two lines.
    let points = file("points.ms", "x,y\n7\nx^2-1,y^2-1\n");
    let out = run(&points, &["dimension"]);
    assert!(out.contains("#quotient dimension:   4\n"), "{}", out);
    assert_eq!(listed(&out), vec!["0, 4"]);
    assert_eq!(
        listed(&run(&file("unit.ms", "x,y\n7\nx,x-1\n"), &["dimension"])),
        vec!["-1, 0"]
    );
    assert_eq!(
        listed(&run(&file("lines.ms", "x,y\n7\nx*y\n"), &["dimension"])),
        vec!["1, 2"]
    );

    // Eliminating every variable, or none, is a malformed command line.
    let code = |arguments: &[&str]| zeebra(arguments).status.code();
    assert_eq!(
        code(&["-f", &curve, "--task", "eliminate", "--eliminate", "3"]),
        Some(1)
    );
    assert_eq!(code(&["-f", &curve, "--task", "eliminate"]), Some(1));
    let _ = std::fs::remove_dir_all(dir);
}

// #1357: --task saturate is the library's `saturate`, and removes the component where g vanishes.
#[test]
fn test_saturate_agrees_with_the_library() {
    let dir = scratch("saturate");
    let file = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_string()
    };
    let saturate =
        |path: &str, by: &str| stdout(&zeebra(&["-f", path, "--task", "saturate", "--by", by]));

    // The line x = 0 and the point (1, 0): saturating by x leaves the point.
    let component = file("component.ms", "x,y\n32003\nx*y,x^2-x\n");
    let out = saturate(&component, "x");
    assert!(out.contains("#variable order:       x, y\n"), "{}", out);
    assert!(out.contains("#saturated by:         x\n"), "{}", out);
    let mut point = listed(&out);
    point.sort();
    assert_eq!(point, vec!["1*x^1+32002", "1*y^1"], "{}", out);

    // A multi-term g, against the library's saturation.
    let names = ["x", "y", "z"];
    let texts = ["x^3*y-x*z", "x*y^2-x*z^2", "y*z^2-z"];
    let path = file("three.ms", &format!("x,y,z\n32003\n{}\n", texts.join(",")));
    let by = "x^2 - 3*y + 5";
    let ideal: Vec<MultivariatePolynomial<3, Zp32003>> = texts
        .iter()
        .map(|t| MultivariatePolynomial::parse(t, names).unwrap())
        .collect();
    let g = MultivariatePolynomial::parse("x^2-3*y+5", names).unwrap();
    let library = zeebra::grobner::saturate::<3, 4, _>(
        &ideal,
        &g,
        GREVLEX,
        &zeebra::grobner::F4Options::default(),
    )
    .unwrap();
    let mut ours: Vec<String> = parsed::<3, Zp32003>(&saturate(&path, by), names)
        .iter()
        .map(|p| format!("{:?}", p))
        .collect();
    let mut theirs: Vec<String> = library.iter().map(|p| format!("{:?}", p)).collect();
    ours.sort();
    theirs.sort();
    assert_eq!(ours, theirs);

    // Saturating by something in the ideal is the unit ideal; a malformed --by is bad input.
    assert_eq!(listed(&saturate(&component, "x*y")), vec!["1"]);
    let code = |by: &str| {
        zeebra(&["-f", &component, "--task", "saturate", "--by", by])
            .status
            .code()
    };
    assert_eq!(code("(x)"), Some(1));
    assert_eq!(code("x+"), Some(1));
    assert_eq!(code("q"), Some(1));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn test_exit_statuses_distinguish_input_support_and_limits() {
    let dir = scratch("exit");
    let file = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_string()
    };
    let code = |arguments: &[&str]| zeebra(arguments).status.code();

    assert_eq!(code(&[]), Some(1));
    assert_eq!(code(&["-f", &file("bad.ms", "x,y\n7\nx*,\n")]), Some(1));
    assert_eq!(
        code(&["-f", &dir.join("missing.ms").to_string_lossy()]),
        Some(1)
    );
    // GF(13) is not built in but is below 2^31, so it is served. 15 is not a field at all.
    assert_eq!(code(&["-f", &file("gf13.ms", "x,y\n13\nx-1,y\n")]), Some(0));
    assert_eq!(code(&["-f", &file("z15.ms", "x,y\n15\nx-1,y\n")]), Some(1));
    // A prime above 2^31 that is not built in, and a width past the served range.
    assert_eq!(
        code(&["-f", &file("wide.ms", "x,y\n2147483659\nx-1,y\n")]),
        Some(2)
    );
    let wide: Vec<String> = (1..=15).map(|i| format!("v{}", i)).collect();
    let fifteen = format!("{}\n13\n{}\n", wide.join(","), wide.join(","));
    assert_eq!(code(&["-f", &file("fifteen.ms", &fifteen)]), Some(2));
    // Characteristic 0 is out of scope.
    assert_eq!(code(&["-f", &file("q.ms", "x,y\n0\nx-1,y\n")]), Some(2));
    // An extension field is served to ten variables and degree eight (#2395).
    assert_eq!(
        code(&["-f", &file("gf256.ms", "x,y\n2^8/283\nx-1,y\n")]),
        Some(0)
    );
    let eleven: Vec<String> = (1..=11).map(|i| format!("v{}", i)).collect();
    let eleven = format!("{}\n2^8/283\n{}\n", eleven.join(","), eleven.join(","));
    assert_eq!(code(&["-f", &file("eleven.ms", &eleven)]), Some(2));
    assert_eq!(
        code(&["-f", &file("gf512.ms", "x,y\n2^9/529\nx-1,y\n")]),
        Some(2)
    );
    // x^2 + 1 is (x + 1)^2 over GF(2); 27 has degree 4 in base 2 and not 8; and GF(4) has no
    // element 4.
    for (name, text) in [
        ("reducible.ms", "x,y\n2^2/5\nx-1,y\n"),
        ("degree.ms", "x,y\n2^8/27\nx-1,y\n"),
        ("monic.ms", "x,y\n3^2/26\nx-1,y\n"),
        ("index.ms", "x,y\n2^2/7\n4*x-1,y\n"),
    ] {
        assert_eq!(code(&["-f", &file(name, text)]), Some(1), "{name}");
    }
    // A positive-dimensional ideal has no lex basis by conversion.
    let positive = file("positive.ms", "x1,x2,x3,x4\n2147483647\nx1*x2-1\n");
    assert_eq!(code(&["-f", &positive, "--task", "lex"]), Some(2));

    let hard = instance("katsura-9", REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
    let hard = write_input(&dir, &hard);
    assert_eq!(
        code(&["-f", hard.to_str().unwrap(), "--time-limit", "0.001"]),
        Some(3)
    );

    let help = zeebra(&["--help"]);
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("GF(2147483647)"));
    let _ = std::fs::remove_dir_all(dir);
}

// The output file is byte-identical to msolve's `-g 2` output on the same input.
#[test]
#[ignore = "needs msolve on PATH or ZEEBRA_MSOLVE"]
fn test_the_basis_output_is_msolves_byte_for_byte() {
    let msolve = std::env::var("ZEEBRA_MSOLVE").unwrap_or_else(|_| "msolve".to_string());
    let dir = scratch("msolve");
    for name in ["katsura-4", "katsura-5", "cyclic-5"] {
        let rung = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("corpus");
        let path = write_input(&dir, &rung);
        let theirs = dir.join(format!("{}.msolve.out", name));
        let status = Command::new(&msolve)
            .args(["-g", "2", "-f"])
            .arg(&path)
            .arg("-o")
            .arg(&theirs)
            .status()
            .expect("msolve runs");
        assert!(status.success(), "msolve failed on {}", name);
        let theirs = std::fs::read_to_string(&theirs).expect("msolve output");
        let ours = stdout(&zeebra(&["-f", path.to_str().unwrap()]));
        assert_eq!(ours, theirs, "{}", name);
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// The quadrics over a wide prime, as an input file: with negative, unreduced and full-width
/// coefficients, which the command line reduces before the library parses them.
fn wide_quadrics(modulus: &str) -> String {
    format!("x,y,z\n{modulus}\nx^2+y*z-3,\ny^2-x*z+1,\nz^2+x*y+{modulus}*x-2*x+5\n")
}

/// `--task` over a 256-bit field agrees with the library, for the basis and the lex basis.
fn assert_wide_field_agrees<F: FiniteField>(modulus: &str, tag: &str) {
    let minus = |k: u64| (F::zero() - F::new(k)).to_string();
    let names = ["x", "y", "z"];
    let system: Vec<MultivariatePolynomial<3, F>> = [
        format!("x^2+y*z+{}", minus(3)),
        format!("y^2+{}*x*z+1", minus(1)),
        format!("z^2+x*y+{}*x+5", minus(2)),
    ]
    .iter()
    .map(|text| MultivariatePolynomial::parse(text, names).expect("parses"))
    .collect();
    let dir = scratch(tag);
    let path = dir.join("wide.ms");
    std::fs::write(&path, wide_quadrics(modulus)).unwrap();
    for (task, order) in [("gb", GREVLEX), ("lex", MonomialOrder::Lexicographic)] {
        let out = stdout(&zeebra(&["-f", path.to_str().unwrap(), "--task", task]));
        assert!(
            out.contains(&format!("#field characteristic: {}\n", modulus)),
            "{}",
            out
        );
        let sorted = |basis: &[MultivariatePolynomial<3, F>]| {
            let mut text: Vec<String> = basis.iter().map(|p| format!("{:?}", p)).collect();
            text.sort();
            text
        };
        assert_eq!(
            sorted(&parsed::<3, F>(&out, names)),
            sorted(&f4(&system, order).expect("library basis")),
            "{} --task {}",
            tag,
            task
        );
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// GF(3^5) with its Conway modulus `x^5 + 2x + 1`, as a compiled type.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
struct Conway3Pow5;

impl zeebra::fields::IrreduciblePolynomial<3, 5> for Conway3Pow5 {
    const COEFFICIENTS: [u64; 5] = [1, 2, 0, 0, 0];
}

/// GF(65521^2) with its Conway modulus `x^2 + 65518x + 17`.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
struct Conway65521Pow2;

impl zeebra::fields::IrreduciblePolynomial<65521, 2> for Conway65521Pow2 {
    const COEFFICIENTS: [u64; 2] = [17, 65518];
}

/// `--task gb` and `--task lex` over the extension the field line names agree with the library
/// over the compiled type `F` of the same modulus. A coefficient is an element's index on both
/// sides: what the field line's convention reads, and what `F` parses.
fn assert_extension_agrees<F: FiniteField>(line: &str, tag: &str, coefficients: [u64; 6]) {
    let [a, b, c, d, e, f] = coefficients;
    let generators = [
        format!("{a}*x^2+y*z+{b}"),
        format!("y^2+{c}*x*z+{d}*y+1"),
        format!("z^2+{e}*x*y+{f}*x+5"),
    ];
    let names = ["x", "y", "z"];
    let system: Vec<MultivariatePolynomial<3, F>> = generators
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names).expect("parses"))
        .collect();
    let dir = scratch(tag);
    let path = dir.join("extension.ms");
    std::fs::write(
        &path,
        format!("x,y,z\n{line}\n{}\n", generators.join(",\n")),
    )
    .unwrap();
    for (task, order) in [("gb", GREVLEX), ("lex", MonomialOrder::Lexicographic)] {
        let out = stdout(&zeebra(&["-f", path.to_str().unwrap(), "--task", task]));
        assert!(
            out.contains(&format!("#field characteristic: {}\n", line)),
            "{}",
            out
        );
        let sorted = |basis: &[MultivariatePolynomial<3, F>]| {
            let mut text: Vec<String> = basis.iter().map(|p| format!("{:?}", p)).collect();
            text.sort();
            text
        };
        assert_eq!(
            sorted(&parsed::<3, F>(&out, names)),
            sorted(&f4(&system, order).expect("library basis")),
            "{} --task {}",
            tag,
            task
        );
    }
    let _ = std::fs::remove_dir_all(dir);
}

// #2395: the field line `p^k/m`, against the compiled types of the same moduli.
#[test]
fn test_extension_fields_are_served() {
    type Gf3Pow5 = zeebra::fields::ExtensionFieldElement<3, 5, Conway3Pow5>;
    type Gf65521Pow2 = zeebra::fields::ExtensionFieldElement<65521, 2, Conway65521Pow2>;
    // The AES field, and the field Sage builds for GF(2^8).
    assert_extension_agrees::<zeebra::fields::Gf256>(
        "2^8/283",
        "gf256",
        [87, 131, 2, 255, 19, 200],
    );
    assert_extension_agrees::<zeebra::fields::Gf256Mq>(
        "2^8/285",
        "gf256mq",
        [87, 131, 2, 255, 19, 200],
    );
    // 250 = 3^5 + 2*3 + 1.
    assert_extension_agrees::<Gf3Pow5>("3^5/250", "gf243", [5, 242, 17, 100, 3, 81]);
    let modulus = 65521u64 * 65521 + 65518 * 65521 + 17;
    assert_extension_agrees::<Gf65521Pow2>(
        &format!("65521^2/{modulus}"),
        "gf65521pow2",
        [65521, 4293001440, 70000, 2, 65522, 131042],
    );
}

#[test]
fn test_extension_field_points_and_derived_tasks() {
    let dir = scratch("extension-tasks");
    let file = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path.to_str().unwrap().to_string()
    };
    // FIPS 197, section 4.2: {57} * {83} = {c1} in the AES field.
    let aes = file("aes.ms", "x,y,z\n2^8/283\nx+87,\ny+131,\nz+x*y\n");
    let out = stdout(&zeebra(&["-f", &aes, "--task", "solutions"]));
    assert_eq!(listed(&out), ["[87, 131, 193]"], "{out}");

    // y^2 + y + 1 has no root in GF(2) and two in GF(4) = GF(2)[a] / (a^2 + a + 1): a is 2 and
    // a + 1 is 3. With x = a*y the points are (a + 1, a) and (1, a + 1).
    let line = file("line.ms", "x,y\n2^2/7\nx+2*y,\ny^2+y+1\n");
    let out = stdout(&zeebra(&["-f", &line, "--task", "solutions"]));
    let mut points = listed(&out);
    points.sort();
    assert_eq!(points, ["[1, 3]", "[3, 2]"], "{out}");
    let out = stdout(&zeebra(&["-f", &line, "--task", "one-solution"]));
    assert!(points.contains(&listed(&out)[0]), "{out}");
    assert_eq!(
        listed(&stdout(&zeebra(&["-f", &line, "--task", "eliminant"]))),
        ["1*y^2+1*y^1+1"]
    );
    let out = stdout(&zeebra(&["-f", &line, "--task", "dimension"]));
    assert!(out.contains("#krull dimension:      0\n"), "{out}");
    assert_eq!(
        listed(&stdout(&zeebra(&[
            "-f",
            &line,
            "--task",
            "eliminate",
            "--eliminate",
            "1"
        ]))),
        ["1*y^2+1*y^1+1"]
    );
    // (x*y, 2*x^2) : x^infinity is the whole ring.
    let fat = file("fat.ms", "x,y\n2^2/7\nx*y,\n2*x^2\n");
    assert_eq!(
        listed(&stdout(&zeebra(&[
            "-f", &fat, "--task", "saturate", "--by", "x"
        ]))),
        ["1"]
    );
    let help = String::from_utf8_lossy(&zeebra(&["--help"]).stdout).to_string();
    assert!(help.contains("GF(p^k)"), "{help}");
    let _ = std::fs::remove_dir_all(dir);
}

// #1345: Goldilocks, and the pairing scalar fields that no `u64` characteristic names.
#[test]
fn test_the_wide_fields_are_served() {
    use zeebra::fields::{
        Bls12_381Fr, Bn254Fr, BLS12_381_FR_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL,
    };
    type Goldilocks = PrimeFieldElement64<18446744069414584321>;
    assert_wide_field_agrees::<Goldilocks>("18446744069414584321", "goldilocks");
    assert_wide_field_agrees::<Bn254Fr>(BN254_FR_MODULUS_DECIMAL, "bn254");
    assert_wide_field_agrees::<Bls12_381Fr>(BLS12_381_FR_MODULUS_DECIMAL, "bls12-381");
}

#[test]
fn test_wide_field_points_budgets_and_refusals() {
    use zeebra::fields::BN254_FR_MODULUS_DECIMAL as BN254;
    let dir = scratch("wide-edges");
    let run = |text: String, extra: &[&str]| {
        let path = dir.join("in.ms");
        std::fs::write(&path, text).unwrap();
        let mut arguments = vec!["-f", path.to_str().unwrap()];
        arguments.extend(extra);
        zeebra(&arguments)
    };
    // x = -1 and y = 2, so the answer needs a full-width residue.
    let out = stdout(&run(
        format!("x,y\n{BN254}\nx+1,\ny-2\n"),
        &["--task", "solutions"],
    ));
    let minus_one = "21888242871839275222246405745257275088548364400416034343698204186575808495616";
    assert_eq!(
        listed(&out),
        vec![format!("[[{}, 2]", minus_one)[1..].to_string()]
    );

    // A 256-bit prime with no compiled field, and a width past the range: unsupported input.
    let refused = run(
        wide_quadrics(zeebra::fields::CURVE25519_FQ_MODULUS_DECIMAL),
        &[],
    );
    assert_eq!(refused.status.code(), Some(2), "{:?}", refused);
    let names: Vec<String> = (1..=15).map(|i| format!("v{}", i)).collect();
    let refused = run(format!("{}\n{BN254}\nv1-1\n", names.join(",")), &[]);
    assert_eq!(refused.status.code(), Some(2), "{:?}", refused);

    let stopped = run(wide_quadrics(BN254), &["--time-limit", "0.000000001"]);
    assert_eq!(stopped.status.code(), Some(3), "{:?}", stopped);
    let _ = std::fs::remove_dir_all(dir);
}

/// Chandrasekhar-H 6 at GF(65521), a prime served at run time, as #1351's panel writes it.
const CHANDRASEKHAR_H_6: &str = "H1,H2,H3,H4,H5,H6
65521
47042+18479*H1+64501*H1*H6+64331*H1*H5+64093*H1*H4+63736*H1*H3+63141*H1*H2+61951*H1^2,
47042+18479*H2+63736*H2*H6+63481*H2*H5+63141*H2*H4+62665*H2*H3+61951*H2^2+60761*H1*H2,
28563+36958*H3+60761*H3*H6+60166*H3*H5+59401*H3*H4+58381*H3^2+56953*H2*H3+54811*H1*H3,
5042+60479*H4+61237*H4*H6+60761*H4*H5+60166*H4^2+59401*H3*H4+58381*H2*H4+56953*H1*H4,
5057+60464*H5+22681*H5*H6+18397*H5^2+13161*H4*H5+6616*H3*H5+63722*H2*H5+52502*H1*H5,
58815+6706*H6+26251*H6^2+22681*H5*H6+18397*H4*H6+13161*H3*H6+6616*H2*H6+63722*H1*H6
";

/// Eleven variables whose names prefix one another (`x1`, `x10`, `x11`).
fn prefixed_names() -> String {
    let names: Vec<String> = (1..=11).map(|i| format!("x{}", i)).collect();
    let mut system: Vec<String> = (1..=10)
        .map(|i| format!("x{}-{}*x{}*x11-{}", i, i + 1, i + 1, i))
        .collect();
    system.push("x11^3+x10*x11+3".to_string());
    format!("{}\n32003\n{}\n", names.join(","), system.join(",\n"))
}

// #1800: the bytes the command line prints, pinned before its rendering was rewritten: every task
// that renders a basis, at a built-in prime, a prime served at run time and a wide field, with
// names that prefix one another and a probabilistic header. A changed digest is a changed output.
#[test]
fn test_the_printed_answers_are_pinned_byte_for_byte() {
    use zeebra::fields::BN254_FR_MODULUS_DECIMAL as BN254;
    let corpus = |name: &str, p: u64| input_file(&instance(name, p, GREVLEX).expect("corpus"));
    let k6 = corpus("katsura-6", REFERENCE_CHARACTERISTIC);
    let k5 = corpus("katsura-5", REFERENCE_CHARACTERISTIC);
    let h6 = CHANDRASEKHAR_H_6.to_string();
    let lex: &[&str] = &["--task", "lex"];
    let cases: [(&str, String, &[&str]); 14] = [
        ("katsura-6 gb", k6.clone(), &[]),
        ("katsura-6 lex", k6.clone(), lex),
        ("katsura-6 eliminant", k6, &["--task", "eliminant"]),
        (
            "cyclic-5 gb",
            corpus("cyclic-5", REFERENCE_CHARACTERISTIC),
            &[],
        ),
        (
            "mq-random-6 gb",
            corpus("mq-random-6", SMALL_PRIME_CHARACTERISTIC),
            &[],
        ),
        ("chandrasekhar-h-6 gb", h6.clone(), &[]),
        ("chandrasekhar-h-6 lex", h6, lex),
        ("x1..x11 gb", prefixed_names(), &[]),
        ("x1..x11 lex", prefixed_names(), lex),
        (
            "katsura-5 eliminate",
            k5.clone(),
            &["--task", "eliminate", "--eliminate", "2"],
        ),
        (
            "katsura-5 saturate",
            k5.clone(),
            &["--task", "saturate", "--by", "x1*x2-1"],
        ),
        (
            "katsura-5 probabilistic",
            k5,
            &["--probabilistic", "--seed", "7"],
        ),
        ("bn254 gb", wide_quadrics(BN254), &[]),
        ("bn254 lex", wide_quadrics(BN254), lex),
    ];
    // The SHA-256 of each case's standard output, printed by `main` at `1cff7272`.
    let pinned = [
        "926b991d6f07d032087989698d63487265f341aab1fc9a706e0d9758f2b223bc",
        "15957ffdc1936815d254397aef22a8c23f7de7b8f38346c2ae293719f3c7d968",
        "9fb07fce9ed412a3ecb771670c9ca596b969ce2c5aa3ca828edb3790dde2489a",
        "69d9f7b99b53772a6ffe14a5c52bbc69bc0a7633f0084a5a9d7812445894893a",
        "54f3224fbdc79f51a3d7474fdfee618663fda94a2548ae935cdfa10177ff3547",
        "280047687bae346cee0fa4c6c423ced16c17b18515095209732ddeb33a79c9f8",
        "f04533986de7998cc6681a9028ae00548b76b7d1d0be6ccb09d7eaaae9addf08",
        "3e425e574afcfbeba4c921c44dd6fcea6736317b7944264fcf10c8888ad4b08a",
        "38f084173fc3cd0b917824f52b43ab84d1198f9cbb243e50f00f1f667112fafa",
        "1f80c6bfb73bb3ba878659eec3f9cecf341bf1d8d1bad3a9049e5aa1fa484311",
        "762d7c374139af969e78a307b5fa62cb9f7a87d803fa8b9b82207445d70f197c",
        "c897b8658979708437808c065324ec56c7325d8669b3a2ec9725610eb11aa84c",
        "78c64946648b57634813ff434731b57a384eb4ecb07a731c4ded96e7d4b3a4f5",
        "7fbc1f1afd624c03a26b2e646a7a60c69a73c991a2a74ded9869bda1a78564f1",
    ];
    let dir = scratch("pinned");
    let mut differ = Vec::new();
    for (at, ((label, text, extra), expected)) in cases.iter().zip(pinned).enumerate() {
        let path = dir.join(format!("{}.ms", at));
        std::fs::write(&path, text).expect("input file");
        let mut arguments = vec!["-t", "1", "-f", path.to_str().unwrap()];
        arguments.extend_from_slice(extra);
        let digest = zeebra::util::sha256_hex(stdout(&zeebra(&arguments)).as_bytes());
        if digest != expected {
            differ.push(format!("{} ({}): {}", label, path.display(), digest));
        }
    }
    assert!(differ.is_empty(), "{:#?}", differ);
    let _ = std::fs::remove_dir_all(dir);
}
