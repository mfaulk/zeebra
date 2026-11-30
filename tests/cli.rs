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
use zeebra::grobner::external::{instance, msolve::input_file, Instance, REFERENCE_CHARACTERISTIC};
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
    let dir = scratch(&format!("{}-{}", instance.name, task));
    let path = write_input(&dir, instance);
    let out = stdout(&zeebra(&["-f", path.to_str().unwrap(), "--task", task]));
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
    // GF(13) is not built in, characteristic 0 is out of scope, and so are extension fields.
    assert_eq!(code(&["-f", &file("gf13.ms", "x,y\n13\nx-1,y\n")]), Some(2));
    assert_eq!(code(&["-f", &file("q.ms", "x,y\n0\nx-1,y\n")]), Some(2));
    assert_eq!(
        code(&["-f", &file("gf256.ms", "x,y\n2^8/283\nx-1,y\n")]),
        Some(2)
    );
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
