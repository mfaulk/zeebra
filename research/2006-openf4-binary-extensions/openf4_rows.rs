//! #2006: planted dense MQ and planted bilinear rows at GF(16), both GF(256) moduli, GF(31) and
//! GF(2^31 - 1), through Zeebra, the pinned OpenF4 driver and Singular, with every basis compared
//! by field arithmetic. One JSON line per (row, field), then the mismatched-modulus control.
//!
//!     openf4_rows <work-dir> [repetitions] [--row NAME] [--field LABEL] [--engine NAME]
//!
//! `--row` and `--field` keep one cell and `--engine` (`zeebra`, `openf4`, `singular`) one engine,
//! which is the form a bench-host job arm takes; a column that needs an engine left out is null.
//!
//! Copy into `examples/` to build (see this directory's README). Needs
//! `tools/external/provision-openf4.sh`; Singular is read from `ZEEBRA_SINGULAR` or `PATH`.
use std::{path::Path, time::Duration};

use rand::{rngs::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{
        BinaryFieldElement, KnownOrder, Zp2147483647, Zp31, X4_X_1, X8_X4_X3_X2_1, X8_X4_X3_X_1,
    },
    grobner::{
        differential::polynomial_to_string,
        external::{
            openf4::bases_agree, ExternalSolver, FieldSpec, Instance, Limits, OpenF4Solver,
            RunReport, SingularSolver, Support, Task, ZeebraSolver,
        },
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WALL: Duration = Duration::from_secs(600);
const SEED: u64 = 2006;

/// Which cells and engines one invocation runs.
struct Selection {
    row: Option<String>,
    field: Option<String>,
    engine: Option<String>,
    repetitions: usize,
}

impl Selection {
    fn runs(&self, engine: &str) -> usize {
        match &self.engine {
            Some(only) if only != engine => 0,
            _ => self.repetitions,
        }
    }
}

#[derive(Clone, Copy)]
enum Shape {
    /// Every monomial of degree at most two, `m` equations.
    DenseMq { m: usize },
    /// Every product of one of the first `nx` variables with one of the rest, every linear term
    /// and a constant, `m` equations.
    Bilinear { nx: usize, m: usize },
}

impl Shape {
    fn name(self, n: usize) -> String {
        match self {
            Self::DenseMq { m } => format!("mq-n{n}-m{m}"),
            Self::Bilinear { nx, m } => format!("bilinear-{nx}x{}-m{m}", n - nx),
        }
    }
}

/// A uniformly random element; `nonzero` draws from the q - 1 units.
fn element<F: KnownOrder>(rng: &mut StdRng, nonzero: bool) -> F {
    let q = F::order_u128().expect("a small field");
    let low = u128::from(nonzero);
    let index = low + u128::from(rng.next_u64()) % (q - low);
    F::element_at(index).expect("below the order")
}

/// The shape's monomials with nonzero seeded coefficients, and each constant set so a seeded
/// point is a root.
fn planted<const N: usize, F: FiniteField + KnownOrder>(
    shape: Shape,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut rng = StdRng::seed_from_u64(SEED);
    let point: Vec<F> = (0..N).map(|_| element(&mut rng, true)).collect();
    let mut monomials = Vec::new();
    let (pairs, m): (Vec<(usize, usize)>, usize) = match shape {
        Shape::DenseMq { m } => (
            (0..N).flat_map(|i| (i..N).map(move |j| (i, j))).collect(),
            m,
        ),
        Shape::Bilinear { nx, m } => (
            (0..nx).flat_map(|i| (nx..N).map(move |j| (i, j))).collect(),
            m,
        ),
    };
    for (i, j) in pairs {
        let mut e = [0u32; N];
        e[i] += 1;
        e[j] += 1;
        monomials.push(Monomial::new(&e));
    }
    for i in 0..N {
        monomials.push(Monomial::univariate(i, 1));
    }
    (0..m)
        .map(|_| {
            let mut terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|mono| (*mono, element(&mut rng, true)))
                .collect();
            let value = terms
                .iter()
                .fold(F::zero(), |acc, (mono, c)| acc + *c * mono.eval(&point));
            terms.push((Monomial::one(), F::zero() - value));
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn instance<const N: usize, F: FiniteField + KnownOrder>(
    shape: Shape,
    field: FieldSpec,
) -> Instance {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let system = planted::<N, F>(shape)
        .iter()
        .map(|p| polynomial_to_string(p, &refs, ORDER))
        .collect();
    Instance::new(shape.name(N), "planted", field, names, system, ORDER)
}

fn seconds(reports: &[RunReport]) -> String {
    let walls: Vec<String> = reports
        .iter()
        .map(|r| format!("{:.6}", r.measurement.wall.as_secs_f64()))
        .collect();
    format!("[{}]", walls.join(","))
}

fn stage(report: &RunReport, name: &str) -> String {
    report
        .measurement
        .stages
        .iter()
        .find(|(stage, _)| stage == name)
        .map_or("null".to_string(), |(_, d)| {
            format!("{:.6}", d.as_secs_f64())
        })
}

fn basis(report: &RunReport) -> Option<&Vec<String>> {
    report
        .status
        .answer()
        .and_then(|answer| answer.basis.as_ref())
}

#[allow(clippy::too_many_arguments)]
fn one<const N: usize, F: FiniteField + KnownOrder>(
    shape: Shape,
    label: &str,
    field: FieldSpec,
    reference: ZeebraSolver,
    work: &Path,
    selection: &Selection,
) {
    if selection
        .row
        .as_ref()
        .is_some_and(|row| *row != shape.name(N))
        || selection.field.as_ref().is_some_and(|field| field != label)
    {
        return;
    }
    let row = instance::<N, F>(shape, field);
    let limits = Limits::wall(WALL).with_workers(1);
    let task = Task::ReducedGrobnerBasis;
    let zeebra: Vec<RunReport> = (0..selection.runs("zeebra"))
        .map(|_| reference.clone().run(&row, task, &limits))
        .collect();
    let mut openf4_solver = OpenF4Solver::from_env(work.join("openf4"))
        .expect("a scratch directory")
        .with_reference(reference.clone());
    let openf4: Vec<RunReport> = (0..selection.runs("openf4"))
        .map(|_| openf4_solver.run(&row, task, &limits))
        .collect();
    let singular_binary = std::env::var("ZEEBRA_SINGULAR").unwrap_or_else(|_| "Singular".into());
    let mut singular_solver =
        SingularSolver::with_binary(singular_binary, work.join("singular"), WALL)
            .expect("a scratch directory");
    let singular: Vec<RunReport> = match singular_solver.supports(&row, task) {
        Support::Yes => (0..selection.runs("singular"))
            .map(|_| singular_solver.run(&row, task, &limits))
            .collect(),
        Support::No(_) => Vec::new(),
    };
    let ours = openf4.first().and_then(basis);
    let agree = |other: Option<&Vec<String>>| match (ours, other) {
        (Some(ours), Some(theirs)) => bases_agree(&row.field, ours, theirs)
            .map_or("null".to_string(), |same| same.to_string()),
        _ => "null".to_string(),
    };
    println!(
        "{{\"row\":\"{}\",\"field\":\"{label}\",\"variables\":{N},\"equations\":{},\
         \"openf4_verified\":{},\"basis_size\":{},\"zeebra_wall_s\":{},\"openf4_wall_s\":{},\
         \"openf4_solve_s\":{},\"singular_wall_s\":{},\"singular_supported\":{},\
         \"openf4_equals_zeebra\":{},\"openf4_equals_singular\":{}}}",
        row.name,
        row.system.len(),
        match openf4.is_empty() {
            true => "null".to_string(),
            false => openf4.iter().all(|r| r.status.is_verified()).to_string(),
        },
        ours.map_or(0, Vec::len),
        seconds(&zeebra),
        seconds(&openf4),
        openf4
            .first()
            .map_or("null".to_string(), |r| stage(r, "engine-solve")),
        seconds(&singular),
        singular_solver.supports(&row, task) == Support::Yes,
        agree(zeebra.first().and_then(basis)),
        agree(singular.first().and_then(basis)),
    );
}

fn all_fields<const N: usize>(shape: Shape, work: &Path, selection: &Selection) {
    let binary = ZeebraSolver::new()
        .with_binary_instantiation::<N, X4_X_1>()
        .and_then(ZeebraSolver::with_binary_instantiation::<N, X8_X4_X3_X2_1>)
        .and_then(ZeebraSolver::with_binary_instantiation::<N, X8_X4_X3_X_1>)
        .expect("binary instantiations");
    let prime = ZeebraSolver::new()
        .with_instantiation::<N, Zp31>()
        .and_then(ZeebraSolver::with_instantiation::<N, Zp2147483647>)
        .expect("prime instantiations");
    one::<N, BinaryFieldElement<X4_X_1>>(
        shape,
        "gf16",
        FieldSpec::extension(2, 4, "t^4+t+1"),
        binary.clone(),
        work,
        selection,
    );
    one::<N, BinaryFieldElement<X8_X4_X3_X2_1>>(
        shape,
        "gf256-0x11d",
        FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1"),
        binary.clone(),
        work,
        selection,
    );
    one::<N, BinaryFieldElement<X8_X4_X3_X_1>>(
        shape,
        "gf256-0x11b",
        FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1"),
        binary,
        work,
        selection,
    );
    one::<N, Zp31>(
        shape,
        "gf31",
        FieldSpec::prime(31),
        prime.clone(),
        work,
        selection,
    );
    one::<N, Zp2147483647>(
        shape,
        "m31",
        FieldSpec::prime(2_147_483_647),
        prime,
        work,
        selection,
    );
}

/// The same coefficient text posed over one GF(256) modulus and compared with Zeebra's basis over
/// the other must disagree, in both directions.
fn mismatch(work: &Path) {
    let reference = ZeebraSolver::new()
        .with_binary_instantiation::<8, X8_X4_X3_X2_1>()
        .and_then(ZeebraSolver::with_binary_instantiation::<8, X8_X4_X3_X_1>)
        .expect("binary instantiations");
    let shape = Shape::DenseMq { m: 16 };
    let aes = instance::<8, BinaryFieldElement<X8_X4_X3_X_1>>(
        shape,
        FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1"),
    );
    let mut relabelled = aes.clone();
    relabelled.field = FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1");
    let limits = Limits::wall(WALL).with_workers(1);
    let task = Task::ReducedGrobnerBasis;
    let mut solver = OpenF4Solver::from_env(work.join("openf4"))
        .expect("a scratch directory")
        .with_reference(reference.clone());
    for (posed, checked) in [(&aes, &relabelled), (&relabelled, &aes)] {
        let ours = solver.run(posed, task, &limits);
        let theirs = reference.clone().run(checked, task, &limits);
        let same = match (basis(&ours), basis(&theirs)) {
            (Some(a), Some(b)) => bases_agree(&checked.field, a, b).ok(),
            _ => None,
        };
        println!(
            "{{\"control\":\"mismatched-modulus\",\"row\":\"{}\",\"openf4_over\":\"{}\",\
             \"zeebra_over\":\"{}\",\"openf4_verified_over_its_own\":{},\"bases_agree\":{}}}",
            posed.name,
            posed.field.defining_polynomial.as_deref().unwrap_or(""),
            checked.field.defining_polynomial.as_deref().unwrap_or(""),
            ours.status.is_verified(),
            same.map_or("null".to_string(), |s| s.to_string()),
        );
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let usage = "usage: openf4_rows <work-dir> [repetitions] [--row R] [--field F] [--engine E]";
    let work = args.next().expect(usage);
    let mut selection = Selection {
        row: None,
        field: None,
        engine: None,
        repetitions: 3,
    };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--row" => selection.row = Some(args.next().expect(usage)),
            "--field" => selection.field = Some(args.next().expect(usage)),
            "--engine" => selection.engine = Some(args.next().expect(usage)),
            count => selection.repetitions = count.parse().expect(usage),
        }
    }
    // The solvers run with the scratch directory as their working directory, so it is absolute.
    std::fs::create_dir_all(&work).expect("a scratch directory");
    let work = std::fs::canonicalize(&work).expect("a scratch directory");
    let work = work.as_path();
    all_fields::<8>(Shape::DenseMq { m: 16 }, work, &selection);
    all_fields::<10>(Shape::DenseMq { m: 20 }, work, &selection);
    all_fields::<12>(Shape::DenseMq { m: 24 }, work, &selection);
    all_fields::<14>(Shape::DenseMq { m: 28 }, work, &selection);
    all_fields::<8>(Shape::Bilinear { nx: 4, m: 10 }, work, &selection);
    all_fields::<10>(Shape::Bilinear { nx: 5, m: 12 }, work, &selection);
    all_fields::<12>(Shape::Bilinear { nx: 6, m: 14 }, work, &selection);
    if selection.row.is_none() && selection.field.is_none() && selection.engine.is_none() {
        mismatch(work);
    }
}
