//! Zeebra's side of the per-primitive univariate comparison against FLINT and NTL (#1206, #2428).
//!
//! Each side runs as its own process on the same job file and times its own call, so parsing and
//! process start-up are outside every figure. `export` writes the jobs; `run` executes one with
//! Zeebra's default entry point and writes the result in the format the FLINT and NTL drivers
//! write, so the harness can `cmp` the outputs before it times anything.
//!
//! ```text
//! cargo run --release --example univariate_primitives -- export dir=<d> field=<f> primitive=<p> n=<size> [structure=<s>]
//! cargo run --release --example univariate_primitives -- run path=<job> [reps=3] [out=<file>]
//! ```
//!
//! A job is `modulus <p>`, `primitive <name>`, then operand blocks `vec <len>` followed by `len`
//! decimal residues one per line. Outputs are one line per value: a polynomial is its coefficients
//! low to high, space-separated (the zero polynomial is an empty line); a scalar is itself; roots
//! are one per line, in any order (the harness sorts them). The harness, the operand shapes of
//! each primitive and the input structures (#2428) are in
//! `tools/external/univariate-primitives/README.md`.
//!
//! Beside `time_ns` and `min_ns`, `run` prints the first call's time (`first_ns`), the conversion
//! from decimal to polynomials (`convert_ns`, `convert_allocs`), any precomputation kept outside
//! the call (`precompute_ns`), and one further steady-state call counted by the allocator below:
//! `allocs`, `alloc_bytes` and `peak_heap_bytes` (live bytes above the operands). `rss_growth_bytes`
//! is the process's peak RSS after the calls minus before them. `PRIMITIVE_THREADS` sets the
//! workers of the primitives here with a parallel path: `ntt`, and the transform products of
//! `mulfft` and `divrem` (#2550).

use std::{
    alloc::{GlobalAlloc, Layout, System},
    collections::HashSet,
    fmt::Write as _,
    path::{Path, PathBuf},
    sync::atomic::{AtomicBool, AtomicIsize, AtomicUsize, Ordering},
    time::{Duration, Instant},
};

use rand::{prelude::StdRng, Rng, SeedableRng};
use zeebra::{
    compose_mod, div_with_remainder_with, evaluate_parallel,
    fields::{
        BabyBear, Bn254Fr, KoalaBear, Mersenne31, Zp18446744069414584321, Zp18446744073709551557,
    },
    gcd, lagrange_interpolate, multiply_with, multipoint_evaluate,
    pow_mod_limbs_unstable as pow_mod_limbs, resultant, roots, with_bluestein, xgcd, FFTDomain,
    KnownOrder, Polynomial, ProductOptions, UnivariatePolynomial,
};

/// Counts allocations and live heap bytes while `COUNTING` is set, which `run` sets only around
/// the conversion and one untimed steady-state call: a timed call pays one relaxed load per
/// allocation.
struct Counting;
static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);
static LIVE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

impl Counting {
    fn grow(size: usize) {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        BYTES.fetch_add(size, Ordering::Relaxed);
        let live = LIVE.fetch_add(size as isize, Ordering::Relaxed) + size as isize;
        PEAK.fetch_max(live, Ordering::Relaxed);
    }

    /// Zeroes the counters and starts counting.
    fn start() {
        ALLOCS.store(0, Ordering::Relaxed);
        BYTES.store(0, Ordering::Relaxed);
        LIVE.store(0, Ordering::Relaxed);
        PEAK.store(0, Ordering::Relaxed);
        COUNTING.store(true, Ordering::SeqCst);
    }

    /// Stops counting and returns (allocations, bytes allocated, peak live bytes).
    fn stop() -> (usize, usize, isize) {
        COUNTING.store(false, Ordering::SeqCst);
        (
            ALLOCS.load(Ordering::Relaxed),
            BYTES.load(Ordering::Relaxed),
            PEAK.load(Ordering::Relaxed),
        )
    }
}

// SAFETY: every call is forwarded to `System` unchanged; the counters are bookkeeping only.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            Counting::grow(layout.size());
        }
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if COUNTING.load(Ordering::Relaxed) {
            LIVE.fetch_sub(layout.size() as isize, Ordering::Relaxed);
        }
        System.dealloc(pointer, layout)
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            // A realloc is a fresh allocation for the count; the live total moves by the change.
            ALLOCS.fetch_add(1, Ordering::Relaxed);
            BYTES.fetch_add(size, Ordering::Relaxed);
            let delta = size as isize - layout.size() as isize;
            let live = LIVE.fetch_add(delta, Ordering::Relaxed) + delta;
            PEAK.fetch_max(live, Ordering::Relaxed);
        }
        System.realloc(pointer, layout, size)
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The process's peak resident set size in bytes, from `getrusage`, the call the C drivers make.
#[cfg(unix)]
fn max_rss_bytes() -> u64 {
    /// `struct timeval` on 64-bit Darwin and Linux: 16 bytes either way, given the padding.
    #[repr(C)]
    #[derive(Default)]
    struct Timeval {
        seconds: i64,
        micros: i64,
    }
    /// `struct rusage`: two times, then fourteen `long`s, of which `ru_maxrss` is the first.
    #[repr(C)]
    #[derive(Default)]
    struct Rusage {
        user: Timeval,
        system: Timeval,
        counts: [i64; 14],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut usage = Rusage::default();
    // SAFETY: `usage` has the layout of `struct rusage` on both targets, and the call fills it.
    if unsafe { getrusage(0, &mut usage) } != 0 {
        return 0;
    }
    let maxrss = usage.counts[0].max(0) as u64;
    // Darwin reports bytes, Linux kilobytes.
    if cfg!(target_os = "macos") {
        maxrss
    } else {
        maxrss * 1024
    }
}

#[cfg(not(unix))]
fn max_rss_bytes() -> u64 {
    0
}

const KOALABEAR: &str = "2130706433";
const GOLDILOCKS: &str = "18446744069414584321";
const P64_59: &str = "18446744073709551557";
const BN254_FR: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";
const BABYBEAR: &str = "2013265921";
const MERSENNE31: &str = "2147483647";

/// Every primitive the comparison covers. Append only: a job's seed is its primitive's index here.
///
/// `mulfft` is Zeebra's `multiply`, which reaches the transform; `mul` is the `&a * &b` operator
/// the univariate layer is built on, which reaches it too since #1225. The other libraries run
/// their ordinary product for both. `ntt` is Zeebra's forward transform over a domain of the
/// operand's length, power of two or not (#2428); the drivers have no counterpart.
const PRIMITIVES: [&str; 12] = [
    "mul",
    "divrem",
    "gcd",
    "xgcd",
    "powmod",
    "roots",
    "multieval",
    "interpolate",
    "compose",
    "resultant",
    "mulfft",
    "ntt",
];

/// The operand structures (#2428). Append only: a non-dense job's seed carries the index.
///
/// - `dense`: uniform coefficients, #1206's operands.
/// - `sparse16`, `sparse256`: each interior coefficient nonzero with probability 1/16 or 1/256,
///   the end coefficients always nonzero. For `interpolate` the values are sparse instead.
/// - `gcdhalf`: `a = g u`, `b = g v` with `g` monic of degree n/2, so the gcd has degree n/2 and
///   the resultant vanishes.
/// - `gcdone`: `a = (x - r) u`, `b = (x - r) v`: one shared root, gcd of degree 1, resultant 0.
/// - `gcdnear`: `gcdhalf` with a random polynomial of degree 2 added to `a`, so the remainder
///   sequence drops from about degree n/2 to below 3 in one step; gcd 1, resultant nonzero.
/// - `sqfree`: `a = s^(n/4)` for a random monic quartic `s`, `b = a'`: the squarefree part has
///   degree 4 and `gcd(a, a')` degree n − 4.
///
/// The planted products use the schoolbook loop in this file, not the library under test, so
/// they are bounded at n = 2^15.
const STRUCTURES: [&str; 7] = [
    "dense",
    "sparse16",
    "sparse256",
    "gcdhalf",
    "gcdone",
    "gcdnear",
    "sqfree",
];

/// The largest n a planted structure is built at: its schoolbook products are quadratic.
const PLANTED_MAX: usize = 1 << 15;

/// Little-endian 64-bit limbs of a decimal string.
fn decimal_limbs(decimal: &str) -> Vec<u64> {
    let mut limbs: Vec<u64> = Vec::new();
    for digit in decimal.bytes() {
        assert!(digit.is_ascii_digit(), "not a decimal: {decimal}");
        let mut carry = u128::from(digit - b'0');
        for limb in &mut limbs {
            let wide = u128::from(*limb) * 10 + carry;
            *limb = wide as u64;
            carry = wide >> 64;
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    limbs
}

fn check_modulus<F: KnownOrder>(decimal: &str) {
    assert_eq!(
        decimal_limbs(decimal),
        F::order_limbs(),
        "modulus constant {decimal} is not the field order"
    );
}

/// `len` uniform residues.
fn random_vec<F: KnownOrder>(len: usize, rng: &mut StdRng) -> Vec<F> {
    (0..len).map(|_| F::random(rng)).collect()
}

/// A uniform nonzero residue.
fn nonzero<F: KnownOrder>(rng: &mut StdRng) -> F {
    loop {
        let x = F::random(rng);
        if !x.is_zero() {
            return x;
        }
    }
}

/// A random polynomial of exactly degree `n`; monic when asked.
fn random_poly<F: KnownOrder>(n: usize, monic: bool, rng: &mut StdRng) -> Vec<F> {
    let mut c = random_vec::<F>(n + 1, rng);
    if monic {
        c[n] = F::one();
    }
    while c[n].is_zero() {
        c[n] = F::random(rng);
    }
    c
}

/// A polynomial of exactly degree `n` whose interior coefficients are nonzero with probability
/// `1 / inverse_density`; the constant and leading coefficients are always nonzero.
fn sparse_poly<F: KnownOrder>(
    n: usize,
    monic: bool,
    inverse_density: u32,
    rng: &mut StdRng,
) -> Vec<F> {
    let mut c = vec![F::zero(); n + 1];
    for coefficient in c.iter_mut().take(n).skip(1) {
        if rng.gen_range(0..inverse_density) == 0 {
            *coefficient = nonzero(rng);
        }
    }
    c[0] = nonzero(rng);
    c[n] = if monic { F::one() } else { nonzero(rng) };
    c
}

/// `a b` by the schoolbook loop: the planted operands must not come from the code under test.
fn schoolbook<F: KnownOrder>(a: &[F], b: &[F]) -> Vec<F> {
    let mut c = vec![F::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            c[i + j] += *x * *y;
        }
    }
    c
}

/// `n` distinct random residues.
fn distinct_points<F: KnownOrder>(n: usize, rng: &mut StdRng) -> Vec<F> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let x = F::random(rng);
        if seen.insert(x.to_string()) {
            out.push(x);
        }
    }
    out
}

/// The gcd-shaped pair (`a` of degree n, `b` of degree n − 1) of a planted structure.
fn planted_pair<F: KnownOrder>(structure: &str, n: usize, rng: &mut StdRng) -> Vec<Vec<F>> {
    assert!(
        (8..=PLANTED_MAX).contains(&n),
        "planted structures are built for 8 <= n <= {PLANTED_MAX}, not {n}"
    );
    match structure {
        "gcdhalf" | "gcdnear" => {
            let h = n / 2;
            let g = random_poly::<F>(h, true, rng);
            let u = random_poly::<F>(n - h, false, rng);
            let v = random_poly::<F>(n - h - 1, false, rng);
            let mut a = schoolbook(&g, &u);
            if structure == "gcdnear" {
                for (c, e) in a.iter_mut().zip(random_vec::<F>(3, rng)) {
                    *c += e;
                }
            }
            vec![a, schoolbook(&g, &v)]
        }
        "gcdone" => {
            let r = F::random(rng);
            let linear = [F::zero() - r, F::one()];
            let u = random_poly::<F>(n - 1, false, rng);
            let v = random_poly::<F>(n - 2, false, rng);
            vec![schoolbook(&linear, &u), schoolbook(&linear, &v)]
        }
        "sqfree" => {
            assert_eq!(n % 4, 0, "sqfree needs 4 | n");
            let s = random_poly::<F>(4, true, rng);
            let mut a = vec![F::one()];
            for _ in 0..n / 4 {
                a = schoolbook(&a, &s);
            }
            let derivative: Vec<F> = (1..a.len()).map(|i| F::new(i as u64) * a[i]).collect();
            vec![a, derivative]
        }
        other => panic!("not a planted structure: {other}"),
    }
}

/// The operands of `primitive` at size `n` and `structure`, or `None` for a combination that is
/// not defined (the harness skips it).
fn operands<F: KnownOrder>(
    primitive: &str,
    structure: &str,
    n: usize,
    rng: &mut StdRng,
) -> Option<Vec<Vec<F>>> {
    let density = match structure {
        "dense" => None,
        "sparse16" => Some(16),
        "sparse256" => Some(256),
        "gcdhalf" | "gcdone" | "gcdnear" | "sqfree" => {
            return matches!(primitive, "gcd" | "xgcd" | "resultant")
                .then(|| planted_pair(structure, n, rng));
        }
        other => panic!("unknown structure {other}; expected one of {STRUCTURES:?}"),
    };
    let poly = |n: usize, monic: bool, rng: &mut StdRng| match density {
        None => random_poly(n, monic, rng),
        Some(d) => sparse_poly(n, monic, d, rng),
    };
    Some(match primitive {
        "mul" | "mulfft" => vec![poly(n, false, rng), poly(n, false, rng)],
        "divrem" => vec![poly(2 * n, false, rng), poly(n, false, rng)],
        "gcd" | "xgcd" | "resultant" => vec![poly(n, false, rng), poly(n - 1, false, rng)],
        "interpolate" => {
            let points = distinct_points(n, rng);
            let values = match density {
                None => random_vec(n, rng),
                Some(d) => (0..n)
                    .map(|_| {
                        if rng.gen_range(0..d) == 0 {
                            nonzero(rng)
                        } else {
                            F::zero()
                        }
                    })
                    .collect(),
            };
            vec![points, values]
        }
        _ if density.is_some() => return None,
        "powmod" | "roots" => vec![random_poly(n, true, rng)],
        "multieval" => vec![random_poly(n - 1, false, rng), distinct_points(n, rng)],
        "compose" => vec![
            random_poly(n - 1, false, rng),
            random_poly(n - 1, false, rng),
            random_poly(n, true, rng),
        ],
        "ntt" => vec![random_vec(n, rng)],
        other => panic!("unknown primitive {other}"),
    })
}

/// Writes `<dir>/<field>-<structure>-<primitive>-<n>.job` and prints its path, or prints
/// `unsupported` and exits 3 for a (primitive, structure) pair that is not defined.
fn write_job<F: KnownOrder>(
    dir: &Path,
    field: &str,
    modulus: &str,
    primitive: &str,
    structure: &str,
    n: usize,
) {
    check_modulus::<F>(modulus);
    // One seed per (field, primitive, size, structure), so a job is the same bytes whenever it is
    // exported. A dense job keeps #1206's seed.
    let index = PRIMITIVES
        .iter()
        .position(|p| *p == primitive)
        .unwrap_or_else(|| panic!("unknown primitive {primitive}"));
    let field_index = FIELDS.iter().position(|f| *f == field).unwrap();
    let structure_index = STRUCTURES
        .iter()
        .position(|s| *s == structure)
        .unwrap_or_else(|| panic!("unknown structure {structure}; expected one of {STRUCTURES:?}"));
    let seed = 0x1206_0000_0000
        ^ (n as u64) << 8
        ^ (index as u64) << 4
        ^ field_index as u64
        ^ (structure_index as u64) << 44;
    let mut rng = StdRng::seed_from_u64(seed);
    let Some(blocks) = operands::<F>(primitive, structure, n, &mut rng) else {
        println!("unsupported");
        std::process::exit(3);
    };
    let mut text = format!("modulus {modulus}\nprimitive {primitive}\n");
    for v in blocks {
        writeln!(text, "vec {}", v.len()).unwrap();
        for c in v {
            writeln!(text, "{c}").unwrap();
        }
    }
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("creating {}: {e}", dir.display()));
    let name = if structure == "dense" {
        format!("{field}-{primitive}-{n}.job")
    } else {
        format!("{field}-{structure}-{primitive}-{n}.job")
    };
    let path = dir.join(name);
    std::fs::write(&path, text).unwrap_or_else(|e| panic!("writing {}: {e}", path.display()));
    println!("{}", path.display());
}

/// The fields, by the names jobs and reports use. Append only: a job's seed is the index here.
const FIELDS: [&str; 6] = [
    "koalabear",
    "goldilocks",
    "p64m59",
    "bn254fr",
    "babybear",
    "m31",
];

/// One job: the files reach hundreds of megabytes at 2^20 over BN254, so the harness exports each
/// just before it runs it and deletes it afterwards.
fn export(dir: &Path, field: &str, primitive: &str, structure: &str, n: usize) {
    match field {
        "koalabear" => write_job::<KoalaBear>(dir, field, KOALABEAR, primitive, structure, n),
        "goldilocks" => {
            write_job::<Zp18446744069414584321>(dir, field, GOLDILOCKS, primitive, structure, n)
        }
        "p64m59" => {
            write_job::<Zp18446744073709551557>(dir, field, P64_59, primitive, structure, n)
        }
        "bn254fr" => write_job::<Bn254Fr>(dir, field, BN254_FR, primitive, structure, n),
        "babybear" => write_job::<BabyBear>(dir, field, BABYBEAR, primitive, structure, n),
        "m31" => write_job::<Mersenne31>(dir, field, MERSENNE31, primitive, structure, n),
        other => panic!("unknown field {other}; expected one of {FIELDS:?}"),
    }
}

fn poly_line<F: KnownOrder>(p: &UnivariatePolynomial<F>) -> String {
    if p.is_zero() {
        return String::new();
    }
    let c = p.coefficients();
    c[..=p.degree() as usize]
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

fn values_line<F: KnownOrder>(v: &[F]) -> String {
    v.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

/// What one call returns, kept typed so that formatting happens after the timer stops, as it
/// does in the C drivers.
enum Output<F: KnownOrder> {
    Polys(Vec<UnivariatePolynomial<F>>),
    Values(Vec<F>),
    Roots(Vec<F>),
    Scalar(F),
}

impl<F: KnownOrder> Output<F> {
    fn lines(&self) -> Vec<String> {
        match self {
            Output::Polys(ps) => ps.iter().map(poly_line).collect(),
            Output::Values(v) => vec![values_line(v)],
            Output::Roots(r) => r.iter().map(ToString::to_string).collect(),
            Output::Scalar(s) => vec![s.to_string()],
        }
    }
}

/// What a primitive needs prepared before its timer starts: the transform domain of `ntt`.
struct Prepared<F: KnownOrder> {
    domain: Option<FFTDomain<F>>,
    workers: usize,
}

/// Builds `ntt`'s domain of the operand's length, with a Bluestein convolution domain attached
/// when the length is not a power of two and the field can host one.
fn prepare<F: KnownOrder>(primitive: &str, ops: &[Vec<F>], rng: &mut StdRng) -> Prepared<F> {
    let workers = std::env::var("PRIMITIVE_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1);
    let domain = (primitive == "ntt").then(|| {
        let n = ops[0].len();
        let domain = FFTDomain::from_generator(F::root_of_unity(n as u64, rng), n);
        if n.is_power_of_two() {
            domain
        } else {
            let plain = domain.clone();
            with_bluestein(domain, rng).unwrap_or(plain)
        }
    });
    Prepared { domain, workers }
}

/// Runs `primitive` once. `polys[i]` is `ops[i]` as a polynomial, built before the timer.
fn execute<F: KnownOrder>(
    primitive: &str,
    ops: &[Vec<F>],
    polys: &[UnivariatePolynomial<F>],
    prepared: &Prepared<F>,
    rng: &mut StdRng,
) -> Output<F> {
    let products = ProductOptions::default().with_workers(prepared.workers);
    match primitive {
        "mul" => Output::Polys(vec![&polys[0] * &polys[1]]),
        "mulfft" => Output::Polys(vec![multiply_with(&polys[0], &polys[1], rng, products)]),
        "divrem" => {
            let (q, r) = div_with_remainder_with(&polys[0], &polys[1], products);
            Output::Polys(vec![q, r])
        }
        "gcd" => Output::Polys(vec![gcd(&polys[0], &polys[1])]),
        "xgcd" => {
            let (g, s, t) = xgcd(&polys[0], &polys[1]);
            Output::Polys(vec![g, s, t])
        }
        "powmod" => {
            let x = UnivariatePolynomial::new(&[F::zero(), F::one()]);
            Output::Polys(vec![pow_mod_limbs(&x, F::order_limbs(), &polys[0])])
        }
        "roots" => Output::Roots(roots(&polys[0], rng)),
        "multieval" => Output::Values(multipoint_evaluate(&polys[0], &ops[1])),
        "interpolate" => {
            let points: Vec<(F, F)> = ops[0].iter().copied().zip(ops[1].iter().copied()).collect();
            Output::Polys(vec![lagrange_interpolate(points)])
        }
        "compose" => Output::Polys(vec![compose_mod(&polys[0], &polys[1], &polys[2])]),
        "resultant" => Output::Scalar(resultant(&polys[0], &polys[1])),
        "ntt" => {
            let domain = prepared.domain.as_ref().expect("ntt is prepared");
            Output::Values(evaluate_parallel(&polys[0], domain, prepared.workers))
        }
        other => panic!("unknown primitive {other}"),
    }
}

/// `ntt` has no comparand to agree with, so its values are checked by Horner at a few points.
fn check_transform<F: KnownOrder>(coefficients: &[F], domain: &FFTDomain<F>, values: &[F]) {
    let n = coefficients.len();
    for i in [0, 1, 2, n / 3, n / 2, n - 1] {
        let x = domain.powers()[i];
        let expected = coefficients
            .iter()
            .rev()
            .fold(F::zero(), |acc, c| acc * x + *c);
        assert!(values[i] == expected, "ntt value {i} of {n} is wrong");
    }
}

/// Times `reps` calls and prints the median, minimum and first. Parsing, building the operand
/// polynomials and formatting the result are all outside the timer; the call itself, including
/// allocating its result, is inside, as in the C drivers.
fn run_in<F: KnownOrder>(
    modulus: &str,
    primitive: &str,
    blocks: &[Vec<&str>],
    reps: usize,
    out: Option<&Path>,
) {
    check_modulus::<F>(modulus);
    Counting::start();
    let convert = Instant::now();
    let ops: Vec<Vec<F>> = blocks
        .iter()
        .map(|b| {
            b.iter()
                .map(|c| F::from_str(c).unwrap_or_else(|e| panic!("residue {c}: {e}")))
                .collect()
        })
        .collect();
    let polys: Vec<UnivariatePolynomial<F>> =
        ops.iter().map(|v| UnivariatePolynomial::new(v)).collect();
    let convert_ns = convert.elapsed().as_nanos();
    let (convert_allocs, _, _) = Counting::stop();
    let mut rng = StdRng::seed_from_u64(1206);
    let precompute = Instant::now();
    let prepared = prepare(primitive, &ops, &mut rng);
    let precompute_ns = precompute.elapsed().as_nanos();

    let rss_before = max_rss_bytes();
    let mut times: Vec<Duration> = Vec::with_capacity(reps);
    let mut last = None;
    for _ in 0..reps {
        drop(last.take());
        let start = Instant::now();
        let result = execute(primitive, &ops, &polys, &prepared, &mut rng);
        times.push(start.elapsed());
        last = Some(std::hint::black_box(result));
    }
    let first = times[0];
    // One more call, untimed, with the allocator counting: the steady state's allocations.
    drop(last.take());
    Counting::start();
    let counted = std::hint::black_box(execute(primitive, &ops, &polys, &prepared, &mut rng));
    let (allocs, alloc_bytes, peak_heap) = Counting::stop();
    let rss_after = max_rss_bytes();
    if let (Some(domain), Output::Values(values)) = (&prepared.domain, &counted) {
        check_transform(&ops[0], domain, values);
    }

    times.sort();
    println!("time_ns {}", times[times.len() / 2].as_nanos());
    println!("min_ns {}", times[0].as_nanos());
    println!("first_ns {}", first.as_nanos());
    println!("convert_ns {convert_ns}");
    println!("convert_allocs {convert_allocs}");
    println!("precompute_ns {precompute_ns}");
    println!("allocs {allocs}");
    println!("alloc_bytes {alloc_bytes}");
    println!("peak_heap_bytes {}", peak_heap.max(0));
    println!("rss_growth_bytes {}", rss_after.saturating_sub(rss_before));
    println!("threads {}", prepared.workers);
    if let Some(out) = out {
        // Every line newline-terminated, so no roots is an empty file, as the drivers write it.
        let lines = counted.lines();
        let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
        std::fs::write(out, text).unwrap_or_else(|e| panic!("writing {}: {e}", out.display()));
    }
}

fn run(path: &Path, reps: usize, out: Option<&Path>) {
    let text =
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let modulus = lines
        .next()
        .and_then(|l| l.strip_prefix("modulus "))
        .expect("first line: modulus <p>");
    let primitive = lines
        .next()
        .and_then(|l| l.strip_prefix("primitive "))
        .expect("second line: primitive <name>");
    let mut blocks: Vec<Vec<&str>> = Vec::new();
    while let Some(header) = lines.next() {
        let len: usize = header
            .strip_prefix("vec ")
            .and_then(|l| l.parse().ok())
            .unwrap_or_else(|| panic!("expected `vec <len>`, got {header}"));
        blocks.push(
            (0..len)
                .map(|_| lines.next().expect("truncated vec"))
                .collect(),
        );
    }
    match modulus {
        KOALABEAR => run_in::<KoalaBear>(modulus, primitive, &blocks, reps, out),
        GOLDILOCKS => run_in::<Zp18446744069414584321>(modulus, primitive, &blocks, reps, out),
        P64_59 => run_in::<Zp18446744073709551557>(modulus, primitive, &blocks, reps, out),
        BN254_FR => run_in::<Bn254Fr>(modulus, primitive, &blocks, reps, out),
        BABYBEAR => run_in::<BabyBear>(modulus, primitive, &blocks, reps, out),
        MERSENNE31 => run_in::<Mersenne31>(modulus, primitive, &blocks, reps, out),
        other => panic!("no field with modulus {other}"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |key: &str| {
        args.iter()
            .find_map(|a| a.strip_prefix(&format!("{key}=")).map(str::to_owned))
    };
    match args.first().map(String::as_str) {
        Some("export") => export(
            &PathBuf::from(value("dir").expect("export needs dir=<path>")),
            &value("field").expect("export needs field=<name>"),
            &value("primitive").expect("export needs primitive=<name>"),
            &value("structure").unwrap_or_else(|| "dense".to_owned()),
            value("n")
                .map(|v| v.parse().expect("n"))
                .expect("export needs n=<size>"),
        ),
        Some("run") => run(
            &PathBuf::from(value("path").expect("run needs path=<job>")),
            value("reps").map_or(3, |v| v.parse().expect("reps")),
            value("out").map(PathBuf::from).as_deref(),
        ),
        _ => {
            eprintln!(
                "usage: univariate_primitives export dir=<d> field=<f> primitive=<p> n=<size> [structure=<s>]"
            );
            eprintln!("       univariate_primitives run path=<job> [reps=3] [out=<file>]");
            std::process::exit(2);
        }
    }
}
