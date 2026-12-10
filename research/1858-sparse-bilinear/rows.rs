//! #1858: the dispatcher on the seeded bilinear family, sparse and overdetermined, against
//! conventional F4 and the signature engine. #1850's instrument
//! (`research/1850-minrank-dispatch/rows.rs`) with the degree-two share
//! (`DispatchFeatures::top_variables`) and #1858's switch (`sparse`) in the features lines.
//!
//!     minrank_dispatch_rows --field gf31 --row ks-m6-n6-k5-r3-s1 --workers 1,8 --reps 5
//!     minrank_dispatch_rows --field gf32003 --file in.ms --row NAME --features-only
//!
//! Rows: `ks-m<m>-n<n>-k<K>-r<r>-s<seed>` (the Kipnis-Shamir generator of #1791's `rows.rs`,
//! copied unchanged), `mq-n<n>-m<m>-s<seed>` (#1791's planted dense MQ), `bilinear-<x>x<y>-s<seed>`
//! and `bilinear-<x>x<y>-s<seed>-p<k>` (`benchmark_systems::bilinear`, affine, full support,
//! planted, m = x + y, the M41 panel's spec; `-p<k>` adds k same-block products per generator,
//! `-m<m>` states the equation count and `-d<per mille>` the support),
//! `katsura-<n>`, `eco-<n>`, and `--file` (msolve's input format: variables, characteristic,
//! generators; `tools/minrank_corpus.py ms` and the gamba fixtures).
//!
//! Arms: `f4` (`F4Options::default()` with `GradedEngine::Conventional`, which is what the
//! shipping route runs), `adaptive` (`F4Options::default()`), `rule` (the same with
//! `SignatureTuning::bilinear_conventional`), `sparse` (the same with
//! `SignatureTuning::sparse_bilinear_conventional`), `sig` (`sig_f4_reported` with the default
//! `SigF4Options` on the count, the parallel cascade above one worker). Every arm's basis is
//! compared with the first arm's, and a generated row's basis is checked at its planted point.
//! Repetitions are interleaved: rep `i` runs the arms rotated by `i`.
use std::time::{Duration, Instant};

use rand::{rngs::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{BabyBear, BinaryFieldElement, Gf256Mq, KnownOrder, Zp31, Zp32003},
    grobner::{
        benchmark_systems::{bilinear, eco, katsura, BilinearSpec},
        f4_reported, signature_route,
        sigf4::{sig_f4_reported, SigF4Options},
        F4Options, F4Parallel, GradedEngine, ParallelForward, ParallelSymbolic,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Gf16 = BinaryFieldElement<0b1_0011>;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn element<F: KnownOrder>(rng: &mut StdRng, nonzero: bool) -> F {
    let q = F::order_u128().expect("a small field");
    let low = u128::from(nonzero);
    let index = low + u128::from(rng.next_u64()) % (q - low);
    F::element_at(index).expect("below the order")
}

/// #1791's planted dense MQ: every monomial of degree at most two, constant set at the point.
fn dense_mq<const N: usize, F: FiniteField + KnownOrder>(
    m: usize,
    seed: u64,
) -> (Vec<MultivariatePolynomial<N, F>>, Vec<F>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let point: Vec<F> = (0..N).map(|_| element(&mut rng, false)).collect();
    let mut monomials = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut e = [0u32; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(Monomial::new(&e));
        }
    }
    for i in 0..N {
        monomials.push(Monomial::univariate(i, 1));
    }
    let system = (0..m)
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
        .collect();
    (system, point)
}

fn inverse<F: FiniteField>(matrix: &[Vec<F>]) -> Option<Vec<Vec<F>>> {
    let r = matrix.len();
    let mut a: Vec<Vec<F>> = matrix
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut row = row.clone();
            row.extend((0..r).map(|j| if i == j { F::one() } else { F::zero() }));
            row
        })
        .collect();
    for c in 0..r {
        let p = (c..r).find(|&i| !a[i][c].is_zero())?;
        a.swap(c, p);
        let inv = a[c][c].inverse();
        for v in a[c].iter_mut() {
            *v = *v * inv;
        }
        for i in 0..r {
            if i != c && !a[i][c].is_zero() {
                let f = a[i][c];
                let pivot = a[c].clone();
                for (v, p) in a[i].iter_mut().zip(pivot) {
                    *v = *v - f * p;
                }
            }
        }
    }
    Some(a.into_iter().map(|row| row[r..].to_vec()).collect())
}

/// #1791's Kipnis-Shamir row: M(x) [I_{n-r}; K] = 0, variables x_1..x_k then K by row.
#[allow(clippy::needless_range_loop)]
fn kipnis_shamir<const N: usize, F: FiniteField + KnownOrder>(
    m: usize,
    n: usize,
    k: usize,
    r: usize,
    seed: u64,
) -> (Vec<MultivariatePolynomial<N, F>>, Vec<F>) {
    assert_eq!(N, k + r * (n - r), "the variable count");
    let mut rng = StdRng::seed_from_u64(seed);
    let random = |rows: usize, cols: usize, rng: &mut StdRng| -> Vec<Vec<F>> {
        (0..rows)
            .map(|_| (0..cols).map(|_| element(rng, false)).collect())
            .collect()
    };
    let x: Vec<F> = (0..k).map(|_| element(&mut rng, false)).collect();
    let pencil: Vec<Vec<Vec<F>>> = (0..k).map(|_| random(m, n, &mut rng)).collect();
    let (a, b, b2inv) = loop {
        let a = random(m, r, &mut rng);
        let b = random(r, n, &mut rng);
        let b2: Vec<Vec<F>> = b.iter().map(|row| row[n - r..].to_vec()).collect();
        let at: Vec<Vec<F>> = (0..r).map(|j| (0..r).map(|i| a[i][j]).collect()).collect();
        if let (Some(b2inv), Some(_)) = (inverse(&b2), inverse(&at)) {
            break (a, b, b2inv);
        }
    };
    let mut m0 = vec![vec![F::zero(); n]; m];
    for i in 0..m {
        for j in 0..n {
            let mut e = F::zero();
            for t in 0..r {
                e = e + a[i][t] * b[t][j];
            }
            for (xi, mi) in x.iter().zip(&pencil) {
                e = e - *xi * mi[i][j];
            }
            m0[i][j] = e;
        }
    }
    let kernel: Vec<Vec<F>> = (0..r)
        .map(|t| {
            (0..n - r)
                .map(|l| {
                    let mut s = F::zero();
                    for u in 0..r {
                        s = s + b2inv[t][u] * b[u][l];
                    }
                    F::zero() - s
                })
                .collect()
        })
        .collect();
    let kvar = |t: usize, l: usize| k + t * (n - r) + l;
    let mut system = Vec::new();
    for i in 0..m {
        for l in 0..n - r {
            let mut terms: Vec<(Monomial<N>, F)> = vec![(Monomial::one(), m0[i][l])];
            for s in 0..k {
                terms.push((Monomial::univariate(s, 1), pencil[s][i][l]));
            }
            for t in 0..r {
                terms.push((Monomial::univariate(kvar(t, l), 1), m0[i][n - r + t]));
                for s in 0..k {
                    let mut e = [0u32; N];
                    e[s] = 1;
                    e[kvar(t, l)] = 1;
                    terms.push((Monomial::new(&e), pencil[s][i][n - r + t]));
                }
            }
            system.push(MultivariatePolynomial::new(&terms));
        }
    }
    let mut point = x;
    for row in kernel {
        point.extend(row);
    }
    (system, point)
}

/// msolve's input format: (variables, characteristic, generator texts).
fn msolve(text: &str) -> (Vec<String>, u64, Vec<String>) {
    let mut lines = text.splitn(3, '\n');
    let variables = lines
        .next()
        .expect("a variables line")
        .trim()
        .trim_end_matches(',')
        .split(',')
        .map(|v| v.trim().to_string())
        .collect();
    let p = lines
        .next()
        .expect("a characteristic line")
        .trim()
        .trim_end_matches(',')
        .parse()
        .expect("a characteristic");
    let body: String = lines
        .next()
        .expect("generators")
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let generators = body
        .trim_end_matches(',')
        .split(',')
        .map(String::from)
        .collect();
    (variables, p, generators)
}

fn numbers(name: &str) -> Vec<usize> {
    name.split('-')
        .skip(1)
        .map(|part| part[1..].parse().expect("a number"))
        .collect()
}

/// The variable count a row name implies.
fn variables(name: &str, file: Option<&str>) -> usize {
    if let Some(text) = file {
        return msolve(text).0.len();
    }
    if let Some(n) = name
        .strip_prefix("katsura-")
        .or_else(|| name.strip_prefix("eco-"))
    {
        return n.parse().expect("a size");
    }
    if let Some(rest) = name.strip_prefix("bilinear-") {
        let (x, rest) = rest.split_once('x').expect("<x>x<y>");
        let y = rest.split('-').next().unwrap();
        return x.parse::<usize>().unwrap() + y.parse::<usize>().unwrap();
    }
    let v = numbers(name);
    if name.starts_with("mq-") {
        v[0]
    } else {
        v[2] + v[3] * (v[1] - v[3])
    }
}

type Built<const N: usize, F> = (Vec<MultivariatePolynomial<N, F>>, Option<Vec<F>>);

fn build<const N: usize, F: FiniteField + KnownOrder>(name: &str, file: Option<&str>) -> Built<N, F> {
    if let Some(text) = file {
        let (names, p, generators) = msolve(text);
        assert_eq!(
            u128::from(p),
            F::characteristic_u128().expect("a prime field"),
            "the file's characteristic is not the field's"
        );
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let names: [&str; N] = names.try_into().expect("N names");
        let system = generators
            .iter()
            .map(|g| MultivariatePolynomial::parse(g, names).expect("a polynomial"))
            .collect();
        return (system, None);
    }
    if name.starts_with("katsura-") {
        return (katsura::<N, F>(), None);
    }
    if name.starts_with("eco-") {
        return (eco::<N, F>(), None);
    }
    if let Some(rest) = name.strip_prefix("bilinear-") {
        let mut parts = rest.split('-');
        let x: usize = parts.next().unwrap().split('x').next().unwrap().parse().unwrap();
        let (mut seed, mut perturbation, mut equations, mut support) = (1, 0, N, 1000);
        for part in parts {
            match part.split_at(1) {
                ("s", v) => seed = v.parse().unwrap(),
                ("p", v) => perturbation = v.parse().unwrap(),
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
            perturbation,
            planted: true,
            seed,
        };
        let generated = bilinear::<N, F>(&spec);
        return (generated.generators, generated.point.map(|p| p.to_vec()));
    }
    let v = numbers(name);
    let (system, point) = if name.starts_with("mq-") {
        dense_mq::<N, F>(v[1], v[2] as u64)
    } else if name.starts_with("ks-") {
        kipnis_shamir::<N, F>(v[0], v[1], v[2], v[3], v[4] as u64)
    } else {
        panic!("unknown row {name}")
    };
    (system, Some(point))
}

fn on(workers: usize, options: F4Options, wall: Duration) -> F4Options {
    options.configured(|o| {
        o.parallel = F4Parallel {
            forward: ParallelForward::Forced { workers },
            symbolic: if workers == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto {
                    max_workers: workers,
                }
            },
        };
        o.limits.max_wall_time = Some(wall);
    })
}

fn arm_options(arm: &str, workers: usize, wall: Duration) -> F4Options {
    let options = on(workers, F4Options::default(), wall);
    match arm {
        "f4" => options.configured(|o| o.reduction.graded_engine = GradedEngine::Conventional),
        "adaptive" => options,
        "rule" => options.configured(|o| o.signature.bilinear_conventional = true),
        "sparse" => options.configured(|o| o.signature.sparse_bilinear_conventional = true),
        other => panic!("unknown arm {other}"),
    }
}

type Basis<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

fn attempt<const N: usize, F: FiniteField>(
    arm: &str,
    workers: usize,
    wall: Duration,
    system: &[MultivariatePolynomial<N, F>],
) -> (Result<Basis<N, F>, String>, Duration, String, usize) {
    let clock = Instant::now();
    if arm == "sig" {
        let options = SigF4Options::default().configured(|o| {
            o.workers = workers;
            o.parallel_cascade = workers > 1;
            o.max_wall_time = Some(wall);
        });
        let (result, _) = sig_f4_reported(system, ORDER, &options);
        let wall = clock.elapsed();
        return (
            result.map_err(|e| format!("{e:?}")),
            wall,
            "Forced".into(),
            workers,
        );
    }
    let (result, statistics) = f4_reported(system, ORDER, &arm_options(arm, workers, wall));
    let wall = clock.elapsed();
    let (route, team) = statistics
        .graded_route
        .as_ref()
        .map_or(("Conventional".into(), workers), |d| {
            (format!("{:?}", d.route), d.workers)
        });
    (result.map_err(|e| format!("{e:?}")), wall, route, team)
}

#[allow(clippy::too_many_arguments)]
fn row<const N: usize, F: FiniteField + KnownOrder>(
    field: &str,
    name: &str,
    file: Option<&str>,
    arms: &[String],
    counts: &[usize],
    reps: usize,
    wall: Duration,
    features_only: bool,
) {
    let (system, point) = build::<N, F>(name, file);
    if let Some(point) = &point {
        assert!(
            system.iter().all(|p| p.eval(point).is_zero()),
            "{name}: the planted point is not a root"
        );
    }
    let head = format!("\"row\":{name:?},\"field\":{field:?},\"variables_n\":{N}");
    for &workers in counts {
        for arm in ["adaptive", "rule", "sparse"] {
            let d = signature_route(&system, ORDER, &arm_options(arm, workers, wall))
                .expect("graded");
            let f = d.features;
            println!(
                "{{{head},\"kind\":\"features\",\"arm\":{arm:?},\"workers\":{workers},\"route\":\"{:?}\",\
                 \"team\":{},\"variables\":{},\"generators\":{},\"min_nonlinear_degree\":{},\
                 \"max_degree\":{},\"terms\":{},\"monomials\":{},\"density\":{:.4},\
                 \"infinity_witness\":{},\"bilinear\":{},\"generator_variables\":{},\
                 \"partial_bilinear\":{},\"top_variables\":{},\"sparse_bilinear\":{}}}",
                d.route,
                d.workers,
                f.variables,
                f.generators,
                f.min_nonlinear_degree,
                f.max_degree,
                f.terms,
                f.monomials,
                f.density(),
                f.infinity_witness.is_some(),
                f.bilinear,
                f.generator_variables,
                f.partial_bilinear(),
                f.top_variables,
                f.sparse_bilinear()
            );
        }
    }
    if features_only {
        return;
    }
    for &workers in counts {
        let mut reference: Option<Basis<N, F>> = None;
        for rep in 0..reps {
            for i in 0..arms.len() {
                let arm = &arms[(i + rep) % arms.len()];
                let (result, elapsed, route, team) = attempt(arm, workers, wall, &system);
                let (status, same, at_point, size) = match &result {
                    Ok(basis) => {
                        let same = match &reference {
                            Some(r) => r == basis,
                            None => {
                                reference = Some(basis.clone());
                                true
                            }
                        };
                        let at_point = point
                            .as_ref()
                            .map(|p| basis.iter().all(|g| g.eval(p).is_zero()));
                        ("complete", Some(same), at_point, basis.len())
                    }
                    Err(_) => ("stopped", None, None, 0),
                };
                let opt = |b: Option<bool>| b.map_or("null".to_string(), |b| b.to_string());
                println!(
                    "{{{head},\"kind\":\"attempt\",\"arm\":{arm:?},\"workers\":{workers},\"rep\":{rep},\
                     \"status\":{status:?},\"wall_s\":{:.6},\"route\":{route:?},\"team\":{team},\
                     \"basis\":{size},\"same_basis\":{},\"vanishes_at_point\":{},\"error\":{:?}}}",
                    elapsed.as_secs_f64(),
                    opt(same),
                    opt(at_point),
                    result.err().unwrap_or_default()
                );
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .map(|i| args[i + 1].clone())
    };
    let field = value("--field").expect("--field");
    let name = value("--row").expect("--row");
    let file = value("--file").map(|p| std::fs::read_to_string(p).expect("readable"));
    let file = file.as_deref();
    let arms: Vec<String> = value("--arms")
        .unwrap_or_else(|| "f4,adaptive,sig".into())
        .split(',')
        .map(String::from)
        .collect();
    let counts: Vec<usize> = value("--workers")
        .unwrap_or_else(|| "1".into())
        .split(',')
        .map(|w| w.parse().expect("a count"))
        .collect();
    let reps: usize = value("--reps").map_or(3, |r| r.parse().expect("reps"));
    let wall = Duration::from_secs(value("--wall-s").map_or(600, |w| w.parse().expect("seconds")));
    let features_only = args.iter().any(|a| a == "--features-only");
    let n = variables(&name, file);
    macro_rules! sized {
        ($F:ty; $($n:literal)*) => {
            match n {
                $($n => row::<$n, $F>(&field, &name, file, &arms, &counts, reps, wall, features_only),)*
                n => panic!("no instantiation for {n} variables at {field}"),
            }
        };
    }
    match field.as_str() {
        "gf31" => sized!(Zp31; 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 23),
        "gf32003" => sized!(Zp32003; 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 23),
        "babybear" => sized!(BabyBear; 6 8 10 12 14 16),
        "gf16" => sized!(Gf16; 10 14),
        "gf256" => sized!(Gf256Mq; 10 14),
        other => panic!("unknown field {other}"),
    }
}
