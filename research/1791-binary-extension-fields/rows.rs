//! #1791: planted dense MQ and a Kipnis–Shamir MinRank row at GF(16), GF(256) and GF(31), through
//! conventional F4, the signature engine and the dispatcher, each result checked at the planted
//! point. Also a scalar multiply-subtract loop per field (`--kernel`), and the comparands' inputs
//! (`--emit DIR`: M4GB's text format and a Singular script).
//!
//!     binary_extension_rows --field gf16 --row mq-n10-m20-s1 --engine sig
//!     binary_extension_rows --field gf256 --row ks-m5-n5-k4-r2-s1 --emit out/
//!     binary_extension_rows --kernel
//!
//! Fields: `gf16` is GF(2)[x]/(x^4 + x + 1), `gf256` is GF(2)[x]/(x^8 + x^4 + x^3 + x^2 + 1)
//! (`Gf256Mq`, 0x11D), which are Singular's and M4GB's moduli, so one bit pattern is one element
//! in all three engines. `gf256aes` is `Gf256` (0x11B), `gf31` is `Zp31`.
//!
//! Engines, all at one worker: `f4` (conventional), `adaptive` (`F4Options::default()`, the
//! dispatcher), `sig` (the signature engine forced), and `sig-lane16` / `adaptive-lane16` with the
//! small-prime lane (a no-op outside primes up to 46,337).
use std::{
    hint::black_box,
    time::{Duration, Instant},
};

use rand::{rngs::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{BinaryFieldElement, Gf256, Gf256Mq, KnownOrder, Zp2147483647, Zp31, Zp32003},
    grobner::{
        f4_reported,
        sigf4::{sig_f4_reported, SigF4Options},
        F4Options, F4Parallel, F4Reduction, GradedEngine, ParallelForward, ParallelSymbolic,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Gf16 = BinaryFieldElement<0b1_0011>;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WALL: Duration = Duration::from_secs(600);

/// A uniformly random element; `nonzero` draws from the q - 1 units.
fn element<F: KnownOrder>(rng: &mut StdRng, nonzero: bool) -> F {
    let q = F::order_u128().expect("a small field");
    let low = u128::from(nonzero);
    let index = low + u128::from(rng.next_u64()) % (q - low);
    F::element_at(index).expect("below the order")
}

/// Dense quadratic: every monomial of degree at most two carries a nonzero coefficient, and the
/// constant is set so that the polynomial vanishes at `point`.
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

/// The inverse of a square matrix, or `None` if it is singular.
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

/// Kipnis–Shamir MinRank: M(x) = M0 + sum x_i M_i (m x n) with rank(M(x*)) = r, modelled as
/// M(x) [I_{n-r}; K] = 0 with the r x (n - r) matrix K unknown. Variables x_1..x_k, then K by row.
/// Planting: E = A B (A m x r, B = [B1 | B2] r x n, B2 invertible), M0 = E - sum x*_i M_i, and
/// K* = -B2^{-1} B1. m (n - r) bilinear equations in k + r (n - r) variables.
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
    // K* = -B2^{-1} B1, r x (n - r).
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
            // M(x)[i][l] + sum_t M(x)[i][n-r+t] K[t][l], M(x) = M0 + sum_s x_s M_s.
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
    for p in &system {
        assert!(p.eval(&point).is_zero(), "the planted point is a root");
    }
    (system, point)
}

/// The text of a coefficient for Singular: a polynomial in `a` over GF(2^k), a residue otherwise.
fn singular_coefficient<F: FiniteField>(c: &F, binary: bool) -> String {
    if !binary {
        return c.to_string();
    }
    let bits: u64 = c.to_string().parse().unwrap();
    if bits == 0 {
        return "0".to_string();
    }
    let terms: Vec<String> = (0..64)
        .filter(|i| bits >> i & 1 == 1)
        .map(|i| match i {
            0 => "1".to_string(),
            1 => "a".to_string(),
            i => format!("a^{i}"),
        })
        .collect();
    format!("({})", terms.join("+"))
}

fn polynomial_text<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    coefficient: impl Fn(&F) -> String,
) -> String {
    let mut terms: Vec<_> = p.terms().iter().collect();
    terms.sort_by(|a, b| ORDER.cmp(b.0, a.0));
    let parts: Vec<String> = terms
        .iter()
        .map(|(mono, c)| {
            let mut factors = vec![coefficient(c)];
            for (i, e) in mono.exponents().iter().enumerate() {
                match e {
                    0 => {}
                    1 => factors.push(format!("x{}", i + 1)),
                    e => factors.push(format!("x{}^{e}", i + 1)),
                }
            }
            factors.join("*")
        })
        .collect();
    parts.join("+")
}

fn emit<const N: usize, F: FiniteField>(
    dir: &str,
    stem: &str,
    q: u64,
    binary: bool,
    system: &[MultivariatePolynomial<N, F>],
    point: &[F],
) {
    std::fs::create_dir_all(dir).unwrap();
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    // M4GB: bit patterns as decimal integers, which is what `Display` writes.
    let mut m4gb = format!("$fieldsize {q}\n$vars {}\n", names.join(" "));
    for p in system {
        m4gb.push_str(&polynomial_text(p, |c| c.to_string()));
        m4gb.push('\n');
    }
    std::fs::write(format!("{dir}/{stem}.m4gb"), m4gb).unwrap();
    let ring = if binary {
        format!("({q},a)", q = format!("2^{}", q.trailing_zeros()))
    } else {
        format!("{q}")
    };
    let generators: Vec<String> = system
        .iter()
        .map(|p| polynomial_text(p, |c| singular_coefficient(c, binary)))
        .collect();
    let images: Vec<String> = point
        .iter()
        .map(|c| singular_coefficient(c, binary))
        .collect();
    let script = format!(
        "ring r={ring},({vars}),dp;\noption(redSB);\nideal I={gens};\n\
         system(\"--ticks-per-sec\",1000);\nint t=rtimer;\nideal G=std(I);\nint ms=rtimer-t;\n\
         map phi=r,{images};\nideal Z=phi(G);\nint ok=size(Z)==0;\nint lin=1;\n\
         for(int i=1;i<=size(G);i++){{if(deg(G[i])>1){{lin=0;}}}}\n\
         \"{{\\\"ms\\\":\"+string(ms)+\",\\\"basis\\\":\"+string(size(G))+\",\\\"vanishes\\\":\"+string(ok)+\",\\\"linear\\\":\"+string(lin)+\"}}\";\nquit;\n",
        vars = names.join(","),
        gens = generators.join(",\n"),
        images = images.join(","),
    );
    std::fs::write(format!("{dir}/{stem}.sing"), script).unwrap();
    let point_text: Vec<String> = point.iter().map(|c| c.to_string()).collect();
    std::fs::write(format!("{dir}/{stem}.point"), point_text.join(" ") + "\n").unwrap();
}

/// The basis vanishes at the point; and whether it is linear (one solution, read off).
fn check<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    point: &[F],
) -> (bool, bool, u64) {
    let vanishes = basis.iter().all(|g| g.eval(point).is_zero());
    let linear = basis.iter().all(|g| g.degree() <= 1);
    let max_degree = basis.iter().map(|g| g.degree()).max().unwrap_or(0);
    (vanishes, linear, max_degree)
}

fn serial(options: F4Options) -> F4Options {
    options.configured(|o| {
        o.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
        o.limits.max_wall_time = Some(WALL);
    })
}

fn run<const N: usize, F: FiniteField + KnownOrder>(
    engine: &str,
    system: &[MultivariatePolynomial<N, F>],
    point: &[F],
) -> String {
    let clock = Instant::now();
    let extra;
    let result: Result<Vec<MultivariatePolynomial<N, F>>, String> = match engine {
        "f4" => {
            let (result, s) = f4_reported(system, ORDER, &serial(F4Options::conventional()));
            extra = format!(
                ",\"batches\":{},\"row_operations\":{},\"max_matrix_rows\":{},\"max_matrix_columns\":{}",
                s.common.batches, s.row_operations, s.common.max_matrix_rows, s.common.max_matrix_columns
            );
            result.map_err(|e| format!("{e:?}"))
        }
        "adaptive" | "adaptive-lane16" => {
            let lane = engine == "adaptive-lane16";
            let options = serial(F4Options::default()).configured(|o| {
                o.reduction = F4Reduction {
                    graded_engine: GradedEngine::Adaptive,
                    ..o.reduction
                };
                o.lanes.small_prime_lane = lane;
            });
            let (result, s) = f4_reported(system, ORDER, &options);
            let route = s
                .graded_route
                .as_ref()
                .map(|d| format!("{:?}", d.route))
                .unwrap_or_default();
            extra = format!(",\"route\":{:?},\"batches\":{}", route, s.common.batches);
            result.map_err(|e| format!("{e:?}"))
        }
        "sig" | "sig-lane16" => {
            let options = SigF4Options::default().configured(|o| {
                o.max_wall_time = Some(WALL);
                o.small_prime_lane = engine == "sig-lane16";
            });
            let (result, s) = sig_f4_reported(system, ORDER, &options);
            extra = format!(
                ",\"batches\":{},\"targets\":{},\"zero_rows\":{},\"products\":{},\"products_on_zero_rows\":{},\
                 \"max_matrix_rows\":{},\"max_matrix_columns\":{},\"symbolic_ns\":{},\"elimination_ns\":{},\
                 \"interreduction_ns\":{},\"bookkeeping_ns\":{},\"engine_total_ns\":{}",
                s.batches,
                s.targets,
                s.zero_rows,
                s.coefficient_products,
                s.products_on_zero_rows,
                s.max_matrix_rows,
                s.max_matrix_columns,
                s.symbolic.as_nanos(),
                s.elimination.as_nanos(),
                s.interreduction.as_nanos(),
                s.bookkeeping.as_nanos(),
                s.total.as_nanos()
            );
            result.map_err(|e| format!("{e:?}"))
        }
        other => panic!("unknown engine {other}"),
    };
    let wall = clock.elapsed();
    match result {
        Ok(basis) => {
            let (vanishes, linear, max_degree) = check(&basis, point);
            format!(
                "\"status\":\"{}\",\"wall_ns\":{},\"basis\":{},\"linear\":{linear},\"max_degree\":{max_degree}{extra}",
                if vanishes { "verified" } else { "WRONG" },
                wall.as_nanos(),
                basis.len()
            )
        }
        Err(e) => format!(
            "\"status\":\"refused\",\"wall_ns\":{},\"error\":{:?}{extra}",
            wall.as_nanos(),
            e
        ),
    }
}

/// One row at one field: generate, optionally emit, run each engine, print one JSON line each.
fn row<const N: usize, F: FiniteField + KnownOrder>(
    field: &str,
    q: u64,
    binary: bool,
    name: &str,
    engines: &[String],
    dir: Option<&str>,
) {
    let (system, point) = build::<N, F>(name);
    if let Some(dir) = dir {
        emit(dir, &format!("{name}@{field}"), q, binary, &system, &point);
    }
    for engine in engines {
        let out = run(engine, &system, &point);
        println!(
            "{{\"row\":{name:?},\"field\":{field:?},\"variables\":{N},\"equations\":{},\"engine\":{engine:?},{out}}}",
            system.len()
        );
    }
}

fn numbers(name: &str) -> Vec<usize> {
    name.split('-')
        .skip(1)
        .map(|part| part[1..].parse().expect("a number"))
        .collect()
}

fn build<const N: usize, F: FiniteField + KnownOrder>(
    name: &str,
) -> (Vec<MultivariatePolynomial<N, F>>, Vec<F>) {
    let v = numbers(name);
    if name.starts_with("mq-") {
        assert_eq!(v[0], N);
        dense_mq::<N, F>(v[1], v[2] as u64)
    } else if name.starts_with("ks-") {
        kipnis_shamir::<N, F>(v[0], v[1], v[2], v[3], v[4] as u64)
    } else {
        panic!("unknown row {name}")
    }
}

fn variables(name: &str) -> usize {
    let v = numbers(name);
    if name.starts_with("mq-") {
        v[0]
    } else {
        v[2] + v[3] * (v[1] - v[3])
    }
}

fn dispatch<F: FiniteField + KnownOrder>(
    field: &str,
    q: u64,
    binary: bool,
    name: &str,
    engines: &[String],
    dir: Option<&str>,
) {
    macro_rules! sized {
        ($($n:literal)*) => {
            match variables(name) {
                $($n => row::<$n, F>(field, q, binary, name, engines, dir),)*
                n => panic!("no instantiation for {n} variables"),
            }
        };
    }
    sized!(6 8 9 10 11 12 13 14 15 16)
}

/// y -= c x over a row of 1,024 entries, repeated: ns per product, scalar, one thread.
fn kernel<F: FiniteField + KnownOrder>(field: &str) {
    let mut rng = StdRng::seed_from_u64(7);
    let x: Vec<F> = (0..1024).map(|_| element(&mut rng, false)).collect();
    let mut y: Vec<F> = (0..1024).map(|_| element(&mut rng, false)).collect();
    let c: F = element(&mut rng, true);
    let reps = 20_000;
    let clock = Instant::now();
    for _ in 0..reps {
        let c = black_box(c);
        for (yi, xi) in y.iter_mut().zip(&x) {
            *yi = *yi - c * *xi;
        }
        black_box(&mut y);
    }
    let ns = clock.elapsed().as_nanos() as f64 / (reps as f64 * 1024.0);
    println!("{{\"kernel\":\"axpy\",\"field\":{field:?},\"ns_per_product\":{ns:.3}}}");
}

/// The two arithmetic forms a GF(2^k) lane could take, on the same y -= c x loop over bytes
/// (counts' calibration, not a lane): a 256-entry row of the full product table for the fixed
/// `c` (scalar lookups, which is M4GB's `mul_table`), and on aarch64 `PMULL` with the crate's
/// own Barrett reduction in place of its 64-step scalar carry-less loop.
fn table_kernels(m: u32, modulus: u64, field: &str) {
    let q = 1usize << m;
    let mut rng = StdRng::seed_from_u64(7);
    let x: Vec<u8> = (0..1024)
        .map(|_| (rng.next_u64() % q as u64) as u8)
        .collect();
    let mut y: Vec<u8> = (0..1024)
        .map(|_| (rng.next_u64() % q as u64) as u8)
        .collect();
    let c = 1 + (rng.next_u64() % (q as u64 - 1)) as u8;
    let slow = |a: u64, b: u64| -> u64 {
        let mut r = 0u64;
        for i in 0..m {
            if a >> i & 1 == 1 {
                r ^= b << i;
            }
        }
        for d in (m..2 * m).rev() {
            if r >> d & 1 == 1 {
                r ^= modulus << (d - m);
            }
        }
        r
    };
    let row: Vec<u8> = (0..256u64)
        .map(|v| {
            if (v as usize) < q {
                slow(u64::from(c), v) as u8
            } else {
                0
            }
        })
        .collect();
    let reps = 200_000;
    let clock = Instant::now();
    for _ in 0..reps {
        let row = black_box(&row);
        for (yi, xi) in y.iter_mut().zip(&x) {
            *yi ^= row[*xi as usize];
        }
        black_box(&mut y);
    }
    let ns = clock.elapsed().as_nanos() as f64 / (reps as f64 * 1024.0);
    println!("{{\"kernel\":\"table-row\",\"field\":{field:?},\"ns_per_product\":{ns:.3}}}");
    #[cfg(target_arch = "aarch64")]
    {
        use std::arch::aarch64::vmull_p64;
        // Barrett constant floor(x^(2m) / P), as the crate computes it.
        let mu = {
            let mut rem: u128 = 1 << (2 * m);
            let mut quo = 0u64;
            for shift in (0..=m).rev() {
                if (rem >> (m + shift)) & 1 == 1 {
                    quo |= 1 << shift;
                    rem ^= u128::from(modulus) << shift;
                }
            }
            quo
        };
        let mask = (1u64 << m) - 1;
        // SAFETY: PMULL is part of the `aes` feature, which every aarch64-apple-darwin part has.
        let mul = |a: u64, b: u64| -> u64 {
            unsafe {
                let p = vmull_p64(a, b);
                let q3 = (vmull_p64((p >> m) as u64, mu) >> m) as u64;
                ((p ^ vmull_p64(q3, modulus)) as u64) & mask
            }
        };
        assert!((0..q as u64).all(|v| mul(u64::from(c), v) == slow(u64::from(c), v)));
        let xs: Vec<u64> = x.iter().map(|&v| u64::from(v)).collect();
        let mut ys: Vec<u64> = y.iter().map(|&v| u64::from(v)).collect();
        let reps = 20_000;
        let clock = Instant::now();
        for _ in 0..reps {
            let c = black_box(u64::from(c));
            for (yi, xi) in ys.iter_mut().zip(&xs) {
                *yi ^= mul(c, *xi);
            }
            black_box(&mut ys);
        }
        let ns = clock.elapsed().as_nanos() as f64 / (reps as f64 * 1024.0);
        println!("{{\"kernel\":\"pmull-barrett\",\"field\":{field:?},\"ns_per_product\":{ns:.3}}}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .map(|i| args[i + 1].clone())
    };
    if args.iter().any(|a| a == "--kernel") {
        kernel::<Gf16>("gf16");
        kernel::<Gf256Mq>("gf256");
        kernel::<Gf256>("gf256aes");
        kernel::<Zp31>("gf31");
        kernel::<Zp32003>("gf32003");
        kernel::<Zp2147483647>("m31");
        table_kernels(4, 0b1_0011, "gf16");
        table_kernels(8, 0x11D, "gf256");
        return;
    }
    let field = value("--field").expect("--field");
    let name = value("--row").expect("--row");
    let engines: Vec<String> = value("--engine")
        .unwrap_or_else(|| "f4,adaptive,sig".into())
        .split(',')
        .filter(|e| !e.is_empty())
        .map(String::from)
        .collect();
    let dir = value("--emit");
    let dir = dir.as_deref();
    match field.as_str() {
        "gf16" => dispatch::<Gf16>("gf16", 16, true, &name, &engines, dir),
        "gf256" => dispatch::<Gf256Mq>("gf256", 256, true, &name, &engines, dir),
        "gf256aes" => dispatch::<Gf256>("gf256aes", 256, true, &name, &engines, dir),
        "gf31" => dispatch::<Zp31>("gf31", 31, false, &name, &engines, dir),
        other => panic!("unknown field {other}"),
    }
}
