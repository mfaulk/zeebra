//! #1790: the support-minors screen's two measured quantities.
//!
//!     support_minors_screen calibrate --side 4096 --weight 60 --products 2000
//!     support_minors_screen basis --file in.ms --planted 1,2,... --arms adaptive,f4 --reps 3
//!
//! `calibrate` is the rate the counted Wiedemann cost is priced at: one core, y = A x over
//! GF(32003) for a random `side` x `side` matrix with `weight` nonzeros per row in compressed
//! rows (32-bit values and column indices, 64-bit accumulation, one reduction per row), the
//! output fed back as the next input so no product is elided. It prints multiply-adds per second.
//!
//! `basis` is Zeebra's basis route on one `sm` row (msolve's input format, from
//! `tools/minrank_corpus.py ms`): the grevlex basis at one worker, in the arms `adaptive`
//! (`F4Options::default()`, the route as shipped) and `f4` (the same with
//! `GradedEngine::Conventional`). Repetitions are interleaved, repetition `i` rotating the arm
//! order by `i`. Every basis is compared with the first and checked at the planted point.
use std::time::{Duration, Instant};

use zeebra::{
    fields::Zp32003,
    grobner::{
        f4_reported, F4Options, F4Parallel, GradedEngine, ParallelForward, ParallelSymbolic,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial, Zero,
};

const P: u64 = 32003;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// A 64-bit xorshift, enough to fill a calibration matrix.
struct Xorshift(u64);

impl Xorshift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn calibrate(side: usize, weight: usize, products: usize) {
    let mut rng = Xorshift(0x1790_5eed);
    let mut columns = Vec::with_capacity(side * weight);
    let mut values = Vec::with_capacity(side * weight);
    for _ in 0..side * weight {
        columns.push((rng.next() % side as u64) as u32);
        values.push((1 + rng.next() % (P - 1)) as u32);
    }
    let mut x: Vec<u32> = (0..side).map(|_| (rng.next() % P) as u32).collect();
    let mut y = vec![0u32; side];
    let clock = Instant::now();
    for _ in 0..products {
        for (row, out) in y.iter_mut().enumerate() {
            let start = row * weight;
            let mut acc = 0u64;
            for k in start..start + weight {
                acc += u64::from(values[k]) * u64::from(x[columns[k] as usize]);
            }
            *out = (acc % P) as u32;
        }
        std::mem::swap(&mut x, &mut y);
    }
    let seconds = clock.elapsed().as_secs_f64();
    let checksum = x.iter().fold(0u64, |a, &v| (a * 31 + u64::from(v)) % P);
    let operations = (side * weight * products) as f64;
    println!(
        "{{\"kind\":\"calibration\",\"side\":{side},\"weight\":{weight},\"products\":{products},\
         \"wall_s\":{seconds:.6},\"multiply_adds_per_s\":{:.6e},\"checksum\":{checksum}}}",
        operations / seconds
    );
}

fn msolve(text: &str) -> (Vec<String>, u64, Vec<String>) {
    let mut lines = text.splitn(3, '\n');
    let variables = lines
        .next()
        .expect("a variables line")
        .trim()
        .split(',')
        .map(|v| v.trim().to_string())
        .collect();
    let p = lines
        .next()
        .expect("a characteristic line")
        .trim()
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
        .map(str::to_string)
        .collect();
    (variables, p, generators)
}

fn options(arm: &str, wall: Duration) -> F4Options {
    let options = F4Options::default().configured(|o| {
        o.parallel = F4Parallel {
            forward: ParallelForward::Forced { workers: 1 },
            symbolic: ParallelSymbolic::Serial,
        };
        o.limits.max_wall_time = Some(wall);
    });
    match arm {
        "adaptive" => options,
        "f4" => options.configured(|o| o.reduction.graded_engine = GradedEngine::Conventional),
        other => panic!("unknown arm {other}"),
    }
}

fn basis<const N: usize>(
    text: &str,
    planted: &[u64],
    arms: &[String],
    reps: usize,
    wall: Duration,
) {
    let (names, p, generators) = msolve(text);
    assert_eq!(p, P, "the screen runs at GF(32003)");
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let names: [&str; N] = names.try_into().expect("N names");
    let system: Vec<MultivariatePolynomial<N, Zp32003>> = generators
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).expect("a polynomial"))
        .collect();
    let point: Vec<Zp32003> = planted.iter().map(|&v| Zp32003::new(v)).collect();
    assert_eq!(point.len(), N, "one planted value per variable");
    assert!(
        system.iter().all(|g| g.eval(&point).is_zero()),
        "the planted point is not a root"
    );
    let mut reference: Option<Vec<MultivariatePolynomial<N, Zp32003>>> = None;
    for rep in 0..reps {
        for i in 0..arms.len() {
            let arm = &arms[(i + rep) % arms.len()];
            let clock = Instant::now();
            let (result, statistics) = f4_reported(&system, ORDER, &options(arm, wall));
            let seconds = clock.elapsed().as_secs_f64();
            let route = statistics
                .graded_route
                .as_ref()
                .map_or("Conventional".to_string(), |d| format!("{:?}", d.route));
            let (status, same, at_point, size, error) = match &result {
                Ok(b) => {
                    let same = reference.as_ref().map_or(true, |r| r == b);
                    if reference.is_none() {
                        reference = Some(b.clone());
                    }
                    let at_point = b.iter().all(|g| g.eval(&point).is_zero());
                    ("complete", same, at_point, b.len(), String::new())
                }
                Err(e) => ("stopped", false, false, 0, format!("{e:?}")),
            };
            println!(
                "{{\"kind\":\"attempt\",\"variables\":{N},\"arm\":{arm:?},\"rep\":{rep},\
                 \"status\":{status:?},\"wall_s\":{seconds:.6},\"route\":{route:?},\
                 \"basis\":{size},\"same_basis\":{same},\"vanishes_at_point\":{at_point},\
                 \"error\":{error:?}}}"
            );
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
    match args.first().map(String::as_str) {
        Some("calibrate") => calibrate(
            value("--side").map_or(4096, |v| v.parse().unwrap()),
            value("--weight").map_or(60, |v| v.parse().unwrap()),
            value("--products").map_or(2000, |v| v.parse().unwrap()),
        ),
        Some("basis") => {
            let file = value("--file").expect("--file");
            let text = std::fs::read_to_string(&file).expect("a readable file");
            let planted: Vec<u64> = value("--planted")
                .expect("--planted")
                .split(',')
                .map(|v| v.parse().expect("a residue"))
                .collect();
            let arms: Vec<String> = value("--arms")
                .unwrap_or_else(|| "adaptive,f4".into())
                .split(',')
                .map(str::to_string)
                .collect();
            let reps = value("--reps").map_or(3, |v| v.parse().unwrap());
            let wall = Duration::from_secs(value("--wall-s").map_or(600, |v| v.parse().unwrap()));
            macro_rules! sized {
                ($($n:literal)*) => {
                    match planted.len() {
                        $($n => basis::<$n>(&text, &planted, &arms, reps, wall),)*
                        n => panic!("no instantiation for {n} variables"),
                    }
                };
            }
            sized!(13 14 21 22 23 24 30 35 40 42 49 55 64 67 69 82 86 95 100 101 104 123 135 142 145 146 172 185 194 245 256 316 330 400 417)
        }
        _ => panic!("calibrate | basis"),
    }
}
