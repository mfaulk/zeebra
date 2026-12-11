//! #1790 item 2: solve a support-minors linearised system with scalar Wiedemann.
//!
//!     support_minors_wiedemann --system system.txt [--seed 1] [--tries 3]
//!
//! The system is `counts.py export`'s: an R x N matrix A of full column rank over GF(p) and a
//! right-hand side. Scalar Wiedemann needs a square nonsingular operator, so it runs on
//! M = A^T D A with D a random nonzero diagonal, and solves M y = A^T D rhs: the sequence
//! u^T M^i b' for i < 2N, Berlekamp–Massey (`zeebra::berlekamp_massey`) for its minimal
//! polynomial f, then y = -(1 / f(0)) sum_i f_(i+1) M^i b'. Each application of M is two sparse
//! products with A, so a solve costs about 3N applications, 6N products with A. The solution is
//! accepted only if A y = rhs; otherwise a new projection u is drawn. It prints the timings and
//! the values of the columns of x1..xK, which `run_prototype.py` checks against the pencil.
use std::time::Instant;

use zeebra::{berlekamp_massey, fields::Zp32003, FiniteField};

struct Xorshift(u64);

impl Xorshift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

struct System {
    p: u64,
    columns: usize,
    starts: Vec<usize>,
    indices: Vec<u32>,
    values: Vec<u32>,
    rhs: Vec<u64>,
    x_columns: Vec<usize>,
}

fn read(path: &str) -> System {
    let text = std::fs::read_to_string(path).expect("a readable system");
    let mut lines = text.lines();
    let head: Vec<u64> = lines
        .next()
        .expect("a header")
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    let (rows, columns, p) = (head[0] as usize, head[1] as usize, head[2]);
    let x_columns = lines
        .next()
        .expect("the x columns")
        .split_whitespace()
        .map(|v| v.parse().unwrap())
        .collect();
    let (mut starts, mut indices, mut values, mut rhs) = (vec![0], vec![], vec![], vec![]);
    for line in lines.take(rows) {
        let v: Vec<u64> = line
            .split_whitespace()
            .map(|v| v.parse().unwrap())
            .collect();
        rhs.push(v[0]);
        for pair in v[2..].chunks(2) {
            indices.push(pair[0] as u32);
            values.push(pair[1] as u32);
        }
        starts.push(indices.len());
    }
    assert_eq!(rhs.len(), rows, "R rows");
    System {
        p,
        columns,
        starts,
        indices,
        values,
        rhs,
        x_columns,
    }
}

impl System {
    fn rows(&self) -> usize {
        self.rhs.len()
    }

    /// out = A v.
    fn apply(&self, v: &[u64], out: &mut [u64]) {
        for (row, o) in out.iter_mut().enumerate() {
            let mut acc = 0u64;
            for k in self.starts[row]..self.starts[row + 1] {
                acc += u64::from(self.values[k]) * v[self.indices[k] as usize];
            }
            *o = acc % self.p;
        }
    }

    /// out = A^T (d .* w).
    fn apply_transpose(&self, d: &[u64], w: &[u64], out: &mut [u64]) {
        out.iter_mut().for_each(|o| *o = 0);
        for row in 0..self.rows() {
            let scaled = d[row] * w[row] % self.p;
            if scaled == 0 {
                continue;
            }
            for k in self.starts[row]..self.starts[row + 1] {
                out[self.indices[k] as usize] += u64::from(self.values[k]) * scaled;
            }
        }
        out.iter_mut().for_each(|o| *o %= self.p);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .map(|i| args[i + 1].clone())
    };
    let path = value("--system").expect("--system");
    let seed: u64 = value("--seed").map_or(1, |v| v.parse().unwrap());
    let tries: usize = value("--tries").map_or(3, |v| v.parse().unwrap());
    let clock = Instant::now();
    let a = read(&path);
    let read_s = clock.elapsed().as_secs_f64();
    let (p, n) = (a.p, a.columns);
    assert_eq!(p, 32003, "the prototype runs at GF(32003)");
    let mut rng = Xorshift(0x1790_0000 ^ seed);
    let mut scratch = vec![0u64; a.rows()];
    let operator = |d: &[u64], v: &[u64], out: &mut [u64], scratch: &mut [u64]| {
        a.apply(v, scratch);
        a.apply_transpose(d, scratch, out);
    };
    let solve_clock = Instant::now();
    let mut applications = 0usize;
    let (mut sequence_s, mut bm_s, mut recovery_s) = (0.0, 0.0, 0.0);
    for attempt in 0..tries {
        let d: Vec<u64> = (0..a.rows()).map(|_| 1 + rng.next() % (p - 1)).collect();
        let u: Vec<u64> = (0..n).map(|_| rng.next() % p).collect();
        let mut b = vec![0u64; n];
        a.apply_transpose(&d, &a.rhs, &mut b);
        // The sequence u^T M^i b, i < 2N.
        let t = Instant::now();
        let mut sequence = Vec::with_capacity(2 * n);
        let (mut v, mut next) = (b.clone(), vec![0u64; n]);
        for i in 0..2 * n {
            let dot = u.iter().zip(&v).fold(0u64, |acc, (x, y)| (acc + x * y) % p);
            sequence.push(Zp32003::new(dot));
            if i + 1 < 2 * n {
                operator(&d, &v, &mut next, &mut scratch);
                applications += 1;
                std::mem::swap(&mut v, &mut next);
            }
        }
        sequence_s += t.elapsed().as_secs_f64();
        let t = Instant::now();
        let f = berlekamp_massey(&sequence);
        bm_s += t.elapsed().as_secs_f64();
        let f: Vec<u64> = f.iter().map(|c| u64::from(c.value())).collect();
        let degree = f.len() - 1;
        if f[0] == 0 {
            println!("{{\"kind\":\"retry\",\"attempt\":{attempt},\"reason\":\"f(0) = 0\",\"degree\":{degree}}}");
            continue;
        }
        // y = -(1 / f0) sum_{i=1..L} f_i M^(i-1) b.
        let t = Instant::now();
        let mut y = vec![0u64; n];
        let mut v = b.clone();
        for (i, &fi) in f.iter().enumerate().skip(1) {
            if fi != 0 {
                for (yj, vj) in y.iter_mut().zip(&v) {
                    *yj = (*yj + fi * vj) % p;
                }
            }
            if i < degree {
                operator(&d, &v, &mut next, &mut scratch);
                applications += 1;
                std::mem::swap(&mut v, &mut next);
            }
        }
        let scale = (p - pow(f[0], p - 2, p)) % p;
        y.iter_mut().for_each(|yj| *yj = *yj * scale % p);
        recovery_s += t.elapsed().as_secs_f64();
        let mut check = vec![0u64; a.rows()];
        a.apply(&y, &mut check);
        let solved = check == a.rhs;
        let solve_s = solve_clock.elapsed().as_secs_f64();
        let nonzeros = a.indices.len();
        let x: Vec<String> = a.x_columns.iter().map(|&c| y[c].to_string()).collect();
        println!(
            "{{\"kind\":\"solve\",\"attempt\":{attempt},\"rows\":{},\"columns\":{n},\
             \"nonzeros\":{nonzeros},\"degree\":{degree},\"solved\":{solved},\
             \"operator_applications\":{applications},\"read_s\":{read_s:.6},\
             \"sequence_s\":{sequence_s:.6},\"berlekamp_massey_s\":{bm_s:.6},\
             \"recovery_s\":{recovery_s:.6},\"solve_s\":{solve_s:.6},\"x\":[{}]}}",
            a.rows(),
            x.join(",")
        );
        if solved {
            return;
        }
    }
    std::process::exit(1);
}

fn pow(mut base: u64, mut exponent: u64, p: u64) -> u64 {
    let mut out = 1;
    base %= p;
    while exponent > 0 {
        if exponent & 1 == 1 {
            out = out * base % p;
        }
        base = base * base % p;
        exponent >>= 1;
    }
    out
}
