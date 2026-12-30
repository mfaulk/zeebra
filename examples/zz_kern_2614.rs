//! TEMPORARY (#2614): schoolbook kernel variants, in isolation, per width and shape.
use rand::{prelude::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::{Bn254Fr, KoalaBear, Mersenne31, Zp18446744069414584321},
    FiniteField,
};

#[inline(never)]
fn v0<F: FiniteField>(outer: &[F], inner: &[F], out: &mut [F]) {
    out.fill(F::zero());
    for (i, x) in outer.iter().enumerate() {
        let x = *x;
        for (slot, y) in out[i..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

#[inline(never)]
fn v2<F: FiniteField>(outer: &[F], inner: &[F], out: &mut [F]) {
    let n = inner.len();
    let mut i = 0;
    if n >= 2 {
        for &[x0, x1] in outer.as_chunks::<2>().0 {
            let o = &mut out[i..i + n + 1];
            o[0] += x0 * inner[0];
            for ((slot, y0), y1) in o[1..n].iter_mut().zip(&inner[1..]).zip(inner) {
                *slot += x0 * *y0 + x1 * *y1;
            }
            o[n] += x1 * inner[n - 1];
            i += 2;
        }
    }
    for (offset, x) in outer[i..].iter().enumerate() {
        let x = *x;
        for (slot, y) in out[i + offset..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

/// Rows in strided order: 0, S, 2S, ..., 1, 1+S, ...
#[inline(never)]
fn vs<F: FiniteField, const S: usize>(outer: &[F], inner: &[F], out: &mut [F]) {
    for r in 0..S.min(outer.len()) {
        for i in (r..outer.len()).step_by(S) {
            let x = outer[i];
            for (slot, y) in out[i..].iter_mut().zip(inner.iter()) {
                *slot += x * *y;
            }
        }
    }
}

/// Output-stationary: each output block of W summed in a local array and stored once.
#[inline(never)]
fn vo<F: FiniteField, const W: usize>(outer: &[F], inner: &[F], out: &mut [F]) {
    let m = outer.len();
    let n = inner.len();
    let total = m + n - 1;
    let mut k = 0;
    // Full-width blocks where every i in lo..hi reads a whole W-window inside inner.
    while k + W <= total {
        let lo = (k + W).saturating_sub(n); // smallest i with k+W-1-i <= n-1
        let hi = (k + 1).min(m); // i <= k, so that k - i >= 0
        let mut acc = [F::zero(); W];
        // Partial rows at the edges, scalar.
        for i in (k + W - 1).saturating_sub(n - 1).min(m)..lo.min(m) {
            let _ = i;
        }
        // Edge rows (some lanes out of range), per lane.
        let full_lo = lo;
        let full_hi = hi;
        for i in 0..m {
            if i >= full_lo && i < full_hi {
                continue;
            }
            let x = outer[i];
            for (l, a) in acc.iter_mut().enumerate() {
                let j = k + l;
                if j >= i && j - i < n {
                    *a += x * inner[j - i];
                }
            }
        }
        for i in full_lo..full_hi {
            let x = outer[i];
            let w: &[F; W] = inner[k - i..k - i + W].try_into().unwrap();
            for l in 0..W {
                acc[l] += x * w[l];
            }
        }
        for (slot, a) in out[k..k + W].iter_mut().zip(acc) {
            *slot += a;
        }
        k += W;
    }
    for j in k..total {
        let mut s = F::zero();
        for i in j.saturating_sub(n - 1)..=j.min(m - 1) {
            s += outer[i] * inner[j - i];
        }
        out[j] += s;
    }
}

/// Output-stationary over W-wide output chunks, inner zero-padded by W-1 on both sides in a stack
/// buffer, so every row reads a whole window: each chunk summed in registers and stored once.
/// Falls back to v0 when inner is longer than CAP.
#[inline(always)]
fn op<F: FiniteField, const W: usize>(outer: &[F], inner: &[F], out: &mut [F]) {
    const CAP: usize = 64;
    let (m, n) = (outer.len(), inner.len());
    if n > CAP {
        return v0(outer, inner, out);
    }
    let mut padded = [F::zero(); CAP + 2 * 16];
    padded[W - 1..W - 1 + n].copy_from_slice(inner);
    let total = m + n - 1;
    let mut t = 0;
    while t < total {
        // Rows touching chunk [t, t+W): r <= t+W-1 and r >= t+1-n.
        let lo = (t + 1).saturating_sub(n);
        let hi = (t + W).min(m);
        let mut acc = [F::zero(); W];
        for r in lo..hi {
            let x = outer[r];
            // inner index t - r + l, padded index t - r + l + W - 1 >= 0 since r <= t + W - 1.
            let start = t + W - 1 - r;
            let w: &[F; W] = padded[start..start + W].try_into().unwrap();
            for l in 0..W {
                acc[l] += x * w[l];
            }
        }
        let width = W.min(total - t);
        out[t..t + width].copy_from_slice(&acc[..width]);
        t += W;
    }
}

/// Register-blocked rows: R rows at a time, the middle in W-chunks accumulated in a local array
/// (one load and one store of `out` per chunk per block), edges per row.
#[inline(never)]
fn rb<F: FiniteField, const R: usize, const W: usize>(outer: &[F], inner: &[F], out: &mut [F]) {
    let n = inner.len();
    out.fill(F::zero());
    let mut i = 0;
    if n >= R + W {
        for xs in outer.as_chunks::<R>().0 {
            let o = &mut out[i..i + n + R - 1];
            // Middle: t in [R-1, n), in chunks of W.
            let mut t = R - 1;
            while t + W <= n {
                let mut acc: [F; W] = o[t..t + W].try_into().unwrap();
                for (r, x) in xs.iter().enumerate() {
                    let w: &[F; W] = inner[t - r..t - r + W].try_into().unwrap();
                    for l in 0..W {
                        acc[l] += *x * w[l];
                    }
                }
                o[t..t + W].copy_from_slice(&acc);
                t += W;
            }
            let middle_end = t;
            // Edges per row: t in [r, R-1) and [middle_end, r+n).
            for (r, x) in xs.iter().enumerate() {
                for tt in r..R - 1 {
                    o[tt] += *x * inner[tt - r];
                }
                for tt in middle_end..r + n {
                    o[tt] += *x * inner[tt - r];
                }
            }
            i += R;
        }
    }
    for (offset, x) in outer[i..].iter().enumerate() {
        let x = *x;
        for (slot, y) in out[i + offset..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

/// Four rows fused in one zip-chained pass (the first library attempt).
#[inline(never)]
fn zf4<F: FiniteField>(outer: &[F], inner: &[F], out: &mut [F]) {
    out.fill(F::zero());
    let n = inner.len();
    let mut rows = outer.as_chunks::<4>().0.iter();
    let mut i = 0;
    if n >= 4 {
        for &[x0, x1, x2, x3] in &mut rows {
            let o = &mut out[i..i + n + 3];
            o[0] += x0 * inner[0];
            o[1] += x0 * inner[1] + x1 * inner[0];
            o[2] += x0 * inner[2] + x1 * inner[1] + x2 * inner[0];
            for ((((slot, y0), y1), y2), y3) in o[3..n]
                .iter_mut()
                .zip(&inner[3..])
                .zip(&inner[2..])
                .zip(&inner[1..])
                .zip(inner)
            {
                *slot += x0 * *y0 + x1 * *y1 + x2 * *y2 + x3 * *y3;
            }
            o[n] += x1 * inner[n - 1] + x2 * inner[n - 2] + x3 * inner[n - 3];
            o[n + 1] += x2 * inner[n - 1] + x3 * inner[n - 2];
            o[n + 2] += x3 * inner[n - 1];
            i += 4;
        }
    }
    for (offset, x) in outer[i..].iter().enumerate() {
        let x = *x;
        for (slot, y) in out[i + offset..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

/// Output-stationary, scalar: each coefficient summed and stored once.
#[inline(never)]
fn os<F: FiniteField>(outer: &[F], inner: &[F], out: &mut [F]) {
    let (m, n) = (outer.len(), inner.len());
    for (k, slot) in out.iter_mut().enumerate() {
        let lo = (k + 1).saturating_sub(n);
        let hi = k.min(m - 1);
        let mut s = F::zero();
        for i in lo..=hi {
            s += outer[i] * inner[k - i];
        }
        *slot = s;
    }
}

#[inline(never)]
pub fn op8_m31(a: &[Mersenne31], b: &[Mersenne31], out: &mut [Mersenne31]) {
    op::<Mersenne31, 8>(a, b, out)
}
#[inline(never)]
pub fn op8_kb(a: &[KoalaBear], b: &[KoalaBear], out: &mut [KoalaBear]) {
    op::<KoalaBear, 8>(a, b, out)
}

type Kernel<F> = fn(&[F], &[F], &mut [F]);

const SHAPES: &[(usize, usize)] = &[
    (2, 3), (3, 5), (3, 9), (5, 9), (2, 9), (4, 5), (4, 17), (8, 9), (9, 17), (5, 17), (11, 11),
    (2, 2), (2, 33), (2, 512), (3, 3), (4, 4), (4, 9), (5, 5), (8, 8), (9, 9), (12, 33),
    (16, 16), (17, 17), (24, 24), (32, 32), (33, 33), (47, 47), (4, 256), (16, 200), (47, 300),
];

fn run<F: FiniteField>(name: &str, seconds: f64, arms: &[(&str, Kernel<F>)]) {
    for &(la, lb) in SHAPES {
        let (m, n) = (la.min(lb), la.max(lb));
        let mut rng = StdRng::seed_from_u64((la * 1000 + lb) as u64);
        let a: Vec<F> = (0..m).map(|_| F::random(&mut rng)).collect();
        let b: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
        let mut reference = vec![F::zero(); m + n - 1];
        v0(&a, &b, &mut reference);
        let mut buffer = vec![F::zero(); m + n + 64];
        let reps = (20_000 / (m * n)).max(1);
        let mut line = format!("{name} {m}x{n}:");
        let mut best = vec![f64::MAX; arms.len()];
        for _ in 0..5 {
            for (index, (_, kernel)) in arms.iter().enumerate() {
                let out = &mut buffer[..m + n - 1];
                out.fill(F::zero());
                kernel(&a, &b, out);
                assert!(out == &reference[..], "{} {m}x{n}", arms[index].0);
                let start = Instant::now();
                let mut calls = 0u64;
                while start.elapsed().as_secs_f64() < seconds {
                    for _ in 0..reps {
                        let out = &mut buffer[..m + n - 1];
                        kernel(std::hint::black_box(&a), std::hint::black_box(&b), out);
                        std::hint::black_box(&mut *out);
                    }
                    calls += reps as u64;
                }
                best[index] = best[index].min(start.elapsed().as_nanos() as f64 / calls as f64);
            }
        }
        for (index, (arm, _)) in arms.iter().enumerate() {
            line.push_str(&format!(" {arm}={:.1}({:.2})", best[index], best[index] / best[0]));
        }
        println!("{line}");
    }
}

fn arms<F: FiniteField>() -> Vec<(&'static str, Kernel<F>)> {
    vec![
        ("v0", v0::<F> as Kernel<F>),
        ("wf", write_first::<F>),
        ("os", os::<F>),
        ("zf4", zf4::<F>),
        ("rb48", rb::<F, 4, 8>),
        ("op8", op::<F, 8>),
    ]
}

/// `out.fill(0)` then the kernel, as `multiply_into_with_base_case` does, with `out` at each
/// element offset within a 64-byte-aligned buffer.
fn offsets<F: FiniteField>(name: &str, seconds: f64, m: usize, n: usize) {
    let mut rng = StdRng::seed_from_u64((m * 1000 + n) as u64);
    let a: Vec<F> = (0..m).map(|_| F::random(&mut rng)).collect();
    let b: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
    let mut buffer = vec![F::zero(); m + n + 4096];
    let base = buffer.as_ptr() as usize;
    let size = std::mem::size_of::<F>();
    let align = (64 - base % 64) % 64 / size;
    let mut line = format!("{name} {m}x{n} fill+v0 by offset:");
    let mut line2 = format!("{name} {m}x{n} write-first by offset:");
    for offset in 0..(64 / size) {
        let start_index = align + offset;
        let mut best = f64::MAX;
        let mut best2 = f64::MAX;
        for _ in 0..5 {
            let start = Instant::now();
            let mut calls = 0u64;
            while start.elapsed().as_secs_f64() < seconds {
                for _ in 0..100 {
                    let out = &mut buffer[start_index..start_index + m + n - 1];
                    out.fill(F::zero());
                    v0(std::hint::black_box(&a), std::hint::black_box(&b), out);
                    std::hint::black_box(&mut *out);
                }
                calls += 100;
            }
            best = best.min(start.elapsed().as_nanos() as f64 / calls as f64);
            let start = Instant::now();
            let mut calls = 0u64;
            while start.elapsed().as_secs_f64() < seconds {
                for _ in 0..100 {
                    let out = &mut buffer[start_index..start_index + m + n - 1];
                    write_first(std::hint::black_box(&a), std::hint::black_box(&b), out);
                    std::hint::black_box(&mut *out);
                }
                calls += 100;
            }
            best2 = best2.min(start.elapsed().as_nanos() as f64 / calls as f64);
        }
        line.push_str(&format!(" {offset}:{best:.1}"));
        line2.push_str(&format!(" {offset}:{best2:.1}"));
    }
    println!("{line}");
    println!("{line2}");
}

#[inline(never)]
fn write_first<F: FiniteField>(outer: &[F], inner: &[F], out: &mut [F]) {
    let n = inner.len();
    let x = outer[0];
    for (slot, y) in out[..n].iter_mut().zip(inner) {
        *slot = x * *y;
    }
    out[n..].fill(F::zero());
    for (i, x) in outer.iter().enumerate().skip(1) {
        let x = *x;
        for (slot, y) in out[i..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

/// A replica of `SubproductTree::build` + root over flat levels, with `kernel` as the product
/// (every product at these sizes is schoolbook). `fill` zeroes `out` first, as main does.
fn tree<F: FiniteField>(zeros: &[F], kernel: Kernel<F>, fill: bool) -> Vec<F> {
    let mut lengths: Vec<usize> = vec![2; zeros.len()];
    let mut coefficients: Vec<F> = Vec::with_capacity(2 * zeros.len());
    for x in zeros {
        coefficients.push(-*x);
        coefficients.push(F::one());
    }
    let mut starts = vec![0];
    let mut total = 0;
    for l in &lengths {
        total += l;
        starts.push(total);
    }
    let mut levels: Vec<(Vec<F>, Vec<usize>)> = vec![(coefficients, starts)];
    while lengths.len() > 1 {
        let (below, below_starts) = levels.last().unwrap();
        let pairs = lengths.len().div_ceil(2);
        let above_lengths: Vec<usize> = (0..pairs)
            .map(|j| match 2 * j + 1 < lengths.len() {
                true => lengths[2 * j] + lengths[2 * j + 1] - 1,
                false => lengths[2 * j],
            })
            .collect();
        let mut starts = vec![0];
        let mut total = 0;
        for l in &above_lengths {
            total += l;
            starts.push(total);
        }
        let mut above = vec![F::zero(); total];
        for j in 0..pairs {
            let out = &mut above[starts[j]..starts[j + 1]];
            let left = &below[below_starts[2 * j]..below_starts[2 * j + 1]];
            if 2 * j + 1 < lengths.len() {
                let right = &below[below_starts[2 * j + 1]..below_starts[2 * j + 2]];
                let (short, long) = if left.len() <= right.len() {
                    (left, right)
                } else {
                    (right, left)
                };
                if fill {
                    out.fill(F::zero());
                }
                kernel(short, long, out);
            } else {
                out.copy_from_slice(left);
            }
        }
        levels.push((above, starts));
        lengths = above_lengths;
    }
    levels.pop().unwrap().0
}

fn tree_main(seconds: f64) {
    type F = KoalaBear;
    let arms: Vec<(&str, Kernel<F>, bool)> = vec![
        ("v0", v0::<F>, true),
        ("wf", write_first::<F>, false),
        ("s4", vs::<F, 4>, true),
    ];
    for pad in [0usize, 48, 96, 160, 320, 640, 1200] {
        let held: Vec<u8> = vec![1; pad];
        let mut line = format!("pad {pad:>4}:");
        for n in 40..=48usize {
            let mut rng = StdRng::seed_from_u64(0x1625 ^ 0x0560 ^ n as u64);
            let zeros: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let reference = zeebra::product_of_factors_unstable(&zeros);
            line.push_str(&format!(" {n}:"));
            for (name, kernel, fill) in &arms {
                let root = tree(&zeros, *kernel, *fill);
                assert_eq!(&root[..], zeebra::Polynomial::coefficients(&reference), "{name}");
                let mut best = f64::MAX;
                for _ in 0..3 {
                    let start = Instant::now();
                    let mut calls = 0u64;
                    while start.elapsed().as_secs_f64() < seconds {
                        for _ in 0..100 {
                            std::hint::black_box(tree(std::hint::black_box(&zeros), *kernel, *fill));
                        }
                        calls += 100;
                    }
                    best = best.min(start.elapsed().as_nanos() as f64 / calls as f64);
                }
                line.push_str(&format!("{best:.0}/"));
            }
        }
        println!("{line}");
        std::hint::black_box(held);
    }
}

fn main() {
    if std::env::var("SYMS").is_ok() {
        let mut o = vec![Mersenne31::new(0); 40];
        op8_m31(&[Mersenne31::new(1); 20], &[Mersenne31::new(1); 20], &mut o[..39]);
        let mut o = vec![KoalaBear::new(0); 40];
        op8_kb(&[KoalaBear::new(1); 20], &[KoalaBear::new(1); 20], &mut o[..39]);
        println!("{:?}", o[3]);
        return;
    }
    if std::env::var("TREE").is_ok() {
        tree_main(0.03);
        return;
    }
    if std::env::var("OFFSETS").is_ok() {
        for (m, n) in [(12, 33), (17, 17), (4, 9), (9, 9), (13, 33)] {
            offsets::<KoalaBear>("kb", 0.01, m, n);
            offsets::<Mersenne31>("m31", 0.01, m, n);
        }
        offsets::<Zp18446744069414584321>("gl", 0.01, 12, 33);
        return;
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seconds: f64 = args.first().map_or(0.01, |a| a.parse().unwrap());
    let which = args.get(1).cloned().unwrap_or_else(|| "kb,m31,gl,bn".into());
    for w in which.split(',') {
        match w {
            "kb" => run::<KoalaBear>("kb", seconds, &arms()),
            "m31" => run::<Mersenne31>("m31", seconds, &arms()),
            "gl" => run::<Zp18446744069414584321>("gl", seconds, &arms()),
            "bn" => run::<Bn254Fr>("bn", seconds, &arms()),
            _ => panic!("{w}"),
        }
    }
}
