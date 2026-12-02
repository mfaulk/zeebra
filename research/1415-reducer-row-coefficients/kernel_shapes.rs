// #1415: shapes of the pivot loop `acc[column] -= coefficient * factor`, out of line, over rows of
// `(column, coefficient)` entries (aos) and rows with the two apart (soa), with a bounds-checked
// accumulator and the Montgomery product of `PrimeFieldElement64<2^64 - 59>`.
//
//   rustc -O -C target-cpu=x86-64-v3 -o kernel_shapes kernel_shapes.rs
//   taskset -c CPU ./kernel_shapes MAX_ROW_LENGTH      (rows are 2..MAX_ROW_LENGTH+2 entries)
//
// aos: one entry to a step. aos4, soa4: four, then the remainder. soa4h, aos2h, soa2h: the
// remainder first as straight-line code, then fours or pairs. soa4t: fours, then the remainder
// as straight-line code. Prints nanoseconds per product on the last two of three rounds.
use std::time::Instant;

const P: u64 = 18446744073709551557;
const fn n_prime() -> u64 {
    let mut inv: u64 = 1;
    let mut i = 0;
    while i < 7 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(P.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}
const NP: u64 = n_prime();

#[inline(always)]
fn mul(v: u64, f: u64) -> u64 {
    let t = v as u128 * f as u128;
    let m = (t as u64).wrapping_mul(NP);
    let (sum, carry) = t.overflowing_add(m as u128 * P as u128);
    let high = (sum >> 64) as u64;
    if carry {
        high.wrapping_sub(P)
    } else if high >= P {
        high - P
    } else {
        high
    }
}
#[inline(always)]
fn sub(a: u64, b: u64) -> u64 {
    let (d, borrow) = a.overflowing_sub(b);
    if borrow { d.wrapping_add(P) } else { d }
}

#[inline(never)]
fn aos_plain(acc: &mut [u64], row: &[(u32, u64)], f: &u64) {
    for (c, v) in &row[1..] {
        let c = *c as usize;
        acc[c] = sub(acc[c], mul(*v, *f));
    }
}
#[inline(never)]
fn aos_four(acc: &mut [u64], row: &[(u32, u64)], f: &u64) {
    let fours = row[1..].chunks_exact(4);
    let rest = fours.remainder();
    for four in fours {
        for (c, v) in four {
            let c = *c as usize;
            acc[c] = sub(acc[c], mul(*v, *f));
        }
    }
    for (c, v) in rest {
        let c = *c as usize;
        acc[c] = sub(acc[c], mul(*v, *f));
    }
}
#[inline(never)]
fn soa_plain(acc: &mut [u64], cols: &[u32], vals: &[u64], f: &u64) {
    for (c, v) in cols[1..].iter().zip(&vals[1..]) {
        let c = *c as usize;
        acc[c] = sub(acc[c], mul(*v, *f));
    }
}
#[inline(never)]
fn soa_four(acc: &mut [u64], cols: &[u32], vals: &[u64], f: &u64) {
    let (c4, v4) = (cols[1..].chunks_exact(4), vals[1..].chunks_exact(4));
    let rest = c4.remainder().iter().zip(v4.remainder());
    for (c, v) in c4.zip(v4) {
        for k in 0..4 {
            let cc = c[k] as usize;
            acc[cc] = sub(acc[cc], mul(v[k], *f));
        }
    }
    for (c, v) in rest {
        let c = *c as usize;
        acc[c] = sub(acc[c], mul(*v, *f));
    }
}
// The remainder first, as straight-line code on its length, then whole fours.
#[inline(never)]
fn soa_four_head(acc: &mut [u64], cols: &[u32], vals: &[u64], f: &u64) {
    let (cols, vals) = (&cols[1..], &vals[1..]);
    let head = cols.len() % 4;
    let mut one = |k: usize| {
        let cc = cols[k] as usize;
        acc[cc] = sub(acc[cc], mul(vals[k], *f));
    };
    if head >= 1 { one(0); }
    if head >= 2 { one(1); }
    if head >= 3 { one(2); }
    for (c, v) in cols[head..].chunks_exact(4).zip(vals[head..].chunks_exact(4)) {
        for k in 0..4 {
            let cc = c[k] as usize;
            acc[cc] = sub(acc[cc], mul(v[k], *f));
        }
    }
}

#[inline(never)]
fn soa_two_head(acc: &mut [u64], cols: &[u32], vals: &[u64], f: &u64) {
    let (cols, vals) = (&cols[1..], &vals[1..]);
    let head = cols.len() % 2;
    if head == 1 {
        let cc = cols[0] as usize;
        acc[cc] = sub(acc[cc], mul(vals[0], *f));
    }
    for (c, v) in cols[head..].chunks_exact(2).zip(vals[head..].chunks_exact(2)) {
        for k in 0..2 {
            let cc = c[k] as usize;
            acc[cc] = sub(acc[cc], mul(v[k], *f));
        }
    }
}
// Tail-first: whole fours, then the remainder as straight-line code.
#[inline(never)]
fn soa_four_tail(acc: &mut [u64], cols: &[u32], vals: &[u64], f: &u64) {
    let (c4, v4) = (cols[1..].chunks_exact(4), vals[1..].chunks_exact(4));
    let (rc, rv) = (c4.remainder(), v4.remainder());
    for (c, v) in c4.zip(v4) {
        for k in 0..4 {
            let cc = c[k] as usize;
            acc[cc] = sub(acc[cc], mul(v[k], *f));
        }
    }
    let n = rc.len().min(rv.len());
    let mut one = |k: usize| {
        let cc = rc[k] as usize;
        acc[cc] = sub(acc[cc], mul(rv[k], *f));
    };
    if n >= 1 { one(0); }
    if n >= 2 { one(1); }
    if n >= 3 { one(2); }
}

#[inline(never)]
fn aos_two_head(acc: &mut [u64], row: &[(u32, u64)], f: &u64) {
    let row = &row[1..];
    let head = row.len() % 2;
    if head == 1 {
        let cc = row[0].0 as usize;
        acc[cc] = sub(acc[cc], mul(row[0].1, *f));
    }
    for pair in row[head..].chunks_exact(2) {
        for (c, v) in pair {
            let cc = *c as usize;
            acc[cc] = sub(acc[cc], mul(*v, *f));
        }
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let max_len: u64 = args.get(1).map_or(400, |s| s.parse().unwrap());
    let ncols = 10_779usize;
    let nrows = 8_688usize;
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let mut aos: Vec<Vec<(u32, u64)>> = Vec::new();
    let mut cols: Vec<Vec<u32>> = Vec::new();
    let mut vals: Vec<Box<[u64]>> = Vec::new();
    for _ in 0..nrows {
        let len = 2 + (rng.next() % max_len) as usize;
        let mut c = (rng.next() % (ncols as u64 / 2)) as usize;
        let mut row = Vec::new();
        while row.len() < len && c < ncols {
            let run = 1 + rng.next() % 40;
            for _ in 0..run {
                if c >= ncols || row.len() >= len {
                    break;
                }
                row.push((c as u32, rng.next() % P));
                c += 1;
            }
            c += (rng.next() % 16) as usize;
        }
        cols.push(row.iter().map(|e| e.0).collect());
        vals.push(row.iter().map(|e| e.1).collect());
        aos.push(row);
    }
    let mut acc = vec![0u64; ncols];
    let applications = 1_500_000usize;
    for round in 0..3 {
        for variant in ["aos", "aos4", "aos2h", "soa", "soa4", "soa4h", "soa4t", "soa2h"] {
            let mut pick = Rng(12345);
            let mut products = 0u64;
            let clock = Instant::now();
            for _ in 0..applications {
                let r = (pick.next() % nrows as u64) as usize;
                let f = pick.next() % P;
                match variant {
                    "aos" => aos_plain(&mut acc, &aos[r], &f),
                    "aos4" => aos_four(&mut acc, &aos[r], &f),
                    "soa" => soa_plain(&mut acc, &cols[r], &vals[r], &f),
                    "soa4" => soa_four(&mut acc, &cols[r], &vals[r], &f),
                    "aos2h" => aos_two_head(&mut acc, &aos[r], &f),
                    "soa2h" => soa_two_head(&mut acc, &cols[r], &vals[r], &f),
                    "soa4t" => soa_four_tail(&mut acc, &cols[r], &vals[r], &f),
                    _ => soa_four_head(&mut acc, &cols[r], &vals[r], &f),
                }
                products += aos[r].len() as u64 - 1;
            }
            let ns = clock.elapsed().as_nanos() as f64;
            let check = acc.iter().fold(0u64, |a, b| a ^ b);
            if round > 0 {
                println!("round {round} {variant:6} {:.3} ns/product  check {check:x}", ns / products as f64);
            }
        }
    }
}
