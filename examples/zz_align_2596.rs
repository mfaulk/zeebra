//! TEMPORARY (#2596): the schoolbook kernel's time against the output buffer's alignment.
use rand::{prelude::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{fields::KoalaBear, FiniteField, Zero};

#[inline(never)]
fn schoolbook_into<F: FiniteField>(a: &[F], b: &[F], out: &mut [F]) {
    out.fill(F::zero());
    let (outer, inner) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    for (i, x) in outer.iter().enumerate() {
        let x = *x;
        for (slot, y) in out[i..].iter_mut().zip(inner.iter()) {
            *slot += x * *y;
        }
    }
}

fn main() {
    let mut rng = StdRng::seed_from_u64(1);
    let shapes = [(33usize, 12usize), (17, 17), (9, 4)];
    let mut buffer = vec![KoalaBear::zero(); 1 << 16];
    let base = buffer.as_ptr() as usize;
    // The first 16 KB page boundary inside the buffer, as an element index.
    let page = ((base + 16383) & !16383) - base;
    assert_eq!(page % 4, 0);
    let page = page / 4;
    println!("buffer base mod 16384 = {}", base % 16384);
    for (la, lb) in shapes {
        let a: Vec<KoalaBear> = (0..la).map(|_| KoalaBear::random(&mut rng)).collect();
        let b: Vec<KoalaBear> = (0..lb).map(|_| KoalaBear::random(&mut rng)).collect();
        let len = la + lb - 1;
        let mut line = format!(
            "{la}x{lb}, out starting k elements before a 16 KB page boundary, k = 0..{}:",
            len + 4
        );
        for k in 0..=len + 4 {
            let start_at = page + 8192 - k;
            let out = &mut buffer[start_at..start_at + len];
            let mut best = f64::MAX;
            for _ in 0..5 {
                let start = Instant::now();
                for _ in 0..20_000 {
                    schoolbook_into(
                        std::hint::black_box(&a),
                        std::hint::black_box(&b),
                        std::hint::black_box(&mut *out),
                    );
                }
                best = best.min(start.elapsed().as_nanos() as f64 / 20_000.0);
            }
            line.push_str(&format!(" {best:.0}"));
        }
        println!("{line}");
    }
}
