//! The transform's bit-reversal permutation on 32-bit words, timed alone (#1208).
//!
//! `plain` is the loop the blocked driver runs. `tiled` is a cache-oblivious variant (COBRA,
//! Carter and Gatlin 1998) that moves 2^8 by 2^8 tiles through a buffer; it is here to size what
//! a better permutation would return, and is not in the library.
//!
//! ```text
//! rustc -O bit_reverse.rs -o bit_reverse && ./bit_reverse
//! ```

use std::time::Instant;

fn reverse(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn plain(v: &mut [u32]) {
    let bits = v.len().trailing_zeros() as usize;
    for i in 0..v.len() {
        let j = reverse(i, bits);
        if j > i {
            v.swap(i, j);
        }
    }
}

/// An index is `(a, b, c)` with `a` and `c` of `q` bits; its reversal is `(c', b', a')`.
fn tiled(v: &mut [u32]) {
    let bits = v.len().trailing_zeros() as usize;
    let q = 8;
    if bits < 2 * q + 1 {
        return plain(v);
    }
    let middle = bits - 2 * q;
    let mut tile = vec![0u32; 1 << (2 * q)];
    for b in 0..1usize << middle {
        let partner = reverse(b, middle);
        if partner < b {
            continue;
        }
        for a in 0..1usize << q {
            let a_reversed = reverse(a, q);
            for c in 0..1usize << q {
                tile[(a_reversed << q) | c] = v[(a << (middle + q)) | (b << q) | c];
            }
        }
        for c in 0..1usize << q {
            let c_reversed = reverse(c, q);
            for a_reversed in 0..1usize << q {
                let destination = (c_reversed << (middle + q)) | (partner << q) | a_reversed;
                std::mem::swap(&mut v[destination], &mut tile[(a_reversed << q) | c]);
            }
        }
        if partner != b {
            for x in 0..1usize << q {
                let x_reversed = reverse(x, q);
                for y in 0..1usize << q {
                    v[(x_reversed << (middle + q)) | (b << q) | y] = tile[(x << q) | y];
                }
            }
        }
    }
}

fn main() {
    println!("size\tplain_us\ttiled_us\tcopy_us");
    for bits in [10usize, 12, 14, 16, 18, 20, 22] {
        let n = 1 << bits;
        let base: Vec<u32> = (0..n as u32).collect();
        let (mut a, mut b) = (base.clone(), base.clone());
        plain(&mut a);
        tiled(&mut b);
        assert_eq!(a, b, "2^{bits}");
        let calls = (1 << 24) / n;
        let mut best = [f64::INFINITY; 3];
        for _ in 0..7 {
            let mut v = base.clone();
            let t = Instant::now();
            for _ in 0..calls {
                plain(std::hint::black_box(&mut v));
            }
            best[0] = best[0].min(t.elapsed().as_secs_f64() / calls as f64);
            let t = Instant::now();
            for _ in 0..calls {
                tiled(std::hint::black_box(&mut v));
            }
            best[1] = best[1].min(t.elapsed().as_secs_f64() / calls as f64);
            let t = Instant::now();
            for _ in 0..calls {
                v.copy_from_slice(std::hint::black_box(&base));
            }
            best[2] = best[2].min(t.elapsed().as_secs_f64() / calls as f64);
        }
        println!(
            "2^{bits}\t{:.1}\t{:.1}\t{:.1}",
            best[0] * 1e6,
            best[1] * 1e6,
            best[2] * 1e6
        );
    }
}
