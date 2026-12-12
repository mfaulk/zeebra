// Standalone shapes of a 4-limb modular add, timed the way field_vs_arkworks times `add`.
use std::hint::black_box;
use std::time::Instant;

const L: usize = 4;
type T = [u64; L];
const P: T = [0x43e1f593f0000001, 0x2833e84879b97091, 0xb85045b68181585d, 0x30644e72e131a029];

#[inline(always)]
fn less_than(a: &T, b: &T) -> bool {
    let mut i = L;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

#[inline(always)]
fn sum(a: &T, b: &T) -> (T, bool) {
    let mut out = [0u64; L];
    let mut carry = false;
    for i in 0..L {
        let (s, c) = a[i].carrying_add(b[i], carry);
        out[i] = s;
        carry = c;
    }
    (out, carry)
}

#[inline(always)]
fn diff(a: &T, b: &T) -> (T, bool) {
    let mut out = [0u64; L];
    let mut borrow = false;
    for i in 0..L {
        let (d, b) = a[i].borrowing_sub(b[i], borrow);
        out[i] = d;
        borrow = b;
    }
    (out, borrow)
}

#[inline(always)]
pub fn add_branch(a: &T, b: &T, p: &T) -> T {
    let (mut out, carry) = sum(a, b);
    if carry || !less_than(&out, p) {
        out = diff(&out, p).0;
    }
    out
}

#[inline(always)]
pub fn add_mask(a: &T, b: &T, p: &T) -> T {
    let (mut out, carry) = sum(a, b);
    let (reduced, borrow) = diff(&out, p);
    let keep = u64::from(borrow & !carry).wrapping_neg();
    for i in 0..L {
        out[i] = (out[i] & keep) | (reduced[i] & !keep);
    }
    out
}

#[inline(always)]
pub fn add_if(a: &T, b: &T, p: &T) -> T {
    let (out, carry) = sum(a, b);
    let (reduced, borrow) = diff(&out, p);
    if borrow & !carry {
        out
    } else {
        reduced
    }
}

/// No spare-bit carry: valid when p has a spare top bit (the sum cannot carry out).
#[inline(always)]
pub fn add_spare(a: &T, b: &T, p: &T) -> T {
    let (out, _) = sum(a, b);
    let (reduced, borrow) = diff(&out, p);
    let mut r = [0u64; L];
    for i in 0..L {
        r[i] = if borrow { out[i] } else { reduced[i] };
    }
    r
}

#[inline(always)]
pub fn add_u128(a: &T, b: &T, p: &T) -> T {
    let mut out = [0u64; L];
    let mut carry = 0u128;
    for i in 0..L {
        let w = a[i] as u128 + b[i] as u128 + carry;
        out[i] = w as u64;
        carry = w >> 64;
    }
    let mut red = [0u64; L];
    let mut borrow = 0u128;
    for i in 0..L {
        let w = (out[i] as u128).wrapping_sub(p[i] as u128).wrapping_sub(borrow);
        red[i] = w as u64;
        borrow = (w >> 64) & 1;
    }
    let keep = ((borrow as u64) & !(carry as u64) & 1).wrapping_neg();
    for i in 0..L {
        out[i] = (out[i] & keep) | (red[i] & !keep);
    }
    out
}

#[inline(always)]
pub fn add_select(a: &T, b: &T, p: &T) -> T {
    let (out, carry) = sum(a, b);
    let (reduced, borrow) = diff(&out, p);
    let keep = borrow & !carry;
    let mut r = [0u64; L];
    for i in 0..L {
        r[i] = std::hint::select_unpredictable(keep, out[i], reduced[i]);
    }
    r
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn add_intrin(a: &T, b: &T, p: &T) -> T {
    use std::arch::x86_64::{_addcarry_u64, _subborrow_u64};
    let mut out = [0u64; L];
    let mut c = 0u8;
    for i in 0..L {
        c = unsafe { _addcarry_u64(c, a[i], b[i], &mut out[i]) };
    }
    let mut red = [0u64; L];
    let mut bw = 0u8;
    for i in 0..L {
        bw = unsafe { _subborrow_u64(bw, out[i], p[i], &mut red[i]) };
    }
    let keep = (bw != 0) & (c == 0);
    let mut r = [0u64; L];
    for i in 0..L {
        r[i] = std::hint::select_unpredictable(keep, out[i], red[i]);
    }
    r
}

/// The top-limb carry folded into the borrow chain as a fifth limb.
#[inline(always)]
pub fn add_fold(a: &T, b: &T, p: &T) -> T {
    let (out, carry) = sum(a, b);
    let (reduced, borrow) = diff(&out, p);
    let (_, under) = (carry as u64).borrowing_sub(0, borrow);
    let mut r = [0u64; L];
    for i in 0..L {
        r[i] = std::hint::select_unpredictable(under, out[i], reduced[i]);
    }
    r
}

/// Portable sum, intrinsic borrow chain, select.
#[inline(always)]
pub fn add_mixed(a: &T, b: &T, p: &T) -> T {
    use std::arch::x86_64::_subborrow_u64;
    let (out, carry) = sum(a, b);
    let mut red = [0u64; L];
    let mut bw = 0u8;
    for i in 0..L {
        bw = unsafe { _subborrow_u64(bw, out[i], p[i], &mut red[i]) };
    }
    let keep = (bw != 0) & !carry;
    let mut r = [0u64; L];
    for i in 0..L {
        r[i] = std::hint::select_unpredictable(keep, out[i], red[i]);
    }
    r
}

fn rng(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn main() {
    const N: usize = 4096;
    let mut s = 0x9e3779b97f4a7c15u64;
    let mut draw = || loop {
        let x = [rng(&mut s), rng(&mut s), rng(&mut s), rng(&mut s) >> 2];
        if less_than(&x, &P) {
            return x;
        }
    };
    let a: Vec<T> = (0..N).map(|_| draw()).collect();
    let b: Vec<T> = (0..N).map(|_| draw()).collect();
    let mut out = vec![[0u64; L]; N];
    for i in 0..N {
        assert_eq!(add_branch(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_mask(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_if(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_spare(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_u128(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_select(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_intrin(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
        assert_eq!(add_fold(&a[i], &b[i], &P), add_branch(&a[i], &b[i], &P));
    }
    macro_rules! shape {
        ($name:expr, $f:ident) => {{
            #[inline(never)]
            fn run(out: &mut [T], a: &[T], b: &[T]) {
                for ((o, x), y) in out.iter_mut().zip(a).zip(b) {
                    *o = $f(x, y, &P);
                }
            }
            if !std::env::args().nth(1).is_some_and(|only| only != $name) {
                let mut best = f64::MAX;
                for _ in 0..600 {
                    let t = Instant::now();
                    for _ in 0..20 {
                        run(&mut out, black_box(&a), black_box(&b));
                        black_box(&out);
                    }
                    best = best.min(t.elapsed().as_nanos() as f64 / (20 * N) as f64);
                }
                println!("{}\t{best:.3}", $name);
            }
        }};
    }
    shape!("mixed", add_mixed);
    macro_rules! dbl {
        ($name:expr, $f:ident) => {{
            #[inline(never)]
            fn run(out: &mut [T], a: &[T]) {
                for (o, x) in out.iter_mut().zip(a) {
                    *o = $f(x, x, &P);
                }
            }
            let mut best = f64::MAX;
            for _ in 0..600 {
                let t = Instant::now();
                for _ in 0..20 {
                    run(&mut out, black_box(&a));
                    black_box(&out);
                }
                best = best.min(t.elapsed().as_nanos() as f64 / (20 * N) as f64);
            }
            println!("double/{}\t{best:.3}", $name);
        }};
    }
    dbl!("branch", add_branch);
    dbl!("intrin", add_intrin);
    dbl!("mixed", add_mixed);
    dbl!("select", add_select);
    shape!("branch", add_branch);
    shape!("mask", add_mask);
    shape!("if", add_if);
    shape!("spare", add_spare);
    shape!("u128", add_u128);
    shape!("select", add_select);
    shape!("intrin", add_intrin);
    shape!("fold", add_fold);
}
