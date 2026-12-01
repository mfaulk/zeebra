//! Standalone copies of the loops the review audits, compiled by `codegen.sh` at several targets.
//! Nothing here is linked into the crate; the point is the generated code.
#![crate_type = "lib"]

/// The 31-bit lane's dense step as shipped: `sum.min(sum - bound)`, an unsigned minimum.
#[no_mangle]
pub fn dense_min(cells: &mut [u64], values: &[u32], negated: u32, bound: u64) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        let sum = *cell + u64::from(value) * u64::from(negated);
        *cell = sum.min(sum.wrapping_sub(bound));
    }
}

/// The signed alternative: subtract, then add `bound` back where the difference went negative.
/// Needs `bound < 2^63`, every cell below `bound`, and `bound >= (p - 1)^2`.
#[no_mangle]
pub fn dense_signed(cells: &mut [u64], values: &[u32], factor: u32, bound: u64) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        let d = cell.wrapping_sub(u64::from(value) * u64::from(factor));
        *cell = if (d as i64) < 0 {
            d.wrapping_add(bound)
        } else {
            d
        };
    }
}

/// Mersenne-31 only: fold each product below 2^32, so a `u64` cell absorbs 2^32 of them with no
/// correction at all.
#[no_mangle]
pub fn dense_m31_fold(cells: &mut [u64], values: &[u32], negated: u32) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        let t = u64::from(value) * u64::from(negated);
        *cell += (t & 0x7fff_ffff) + (t >> 31);
    }
}

/// The 128-bit delayed-reduction step over a 64-bit prime, dense form. `k = 2^128 mod p`.
#[no_mangle]
pub fn dense_wide(cells: &mut [u128], values: &[u64], negated: u64, k: u64) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        let (sum, carry) = cell.overflowing_add(u128::from(value) * u128::from(negated));
        *cell = sum.wrapping_add(u128::from(if carry { k } else { 0 }));
    }
}

/// The monomial product as shipped: a checked add, and so a branch, per variable.
#[no_mangle]
pub fn mono_checked(a: &[u32; 12], b: &[u32; 12]) -> [u32; 12] {
    let mut e = [0u32; 12];
    for i in 0..12 {
        e[i] = a[i].checked_add(b[i]).expect("monomial exponent overflow");
    }
    e
}

/// The same check, deferred: wrapping adds, one test of the accumulated carries.
#[no_mangle]
pub fn mono_deferred(a: &[u32; 12], b: &[u32; 12]) -> [u32; 12] {
    let mut e = [0u32; 12];
    let mut over = false;
    for i in 0..12 {
        let (s, o) = a[i].overflowing_add(b[i]);
        e[i] = s;
        over |= o;
    }
    assert!(!over, "monomial exponent overflow");
    e
}

/// Divisibility of exponent vectors as shipped in `checked_div`: an early exit per variable.
#[no_mangle]
pub fn divides_early(a: &[u32; 12], b: &[u32; 12]) -> bool {
    for i in 0..12 {
        if a[i] < b[i] {
            return false;
        }
    }
    true
}

/// Divisibility with no early exit, which the vectorizer can take.
#[no_mangle]
pub fn divides_flat(a: &[u32; 12], b: &[u32; 12]) -> bool {
    let mut ok = true;
    for i in 0..12 {
        ok &= a[i] >= b[i];
    }
    ok
}
