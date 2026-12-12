//! Montgomery arithmetic modulo an odd 6-limb prime: [`montgomery_256`](super::montgomery_256) at
//! `R = 2^384`.
//!
//! A sibling rather than a limb count on the 4-limb kernels (#1369), so no wide base field can
//! change the code the 4-limb scalar fields compile to. The bodies are the 4-limb ones with the
//! width changed; the references and the argument for each step are there. Two things are left
//! out: the batched inverse, whose batch count and bounds were derived for 226 to 255 bits, and
//! the Montgomery factor, which depends on the low limb alone and is shared.

/// 64-bit limbs in a 384-bit value.
pub const LIMBS: usize = 6;

/// `a < b`, comparing from the most significant limb down.
pub const fn less_than(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> bool {
    let mut i = LIMBS;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

/// The index of the highest nonzero limb of `modulus`.
///
/// A modulus narrower than 384 bits leaves high limbs zero, and anything deriving a bit width
/// from the limbs has to ask which limb is the top one rather than assume it is the last.
///
/// # Panics
/// Panics at compile time if `modulus` is zero, which is not an odd prime.
pub const fn highest_occupied_limb(modulus: &[u64; LIMBS]) -> usize {
    let mut i = LIMBS;
    while i > 0 {
        i -= 1;
        if modulus[i] != 0 {
            return i;
        }
    }
    panic!("the modulus must be nonzero")
}

/// `a -= p`, wrapping. Correct only where `a >= p`, which every caller establishes.
///
/// Spelled with `overflowing_sub` rather than `borrowing_sub` because this runs at compile time
/// too, and the carrying operations are not `const fn`.
const fn sub_assign_wrapping(a: &mut [u64; LIMBS], p: &[u64; LIMBS]) {
    let mut borrow = false;
    let mut i = 0;
    while i < LIMBS {
        let (difference, first) = a[i].overflowing_sub(p[i]);
        let (difference, second) = difference.overflowing_sub(borrow as u64);
        a[i] = difference;
        borrow = first || second;
        i += 1;
    }
}

/// `2^exponent mod p`, by doubling.
///
/// Doubling needs a shift and a conditional subtraction, both of which a `const fn` can do, so
/// `R mod p` and `R^2 mod p` are compile-time constants. Computing them by division would need
/// `multi_word_div`, which allocates and therefore cannot run in a constant.
pub const fn power_of_two_mod_p(exponent: u32, p: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut acc = [0u64; LIMBS];
    acc[0] = 1;

    let mut doubled = 0;
    while doubled < exponent {
        let mut carry = 0u64;
        let mut i = 0;
        while i < LIMBS {
            let next_carry = acc[i] >> 63;
            acc[i] = (acc[i] << 1) | carry;
            carry = next_carry;
            i += 1;
        }
        // A bit shifted off the top means the true value is `2^384 + acc`, which exceeds p. One
        // subtraction suffices because `acc < p` held before the doubling, so the true value is
        // below `2p`.
        if carry == 1 || !less_than(&acc, p) {
            sub_assign_wrapping(&mut acc, p);
        }
        doubled += 1;
    }
    acc
}

/// `a * b * R^{-1} mod p`, which is the product in Montgomery form when both inputs are.
///
/// `(aR)(bR) * R^{-1} = (ab)R`, so the representation is preserved.
///
/// Coarsely Integrated Operand Scanning: the reduction is interleaved with the product, so the
/// twelve-limb intermediate is never materialized. Each pass over `i` adds `a * b[i]` into the
/// accumulator and then cancels one low limb, leaving the accumulator one limb shorter than it
/// would otherwise grow.
#[inline(always)]
pub fn mul(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS], p_prime: u64) -> [u64; LIMBS] {
    // The accumulator is conceptually LIMBS + 2 words. The top two are kept separately so the
    // array stays the width of a field element and the compiler keeps it all in registers.
    let mut t = [0u64; LIMBS];
    let mut high = 0u64;

    for i in 0..LIMBS {
        let b_i = b[i];

        // t += a * b[i]
        let mut carry = 0u64;
        for j in 0..LIMBS {
            let wide = (a[j] as u128) * (b_i as u128) + (t[j] as u128) + (carry as u128);
            t[j] = wide as u64;
            carry = (wide >> 64) as u64;
        }
        let (sum, carried) = high.overflowing_add(carry);
        high = sum;
        let overflow = carried as u64;

        // m is chosen so that the low limb of t + m*p is zero, making the division by 2^64 a
        // shift — which is the `t[j - 1]` indexing below rather than an explicit shift.
        let m = t[0].wrapping_mul(p_prime);
        let wide = (m as u128) * (p[0] as u128) + (t[0] as u128);
        debug_assert_eq!(wide as u64, 0, "m must cancel the low limb");
        let mut carry = (wide >> 64) as u64;

        for j in 1..LIMBS {
            let wide = (m as u128) * (p[j] as u128) + (t[j] as u128) + (carry as u128);
            t[j - 1] = wide as u64;
            carry = (wide >> 64) as u64;
        }
        let (sum, carried) = high.overflowing_add(carry);
        t[LIMBS - 1] = sum;
        high = overflow + carried as u64;
    }

    // CIOS leaves a result below 2p, so one conditional subtraction finishes it.
    if high > 0 || !less_than(&t, p) {
        sub_assign_wrapping(&mut t, p);
    }
    t
}

/// `a * a * R^{-1} mod p`: [`mul`]`(a, a)` with each cross product computed once.
///
/// `a[i]*a[j]` and `a[j]*a[i]` are the same limb product, so the twelve-limb square is the 15
/// cross products doubled plus the six diagonal squares — 21 products where `mul` takes 36.
/// That saving needs the product materialized before it is reduced, so this is the separated form
/// rather than CIOS: the reduction is a second pass of 36 products over the twelve limbs.
#[inline(always)]
pub fn square(a: &[u64; LIMBS], p: &[u64; LIMBS], p_prime: u64) -> [u64; LIMBS] {
    let mut r = [0u64; 2 * LIMBS];

    // The cross products `a[i]*a[j]` for i < j.
    for i in 0..LIMBS - 1 {
        let mut carry = 0u64;
        for j in i + 1..LIMBS {
            let wide = (a[i] as u128) * (a[j] as u128) + (r[i + j] as u128) + (carry as u128);
            r[i + j] = wide as u64;
            carry = (wide >> 64) as u64;
        }
        r[i + LIMBS] = carry;
    }

    // Doubled. The cross sum is below a^2 / 2 < 2^767, so the shift loses no bit off the top.
    r[2 * LIMBS - 1] = r[2 * LIMBS - 2] >> 63;
    for k in (2..2 * LIMBS - 1).rev() {
        r[k] = (r[k] << 1) | (r[k - 1] >> 63);
    }
    r[1] <<= 1;

    // Plus the diagonal squares. The total is a^2 < 2^768, so no carry leaves the top limb.
    let mut carry = 0u64;
    for i in 0..LIMBS {
        let wide = (a[i] as u128) * (a[i] as u128) + (r[2 * i] as u128) + (carry as u128);
        r[2 * i] = wide as u64;
        let wide = (r[2 * i + 1] as u128) + (wide >> 64);
        r[2 * i + 1] = wide as u64;
        carry = (wide >> 64) as u64;
    }

    // Montgomery reduction, one low limb cancelled per pass as in `mul`. A carry out of the upper
    // half's limb `i + LIMBS` belongs to limb `i + LIMBS + 1`, which the next pass adds to, so it
    // is held in `high` across passes; after the last it is the result's bit 384.
    let mut high = 0u64;
    for i in 0..LIMBS {
        let m = r[i].wrapping_mul(p_prime);
        let wide = (m as u128) * (p[0] as u128) + (r[i] as u128);
        debug_assert_eq!(wide as u64, 0, "m must cancel the low limb");
        let mut carry = (wide >> 64) as u64;
        for j in 1..LIMBS {
            let wide = (m as u128) * (p[j] as u128) + (r[i + j] as u128) + (carry as u128);
            r[i + j] = wide as u64;
            carry = (wide >> 64) as u64;
        }
        let wide = (r[i + LIMBS] as u128) + (carry as u128) + (high as u128);
        r[i + LIMBS] = wide as u64;
        high = (wide >> 64) as u64;
    }

    // (a^2 + M*p) / R < (p^2 + R*p) / R < 2p, so one conditional subtraction finishes it, as in
    // `mul`.
    let mut t = [0u64; LIMBS];
    t.copy_from_slice(&r[LIMBS..]);
    if high > 0 || !less_than(&t, p) {
        sub_assign_wrapping(&mut t, p);
    }
    t
}

/// `a + b mod p`, both operands reduced.
#[inline(always)]
pub fn add(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
    #[cfg(target_arch = "x86_64")]
    {
        add_x86_64(a, b, p)
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        add_portable(a, b, p)
    }
}

/// [`add`] wherever the compiler turns the final test into a select by itself, which it does on
/// aarch64.
#[inline(always)]
fn add_portable(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    let mut carry = false;
    for i in 0..LIMBS {
        let (sum, carried) = a[i].carrying_add(b[i], carry);
        out[i] = sum;
        carry = carried;
    }
    // Reduced operands sum to below 2p, so one conditional subtraction suffices. A carry out of
    // the top limb means the true sum is `2^384 + out`, which is above p.
    if carry || !less_than(&out, p) {
        sub_assign_wrapping(&mut out, p);
    }
    out
}

/// [`add`] on x86-64 (#1893). There the portable form compiled to a compare, a branch and a
/// borrow chain built from `setb`, 3.6 times `ark-ff`'s time on random operands. This one always
/// subtracts p, through the carry intrinsics so the chains are `adc` and `sbb`, and selects
/// without a branch. The sum is below p exactly when it did not carry out of the top limb and
/// `sum - p` borrows.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn add_x86_64(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
    use core::arch::x86_64::{_addcarry_u64, _subborrow_u64};
    let mut sum = [0u64; LIMBS];
    let mut carry = 0u8;
    let mut reduced = [0u64; LIMBS];
    let mut borrow = 0u8;
    // SAFETY: both intrinsics are in the x86-64 baseline and have no precondition. They are
    // `unsafe fn` at the crate's minimum Rust version and safe in later ones, hence the `allow`.
    #[allow(unused_unsafe)]
    unsafe {
        for i in 0..LIMBS {
            carry = _addcarry_u64(carry, a[i], b[i], &mut sum[i]);
        }
        for i in 0..LIMBS {
            borrow = _subborrow_u64(borrow, sum[i], p[i], &mut reduced[i]);
        }
    }
    let below = carry == 0 && borrow != 0;
    let mut out = [0u64; LIMBS];
    for i in 0..LIMBS {
        out[i] = core::hint::select_unpredictable(below, sum[i], reduced[i]);
    }
    out
}

/// `2a mod p`, `a` reduced.
///
/// The portable sum on every target (#1893). With both operands the same, the compiler turns its
/// carry chain into shifts, and on x86-64 that reads faster than [`add_x86_64`]'s `adc` chain and
/// than a hand-written shift followed by the branch-free select.
#[inline(always)]
pub fn double(a: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
    add_portable(a, a, p)
}

/// `a - b mod p`, both operands reduced.
#[inline(always)]
pub fn sub(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut out = [0u64; LIMBS];
    let mut borrow = false;
    for i in 0..LIMBS {
        let (difference, borrowed) = a[i].borrowing_sub(b[i], borrow);
        out[i] = difference;
        borrow = borrowed;
    }
    // On borrow the difference is negative, and adding p brings it back into range.
    if borrow {
        let mut carry = false;
        for i in 0..LIMBS {
            let (sum, carried) = out[i].carrying_add(p[i], carry);
            out[i] = sum;
            carry = carried;
        }
    }
    out
}

/// `x / 2 mod p`, for odd p.
///
/// An even `x` halves by a shift. An odd one does not, but `x + p` is even, and `(x + p) / 2` is
/// the same residue — so the bit carried out of `x + p` is shifted back in from the top.
#[inline(always)]
fn halve(x: &mut [u64; LIMBS], p: &[u64; LIMBS]) {
    let mut carry = false;
    if x[0] & 1 == 1 {
        for i in 0..LIMBS {
            let (sum, carried) = x[i].carrying_add(p[i], carry);
            x[i] = sum;
            carry = carried;
        }
    }

    let mut i = LIMBS;
    let mut high_bit = carry as u64;
    while i > 0 {
        i -= 1;
        let next_high_bit = x[i] & 1;
        x[i] = (x[i] >> 1) | (high_bit << 63);
        high_bit = next_high_bit;
    }
}

/// Whether `limbs` is one.
#[inline(always)]
fn is_one(limbs: &[u64; LIMBS]) -> bool {
    *limbs == [1, 0, 0, 0, 0, 0]
}

/// `a -= b`, wrapping. Correct only where `a >= b`.
#[inline(always)]
fn sub_assign(a: &mut [u64; LIMBS], b: &[u64; LIMBS]) {
    let mut borrow = false;
    for i in 0..LIMBS {
        let (difference, borrowed) = a[i].borrowing_sub(b[i], borrow);
        a[i] = difference;
        borrow = borrowed;
    }
}

/// The multiplicative inverse of a nonzero `a`, both argument and result in Montgomery form.
///
/// The binary extended Euclidean algorithm, which needs no division — unlike exponentiation by
/// `p - 2`, whose exponent does not fit in a `u128` and which would cost hundreds of
/// multiplications besides.
///
/// Seeding `b` with `R^2 mod p` rather than with one is what makes the result come out already in
/// Montgomery form: the invariant carried through the loop is `a * b = u * R^2` and
/// `a * c = -v * R^2` modulo p, so when `u` reaches one, `b` holds `a^{-1} * R`.
///
/// # Panics
/// Panics if `a` is zero.
pub fn inverse(a: &[u64; LIMBS], p: &[u64; LIMBS], r_squared: &[u64; LIMBS]) -> [u64; LIMBS] {
    assert_ne!(
        *a, [0u64; LIMBS],
        "The zero element does not have a multiplicative inverse."
    );

    let mut u = *a;
    let mut v = *p;
    let mut b = *r_squared;
    let mut c = [0u64; LIMBS];

    while !is_one(&u) && !is_one(&v) {
        while u[0] & 1 == 0 {
            let mut shifted = u;
            let mut i = LIMBS;
            let mut high_bit = 0u64;
            while i > 0 {
                i -= 1;
                let next_high_bit = shifted[i] & 1;
                shifted[i] = (shifted[i] >> 1) | (high_bit << 63);
                high_bit = next_high_bit;
            }
            u = shifted;
            halve(&mut b, p);
        }

        while v[0] & 1 == 0 {
            let mut shifted = v;
            let mut i = LIMBS;
            let mut high_bit = 0u64;
            while i > 0 {
                i -= 1;
                let next_high_bit = shifted[i] & 1;
                shifted[i] = (shifted[i] >> 1) | (high_bit << 63);
                high_bit = next_high_bit;
            }
            v = shifted;
            halve(&mut c, p);
        }

        if less_than(&v, &u) {
            sub_assign(&mut u, &v);
            b = sub(&b, &c, p);
        } else {
            sub_assign(&mut v, &u);
            c = sub(&c, &b, p);
        }
    }

    if is_one(&u) {
        b
    } else {
        c
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// BLS12-381's base field modulus, 381 bits.
    const P: [u64; LIMBS] = [
        0xb9feffffffffaaab,
        0x1eabfffeb153ffff,
        0x6730d2a0f6b0f624,
        0x64774b84f38512bf,
        0x4b1ba7b6434bacd7,
        0x1a0111ea397fe69a,
    ];

    /// 2^384 - 317, a prime with no spare top bit: a sum of two residues can carry out.
    const FULL_WIDTH: [u64; LIMBS] = [
        u64::MAX - 316,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        u64::MAX,
        u64::MAX,
    ];

    /// `a + b mod p` by the schoolbook route: the sum with its carry-out, then one subtraction of
    /// `p` when the sum is at or above it.
    fn add_reference(a: &[u64; LIMBS], b: &[u64; LIMBS], p: &[u64; LIMBS]) -> [u64; LIMBS] {
        let mut sum = [0u64; LIMBS];
        let mut carry = 0u128;
        for i in 0..LIMBS {
            let wide = a[i] as u128 + b[i] as u128 + carry;
            sum[i] = wide as u64;
            carry = wide >> 64;
        }
        if carry == 1 || !less_than(&sum, p) {
            let mut borrow = 0i128;
            for i in 0..LIMBS {
                let wide = sum[i] as i128 - p[i] as i128 - borrow;
                sum[i] = wide as u64;
                borrow = i128::from(wide < 0);
            }
        }
        sum
    }

    /// #1893: `add`, and the portable form beside it, agree with the schoolbook sum on the operands at each edge of its final
    /// reduction (a sum below p, equal to p, above p, and one that carries out of the top limb)
    /// and on random reduced operands, over a modulus with spare top bits and one without.
    #[test]
    fn test_add_agrees_with_the_schoolbook_sum_at_the_reduction_edges() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(1893);
        for p in [P, FULL_WIDTH] {
            let mut top = p;
            top[0] -= 1;
            let mut half = p;
            halve_plain(&mut half);
            let mut over = half;
            over[0] += 1;
            let mut one = [0u64; LIMBS];
            one[0] = 1;
            let mut operands = vec![[0u64; LIMBS], one, top, half, over];
            while operands.len() < 200 {
                let mut x = [0u64; LIMBS];
                rng.fill(&mut x[..]);
                if less_than(&x, &p) {
                    operands.push(x);
                }
            }
            for a in &operands {
                for b in &operands {
                    let sum = add(a, b, &p);
                    assert_eq!(sum, add_reference(a, b, &p), "{a:?} + {b:?} mod {p:?}");
                    assert_eq!(sum, add_portable(a, b, &p));
                    assert!(less_than(&sum, &p));
                }
            }
        }
    }

    /// `x >> 1` across the limbs.
    fn halve_plain(x: &mut [u64; LIMBS]) {
        for i in 0..LIMBS {
            let next = if i + 1 < LIMBS { x[i + 1] & 1 } else { 0 };
            x[i] = (x[i] >> 1) | (next << 63);
        }
    }

    /// #1893: `double` is `add(a, a)` on the edge operands of the final reduction and on random
    /// reduced operands, over a modulus with spare top bits and one without.
    #[test]
    fn test_double_agrees_with_the_schoolbook_sum_of_an_operand_with_itself() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(18930);
        for p in [P, FULL_WIDTH] {
            let mut top = p;
            top[0] -= 1;
            let mut half = p;
            halve_plain(&mut half);
            let mut over = half;
            over[0] += 1;
            let mut one = [0u64; LIMBS];
            one[0] = 1;
            let mut operands = vec![[0u64; LIMBS], one, top, half, over];
            while operands.len() < 2000 {
                let mut x = [0u64; LIMBS];
                rng.fill(&mut x[..]);
                if less_than(&x, &p) {
                    operands.push(x);
                }
            }
            for a in &operands {
                assert_eq!(
                    double(a, &p),
                    add_reference(a, a, &p),
                    "2 * {a:?} mod {p:?}"
                );
            }
        }
    }
}
