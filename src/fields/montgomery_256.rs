//! Montgomery arithmetic modulo an odd 4-limb prime.
//!
//! An element `a` is held as `a * R mod p` with `R = 2^256`, so multiplication needs no division.
//! This is `prime_field_64`'s [`montgomery`](super::prime_field_64) module at four limbs rather
//! than one, with the same invariant and the same reason for existing.
//!
//! The crate's general wide-integer operations are not usable here: `multi_word_mul` and
//! `multi_word_div` allocate, and long division is what made the removed `PrimeFieldElement128`
//! multiply in 135 ns against this module's 21. Nothing below allocates, and the constants are
//! `const fn`s so they are computed at compile time.
//!
//! # References
//! * Koç, Acar and Kaliski, *Analyzing and Comparing Montgomery Multiplication Algorithms*, IEEE
//!   Micro 16(3), 1996, for CIOS.
//! * Guajardo, Kumar, Paar and Pelzl, *Efficient Software-Implementation of Finite Fields with
//!   Applications to Cryptography*, Algorithm 16, for the binary inversion.

/// 64-bit limbs in a 256-bit value.
pub const LIMBS: usize = 4;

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
/// A modulus narrower than 256 bits leaves high limbs zero, and anything deriving a bit width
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
        // A bit shifted off the top means the true value is `2^256 + acc`, which exceeds p. One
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
/// eight-limb intermediate is never materialized. Each pass over `i` adds `a * b[i]` into the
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

    // CIOS leaves a result below 2p, so one conditional subtraction finishes it. A branch rather
    // than a mask: masking both candidates was measured and was slower, because the branch
    // predicts well enough and the mask lengthens the dependency chain.
    if high > 0 || !less_than(&t, p) {
        sub_assign_wrapping(&mut t, p);
    }
    t
}

/// [`mul`] for a constant (#1894): the same CIOS product written with `while`, which a
/// `const fn` can run. Not for a hot path; `mul` is the one the compiler keeps in registers.
pub const fn mul_const(
    a: &[u64; LIMBS],
    b: &[u64; LIMBS],
    p: &[u64; LIMBS],
    p_prime: u64,
) -> [u64; LIMBS] {
    let mut t = [0u64; LIMBS];
    let mut high = 0u64;
    let mut i = 0;
    while i < LIMBS {
        let mut carry = 0u64;
        let mut j = 0;
        while j < LIMBS {
            let wide = (a[j] as u128) * (b[i] as u128) + (t[j] as u128) + (carry as u128);
            t[j] = wide as u64;
            carry = (wide >> 64) as u64;
            j += 1;
        }
        let (sum, carried) = high.overflowing_add(carry);
        high = sum;
        let overflow = carried as u64;

        let m = t[0].wrapping_mul(p_prime);
        let wide = (m as u128) * (p[0] as u128) + (t[0] as u128);
        let mut carry = (wide >> 64) as u64;
        let mut j = 1;
        while j < LIMBS {
            let wide = (m as u128) * (p[j] as u128) + (t[j] as u128) + (carry as u128);
            t[j - 1] = wide as u64;
            carry = (wide >> 64) as u64;
            j += 1;
        }
        let (sum, carried) = high.overflowing_add(carry);
        t[LIMBS - 1] = sum;
        high = overflow + carried as u64;
        i += 1;
    }
    if high > 0 || !less_than(&t, p) {
        sub_assign_wrapping(&mut t, p);
    }
    t
}

/// The candidates [`two_sylow_generator`] tries: 2, 3, ... up to this many. Half the residues of
/// a prime are non-squares and the least one is small; a modulus with none this low gets `None`
/// and its square root finds a non-residue at run time.
const SYLOW_CANDIDATES: u64 = 64;

/// A generator of the 2-Sylow subgroup of the units mod an odd prime p, in Montgomery form
/// (#1894): `z^m` for the least non-residue z from 2, where `p - 1 = 2^s * m` with m odd. A
/// compile-time constant for a field's square root, which otherwise spends two exponentiations
/// finding one on every call.
pub const fn two_sylow_generator(p: &[u64; LIMBS], p_prime: u64) -> Option<[u64; LIMBS]> {
    let one = power_of_two_mod_p(LIMBS as u32 * 64, p);
    // s, the trailing zero bits of p - 1. p is odd, so p - 1 only clears bit 0.
    let mut group = *p;
    group[0] -= 1;
    let mut s = 0usize;
    while s < LIMBS * 64 && (group[s / 64] >> (s % 64)) & 1 == 0 {
        s += 1;
    }
    if s == LIMBS * 64 {
        return None;
    }
    let mut z = one;
    let mut candidate = 2;
    while candidate < 2 + SYLOW_CANDIDATES {
        // z = candidate, in Montgomery form: one more `one` each round.
        let mut carry = 0u64;
        let mut i = 0;
        while i < LIMBS {
            let wide = (z[i] as u128) + (one[i] as u128) + (carry as u128);
            z[i] = wide as u64;
            carry = (wide >> 64) as u64;
            i += 1;
        }
        if carry == 1 || !less_than(&z, p) {
            sub_assign_wrapping(&mut z, p);
        }
        // w = z^m, reading m = (p - 1) >> s from its top bit down.
        let mut w = one;
        let mut bit = LIMBS * 64;
        while bit > s {
            bit -= 1;
            w = mul_const(&w, &w, p, p_prime);
            if (group[bit / 64] >> (bit % 64)) & 1 == 1 {
                w = mul_const(&w, &z, p, p_prime);
            }
        }
        // w generates the subgroup exactly when `w^(2^(s-1))` is not 1, i.e. z is a non-residue.
        let mut top = w;
        let mut squared = 1;
        while squared < s {
            top = mul_const(&top, &top, p, p_prime);
            squared += 1;
        }
        let mut is_one = true;
        let mut i = 0;
        while i < LIMBS {
            is_one = is_one && top[i] == one[i];
            i += 1;
        }
        if !is_one {
            return Some(w);
        }
        candidate += 1;
    }
    None
}

/// `a * a * R^{-1} mod p`: [`mul`]`(a, a)` with each cross product computed once.
///
/// `a[i]*a[j]` and `a[j]*a[i]` are the same limb product, so the eight-limb square is the six
/// cross products doubled plus the four diagonal squares — ten products where `mul` takes sixteen.
/// That saving needs the product materialized before it is reduced, so this is the separated form
/// rather than CIOS: the reduction is a second pass of sixteen products over the eight limbs.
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

    // Doubled. The cross sum is below a^2 / 2 < 2^511, so the shift loses no bit off the top.
    r[2 * LIMBS - 1] = r[2 * LIMBS - 2] >> 63;
    for k in (2..2 * LIMBS - 1).rev() {
        r[k] = (r[k] << 1) | (r[k - 1] >> 63);
    }
    r[1] <<= 1;

    // Plus the diagonal squares. The total is a^2 < 2^512, so no carry leaves the top limb.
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
    // is held in `high` across passes; after the last it is the result's bit 256.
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
    // the top limb means the true sum is `2^256 + out`, which is above p.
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
    limbs[0] == 1 && limbs[1] == 0 && limbs[2] == 0 && limbs[3] == 0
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

/// Inner steps of [`batched_inverse`] per batch: `k - 1` in Pornin's notation, with `k = 32`.
///
/// Thirty-two is what makes the approximations fit a `u64`: each is the `k - 1` low bits and the
/// `k + 1` high bits of its operand, `2k` bits in all.
const BATCH_STEPS: u32 = 31;

/// Batches [`batched_inverse`] runs at most.
///
/// Each batch of 31 steps shortens `len(a) + len(b)` by at least 31 bits, and `2 len(p) - 1`
/// bits are enough (Pornin, §3 and Appendix A), so a 255-bit modulus needs
/// `ceil(509 / 31) = 17`.
pub const BATCHES: usize = 17;

/// Whether [`batched_inverse`] serves `p`: moduli of 226 to 255 bits.
///
/// The upper bound keeps `a f + b g` and the reduced `u` inside four limbs. The lower bound is
/// what lets one 64-bit Montgomery reduction step bring `u` back into `[0, p)` with a single
/// correction: the reduced value lies in `(-2^224, 2^224 + p)`.
pub const fn batched_inverse_applies(p: &[u64; LIMBS]) -> bool {
    let top = highest_occupied_limb(p);
    let bits = 64 * top as u32 + 64 - p[top].leading_zeros();
    226 <= bits && bits <= 255
}

/// The correction factors for [`batched_inverse`]: entry `t` is `2^(33t + 768) mod p`.
///
/// A batch divides `a` and `b` by `2^31` and `u` and `v` by `2^64`, which moves the invariant
/// `b = y v` by a factor of `2^33`; after `t` batches `y^{-1} = v 2^{33t}`. For a Montgomery input
/// `y = xR`, the wanted `x^{-1} R` is `y^{-1} R^2`, which is the Montgomery product of `v` and
/// `2^{33t} R^3`.
pub const fn batched_inverse_corrections(p: &[u64; LIMBS]) -> [[u64; LIMBS]; BATCHES + 1] {
    let mut table = [[0u64; LIMBS]; BATCHES + 1];
    let mut t = 0;
    while t <= BATCHES {
        table[t] = power_of_two_mod_p(33 * t as u32 + 768, p);
        t += 1;
    }
    table
}

/// The bit length of `x`, zero for zero.
#[inline(always)]
fn bit_length(x: &[u64; LIMBS]) -> u32 {
    let mut i = LIMBS;
    while i > 0 {
        i -= 1;
        if x[i] != 0 {
            return 64 * i as u32 + 64 - x[i].leading_zeros();
        }
    }
    0
}

/// The low 64 bits of `x >> shift`.
#[inline(always)]
fn bits_from(x: &[u64; LIMBS], shift: u32) -> u64 {
    let limb = (shift / 64) as usize;
    let offset = shift % 64;
    let low = x[limb] >> offset;
    if offset == 0 || limb + 1 == LIMBS {
        low
    } else {
        low | (x[limb + 1] << (64 - offset))
    }
}

/// `x f + y g` as five limbs of two's complement, the top one signed.
///
/// `|x f + y g| < 2^256 * 2^32`, so the top limb holds the sign and at most 32 bits.
#[inline(always)]
fn linear_combination(x: &[u64; LIMBS], f: i64, y: &[u64; LIMBS], g: i64) -> ([u64; LIMBS], i64) {
    let mut out = [0u64; LIMBS];
    let mut carry: i128 = 0;
    for i in 0..LIMBS {
        let sum = carry + x[i] as i128 * f as i128 + y[i] as i128 * g as i128;
        out[i] = sum as u64;
        carry = sum >> 64;
    }
    (out, carry as i64)
}

/// `(x f + y g) / 2^31`, which the caller guarantees is exact, as a magnitude and a sign.
#[inline(always)]
fn update_operand(x: &[u64; LIMBS], f: i64, y: &[u64; LIMBS], g: i64) -> ([u64; LIMBS], bool) {
    let (low, top) = linear_combination(x, f, y, g);
    let mut shifted = [0u64; LIMBS];
    for i in 0..LIMBS - 1 {
        shifted[i] = (low[i] >> BATCH_STEPS) | (low[i + 1] << (64 - BATCH_STEPS));
    }
    shifted[LIMBS - 1] = (low[LIMBS - 1] >> BATCH_STEPS) | ((top as u64) << (64 - BATCH_STEPS));

    let negative = top < 0;
    if negative {
        // The quotient's magnitude is below 2^256, so negating its low four limbs gives it.
        let mut borrow = false;
        for limb in shifted.iter_mut() {
            let (difference, borrowed) = 0u64.borrowing_sub(*limb, borrow);
            *limb = difference;
            borrow = borrowed;
        }
    }
    (shifted, negative)
}

/// `(x f + y g) / 2^64 mod p` for `x, y` in `[0, p)`, reduced into `[0, p)`.
///
/// One step of Montgomery reduction: adding `q p` clears the low limb without changing the residue
/// modulo p. Correct only for the moduli [`batched_inverse_applies`] admits.
#[inline(always)]
fn update_coefficient(
    x: &[u64; LIMBS],
    f: i64,
    y: &[u64; LIMBS],
    g: i64,
    p: &[u64; LIMBS],
    p_prime: u64,
) -> [u64; LIMBS] {
    let (low, top) = linear_combination(x, f, y, g);
    let q = low[0].wrapping_mul(p_prime);

    let mut sum = [0u64; LIMBS];
    let mut carry = 0u64;
    for i in 0..LIMBS {
        let product = q as u128 * p[i] as u128;
        let (product_low, product_high) = (product as u64, (product >> 64) as u64);
        let (partial, first) = low[i].overflowing_add(product_low);
        let (partial, second) = partial.overflowing_add(carry);
        sum[i] = partial;
        carry = product_high + first as u64 + second as u64;
    }
    // `sum[0]` is zero by the choice of q; the quotient is `sum[1..]` with `top + carry` on top.
    let high = top as i128 + carry as i128;
    let mut reduced = [sum[1], sum[2], sum[3], high as u64];

    if high < 0 {
        // Above -2^224, so one addition of p lands in [0, p).
        let mut carry = false;
        for i in 0..LIMBS {
            let (total, carried) = reduced[i].carrying_add(p[i], carry);
            reduced[i] = total;
            carry = carried;
        }
    } else if !less_than(&reduced, p) {
        // Below 2^224 + p < 2p.
        sub_assign(&mut reduced, p);
    }
    reduced
}

/// The multiplicative inverse of a nonzero `a`, both in Montgomery form, by Pornin's optimized
/// binary GCD.
///
/// The classic binary algorithm ([`inverse`]) moves one bit per step across all four limbs. This
/// one runs 31 steps at a time on 64-bit approximations of the operands — their low 31 bits and
/// their high 33 — and applies the accumulated transition matrix to the full values once per
/// batch. The low bits are exact, so the division by `2^31` that follows is exact; the high bits
/// only steer the comparisons, and a wrong steer costs progress but never correctness. Pornin
/// proves each batch still shortens `len(a) + len(b)` by at least 31 bits.
///
/// Variable-time: it stops at the first batch that leaves `a` zero and looks up the matching
/// correction. Nothing this crate inverts is secret.
///
/// Serves only the moduli [`batched_inverse_applies`] admits; `corrections` is
/// [`batched_inverse_corrections`] of the same modulus.
///
/// # Panics
/// Panics if `a` is zero.
///
/// # References
/// * Pornin, *Optimized Binary GCD for Modular Inversion*, IACR ePrint 2020/972, Algorithm 2.
pub fn batched_inverse(
    a: &[u64; LIMBS],
    p: &[u64; LIMBS],
    p_prime: u64,
    corrections: &[[u64; LIMBS]; BATCHES + 1],
) -> [u64; LIMBS] {
    assert_ne!(
        *a, [0u64; LIMBS],
        "The zero element does not have a multiplicative inverse."
    );
    debug_assert!(batched_inverse_applies(p));

    const LOW_MASK: u64 = (1 << BATCH_STEPS) - 1;

    let mut x = *a;
    let mut y = *p;
    let mut u = [1u64, 0, 0, 0];
    let mut v = [0u64; LIMBS];

    for batch in 1..=BATCHES {
        let n = bit_length(&x).max(bit_length(&y)).max(64);
        let (mut x_bar, mut y_bar) = if n == 64 {
            (x[0], y[0])
        } else {
            let shift = n - (BATCH_STEPS + 2);
            (
                (x[0] & LOW_MASK) | (bits_from(&x, shift) << BATCH_STEPS),
                (y[0] & LOW_MASK) | (bits_from(&y, shift) << BATCH_STEPS),
            )
        };

        let (mut f0, mut g0, mut f1, mut g1) = (1i64, 0i64, 0i64, 1i64);
        for _ in 0..BATCH_STEPS {
            if x_bar & 1 == 1 {
                if x_bar < y_bar {
                    std::mem::swap(&mut x_bar, &mut y_bar);
                    std::mem::swap(&mut f0, &mut f1);
                    std::mem::swap(&mut g0, &mut g1);
                }
                x_bar -= y_bar;
                f0 -= f1;
                g0 -= g1;
            }
            x_bar >>= 1;
            f1 <<= 1;
            g1 <<= 1;
        }

        let (next_x, x_negative) = update_operand(&x, f0, &y, g0);
        let (next_y, y_negative) = update_operand(&x, f1, &y, g1);
        if x_negative {
            f0 = -f0;
            g0 = -g0;
        }
        if y_negative {
            f1 = -f1;
            g1 = -g1;
        }
        let next_u = update_coefficient(&u, f0, &v, g0, p, p_prime);
        let next_v = update_coefficient(&u, f1, &v, g1, p, p_prime);
        (x, y, u, v) = (next_x, next_y, next_u, next_v);

        if x == [0u64; LIMBS] {
            debug_assert!(is_one(&y), "a nonzero residue modulo a prime is a unit");
            return mul(&v, &corrections[batch], p, p_prime);
        }
    }
    unreachable!("{BATCHES} batches shorten any pair of operands below 2^255 to zero")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::residue::montgomery_factor;

    /// BN254's scalar field modulus, for exercising the primitives directly.
    const P: [u64; LIMBS] = [
        0x43e1f593f0000001,
        0x2833e84879b97091,
        0xb85045b68181585d,
        0x30644e72e131a029,
    ];

    /// `n_prime` is the negated inverse of the low limb modulo 2^64.
    #[test]
    fn test_n_prime_negates_the_inverse_of_the_low_limb() {
        let np = montgomery_factor(P[0], 6);
        assert_eq!(P[0].wrapping_mul(np), 1u64.wrapping_neg());
    }

    /// `2^0 mod p` is one, and the doubling loop leaves a reduced residue.
    #[test]
    fn test_power_of_two_mod_p_at_zero_is_one() {
        assert_eq!(power_of_two_mod_p(0, &P), [1, 0, 0, 0]);
    }

    /// `R mod p` and `R^2 mod p` are reduced, and `R^2` is `R` squared.
    #[test]
    fn test_r_and_r_squared_are_consistent() {
        let r = power_of_two_mod_p(256, &P);
        let r2 = power_of_two_mod_p(512, &P);
        assert!(less_than(&r, &P));
        assert!(less_than(&r2, &P));

        // In Montgomery form `mul(x, y)` is `x*y/R`, so `mul(r, r)` is `R^2/R = R`, and
        // `mul(r2, 1)` is `R^2/R = R` as well.
        let np = montgomery_factor(P[0], 6);
        assert_eq!(mul(&r, &r, &P, np), r);
        assert_eq!(mul(&r2, &[1, 0, 0, 0], &P, np), r);
    }

    /// Halving undoes doubling for both even and odd representatives.
    #[test]
    fn test_halve_inverts_addition_to_self() {
        // 3 and 4 cover the odd and even cases; p - 1 covers the top of the range.
        let mut p_minus_one = P;
        p_minus_one[0] -= 1;
        for x in [[3u64, 0, 0, 0], [4, 0, 0, 0], p_minus_one] {
            let doubled = add(&x, &x, &P);
            let mut halved = doubled;
            halve(&mut halved, &P);
            assert_eq!(halved, x, "halving {x:?} doubled");
        }
    }

    /// BLS12-381's scalar field modulus, 255 bits: the widest modulus the batched inverse serves.
    const P_BLS: [u64; LIMBS] = [
        0xffffffff00000001,
        0x53bda402fffe5bfe,
        0x3339d80809a1d805,
        0x73eda753299d7d48,
    ];

    /// The batched inverse serves 226- to 255-bit moduli and nothing outside that range.
    #[test]
    fn test_batched_inverse_applies_only_to_its_width_range() {
        assert!(batched_inverse_applies(&P));
        assert!(batched_inverse_applies(&P_BLS));
        // 3*2^66 + 1, 68 bits.
        assert!(!batched_inverse_applies(&[1, 12, 0, 0]));
        // 2^226 - 5 is too narrow by one bit; 2^256 - 189 is too wide by one bit.
        assert!(!batched_inverse_applies(&[
            u64::MAX - 4,
            u64::MAX,
            u64::MAX,
            (1 << 33) - 1
        ]));
        assert!(batched_inverse_applies(&[1, 0, 0, 1 << 33]));
        assert!(!batched_inverse_applies(&[
            u64::MAX - 188,
            u64::MAX,
            u64::MAX,
            u64::MAX
        ]));
    }

    /// Inputs that stress the batched inverse: the edges of the range, powers of two (all the
    /// length in one value, the paper's worst case), and long runs of ones.
    fn hard_inputs(p: &[u64; LIMBS]) -> Vec<[u64; LIMBS]> {
        let mut inputs = vec![[1, 0, 0, 0], [2, 0, 0, 0], [3, 0, 0, 0]];
        let mut p_minus = *p;
        for _ in 0..3 {
            p_minus[0] -= 1;
            inputs.push(p_minus);
        }
        let bits =
            64 * highest_occupied_limb(p) as u32 + 64 - p[highest_occupied_limb(p)].leading_zeros();
        for k in 0..bits - 1 {
            let mut power = [0u64; LIMBS];
            power[(k / 64) as usize] = 1 << (k % 64);
            inputs.push(power);
            // 2^(k+1) - 1: a run of k + 1 ones.
            let mut ones = [0u64; LIMBS];
            for bit in 0..=k {
                ones[(bit / 64) as usize] |= 1 << (bit % 64);
            }
            inputs.push(ones);
        }
        inputs
    }

    /// The batched inverse agrees with the binary inverse it replaces, on random residues and on
    /// [`hard_inputs`], over both fields it serves.
    #[test]
    fn test_batched_inverse_agrees_with_the_binary_inverse() {
        for p in [P, P_BLS] {
            let np = montgomery_factor(p[0], 6);
            let r_squared = power_of_two_mod_p(512, &p);
            let corrections = batched_inverse_corrections(&p);

            // A xorshift generator: the residues need to be varied, not unpredictable.
            let mut state = 0x9e3779b97f4a7c15u64;
            let mut next = || {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state
            };
            let mut inputs = hard_inputs(&p);
            while inputs.len() < 20_000 {
                let mut x = [next(), next(), next(), next()];
                x[LIMBS - 1] &= p[LIMBS - 1].next_power_of_two() - 1;
                if less_than(&x, &p) && x != [0; LIMBS] {
                    inputs.push(x);
                }
            }

            for x in inputs {
                let expected = inverse(&x, &p, &r_squared);
                let actual = batched_inverse(&x, &p, np, &corrections);
                assert_eq!(actual, expected, "inverse of {x:x?} modulo {p:x?}");
            }
        }
    }

    /// Zero has no inverse, in the batched routine as in the binary one.
    #[test]
    #[should_panic(expected = "does not have a multiplicative inverse")]
    fn test_batched_inverse_of_zero_panics() {
        batched_inverse(
            &[0; LIMBS],
            &P,
            montgomery_factor(P[0], 6),
            &batched_inverse_corrections(&P),
        );
    }

    /// `less_than` orders on the most significant differing limb, not the least.
    #[test]
    fn test_less_than_compares_from_the_top_limb() {
        assert!(less_than(&[0, 0, 0, 1], &[u64::MAX, 0, 0, 2]));
        assert!(!less_than(&[u64::MAX, 0, 0, 2], &[0, 0, 0, 1]));
        assert!(!less_than(&P, &P));
    }

    /// 2^256 - 189, a prime with no spare top bit: a sum of two residues can carry out.
    const FULL_WIDTH: [u64; LIMBS] = [u64::MAX - 188, u64::MAX, u64::MAX, u64::MAX];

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

    /// #1894: `mul_const` is `mul` on random reduced operands and at the edges, over both moduli.
    #[test]
    fn test_mul_const_agrees_with_mul() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(1894);
        for p in [P, FULL_WIDTH] {
            let p_prime = crate::fields::residue::montgomery_factor(p[0], 6);
            let mut top = p;
            top[0] -= 1;
            let mut operands = vec![[0u64; LIMBS], top];
            while operands.len() < 60 {
                let mut x = [0u64; LIMBS];
                rng.fill(&mut x[..]);
                if less_than(&x, &p) {
                    operands.push(x);
                }
            }
            for a in &operands {
                for b in &operands {
                    assert_eq!(mul_const(a, b, &p, p_prime), mul(a, b, &p, p_prime));
                }
            }
        }
    }

    /// #1894: the constant generator has order exactly `2^s`: squared `s - 1` times it is -1, and
    /// once more it is 1.
    #[test]
    fn test_two_sylow_generator_has_order_two_to_the_two_adicity() {
        for p in [P, FULL_WIDTH] {
            let p_prime = crate::fields::residue::montgomery_factor(p[0], 6);
            let one = power_of_two_mod_p(LIMBS as u32 * 64, &p);
            let mut minus_one = p;
            sub_assign_wrapping(&mut minus_one, &one);
            let mut s = 0;
            let mut group = p;
            group[0] -= 1;
            while (group[s / 64] >> (s % 64)) & 1 == 0 {
                s += 1;
            }
            let mut g = two_sylow_generator(&p, p_prime).expect("a prime has a small non-residue");
            for _ in 0..s - 1 {
                g = mul(&g, &g, &p, p_prime);
            }
            assert_eq!(g, minus_one, "order is not a proper divisor of 2^{s}");
            assert_eq!(mul(&g, &g, &p, p_prime), one);
        }
    }
}
