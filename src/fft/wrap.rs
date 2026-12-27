//! Wrap and correct: a product a few coefficients past a power of two on the power of two (#2547).
//!
//! A product of `L = N + r` coefficients computed as a cyclic product of length `N` comes back
//! with its top `r` coefficients added onto its bottom `r`: coefficient `t < r` is
//! `c_t + c_(N+t)`. The top `r` are a short schoolbook product of the operands' top coefficients,
//! `O(r^2)` work, so they can be computed directly, subtracted back, and appended. For two
//! degree-`2^k` operands `r = 1` and the wrapped coefficient is `lc(a) lc(b)`, which halves the
//! transform the product would otherwise pad to.
//!
//! The transforms here are cyclic (the domain is the powers of a root starting at one), so the
//! wrap adds; a negacyclic product would subtract it instead and is not served by this module.

use crate::FiniteField;

/// The most top coefficients a product may wrap: past this the `O(r^2)` correction is no longer
/// negligible beside the transform it saves on the smallest domains that reach it.
///
/// Every `r` up to this bound measured as a win over padding at the transform sizes the product
/// routes reach (`docs/research/2547-wrap-and-correct.md`).
pub(crate) const MAX_WRAP: usize = 64;

/// The smallest transform a product wraps onto. Below it the transform is too cheap for the
/// saving to matter, and the plain padded product stays the only route.
const MIN_WRAP_SIZE: usize = 16;

/// How many coefficients past `size` a product may run on a cyclic transform of `size` points
/// and still be recovered: at most [`MAX_WRAP`], and at most `sqrt(size)`, so the correction's
/// `r (r + 1) / 2` multiplications stay below half a point per transform point. None below
/// [`MIN_WRAP_SIZE`].
pub(crate) fn wrap_allowance(size: usize) -> usize {
    if size < MIN_WRAP_SIZE {
        return 0;
    }
    MAX_WRAP.min(size.isqrt())
}

/// The transform size a product of `points` coefficients needs: the next power of two, or half of
/// it when the excess over that half is within [`wrap_allowance`].
pub(crate) fn wrapped_size(points: usize) -> usize {
    let full = points.next_power_of_two();
    let half = full / 2;
    if points < full && points - half <= wrap_allowance(half) {
        half
    } else {
        full
    }
}

/// Coefficients `size .. len a + len b - 1` of `a * b`, through `lift`: the ones a cyclic product
/// of `size` points folds onto its first few. Empty when the product fits.
pub(crate) fn top_coefficients<T: Copy, Q: FiniteField>(
    a: &[T],
    b: &[T],
    size: usize,
    lift: impl Fn(T) -> Q,
) -> Vec<Q> {
    let points = a.len() + b.len() - 1;
    (size..points)
        .map(|t| {
            let low = t.saturating_sub(b.len() - 1);
            let high = t.min(a.len() - 1);
            (low..=high).fold(Q::zero(), |acc, i| acc + lift(a[i]) * lift(b[t - i]))
        })
        .collect()
}

/// Turn the `size` values of a cyclic product into the product itself: subtract the wrapped `top`
/// from the bottom coefficients and append it. `values` may be shorter than `size` where the
/// cyclic product's high coefficients were trimmed as zeros.
pub(crate) fn unwrap_cyclic<Q: FiniteField>(values: &mut Vec<Q>, size: usize, top: &[Q]) {
    if top.is_empty() {
        return;
    }
    values.resize(size, Q::zero());
    for (v, t) in values.iter_mut().zip(top) {
        *v -= *t;
    }
    values.extend_from_slice(top);
}

/// `c` reduced modulo `x^size - 1`: coefficients at and past `size` folded onto the bottom.
/// Borrowed when it already fits.
pub(crate) fn fold_cyclic<Q: FiniteField>(c: &[Q], size: usize) -> std::borrow::Cow<'_, [Q]> {
    if c.len() <= size {
        return std::borrow::Cow::Borrowed(c);
    }
    let mut folded = c[..size].to_vec();
    for (i, x) in c[size..].iter().enumerate() {
        folded[i % size] += *x;
    }
    std::borrow::Cow::Owned(folded)
}

#[cfg(test)]
mod tests {
    use super::{wrap_allowance, wrapped_size};

    /// A power of two keeps its size; one past it wraps onto it up to the allowance, which is
    /// `sqrt(size)` on small domains and [`super::MAX_WRAP`] on large ones, and nothing below 16.
    #[test]
    fn test_the_wrapped_size_halves_only_within_the_allowance() {
        assert_eq!(wrapped_size(1), 1);
        assert_eq!(wrapped_size(2), 2);
        assert_eq!(wrapped_size(3), 4);
        assert_eq!(wrapped_size(9), 16);
        assert_eq!(wrapped_size(16), 16);
        assert_eq!(wrapped_size(17), 16);
        assert_eq!(wrapped_size(20), 16);
        assert_eq!(wrapped_size(21), 32);
        assert_eq!(wrapped_size(1 << 14), 1 << 14);
        assert_eq!(wrapped_size((1 << 14) + 1), 1 << 14);
        assert_eq!(wrap_allowance(1 << 14), 64);
        assert_eq!(wrapped_size((1 << 14) + 64), 1 << 14);
        assert_eq!(wrapped_size((1 << 14) + 65), 1 << 15);
        assert_eq!(wrap_allowance(256), 16);
        assert_eq!(wrapped_size(256 + 16), 256);
        assert_eq!(wrapped_size(256 + 17), 512);
    }
}
