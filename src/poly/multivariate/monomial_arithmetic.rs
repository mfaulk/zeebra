//! Arithmetic operations on monomials.

use crate::impl_mul_variants;
use crate::Monomial;
use std::ops;

// &Monomial * &Monomial
impl<const N: usize> ops::Mul<&Monomial<N>> for &Monomial<N> {
    type Output = Monomial<N>;

    // `#[inline]` is load-bearing (#1626): without it this is one shared instance a shape, inlined
    // into another codegen unit only at the optimizer's discretion, and a merge that touched no
    // caller left it out of line at 9 to 11 variables for 9-17% of a Noon run.
    #[inline]
    fn mul(self, rhs: &Monomial<N>) -> Self::Output {
        // Checked in every build, not only where `overflow-checks` is on. A wrapped exponent is not
        // a large monomial, it is a *different* monomial, so a release build would silently
        // compute in the wrong ring — and release is where this is called millions of times.
        //
        // The carries are OR-ed and tested once, after every variable: a `checked_add` per
        // variable is a branch per variable, which keeps the loop scalar. Deferred, it compiles to
        // vector adds and one test (#1411).
        let mut exponents = [0u32; N];
        let mut overflow = false;
        for i in 0..N {
            let (sum, carry) = self.exponents[i].overflowing_add(rhs.exponents[i]);
            exponents[i] = sum;
            overflow |= carry;
        }
        assert!(!overflow, "monomial exponent overflow");

        Monomial { exponents }
    }
}

impl_mul_variants!([const N: usize], Monomial<N>);

impl<const N: usize> Monomial<N> {
    /// `self / rhs`, or `None` when `rhs` does not divide `self`.
    #[inline]
    pub fn checked_div(&self, rhs: &Self) -> Option<Self> {
        // Every variable is compared and the verdict taken once, with no exit per variable, so
        // the comparison and the subtraction vectorize (#1411). A wrapped difference is discarded
        // with the `None`.
        let mut exponents = [0u32; N];
        let mut divides = true;
        for i in 0..N {
            divides &= self.exponents[i] >= rhs.exponents[i];
            exponents[i] = self.exponents[i].wrapping_sub(rhs.exponents[i]);
        }

        divides.then_some(Monomial { exponents })
    }
}

#[cfg(test)]
mod tests {
    use crate::Monomial;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn test_mul_with_one_is_self(x in any::<Monomial<3>>()) {
            let one = Monomial::<3>::one();
            prop_assert_eq!(x * &one, x);
        }
    }

    #[test]
    fn test_checked_div() {
        let a = Monomial::<3>::new(&[1, 2, 3]);
        let b = Monomial::<3>::new(&[1, 1, 1]);
        let c = Monomial::<3>::new(&[0, 1, 2]);
        assert_eq!(a.checked_div(&b), Some(c));

        let d = Monomial::<3>::new(&[2, 1, 1]);
        assert_eq!(a.checked_div(&d), None);
    }

    /// Multiplying monomials adds exponents, which panics rather than wrapping on overflow.
    ///
    /// Regression test for a release-only defect: the addition used to be a plain `+`, so this
    /// test passed in debug, where `overflow-checks` is on, and failed in release, where the
    /// exponent wrapped and the product was a different monomial entirely.
    #[test]
    #[should_panic(expected = "monomial exponent overflow")]
    fn test_overflow_panics() {
        let a = Monomial::<3>::new(&[u32::MAX, 0, 0]);
        let b = Monomial::<3>::new(&[1, 0, 0]);
        let _product = &a * &b;
    }

    /// The carry test covers every variable, not only the first: the overflow here is in the
    /// last of twelve, past any lane a vectorized add would fill first.
    #[test]
    #[should_panic(expected = "monomial exponent overflow")]
    fn test_overflow_in_last_variable_panics() {
        let mut a = [1u32; 12];
        a[11] = u32::MAX;
        let mut b = [0u32; 12];
        b[11] = 1;
        let _product = &Monomial::<12>::new(&a) * &Monomial::<12>::new(&b);
    }

    #[test]
    fn test_largest_exponent_does_not_overflow() {
        let a = Monomial::<12>::new(&[u32::MAX - 1; 12]);
        let b = Monomial::<12>::new(&[1; 12]);
        assert_eq!(&a * &b, Monomial::<12>::new(&[u32::MAX; 12]));
    }

    #[test]
    fn test_checked_div_by_itself_is_one() {
        let a = Monomial::<12>::new(&[3, 0, 7, 1, 0, 0, 2, 9, 0, 4, 1, u32::MAX]);
        assert_eq!(a.checked_div(&a), Some(Monomial::one()));
    }

    #[test]
    fn test_checked_div_fails_in_last_variable_only() {
        let mut a = [5u32; 12];
        let b = [5u32; 12];
        a[11] = 4;
        assert_eq!(
            Monomial::<12>::new(&a).checked_div(&Monomial::new(&b)),
            None
        );
    }

    #[test]
    fn test_checked_div_by_and_of_one() {
        let one = Monomial::<12>::one();
        let x = Monomial::<12>::univariate(11, 1);
        assert_eq!(x.checked_div(&one), Some(x));
        assert_eq!(one.checked_div(&one), Some(one));
        assert_eq!(one.checked_div(&x), None);
    }

    proptest! {
        #[test]
        fn test_checked_div_matches_per_variable_reference(
            a in proptest::array::uniform12(0u32..4),
            b in proptest::array::uniform12(0u32..4),
        ) {
            let expected = a
                .iter()
                .zip(&b)
                .map(|(x, y)| x.checked_sub(*y))
                .collect::<Option<Vec<u32>>>()
                .map(|e| Monomial::<12>::new(&e));
            prop_assert_eq!(Monomial::<12>::new(&a).checked_div(&Monomial::new(&b)), expected);
        }

        #[test]
        fn test_mul_matches_wide_reference(
            a in proptest::array::uniform12(any::<u32>()),
            b in proptest::array::uniform12(any::<u32>()),
        ) {
            let wide: Vec<u64> = a.iter().zip(&b).map(|(x, y)| *x as u64 + *y as u64).collect();
            let product = std::panic::catch_unwind(|| {
                &Monomial::<12>::new(&a) * &Monomial::<12>::new(&b)
            });
            if wide.iter().all(|e| *e <= u32::MAX as u64) {
                let e: Vec<u32> = wide.iter().map(|e| *e as u32).collect();
                prop_assert_eq!(product.ok(), Some(Monomial::<12>::new(&e)));
            } else {
                prop_assert!(product.is_err());
            }
        }
    }
}
