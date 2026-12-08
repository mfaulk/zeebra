//! `c * p` for every concrete field type, which is where the orphan rule forces this to live.
//!
//! The mathematics writes `c·p`, and until now the crate had to write `p * c` or `m.scale(&c)` —
//! `impl<F: FiniteField> Mul<DensePolynomial<F>> for F` does not compile, because `F` is a type
//! parameter and the `Self` type of that impl is therefore not local.
//!
//! Each implementation is generated for a concrete field struct, so it also covers new
//! moduli and aliases of that struct.

macro_rules! implement_left_scalar_mul {
    (() $([$($params:tt)*] $field:ty => [$($samples:tt)*];)*) => {
        $(crate::impl_left_scalar_mul!([$($params)*], $field);)*
    };
}

crate::field_types!(implement_left_scalar_mul);

#[cfg(test)]
mod tests {
    use crate::{
        fields::{KoalaBear, Zp13},
        linalg::{Matrix, Vector},
        FiniteField, Monomial, MultivariatePolynomial, UnivariatePolynomial,
    };

    /// `c * p` agrees with `p * c` for a univariate polynomial, in all four ownership spellings.
    #[test]
    fn test_left_and_right_scalar_multiplication_agree_on_a_univariate_polynomial() {
        type F = Zp13;
        let p = UnivariatePolynomial::<F>::new(&[F::new(1), F::new(2), F::new(3)]);
        let c = F::new(5);
        let expected = &p * &c;
        assert_eq!(&c * &p, expected);
        assert_eq!(&c * p.clone(), expected);
        assert_eq!(c * &p, expected);
        assert_eq!(c * p, expected);
    }

    /// `c * p` agrees with `p * c` for a multivariate polynomial, in all four ownership spellings.
    ///
    /// Covers the right-hand operator too, which `SparseMultiPoly` had in neither direction.
    #[test]
    fn test_left_and_right_scalar_multiplication_agree_on_a_multivariate_polynomial() {
        type F = KoalaBear;
        let p = MultivariatePolynomial::<3, F>::new(&[
            (Monomial::new(&[2, 0, 1]), F::new(7)),
            (Monomial::new(&[0, 1, 0]), F::new(11)),
        ]);
        let c = F::new(5);
        let expected = p.scale(&c);
        assert_eq!(&p * &c, expected);
        assert_eq!(&p * c, expected);
        assert_eq!(p.clone() * &c, expected);
        assert_eq!(p.clone() * c, expected);
        assert_eq!(&c * &p, expected);
        assert_eq!(&c * p.clone(), expected);
        assert_eq!(c * &p, expected);
        assert_eq!(c * p, expected);
    }

    /// `c * m` and `c * v` agree with the right-hand spellings, over a matrix and a vector.
    #[test]
    fn test_left_and_right_scalar_multiplication_agree_on_a_matrix_and_a_vector() {
        type F = Zp13;
        let m = Matrix::<F>::new(2, 2, &[F::new(1), F::new(2), F::new(3), F::new(4)]);
        let c = F::new(5);
        let expected = &m * &c;
        assert_eq!(&c * &m, expected);
        assert_eq!(&c * m.clone(), expected);
        assert_eq!(c * &m, expected);
        assert_eq!(c * m.clone(), expected);
        assert_eq!(m.clone() * &c, expected);
        assert_eq!(m * c, expected);

        let v = Vector::<F>::new(&[F::new(1), F::new(2), F::new(3)]);
        let expected = &v * &c;
        assert_eq!(&c * &v, expected);
        assert_eq!(&c * v.clone(), expected);
        assert_eq!(c * &v, expected);
        assert_eq!(c * v.clone(), expected);
        assert_eq!(v.clone() * &c, expected);
        assert_eq!(v * c, expected);
    }

    // Check each generic family, including fields without an Arbitrary-based representative.
    fn covered<F>()
    where
        F: FiniteField + std::ops::Mul<UnivariatePolynomial<F>, Output = UnivariatePolynomial<F>>,
        F: std::ops::Mul<MultivariatePolynomial<2, F>, Output = MultivariatePolynomial<2, F>>,
        F: std::ops::Mul<Matrix<F>, Output = Matrix<F>>,
        F: std::ops::Mul<Vector<F>, Output = Vector<F>>,
    {
        let p = UnivariatePolynomial::<F>::new(&[F::one(), F::one()]);
        assert_eq!(F::one() * p.clone(), p);
    }

    macro_rules! check_left_scalar_mul {
        (() $([$($params:tt)*] $field:ty => [$($name:ident: $sample:ident),* $(,)?];)*) => {{
            $({
                #[allow(dead_code)]
                fn check<$($params)*>() {
                    covered::<$field>();
                }
                $(covered::<crate::fields::$sample>();)*
            })*
        }};
    }

    #[test]
    fn test_the_field_list_covers_every_field_type() {
        crate::field_types!(check_left_scalar_mul);
    }
}
