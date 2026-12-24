use crate::FiniteField;
#[cfg(any(test, feature = "proptest"))]
use proptest::{
    arbitrary::Arbitrary,
    collection::vec,
    prelude::{BoxedStrategy, Strategy},
};
use rand::{distributions::Standard, prelude::Distribution, Rng};
use serde::{Deserialize, Serialize};
use std::fmt::{Display, Formatter};

/// A monomial x^e = x_0^e_0 * x_1^e_1 * ... * x_{n-1}^e_{n-1} in N variables.
#[derive(Eq, PartialEq, Copy, Clone, Debug, Deserialize, Hash, Serialize, Ord, PartialOrd)]
pub struct Monomial<const N: usize> {
    // Exponent of each variable
    #[serde(with = "serde_arrays")]
    pub(crate) exponents: [u32; N],
}

impl<const N: usize> Monomial<N> {
    /// A monomial in N variables.
    pub fn new(exponents: &[u32]) -> Self {
        assert_eq!(exponents.len(), N);
        let mut e = [0; N];
        e.copy_from_slice(exponents);
        Self { exponents: e }
    }

    /// A monomial in N variables, with a single variable raised to a given exponent.
    pub fn univariate(index: usize, exponent: u32) -> Self {
        let mut exponents = [0; N];
        exponents[index] = exponent;
        Self { exponents }
    }

    /// x^0 = 1
    pub fn one() -> Self {
        Self { exponents: [0; N] }
    }

    /// True if x = x^0 = 1.
    pub fn is_one(&self) -> bool {
        self.exponents.iter().all(|e| *e == 0)
    }

    /// The exponents e_0, e_1, ..., e_{n-1}.
    pub fn exponents(&self) -> &[u32] {
        &self.exponents
    }

    /// The total degree (sum of exponents).
    pub fn degree(&self) -> u64 {
        // Cast to u64 before summing to avoid overflow.
        self.exponents.iter().map(|e| *e as u64).sum()
    }

    /// The nonzero exponents with their variables, in variable order.
    ///
    /// Zeros are skipped sixteen at a time, so a monomial in few of several hundred variables
    /// costs a scan the compiler vectorizes and not a branch a variable (#2329). Up to sixteen
    /// variables it is the plain loop.
    pub(crate) fn support(&self) -> impl Iterator<Item = (usize, u32)> + '_ {
        const RUN: usize = 16;
        self.exponents
            .chunks(RUN)
            .enumerate()
            .filter(|(_, run)| run.iter().fold(0, |any, &e| any | e) != 0)
            .flat_map(|(r, run)| {
                run.iter()
                    .enumerate()
                    .filter(|(_, &e)| e != 0)
                    .map(move |(i, &e)| (RUN * r + i, e))
            })
    }

    /// Evaluate the monomial at the vector x.
    pub fn eval<F: FiniteField>(&self, x: &[F]) -> F {
        assert_eq!(x.len(), N);
        self.support().fold(F::one(), |acc, (i, e)| {
            let x = &x[i];
            // Fixed chains avoid pulling the general exponentiation walks into this loop.
            let power = match e {
                1 => *x,
                2 => *x * *x,
                3 => (*x * *x) * *x,
                4 => {
                    let square = *x * *x;
                    square * square
                }
                5 => {
                    let square = *x * *x;
                    (square * square) * *x
                }
                _ => x.pow(e as u128),
            };
            acc * power
        })
    }

    /// The least common multiple of two monomials.
    pub fn lcm(a: &Self, b: &Self) -> Self {
        let mut lcm = [0; N];
        for i in 0..N {
            lcm[i] = std::cmp::max(a.exponents()[i], b.exponents()[i]);
        }
        Self::new(&lcm)
    }
}

/// Default
impl<const N: usize> Default for Monomial<N> {
    fn default() -> Self {
        Self::one()
    }
}

/// Display
impl<const N: usize> Display for Monomial<N> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let mut first = true;
        for (i, exponent) in self.exponents.iter().enumerate() {
            if *exponent > 0 {
                if !first {
                    write!(f, "*")?;
                }
                if *exponent > 1 {
                    write!(f, "x_{}^{}", i, exponent)?;
                } else {
                    write!(f, "x_{}", i)?;
                }
                first = false;
            }
        }
        Ok(())
    }
}

/// Distribution
impl<const N: usize> Distribution<Monomial<N>> for Standard {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> Monomial<N> {
        let mut exponents = [0u32; N];
        for i in 0..N {
            exponents[i] = rng.gen();
        }
        Monomial::new(&exponents)
    }
}

#[cfg(any(test, feature = "proptest"))]
impl<const N: usize> Arbitrary for Monomial<N> {
    type Parameters = ();
    fn arbitrary_with(_: Self::Parameters) -> Self::Strategy {
        // Exponents are kept small: multiplying monomials adds exponents, so full-range u32
        // values would overflow in any product rather than exercising the operation.
        vec(0u32..=16, N)
            // Map the generated vector to a Monomial
            .prop_map(|vec| {
                let mut array = [0; N];
                for (i, &item) in vec.iter().enumerate() {
                    array[i] = item;
                }
                Monomial { exponents: array }
            })
            .boxed()
    }

    type Strategy = BoxedStrategy<Self>;
}

#[cfg(test)]
mod tests {
    use proptest::{
        prelude::{any, TestCaseError},
        prop_assert, prop_assert_eq, proptest,
    };

    use crate::{
        fields::PrimeFieldElement64, poly::MonomialOrder, FiniteField, Monomial, One, Zero,
    };

    // What is Monomial::<0>? It should probably have degree 0 and always evaluate to 1.

    #[test]
    fn test_degree() {
        // 1
        assert_eq!(Monomial::<3>::new(&[0, 0, 0]).degree(), 0);

        // xy^4z^2
        assert_eq!(Monomial::<3>::new(&[1, 4, 2]).degree(), 7)
    }

    /// #2329: across runs of zeros, at a run's edges and in a ragged last run, `support` lists every nonzero exponent in variable order and `eval` is the product of the powers.
    #[test]
    fn test_support_and_eval_skip_runs_of_zeros() {
        type F = PrimeFieldElement64<2147483647>;
        const N: usize = 37;
        let point: Vec<F> = (0..N as u64).map(|i| F::new(3 * i + 2)).collect();
        for nonzero in [
            vec![],
            vec![(0, 1)],
            vec![(15, 2), (16, 3)],
            vec![(31, 7), (32, 1), (36, 6)],
            vec![(5, 4), (20, 5), (21, 1), (36, 2)],
            (0..N).map(|i| (i, 1 + (i as u32 % 7))).collect(),
        ] {
            let mut exponents = [0u32; N];
            for &(i, e) in &nonzero {
                exponents[i] = e;
            }
            let monomial = Monomial::<N>::new(&exponents);
            assert_eq!(monomial.support().collect::<Vec<_>>(), nonzero);
            let expected = nonzero.iter().fold(F::one(), |product, &(i, e)| {
                product * point[i].pow(e as u128)
            });
            assert_eq!(monomial.eval(&point), expected, "{nonzero:?}");
        }
    }

    /// Evaluation multiplies each variable's declared power over prime and extension fields.
    #[test]
    fn test_eval_small_exponents_across_fields() {
        fn check<F: FiniteField>() {
            use rand::{rngs::StdRng, SeedableRng};
            let mut rng = StdRng::seed_from_u64(632);
            for _ in 0..8 {
                let random = std::array::from_fn(|_| F::random(&mut rng));
                for point in [[F::zero(); 4], [F::one(); 4], random] {
                    for exponent in 0..=8 {
                        for position in 0..4 {
                            let mut exponents = [3, 0, 5, 1];
                            exponents[position] = exponent;
                            let expected =
                                point.iter().zip(exponents).fold(F::one(), |acc, (x, e)| {
                                    acc * (0..e).fold(F::one(), |power, _| power * *x)
                                });
                            assert_eq!(Monomial::<4>::new(&exponents).eval(&point), expected);
                        }
                    }
                }
            }
        }
        check::<crate::fields::Mersenne31>();
        check::<crate::fields::Zp18446744073709551557>();
        check::<crate::fields::Bn254Fr>();
        check::<crate::fields::Gf256>();
        check::<crate::fields::Gf13Pow4>();
    }

    /// Zero-arity evaluation returns one and the full u32 exponent range remains supported.
    #[test]
    fn test_eval_empty_and_large_exponents() {
        type F = crate::fields::Bn254Fr;
        assert_eq!(Monomial::<0>::one().eval::<F>(&[]), F::one());
        let point = [F::zero(), F::one() + F::one(), F::one()];
        assert_eq!(
            Monomial::<3>::new(&[0, u32::MAX, 5]).eval(&point),
            point[1].pow(u32::MAX as u128)
        );
        assert_eq!(
            Monomial::<3>::new(&[u32::MAX, 0, 0]).eval(&point),
            F::zero()
        );
    }

    #[test]
    fn test_eval() {
        type F = PrimeFieldElement64<7>;
        let m = Monomial::<3>::new(&[1, 5, 3]);
        assert_eq!(m.eval(&[F::new(1), F::new(1), F::new(1)]), F::one());
        assert_eq!(m.eval(&[F::new(1), F::new(0), F::new(1)]), F::zero());
        assert_eq!(m.eval(&[F::new(1), F::new(2), F::new(1)]), F::new(2).pow(5));
        assert_eq!(
            m.eval(&[F::new(3), F::new(2), F::new(9)]),
            F::new(3) * F::new(2).pow(5) * F::new(9).pow(3)
        );
    }

    #[test]
    /// Serializing and deserializing should recover the original struct.
    fn test_ser_de() {
        let monomial = Monomial::<3>::new(&[1, 5, 3]);
        let bytes = bincode::serialize(&monomial).unwrap();
        let recovered: Monomial<3> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(monomial, recovered);
    }

    /// Assert properties of the least common multiple.
    fn test_lcm_helper(a: &Monomial<7>, b: &Monomial<7>) -> Result<(), TestCaseError> {
        let lcm = Monomial::lcm;
        prop_assert_eq!(lcm(a, b), lcm(b, a)); // LCM is symmetric.
        prop_assert_eq!(lcm(a, a), *a);
        prop_assert_eq!(lcm(a, &Monomial::one()), *a);
        prop_assert!(lcm(a, b) >= *a);
        prop_assert!(lcm(a, b) >= *b);
        Ok(())
    }

    proptest! {
        #[test]
        fn test_lcm(a in any::<Monomial<7>>(), b in any::<Monomial<7>>()) {
            test_lcm_helper(&a, &b)?;
        }

        #[test]
        /// The (derived) ordering is Lexicographic.
        fn test_ordering_is_lexicographic(a in any::<Monomial<7>>(), b in any::<Monomial<7>>()) {
            let cmp = a.cmp(&b);
            let lex = MonomialOrder::Lexicographic.cmp(&a, &b);
            prop_assert_eq!(cmp, lex);
        }
    }

    /// The strategy is usable and equal monomials hash equally.
    #[test]
    fn test_arbitrary_and_representation_are_sound() {
        use crate::test_support::{
            assert_hash_agrees_with_eq, assert_strategy_is_not_degenerate, draw,
        };
        let strategy = any::<Monomial<3>>();
        assert_strategy_is_not_degenerate(&strategy, "Monomial");

        let mut values = draw(&strategy, 32);
        values.extend([Monomial::<3>::one(), Monomial::<3>::new(&[0, 0, 0])]);
        assert_hash_agrees_with_eq(&values, "Monomial");
    }
}
