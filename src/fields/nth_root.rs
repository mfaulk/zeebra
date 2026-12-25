//! `r`-th roots in a finite field, and the test for having one (#2349).
//!
//! Free functions generic over [`KnownOrder`], beside the square root the trait already has:
//! [`is_nth_power`], which is one exponentiation; [`nth_root`], by Adleman–Manders–Miller; and
//! [`all_nth_roots`], which multiplies one root by the roots of unity.
//!
//! What a root costs depends on `r` and on the field together, through the primes of
//! `gcd(r, q - 1)`: each needs logarithms in the subgroup of its order. So the two root functions
//! take the [`DiscreteLogBudget`] that [`discrete_log`](super::discrete_log) takes, and report a
//! root it does not cover as a typed error.

use rand::{CryptoRng, RngCore};
use std::fmt::{Display, Formatter};

use super::discrete_log::{log_in_cyclic_group, mod_inverse, DiscreteLogBudget, FactoredOrder};
use crate::{
    integers::{big_uint::BigUInt, factor_with_budget},
    KnownOrder,
};

/// Why the `r`-th roots of an element were not computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NthRootError {
    /// `r` is zero. `x^0` is one for every `x`, so there is no root to take.
    ZeroDegree,
    /// The budget did not finish factoring `gcd(r, q - 1)`, leaving these composite cofactors.
    IncompleteFactorization {
        /// The cofactors of `gcd(r, q - 1)` that were not split, in increasing order.
        unfactored: Vec<BigUInt>,
    },
    /// A prime factor of `gcd(r, q - 1)` is too large for the logarithm the root needs.
    BudgetExceeded {
        /// The bit length of that prime factor.
        largest_factor_bits: u32,
    },
    /// There are more roots than the caller allowed [`all_nth_roots`] to return.
    TooManyRoots {
        /// How many roots there are: `gcd(r, q - 1)`.
        count: BigUInt,
        /// The limit that was passed.
        limit: usize,
    },
}

impl Display for NthRootError {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ZeroDegree => write!(formatter, "there is no zeroth root"),
            Self::IncompleteFactorization { unfactored } => {
                let cofactors: Vec<String> = unfactored.iter().map(BigUInt::to_dec_str).collect();
                write!(
                    formatter,
                    "the effort budget did not finish factoring gcd(r, q - 1); unsplit \
                     cofactors: {}",
                    cofactors.join(", ")
                )
            }
            Self::BudgetExceeded {
                largest_factor_bits,
            } => write!(
                formatter,
                "the root needs a discrete logarithm in a subgroup of {largest_factor_bits}-bit \
                 prime order, which the budget does not cover"
            ),
            Self::TooManyRoots { count, limit } => write!(
                formatter,
                "there are {} roots, more than the limit of {limit}",
                count.to_dec_str()
            ),
        }
    }
}

impl std::error::Error for NthRootError {}

/// `q - 1`, the order of `F`'s multiplicative group.
fn group_order<F: KnownOrder>() -> BigUInt {
    &BigUInt::new(F::order_limbs()) - &BigUInt::one()
}

/// Whether `a` is an `r`-th power: whether some `x` has `x^r = a`.
///
/// The multiplicative group is cyclic of order `q - 1`, so its `r`-th powers are the subgroup of
/// index `d = gcd(r, q - 1)`, and a nonzero `a` is one exactly when `a^((q - 1) / d) = 1`. That is
/// one exponentiation, with no factoring and so no budget. For `r = 2` it is Euler's criterion,
/// which [`legendre_symbol`](super::legendre_symbol) reports as a sign.
///
/// Zero is the `r`-th power of zero for every `r >= 1`. For `r = 0` only one is a power.
pub fn is_nth_power<F: KnownOrder>(a: &F, r: u64) -> bool {
    if r == 0 {
        return a.is_one();
    }
    if a.is_zero() {
        return true;
    }
    let group_order = group_order::<F>();
    let index = BigUInt::new_from_u64(r).gcd(&group_order);
    a.pow_limbs((&group_order / &index).as_le_words()).is_one()
}

/// The `r`-th roots of a nonzero element: `root * generator^i` for `i` below `count`.
struct RootCoset<F> {
    root: F,
    /// A primitive `count`-th root of unity.
    generator: F,
    /// `gcd(r, q - 1)`.
    count: BigUInt,
}

/// The `r`-th roots of the nonzero `a`, for `r >= 1`, or `None` if it has none.
///
/// Adleman–Manders–Miller, stated through the logarithm it rests on. Write `q - 1 = n1 * n2` with
/// `n1` the part made of the primes of `gcd(r, q - 1)` and `n2` coprime to `r`. The group is the
/// product of its subgroups of those two orders. In the second, the `r`-th power map is a
/// bijection, and a root is a power by `1 / r mod n2`. In the first, with a generator `zeta`, the
/// component of `a` is `zeta^y` for a logarithm `y` that Pohlig–Hellman finds, and its roots are
/// `zeta^z` for the solutions of `r z = y (mod n1)`.
fn root_coset<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &F,
    r: u64,
    budget: &DiscreteLogBudget,
    rng: &mut R,
) -> Result<Option<RootCoset<F>>, NthRootError> {
    let group_order = group_order::<F>();
    let degree = BigUInt::new_from_u64(r);
    let count = degree.gcd(&group_order);
    let invert = |value: &BigUInt, modulus: &BigUInt| {
        mod_inverse(value, modulus).expect("the two are coprime by construction")
    };

    if count.is_one() {
        // The `r`-th power map is a bijection of the whole group.
        let exponent = invert(&degree, &group_order);
        return Ok(Some(RootCoset {
            root: a.pow_limbs(exponent.as_le_words()),
            generator: F::one(),
            count,
        }));
    }
    if !a.pow_limbs((&group_order / &count).as_le_words()).is_one() {
        return Ok(None);
    }

    let factorization = factor_with_budget(&count, &budget.factoring, rng);
    if !factorization.is_complete() {
        return Err(NthRootError::IncompleteFactorization {
            unfactored: factorization
                .unfactored
                .into_iter()
                .map(|(cofactor, _power)| cofactor)
                .collect(),
        });
    }

    // `n1`, with each prime of `gcd(r, q - 1)` to the power it has in `q - 1`, and a generator
    // of the subgroup of that order: the product of one generator per Sylow subgroup.
    let mut prime_powers = Vec::with_capacity(factorization.primes.len());
    let mut smooth_order = BigUInt::one();
    let mut generator = F::one();
    for prime in &factorization.primes {
        let mut multiplicity = 0;
        let mut cofactor = group_order.clone();
        while (&cofactor % prime).is_zero() {
            cofactor = &cofactor / prime;
            multiplicity += 1;
        }
        let sylow_order = &group_order / &cofactor;
        // `c^cofactor` generates the Sylow subgroup unless `c` is a `prime`-th power, which one
        // element in `prime` is.
        let top = &sylow_order / prime;
        generator *= loop {
            let candidate = F::random(rng);
            if candidate.is_zero() {
                continue;
            }
            let power = candidate.pow_limbs(cofactor.as_le_words());
            if !power.pow_limbs(top.as_le_words()).is_one() {
                break power;
            }
        };
        smooth_order = &smooth_order * &sylow_order;
        prime_powers.push((prime.clone(), multiplicity));
    }
    let coprime_order = &group_order / &smooth_order;

    // The two components of `a`, by the idempotents of the Chinese remainder theorem.
    let to_smooth = &coprime_order * &invert(&coprime_order, &smooth_order);
    let to_coprime = &smooth_order * &invert(&smooth_order, &coprime_order);
    let smooth_part = a.pow_limbs(to_smooth.as_le_words());
    let coprime_part = a.pow_limbs(to_coprime.as_le_words());

    let order = FactoredOrder {
        value: smooth_order.clone(),
        prime_powers,
    };
    let log =
        log_in_cyclic_group(&generator, &smooth_part, &order, budget, rng).map_err(|refused| {
            NthRootError::BudgetExceeded {
                largest_factor_bits: refused.largest_factor_bits,
            }
        })?;

    // `r z = log (mod n1)`: `count` divides `log` because `a` is an `r`-th power.
    let reduced_order = &smooth_order / &count;
    let solution =
        &(&(&log / &count) * &invert(&(&degree / &count), &reduced_order)) % &reduced_order;
    let coprime_root = coprime_part.pow_limbs(invert(&degree, &coprime_order).as_le_words());
    Ok(Some(RootCoset {
        root: generator.pow_limbs(solution.as_le_words()) * coprime_root,
        generator: generator.pow_limbs(reduced_order.as_le_words()),
        count,
    }))
}

/// An `r`-th root of `a`, or `None` if it has none.
///
/// A root exists exactly when [`is_nth_power`] holds, and then there are `gcd(r, q - 1)` of them
/// for a nonzero `a`; which one is returned is unspecified, and may differ between calls.
/// [`all_nth_roots`] returns them all. The root of zero is zero.
///
/// When `r` is coprime to `q - 1` the root is unique and is one exponentiation, by the inverse of
/// `r` modulo `q - 1`: every `p`-th root in characteristic `p` is of this kind. Otherwise the
/// method is Adleman–Manders–Miller, the generalization of Tonelli–Shanks from 2 to `r`: the root
/// is corrected inside the Sylow subgroups of the primes of `d = gcd(r, q - 1)`, by a logarithm
/// there. That costs:
///
/// * a factorization of `d`, which is at most `r` and not of `q - 1`, under
///   [`DiscreteLogBudget::factoring`]. So a root over a field whose group order this crate cannot
///   factor is available whenever `d` factors;
/// * for each prime `l` of `d`, with `l^k` the power of `l` in `q - 1`, `k` logarithms in the
///   subgroup of order `l`, by the method and under the bounds of
///   [`discrete_log`](super::discrete_log);
/// * a few draws from `rng` to find an element that is not an `l`-th power.
///
/// # Errors
/// [`NthRootError::ZeroDegree`] for `r = 0`; [`NthRootError::IncompleteFactorization`] when the
/// budget did not factor `gcd(r, q - 1)`; [`NthRootError::BudgetExceeded`] when a prime factor of
/// it is past the table and operation bounds.
pub fn nth_root<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &F,
    r: u64,
    budget: &DiscreteLogBudget,
    rng: &mut R,
) -> Result<Option<F>, NthRootError> {
    if r == 0 {
        return Err(NthRootError::ZeroDegree);
    }
    if a.is_zero() {
        return Ok(Some(F::zero()));
    }
    Ok(root_coset(a, r, budget, rng)?.map(|coset| coset.root))
}

/// Every `r`-th root of `a`: `gcd(r, q - 1)` of them for a nonzero `r`-th power, none for another
/// nonzero element, and zero alone for zero. They are distinct and in no particular order.
///
/// The roots are one root times the `gcd(r, q - 1)`-th roots of unity, so the list can be as long
/// as the field is large: over Goldilocks the `2^32`-th roots of one are `2^32` elements.
/// `max_roots` is the most the caller will take, and a longer list is
/// [`NthRootError::TooManyRoots`] with the count, before anything is allocated. The cost is that
/// of [`nth_root`] and one multiplication per root.
///
/// # Errors
/// Those of [`nth_root`], and [`NthRootError::TooManyRoots`].
pub fn all_nth_roots<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &F,
    r: u64,
    max_roots: usize,
    budget: &DiscreteLogBudget,
    rng: &mut R,
) -> Result<Vec<F>, NthRootError> {
    if r == 0 {
        return Err(NthRootError::ZeroDegree);
    }
    if a.is_zero() {
        return Ok(vec![F::zero()]);
    }
    let Some(coset) = root_coset(a, r, budget, rng)? else {
        return Ok(Vec::new());
    };
    let count = match coset.count.as_le_words() {
        [count] if *count <= max_roots as u64 => *count as usize,
        _ => {
            return Err(NthRootError::TooManyRoots {
                count: coset.count,
                limit: max_roots,
            })
        }
    };
    let mut roots = Vec::with_capacity(count);
    let mut root = coset.root;
    for _ in 0..count {
        roots.push(root);
        root *= coset.generator;
    }
    Ok(roots)
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};
    use std::collections::HashSet;

    use super::*;
    use crate::{
        fields::{
            irreducible_polynomials::Modulus5Pow3, BabyBear, BabyBear4, BinaryTower16, Bn254Fr,
            ExtensionFieldElement, Gf13Pow4, Gf256, Zp13, Zp18446744069414584321, Zp2,
        },
        integers::EcmBudget,
        FiniteField, One, Zero,
    };

    type Gf5Pow3 = ExtensionFieldElement<5, 3, Modulus5Pow3>;
    type Goldilocks = Zp18446744069414584321;

    /// Sage's answers, generated by `tools/reference/2349-discrete-log-roots.py`.
    const REFERENCE: &str = include_str!("../../tests/fixtures/fields/2349-discrete-log-roots.txt");

    /// The three functions agree with Sage's `nth_root` on every `root` record of `field`.
    fn assert_agrees_with_sage<F: KnownOrder>(
        field: &str,
        budget: &DiscreteLogBudget,
        expected_records: usize,
    ) {
        let mut rng = StdRng::seed_from_u64(2349);
        let header = format!("field {field}");
        let records: Vec<&str> = REFERENCE
            .lines()
            .skip_while(|line| *line != header)
            .skip(1)
            .take_while(|line| !line.starts_with("field "))
            .filter(|line| line.starts_with("root | "))
            .collect();
        assert_eq!(records.len(), expected_records, "{field}: record count");
        for record in records {
            let parts: Vec<&str> = record.split(" | ").collect();
            assert_eq!(parts.len(), 5, "malformed reference record: {record}");
            let a = F::from_str(parts[1]).unwrap();
            let r: u64 = parts[2].parse().unwrap();
            let sage_root = (parts[3] != "-").then(|| F::from_str(parts[3]).unwrap());
            let sage_roots: HashSet<F> = parts[4]
                .split(';')
                .filter(|root| *root != "-")
                .map(|root| F::from_str(root).unwrap())
                .collect();
            let context = format!("{field}: {r}-th roots of {}", parts[1]);

            let roots = all_nth_roots(&a, r, 1 << 12, budget, &mut rng).unwrap();
            assert_eq!(roots.len(), sage_roots.len(), "{context}: count");
            assert_eq!(
                roots.into_iter().collect::<HashSet<F>>(),
                sage_roots,
                "{context}"
            );
            assert_eq!(is_nth_power(&a, r), sage_root.is_some(), "{context}");
            match nth_root(&a, r, budget, &mut rng).unwrap() {
                Some(root) => assert!(sage_roots.contains(&root), "{context}: {root}"),
                None => assert_eq!(sage_root, None, "{context}"),
            }
            if let Some(root) = sage_root {
                assert!(sage_roots.contains(&root), "{context}: Sage's own root");
            }
        }
    }

    #[test]
    fn test_gf2_and_a_small_prime_field_agree_with_sage() {
        let budget = DiscreteLogBudget::default();
        assert_agrees_with_sage::<Zp2>("zp2", &budget, 6);
        assert_agrees_with_sage::<Zp13>("zp13", &budget, 104);
    }

    #[test]
    fn test_a_64_bit_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Goldilocks>("goldilocks", &DiscreteLogBudget::default(), 28);
    }

    #[test]
    fn test_a_four_limb_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Bn254Fr>("bn254fr", &DiscreteLogBudget::default(), 36);
    }

    #[test]
    fn test_the_extension_fields_agree_with_sage() {
        let budget = DiscreteLogBudget::default();
        assert_agrees_with_sage::<Gf5Pow3>("gf5pow3", &budget, 875);
        assert_agrees_with_sage::<Gf13Pow4>("gf13pow4", &budget, 72);
        assert_agrees_with_sage::<Gf256>("gf256", &budget, 144);
        assert_agrees_with_sage::<BabyBear4>("babybear4", &budget, 20);
    }

    /// `gcd(r, q - 1)`, the number of `r`-th roots of an `r`-th power.
    fn root_count<F: KnownOrder>(r: u64) -> BigUInt {
        let group_order = &BigUInt::new(F::order_limbs()) - &BigUInt::one();
        BigUInt::new_from_u64(r).gcd(&group_order)
    }

    /// Every root returned is a root, they are distinct, and there are `gcd(r, q - 1)` or none.
    fn assert_root_properties<F: KnownOrder>(degrees: &[u64], seed: u64, samples: u32) {
        let mut rng = StdRng::seed_from_u64(seed);
        let budget = DiscreteLogBudget::default();
        for &r in degrees {
            let count = root_count::<F>(r);
            let mut powers_seen = 0;
            for sample in 0..samples {
                // Alternate a random element with one that is certainly an `r`-th power.
                let a = if sample % 2 == 0 {
                    F::random(&mut rng)
                } else {
                    F::random(&mut rng).pow(u128::from(r))
                };
                let context = format!("{r}-th roots of {a}");
                let roots = match all_nth_roots(&a, r, 1 << 12, &budget, &mut rng) {
                    Ok(roots) => roots,
                    Err(error) => {
                        // More roots than the limit: one of them is still available.
                        let limit = 1 << 12;
                        assert!(count > BigUInt::new_from_u64(limit as u64), "{context}");
                        let count = count.clone();
                        assert_eq!(error, NthRootError::TooManyRoots { count, limit });
                        let root = nth_root(&a, r, &budget, &mut rng).unwrap().unwrap();
                        assert_eq!(root.pow(u128::from(r)), a, "{context}: {root}");
                        assert!(is_nth_power(&a, r), "{context}");
                        powers_seen += 1;
                        continue;
                    }
                };
                for root in &roots {
                    assert_eq!(root.pow(u128::from(r)), a, "{context}: {root} is no root");
                }
                let distinct: HashSet<&F> = roots.iter().collect();
                assert_eq!(distinct.len(), roots.len(), "{context}: a repeated root");
                if a.is_zero() {
                    assert_eq!(roots, vec![F::zero()], "{context}");
                } else if !roots.is_empty() {
                    assert_eq!(
                        BigUInt::new_from_u64(roots.len() as u64),
                        count,
                        "{context}"
                    );
                }
                assert_eq!(!roots.is_empty(), is_nth_power(&a, r), "{context}");
                assert!(sample % 2 == 0 || !roots.is_empty(), "{context}: a power");
                powers_seen += u32::from(!roots.is_empty());

                match nth_root(&a, r, &budget, &mut rng).unwrap() {
                    Some(root) => assert!(roots.contains(&root), "{context}: {root}"),
                    None => assert!(roots.is_empty(), "{context}: a root was missed"),
                }
            }
            assert!(powers_seen >= samples / 2);
        }
    }

    #[test]
    fn test_every_root_is_a_root_and_the_count_is_the_gcd() {
        assert_root_properties::<Zp2>(&[1, 2, 3], 1, 4);
        assert_root_properties::<Zp13>(&[1, 2, 3, 4, 5, 6, 12, 13, 24, 36], 2, 12);
        // p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537.
        assert_root_properties::<Goldilocks>(&[2, 3, 7, 15, 64, 257, 65537, 1 << 40], 3, 4);
        // p - 1 = 2^27 * 3 * 5.
        assert_root_properties::<BabyBear>(&[2, 3, 6, 1024, 2_013_265_921], 4, 4);
        // 124 = 2^2 * 31.
        assert_root_properties::<Gf5Pow3>(&[2, 4, 5, 31, 62, 124], 5, 12);
        // 28560 = 2^4 * 3 * 5 * 7 * 17.
        assert_root_properties::<Gf13Pow4>(&[2, 3, 13, 16, 32, 105, 169, 1020], 6, 6);
        // 255 = 3 * 5 * 17.
        assert_root_properties::<Gf256>(&[2, 3, 5, 15, 17, 255, 256, 257], 7, 8);
        // 65535 = 3 * 5 * 17 * 257.
        assert_root_properties::<BinaryTower16>(&[3, 257, 771], 8, 4);
        // p^4 - 1 = 2^29 * 3 * 5 * 31 * 97 * 12241 * 32472031 * 1706804017873.
        assert_root_properties::<BabyBear4>(&[2, 31, 97, 12241, 2048], 9, 2);
    }

    /// The roots of every element of a small field, against the definition.
    #[test]
    fn test_the_roots_over_a_small_field_are_exactly_the_solutions() {
        fn check<F: KnownOrder>(degrees: &[u64]) {
            let mut rng = StdRng::seed_from_u64(11);
            let budget = DiscreteLogBudget::default();
            let order = F::order_u128().unwrap();
            let elements: Vec<F> = (0..order).map(|i| F::element_at(i).unwrap()).collect();
            for &r in degrees {
                for a in &elements {
                    let expected: HashSet<F> = elements
                        .iter()
                        .copied()
                        .filter(|x| x.pow(u128::from(r)) == *a)
                        .collect();
                    let roots = all_nth_roots(a, r, 1 << 12, &budget, &mut rng).unwrap();
                    assert_eq!(roots.len(), expected.len(), "{r}-th roots of {a}");
                    assert_eq!(roots.into_iter().collect::<HashSet<F>>(), expected);
                    assert_eq!(is_nth_power(a, r), !expected.is_empty());
                }
            }
        }
        check::<Zp2>(&[1, 2, 5]);
        check::<Zp13>(&[1, 2, 3, 4, 6, 8, 9, 12, 13, 18, 144]);
        check::<Gf5Pow3>(&[2, 3, 4, 25, 31, 124, 248]);
        check::<Gf256>(&[2, 3, 15, 85, 255]);
    }

    /// For `r = 2` the root is one of the two the trait's Tonelli–Shanks returns.
    #[test]
    fn test_a_second_root_is_a_square_root() {
        fn check<F: KnownOrder>(seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            let budget = DiscreteLogBudget::default();
            for _ in 0..12 {
                let a = F::random(&mut rng);
                let expected = a.sqrt(&mut rng);
                let root = nth_root(&a, 2, &budget, &mut rng).unwrap();
                assert_eq!(root.is_some(), expected.is_some(), "{a}");
                if let (Some(root), Some(expected)) = (root, expected) {
                    assert!(root == expected || root == expected.neg(), "{a}");
                }
            }
        }
        check::<Zp13>(21);
        check::<Goldilocks>(22);
        check::<Bn254Fr>(23);
        check::<Gf13Pow4>(24);
        check::<Gf256>(25);
        check::<BabyBear4>(26);
    }

    /// Only `gcd(r, q - 1)` is factored, so BN254's scalar field, whose `r - 1` this crate does
    /// not factor, has its roots taken with a budget of no curves at all.
    #[test]
    fn test_roots_over_a_four_limb_field_need_no_factoring_of_its_order() {
        let mut rng = StdRng::seed_from_u64(31);
        let budget = DiscreteLogBudget {
            factoring: EcmBudget {
                b1: 100,
                b2: 0,
                curves: 0,
            },
            ..DiscreteLogBudget::default()
        };
        // r - 1 = 2^28 * 3^2 * 13 * 29 * 983 * 11003 * 237073 * ...; 5 and 7 do not divide it.
        for r in [2, 3, 5, 7, 9, 27, 13, 1 << 20, 983 * 11003, 237_073] {
            let x = Bn254Fr::random(&mut rng);
            let a = x.pow(u128::from(r));
            let root = nth_root(&a, r, &budget, &mut rng).unwrap().unwrap();
            assert_eq!(root.pow(u128::from(r)), a, "{r}-th root");
            assert!(is_nth_power(&a, r));

            let count = root_count::<Bn254Fr>(r);
            let roots = all_nth_roots(&a, r, 1 << 10, &budget, &mut rng);
            if count <= BigUInt::new_from_u64(1 << 10) {
                let roots = roots.unwrap();
                assert_eq!(BigUInt::new_from_u64(roots.len() as u64), count);
                assert!(roots.contains(&x), "{r}: the root the power was made from");
            } else {
                assert_eq!(
                    roots,
                    Err(NthRootError::TooManyRoots { count, limit: 1024 })
                );
            }
        }
        // A third of the elements are cubes, and a generator of the 3-Sylow subgroup is not one.
        let non_cube = loop {
            let candidate = Bn254Fr::random(&mut rng);
            if !is_nth_power(&candidate, 3) {
                break candidate;
            }
        };
        assert_eq!(nth_root(&non_cube, 3, &budget, &mut rng), Ok(None));
        assert_eq!(
            all_nth_roots(&non_cube, 3, 8, &budget, &mut rng),
            Ok(vec![])
        );
    }

    #[test]
    fn test_more_roots_than_the_limit_is_a_typed_error() {
        let mut rng = StdRng::seed_from_u64(41);
        let budget = DiscreteLogBudget::default();
        let one = Goldilocks::one();
        // Every 2^32-th root of unity: 2^32 elements, which nobody asked to have in memory.
        let error = all_nth_roots(&one, 1 << 32, 1000, &budget, &mut rng).unwrap_err();
        assert_eq!(
            error,
            NthRootError::TooManyRoots {
                count: BigUInt::new_from_u64(1 << 32),
                limit: 1000
            }
        );
        assert!(error.to_string().contains("4294967296 roots"));
        // One of them is still available.
        let a = Goldilocks::new(7).pow(1 << 32);
        let root = nth_root(&a, 1 << 32, &budget, &mut rng).unwrap().unwrap();
        assert_eq!(root.pow(1 << 32), a);
        // A limit that is exactly the count is enough.
        assert_eq!(
            all_nth_roots(&one, 4, 4, &budget, &mut rng).unwrap().len(),
            4
        );
        assert!(all_nth_roots(&one, 4, 3, &budget, &mut rng).is_err());
    }

    #[test]
    fn test_the_zeroth_root_is_an_error_and_zero_has_one_root() {
        let mut rng = StdRng::seed_from_u64(43);
        let budget = DiscreteLogBudget::default();
        let a = Zp13::new(5);
        assert_eq!(
            nth_root(&a, 0, &budget, &mut rng),
            Err(NthRootError::ZeroDegree)
        );
        assert_eq!(
            all_nth_roots(&a, 0, 10, &budget, &mut rng),
            Err(NthRootError::ZeroDegree)
        );
        assert!(is_nth_power(&Zp13::one(), 0));
        assert!(!is_nth_power(&a, 0));
        assert!(!is_nth_power(&Zp13::zero(), 0));

        let zero = Zp13::zero();
        assert_eq!(nth_root(&zero, 6, &budget, &mut rng), Ok(Some(zero)));
        assert_eq!(
            all_nth_roots(&zero, 6, 0, &budget, &mut rng),
            Ok(vec![zero])
        );
        assert!(is_nth_power(&zero, 6));
    }

    /// A root whose logarithm the budget does not cover is refused by the size of the prime.
    #[test]
    fn test_a_root_past_the_operation_budget_is_a_typed_error() {
        let mut rng = StdRng::seed_from_u64(47);
        let budget = DiscreteLogBudget {
            max_group_operations: 100,
            ..DiscreteLogBudget::default()
        };
        // 65537 divides p - 1 exactly once, and its logarithm needs about 512 operations.
        let a = Goldilocks::new(3).pow(65537);
        assert_eq!(
            nth_root(&a, 65537, &budget, &mut rng),
            Err(NthRootError::BudgetExceeded {
                largest_factor_bits: 17
            })
        );
        let root = nth_root(&a, 65537, &DiscreteLogBudget::default(), &mut rng);
        assert_eq!(root.unwrap().unwrap().pow(65537), a);
    }
}
