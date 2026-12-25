//! Discrete logarithms in the multiplicative group of a finite field, by the generic-group
//! method (#2349).
//!
//! [`discrete_log`] is a free function generic over [`KnownOrder`], so it serves every field in
//! the crate and adds nothing to the field traits. It is Pohlig–Hellman over the factored order of
//! the base: one logarithm in a group of prime order `r` for each prime power `r^e` dividing that
//! order, by a scan for the smallest `r`, baby-step giant-step while its table of about `sqrt(r)`
//! elements fits the budget, and Pollard's rho, which keeps a constant number of elements, above
//! that.
//!
//! **This is the generic-group method and nothing more.** Its cost is about the square root of the
//! largest prime factor of the base's order, in field multiplications. It is exact, and practical
//! on a laptop while that factor stays under about `2^50`. Index calculus, which is what makes a
//! logarithm in a large field of small characteristic or in a 200-bit prime field tractable, is
//! out of scope. A logarithm the budget does not cover is the typed outcome
//! [`DiscreteLog::BudgetExceeded`], never an unbounded computation.

use rand::{CryptoRng, RngCore};
use std::{
    collections::{hash_map::DefaultHasher, HashMap},
    hash::Hasher,
};

use super::element_algebra::{order_from_factorization, MultiplicativeOrderError};
use crate::{
    integers::{
        big_uint::BigUInt, factor_with_budget, highest_set_bit, EcmBudget, PartialFactorization,
    },
    KnownOrder,
};

/// How much a discrete logarithm, or an `r`-th root, may spend.
///
/// Three independent bounds, because the three costs are independent: factoring the group order
/// depends on its second-largest prime factor, the table on the square root of the largest prime
/// factor the baby-step giant-step method is used for, and the operation count on the square root
/// of the largest prime factor of all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscreteLogBudget {
    /// The effort spent factoring `q - 1`.
    pub factoring: EcmBudget,
    /// The most field elements a baby-step giant-step table may hold. A prime factor `r` of the
    /// order with `sqrt(r)` above this goes to Pollard's rho, which keeps a constant number of
    /// elements. Zero turns the table method off.
    pub max_table_entries: usize,
    /// The most group operations one logarithm in a subgroup of prime order may be expected to
    /// take. A prime factor `r` costs `2 sqrt(r)` by baby-step giant-step and is reckoned at
    /// `4 sqrt(r)` by Pollard's rho; one reckoned above this bound is refused before any work is
    /// done on it. A rho walk is random, and one that runs to four times its reckoning, which
    /// chance does not account for, is cut off and refused too.
    pub max_group_operations: u64,
}

impl Default for DiscreteLogBudget {
    /// A budget for the stated range of the method: prime factors of the order up to `2^50`.
    ///
    /// `EcmBudget::for_digits(15)` for the factoring, a table of `2^18` elements (which serves
    /// prime factors up to `2^36` and is a few tens of megabytes for the widest field), and `2^27`
    /// group operations.
    fn default() -> Self {
        DiscreteLogBudget {
            factoring: EcmBudget::for_digits(15),
            max_table_entries: 1 << 18,
            max_group_operations: 1 << 27,
        }
    }
}

/// What [`discrete_log`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiscreteLog {
    /// The logarithm: the least `x >= 0` with `base^x = target`, below the order of `base`.
    Log(BigUInt),
    /// `target` is not a power of `base`. Also the answer when either is zero, which is outside
    /// the multiplicative group.
    NotInSubgroup,
    /// The budget does not cover this logarithm.
    BudgetExceeded {
        /// The bit length of the largest factor of the order of `base` that stopped it: a prime
        /// factor whose logarithm needs more table entries and group operations than the budget
        /// has, or a composite cofactor of `q - 1` that the factoring budget did not split.
        largest_factor_bits: u32,
    },
}

impl DiscreteLog {
    /// The logarithm, or `None` if there is none or it was not found.
    pub fn log(self) -> Option<BigUInt> {
        match self {
            Self::Log(x) => Some(x),
            Self::NotInSubgroup | Self::BudgetExceeded { .. } => None,
        }
    }
}

/// The discrete logarithm of `target` to the base `base`: the least `x >= 0` with
/// `base^x = target`.
///
/// The exponent is a [`BigUInt`] for every field, since the order of a wide field's group does
/// not fit a machine integer; `x.as_le_words()` is the form
/// [`FiniteField::pow_limbs`](crate::FiniteField::pow_limbs) takes. It is below the multiplicative
/// order of `base`, which is the value Sage's `target.log(base)` returns.
///
/// `base` need not generate the group. `q - 1` is factored with
/// [`factor_with_budget`](crate::integers::factor_with_budget) and the order of `base` read off
/// the factorization, as [`multiplicative_order`](super::multiplicative_order) does; `target` is a
/// power of `base` exactly when it is killed by that order, which is one exponentiation. Then
/// Pohlig–Hellman: for each prime power `r^e` dividing the order, `e` logarithms in the subgroup
/// of order `r`, combined by the Chinese remainder theorem. A logarithm in a subgroup of prime
/// order `r` is
///
/// * a scan, for `r <= 64`;
/// * baby-step giant-step, with a table of `ceil(sqrt(r))` elements and as many giant steps,
///   while that table is within [`DiscreteLogBudget::max_table_entries`];
/// * Pollard's rho above that, with a walk of twenty random multipliers and Floyd's cycle
///   detection, so it keeps a constant number of elements. It is reckoned at `4 sqrt(r)` steps
///   against [`DiscreteLogBudget::max_group_operations`].
///
/// Every prime factor is checked against the budget before work starts on any of them, so a
/// refusal is immediate. The rng serves the factoring and the rho walks; the answer does not
/// depend on it.
///
/// # Outcomes
/// [`DiscreteLog::Log`] with the exponent; [`DiscreteLog::NotInSubgroup`] when `target` is not a
/// power of `base`, or either is zero; [`DiscreteLog::BudgetExceeded`] when the order of `base`
/// has a prime factor past the budget, or depends on a cofactor of `q - 1` the factoring budget
/// did not split. A base of smooth order gets its logarithms over a field whose `q - 1` this
/// crate cannot factor, for the reason an element of smooth order gets its order there.
///
/// # Limits
/// The generic-group method: about `sqrt(r)` multiplications for the largest prime factor `r` of
/// the order of `base`. It is practical on a laptop for `r` under about `2^50`, which the default
/// budget is set for. There is no index calculus.
pub fn discrete_log<F: KnownOrder, R: RngCore + CryptoRng>(
    base: &F,
    target: &F,
    budget: &DiscreteLogBudget,
    rng: &mut R,
) -> DiscreteLog {
    if base.is_zero() || target.is_zero() {
        return DiscreteLog::NotInSubgroup;
    }
    let group_order = &BigUInt::new(F::order_limbs()) - &BigUInt::one();
    let factorization = factor_with_budget(&group_order, &budget.factoring, rng);
    let order = match factored_order(base, &group_order, &factorization) {
        Ok(order) => order,
        Err(refused) => return refused.into(),
    };
    if !target.pow_limbs(order.value.as_le_words()).is_one() {
        return DiscreteLog::NotInSubgroup;
    }
    match log_in_cyclic_group(base, target, &order, budget, rng) {
        Ok(x) => DiscreteLog::Log(x),
        Err(refused) => refused.into(),
    }
}

/// A logarithm the budget does not cover, by the bit length of the factor that stopped it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Refused {
    pub(crate) largest_factor_bits: u32,
}

impl From<Refused> for DiscreteLog {
    fn from(refused: Refused) -> Self {
        DiscreteLog::BudgetExceeded {
            largest_factor_bits: refused.largest_factor_bits,
        }
    }
}

/// The order of a cyclic group with its prime factorization.
pub(crate) struct FactoredOrder {
    /// The order.
    pub(crate) value: BigUInt,
    /// Its prime factors with their multiplicities, the primes distinct.
    pub(crate) prime_powers: Vec<(BigUInt, u32)>,
}

/// The number of bits of `n`: zero for zero.
fn bit_length(n: &BigUInt) -> u32 {
    highest_set_bit(n.as_le_words()).map_or(0, |bit| bit as u32 + 1)
}

/// The order of the nonzero `a` and its factorization, from a factorization of
/// `group_order = q - 1` that may be partial.
fn factored_order<F: KnownOrder>(
    a: &F,
    group_order: &BigUInt,
    factorization: &PartialFactorization,
) -> Result<FactoredOrder, Refused> {
    let value = match order_from_factorization(a, group_order, factorization) {
        Ok(order) => order,
        Err(MultiplicativeOrderError::IncompleteFactorization { unfactored }) => {
            return Err(Refused {
                largest_factor_bits: unfactored.iter().map(bit_length).max().unwrap_or(0),
            })
        }
        // The callers have excluded zero; an order of one makes every later step trivial.
        Err(MultiplicativeOrderError::Zero) => BigUInt::one(),
    };

    // The order has no factor in an unsplit cofactor, so the known primes account for all of it.
    let mut prime_powers = Vec::new();
    let mut remaining = value.clone();
    for prime in &factorization.primes {
        let mut multiplicity = 0;
        while (&remaining % prime).is_zero() {
            remaining = &remaining / prime;
            multiplicity += 1;
        }
        if multiplicity > 0 {
            prime_powers.push((prime.clone(), multiplicity));
        }
    }
    Ok(FactoredOrder {
        value,
        prime_powers,
    })
}

/// The inverse of `a` modulo `modulus >= 1`, or `None` if they have a common factor.
pub(crate) fn mod_inverse(a: &BigUInt, modulus: &BigUInt) -> Option<BigUInt> {
    if modulus.is_one() {
        return Some(BigUInt::zero());
    }
    // Euclid's algorithm, keeping `coefficient * a = remainder (mod modulus)` for both pairs.
    let (mut previous, mut remainder) = (a % modulus, modulus.clone());
    let (mut previous_coefficient, mut coefficient) = (BigUInt::one(), BigUInt::zero());
    while !remainder.is_zero() {
        let quotient = &previous / &remainder;
        let next = &previous - &(&quotient * &remainder);
        let product = &(&quotient * &coefficient) % modulus;
        let next_coefficient = &(&(&previous_coefficient + modulus) - &product) % modulus;
        previous = std::mem::replace(&mut remainder, next);
        previous_coefficient = std::mem::replace(&mut coefficient, next_coefficient);
    }
    previous.is_one().then_some(previous_coefficient)
}

/// The logarithm of `target` to the base `base`, in the cyclic group `base` generates.
///
/// `base` has the order `order`, and `target` is a power of `base`; the result is below `order`.
pub(crate) fn log_in_cyclic_group<F: KnownOrder, R: RngCore + CryptoRng>(
    base: &F,
    target: &F,
    order: &FactoredOrder,
    budget: &DiscreteLogBudget,
    rng: &mut R,
) -> Result<BigUInt, Refused> {
    // Refuse before working: the largest factor past the budget is the one to report.
    let mut methods = Vec::with_capacity(order.prime_powers.len());
    let mut refused: Option<Refused> = None;
    for (prime, _multiplicity) in &order.prime_powers {
        match Method::for_prime(prime, budget) {
            Ok(method) => methods.push(method),
            Err(refusal) => {
                let bits = refused.map_or(0, |worst| worst.largest_factor_bits);
                refused = Some(Refused {
                    largest_factor_bits: bits.max(refusal.largest_factor_bits),
                });
            }
        }
    }
    if let Some(refused) = refused {
        return Err(refused);
    }

    // Pohlig–Hellman: the logarithm modulo each prime power, then the Chinese remainder theorem.
    let mut log = BigUInt::zero();
    let mut modulus = BigUInt::one();
    for ((prime, multiplicity), method) in order.prime_powers.iter().zip(methods) {
        let prime_power = prime.pow(&BigUInt::new_from_u64(u64::from(*multiplicity)));
        let cofactor = &order.value / &prime_power;
        let residue = log_in_prime_power_group(
            &base.pow_limbs(cofactor.as_le_words()),
            &target.pow_limbs(cofactor.as_le_words()),
            prime,
            *multiplicity,
            method,
            rng,
        )?;
        let inverse = mod_inverse(&modulus, &prime_power)
            .expect("the prime powers of a factorization are coprime");
        let difference = &(&(&residue + &prime_power) - &(&log % &prime_power)) % &prime_power;
        log = &log + &(&modulus * &(&(&difference * &inverse) % &prime_power));
        modulus = &modulus * &prime_power;
    }
    Ok(log)
}

/// The logarithm of `target` to the base `base` of order `prime^multiplicity`, one digit in base
/// `prime` at a time, each a logarithm in the subgroup of order `prime`.
fn log_in_prime_power_group<F: KnownOrder, R: RngCore + CryptoRng>(
    base: &F,
    target: &F,
    prime: &BigUInt,
    multiplicity: u32,
    method: Method,
    rng: &mut R,
) -> Result<BigUInt, Refused> {
    let power = |exponent: u32| prime.pow(&BigUInt::new_from_u64(u64::from(exponent)));
    let generator = base.pow_limbs(power(multiplicity - 1).as_le_words());
    let solver = PrimeOrderSolver::new(generator, prime, method);
    let base_inverse = base.inverse();

    let mut log = BigUInt::zero();
    let mut place = BigUInt::one();
    for digit in 0..multiplicity {
        // With the digits below this one removed, the target's power lies in the subgroup of
        // order `prime`, and its logarithm there is this digit.
        let reduced = *target * base_inverse.pow_limbs(log.as_le_words());
        let projected = reduced.pow_limbs(power(multiplicity - 1 - digit).as_le_words());
        let value = solver.solve(&projected, rng)?;
        log = &log + &(&value * &place);
        place = &place * prime;
    }
    Ok(log)
}

/// The largest prime order a logarithm is found in by trying every exponent.
const SCAN_LIMIT: u64 = 64;

/// How many multipliers a rho walk chooses among. Teske's r-adding walk with twenty behaves
/// like a random map, which the three-way walk of the original method does not.
const RHO_MULTIPLIERS: usize = 20;

/// A rho walk is stopped after this many times `sqrt(order)` steps: four times the `4 sqrt(order)`
/// it is reckoned at. Floyd's detection takes about `3.5 sqrt(order)` on average, and the chance
/// of a walk this long is below `e^-10`.
const RHO_CUTOFF: u64 = 16;

/// How a logarithm in a subgroup of one prime order is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Method {
    /// Try every exponent.
    Scan,
    /// Baby-step giant-step with a table of this many elements.
    BabyStepGiantStep { steps: u64 },
    /// Pollard's rho, in a group of this order, cut off after this many steps of the walk.
    Rho { order: u128, max_steps: u64 },
}

impl Method {
    /// The method the budget allows for the prime `order`, or a refusal by its bit length.
    fn for_prime(order: &BigUInt, budget: &DiscreteLogBudget) -> Result<Self, Refused> {
        if *order <= BigUInt::new_from_u64(SCAN_LIMIT) {
            return Ok(Self::Scan);
        }
        let refused = Refused {
            largest_factor_bits: bit_length(order),
        };
        // ceil(sqrt(order)): the baby steps, the giant steps, and a quarter of rho's allowance.
        let floor = order.isqrt();
        let exact = &floor * &floor == *order;
        let steps = match floor.as_le_words() {
            [steps] => steps.checked_add(u64::from(!exact)).ok_or(refused)?,
            _ => return Err(refused),
        };
        let operations = budget.max_group_operations;
        if steps <= budget.max_table_entries as u64 && steps <= operations / 2 {
            Ok(Self::BabyStepGiantStep { steps })
        } else if steps <= operations / 4 {
            // `steps <= 2^62`, so the order is below `2^124` and sums of two residues fit.
            let words = order.as_le_words();
            let high = words.get(1).copied().unwrap_or(0);
            Ok(Self::Rho {
                order: u128::from(high) << 64 | u128::from(words[0]),
                max_steps: steps.saturating_mul(RHO_CUTOFF),
            })
        } else {
            Err(refused)
        }
    }
}

/// Logarithms to one base of prime order, with what can be prepared once per base.
enum PrimeOrderSolver<F> {
    Scan {
        generator: F,
        order: u64,
    },
    BabyStepGiantStep {
        /// `generator^j -> j` for `j < steps`.
        baby_steps: HashMap<F, u64>,
        /// `generator^(-steps)`.
        giant_step: F,
        steps: u64,
        order: BigUInt,
    },
    Rho {
        generator: F,
        order: u128,
        max_steps: u64,
    },
}

impl<F: KnownOrder> PrimeOrderSolver<F> {
    fn new(generator: F, order: &BigUInt, method: Method) -> Self {
        match method {
            Method::Scan => Self::Scan {
                generator,
                order: order.as_le_words()[0],
            },
            Method::BabyStepGiantStep { steps } => {
                let mut baby_steps = HashMap::with_capacity(steps as usize);
                let mut power = F::one();
                for j in 0..steps {
                    baby_steps.entry(power).or_insert(j);
                    power *= generator;
                }
                Self::BabyStepGiantStep {
                    baby_steps,
                    // `power` is `generator^steps` here.
                    giant_step: power.inverse(),
                    steps,
                    order: order.clone(),
                }
            }
            Method::Rho { order, max_steps } => Self::Rho {
                generator,
                order,
                max_steps,
            },
        }
    }

    /// The logarithm of `target`, which lies in the subgroup, to this solver's base.
    fn solve<R: RngCore + CryptoRng>(&self, target: &F, rng: &mut R) -> Result<BigUInt, Refused> {
        if target.is_one() {
            return Ok(BigUInt::zero());
        }
        match self {
            Self::Scan { generator, order } => {
                let mut power = *generator;
                for exponent in 1..*order {
                    if power == *target {
                        return Ok(BigUInt::new_from_u64(exponent));
                    }
                    power *= *generator;
                }
                unreachable!("the target lies in the subgroup the base generates")
            }
            Self::BabyStepGiantStep {
                baby_steps,
                giant_step,
                steps,
                order,
            } => {
                let mut giant = *target;
                for i in 0..*steps {
                    if let Some(j) = baby_steps.get(&giant) {
                        let exponent = u128::from(i) * u128::from(*steps) + u128::from(*j);
                        return Ok(&BigUInt::new_from_u128(exponent) % order);
                    }
                    giant *= *giant_step;
                }
                unreachable!("the target lies in the subgroup the base generates")
            }
            Self::Rho {
                generator,
                order,
                max_steps,
            } => rho(generator, target, *order, *max_steps, rng),
        }
    }
}

/// A point of a rho walk: the element `generator^a * target^b` with its two exponents.
#[derive(Clone, Copy)]
struct WalkPoint<F> {
    element: F,
    a: u128,
    b: u128,
}

/// A uniform-enough residue below `modulus`.
fn random_below<R: RngCore + CryptoRng>(modulus: u128, rng: &mut R) -> u128 {
    (u128::from(rng.next_u64()) << 64 | u128::from(rng.next_u64())) % modulus
}

/// Pollard's rho for the logarithm of `target` to `generator`, of prime order `order < 2^124`,
/// in at most `max_steps` steps of the walk.
fn rho<F: KnownOrder, R: RngCore + CryptoRng>(
    generator: &F,
    target: &F,
    order: u128,
    max_steps: u64,
    rng: &mut R,
) -> Result<BigUInt, Refused> {
    let refused = Refused {
        largest_factor_bits: 128 - order.leading_zeros(),
    };
    let point = |a: u128, b: u128| WalkPoint {
        element: generator.pow(a) * target.pow(b),
        a,
        b,
    };
    let big_order = BigUInt::new_from_u128(order);
    let mut steps: u64 = 0;

    loop {
        let mut draw = || random_below(order, rng);
        let multipliers: Vec<WalkPoint<F>> = (0..RHO_MULTIPLIERS)
            .map(|_| point(draw(), draw()))
            .collect();
        let step = |from: &WalkPoint<F>| {
            let mut hasher = DefaultHasher::new();
            from.element.hash(&mut hasher);
            let chosen = &multipliers[(hasher.finish() % RHO_MULTIPLIERS as u64) as usize];
            WalkPoint {
                element: from.element * chosen.element,
                a: (from.a + chosen.a) % order,
                b: (from.b + chosen.b) % order,
            }
        };

        let start = point(draw(), draw());
        let (mut tortoise, mut hare) = (start, start);
        loop {
            steps = steps.saturating_add(3);
            if steps > max_steps {
                return Err(refused);
            }
            tortoise = step(&tortoise);
            hare = step(&step(&hare));
            if tortoise.element == hare.element {
                break;
            }
        }

        // generator^(a_t) target^(b_t) = generator^(a_h) target^(b_h), so the logarithm x has
        // x (b_t - b_h) = a_h - a_t modulo the order. A collision with equal b says nothing, and
        // the walk starts again with new multipliers.
        let numerator = BigUInt::new_from_u128((hare.a + order - tortoise.a) % order);
        let denominator = BigUInt::new_from_u128((tortoise.b + order - hare.b) % order);
        if let Some(inverse) = mod_inverse(&denominator, &big_order) {
            return Ok(&(&numerator * &inverse) % &big_order);
        }
    }
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, RngCore, SeedableRng};

    use super::*;
    use crate::{
        fields::{
            irreducible_polynomials::Modulus5Pow3, multiplicative_order, BabyBear, BabyBear4,
            BinaryTower16, BinaryTower32, BinaryTower64, Bn254Fr, ExtensionFieldElement, Gf13Pow4,
            Gf256, Zp13, Zp18446744069414584321, Zp2,
        },
        FiniteField, One, Zero,
    };

    type Gf5Pow3 = ExtensionFieldElement<5, 3, Modulus5Pow3>;
    type Goldilocks = Zp18446744069414584321;

    /// The four prime factors of BN254's `r - 1` above the trial-division table.
    const BN254_LARGE: &str = "2221889875281936100788479530767019697611287210007140947323";

    fn trial_division_only() -> DiscreteLogBudget {
        DiscreteLogBudget {
            factoring: EcmBudget {
                b1: 100,
                b2: 0,
                curves: 0,
            },
            ..DiscreteLogBudget::default()
        }
    }

    /// Sage's answers, generated by `tools/reference/2349-discrete-log-roots.py`.
    const REFERENCE: &str = include_str!("../../tests/fixtures/fields/2349-discrete-log-roots.txt");

    /// `discrete_log` agrees with Sage's `target.log(base)` on every `log` record of `field`.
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
            .filter(|line| line.starts_with("log | "))
            .collect();
        assert_eq!(records.len(), expected_records, "{field}: record count");
        for record in records {
            let parts: Vec<&str> = record.split(" | ").collect();
            assert_eq!(parts.len(), 4, "malformed reference record: {record}");
            let base = F::from_str(parts[1]).unwrap();
            let target = F::from_str(parts[2]).unwrap();
            let expected = match parts[3] {
                "-" => DiscreteLog::NotInSubgroup,
                x => DiscreteLog::Log(BigUInt::from_dec_str(x).unwrap()),
            };
            assert_eq!(
                discrete_log(&base, &target, budget, &mut rng),
                expected,
                "{field}: {record}"
            );
        }
    }

    #[test]
    fn test_gf2_and_a_small_prime_field_agree_with_sage() {
        let budget = DiscreteLogBudget::default();
        assert_agrees_with_sage::<Zp2>("zp2", &budget, 1);
        assert_agrees_with_sage::<Zp13>("zp13", &budget, 144);
    }

    #[test]
    fn test_a_64_bit_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Goldilocks>("goldilocks", &DiscreteLogBudget::default(), 24);
    }

    /// The recorded bases have orders coprime to the part of `r - 1` trial division leaves.
    #[test]
    fn test_a_four_limb_prime_field_agrees_with_sage() {
        assert_agrees_with_sage::<Bn254Fr>("bn254fr", &trial_division_only(), 10);
    }

    #[test]
    fn test_the_extension_fields_agree_with_sage() {
        let budget = DiscreteLogBudget::default();
        assert_agrees_with_sage::<Gf5Pow3>("gf5pow3", &budget, 620);
        assert_agrees_with_sage::<Gf13Pow4>("gf13pow4", &budget, 80);
        assert_agrees_with_sage::<Gf256>("gf256", &budget, 315);
        assert_agrees_with_sage::<BinaryTower16>("binarytower16", &budget, 40);
    }

    /// The last of these records is in the whole group, 41-bit prime factor included.
    #[test]
    fn test_the_babybear_quartic_extension_agrees_with_sage() {
        assert_agrees_with_sage::<BabyBear4>("babybear4", &DiscreteLogBudget::default(), 7);
    }

    /// Which method a prime factor gets is decided by the two bounds, before any work.
    #[test]
    fn test_the_budget_chooses_the_method() {
        let budget = DiscreteLogBudget {
            factoring: EcmBudget::for_digits(10),
            max_table_entries: 1000,
            max_group_operations: 40_000,
        };
        let method = |prime: u64| Method::for_prime(&BigUInt::new_from_u64(prime), &budget);
        let refused = |largest_factor_bits| {
            Err(Refused {
                largest_factor_bits,
            })
        };
        assert_eq!(method(2), Ok(Method::Scan));
        assert_eq!(method(61), Ok(Method::Scan));
        assert_eq!(method(67), Ok(Method::BabyStepGiantStep { steps: 9 }));
        // 997^2 and the prime after it: the table is the ceiling of the square root.
        assert_eq!(
            method(994_009),
            Ok(Method::BabyStepGiantStep { steps: 997 })
        );
        assert_eq!(
            method(994_013),
            Ok(Method::BabyStepGiantStep { steps: 998 })
        );
        // Past a table of 1000, rho, while four square roots are within the operations.
        let rho = Method::Rho {
            order: 1_000_003,
            max_steps: 16 * 1001,
        };
        assert_eq!(method(1_000_003), Ok(rho));
        assert!(matches!(method(99_999_989), Ok(Method::Rho { .. })));
        assert_eq!(method(100_000_007), refused(27));
        assert_eq!(method(u64::MAX), refused(64));
        // Wider than any square root a `u64` holds.
        let wide = BigUInt::from_dec_str(BN254_LARGE).unwrap();
        assert_eq!(Method::for_prime(&wide, &budget), refused(191));
    }

    #[test]
    fn test_modular_inverses() {
        let n = |value: u64| BigUInt::new_from_u64(value);
        assert_eq!(mod_inverse(&n(3), &n(7)), Some(n(5)));
        assert_eq!(mod_inverse(&n(10), &n(7)), Some(n(5)));
        assert_eq!(mod_inverse(&n(4), &n(6)), None);
        assert_eq!(mod_inverse(&n(0), &n(6)), None);
        assert_eq!(mod_inverse(&n(0), &n(1)), Some(n(0)));
        assert_eq!(mod_inverse(&n(9), &n(1)), Some(n(0)));
        let modulus = BigUInt::from_dec_str(BN254_LARGE).unwrap();
        let inverse = mod_inverse(&n(1 << 40), &modulus).unwrap();
        assert!((&(&inverse * &n(1 << 40)) % &modulus).is_one());
    }

    /// `base^log == target`, and the logarithm is the least one, for random bases and exponents.
    fn assert_logs_round_trip<F: KnownOrder>(budget: &DiscreteLogBudget, seed: u64, samples: u32) {
        let mut rng = StdRng::seed_from_u64(seed);
        for _ in 0..samples {
            let base = F::random(&mut rng);
            if base.is_zero() {
                continue;
            }
            let exponent = [rng.next_u64(), rng.next_u64(), rng.next_u64()];
            let target = base.pow_limbs(&exponent);
            let DiscreteLog::Log(x) = discrete_log(&base, &target, budget, &mut rng) else {
                panic!("no logarithm of {target} to the base {base}");
            };
            assert_eq!(base.pow_limbs(x.as_le_words()), target, "base {base}");
            let order = multiplicative_order(&base, &budget.factoring, &mut rng).unwrap();
            assert!(
                x < order,
                "the logarithm of {target} to {base} is not least"
            );
            assert_eq!(x, &BigUInt::new(&exponent) % &order);
        }
    }

    #[test]
    fn test_base_to_the_log_is_the_target() {
        let budget = DiscreteLogBudget::default();
        assert_logs_round_trip::<Zp2>(&budget, 1, 4);
        assert_logs_round_trip::<Zp13>(&budget, 2, 40);
        assert_logs_round_trip::<Goldilocks>(&budget, 3, 6);
        assert_logs_round_trip::<BabyBear>(&budget, 4, 6);
        assert_logs_round_trip::<Gf5Pow3>(&budget, 5, 40);
        assert_logs_round_trip::<Gf13Pow4>(&budget, 6, 20);
        assert_logs_round_trip::<Gf256>(&budget, 7, 40);
        assert_logs_round_trip::<BinaryTower16>(&budget, 8, 20);
        assert_logs_round_trip::<BinaryTower32>(&budget, 9, 6);
    }

    /// Every pair of a small field, against the definition.
    #[test]
    fn test_every_logarithm_of_a_small_field_is_the_least_exponent() {
        fn check<F: KnownOrder>() {
            let mut rng = StdRng::seed_from_u64(11);
            let budget = DiscreteLogBudget::default();
            let order = F::order_u128().unwrap();
            let elements: Vec<F> = (0..order).map(|i| F::element_at(i).unwrap()).collect();
            for base in &elements {
                for target in &elements {
                    let mut expected = DiscreteLog::NotInSubgroup;
                    if !base.is_zero() {
                        let mut power = F::one();
                        for x in 0..order - 1 {
                            if power == *target {
                                expected = DiscreteLog::Log(BigUInt::new_from_u128(x));
                                break;
                            }
                            power *= *base;
                        }
                    }
                    assert_eq!(
                        discrete_log(base, target, &budget, &mut rng),
                        expected,
                        "log of {target} to the base {base}"
                    );
                }
            }
        }
        check::<Zp2>();
        check::<Zp13>();
        check::<Gf5Pow3>();
    }

    /// Pollard's rho and baby-step giant-step give the same logarithm: with no table allowed,
    /// every prime factor above the scan's range goes to rho.
    #[test]
    fn test_rho_agrees_with_baby_step_giant_step() {
        fn check<F: KnownOrder>(seed: u64, samples: u32) {
            let mut rng = StdRng::seed_from_u64(seed);
            let table = DiscreteLogBudget::default();
            let no_table = DiscreteLogBudget {
                max_table_entries: 0,
                ..DiscreteLogBudget::default()
            };
            for _ in 0..samples {
                let base = F::random(&mut rng);
                let target = base.pow(u128::from(rng.next_u64()));
                if base.is_zero() {
                    continue;
                }
                let with_table = discrete_log(&base, &target, &table, &mut rng);
                assert!(matches!(with_table, DiscreteLog::Log(_)));
                assert_eq!(
                    discrete_log(&base, &target, &no_table, &mut rng),
                    with_table
                );
            }
        }
        // 2^16 - 1 = 3 * 5 * 17 * 257, 2^32 - 1 adds 65537, 2^64 - 1 adds 641 and 6700417.
        check::<BinaryTower16>(21, 10);
        check::<BinaryTower32>(22, 4);
        check::<BinaryTower64>(23, 2);
        check::<Gf13Pow4>(24, 10);
    }

    /// `p^4 - 1` for BabyBear has the 41-bit prime factor 1706804017873, whose square root is
    /// past the default table: this logarithm is rho's.
    #[test]
    fn test_a_41_bit_prime_factor_goes_to_rho() {
        let mut rng = StdRng::seed_from_u64(31);
        let budget = DiscreteLogBudget::default();
        // An element of order 1706804017873.
        let cofactor = &(&BigUInt::new(BabyBear4::order_limbs()) - &BigUInt::one())
            / &BigUInt::new_from_u64(1_706_804_017_873);
        let base = loop {
            let candidate = BabyBear4::random(&mut rng).pow_limbs(cofactor.as_le_words());
            if !candidate.is_one() && !candidate.is_zero() {
                break candidate;
            }
        };
        let exponent = 1_234_567_890_123_u128;
        let target = base.pow(exponent);
        assert_eq!(
            discrete_log(&base, &target, &budget, &mut rng),
            DiscreteLog::Log(BigUInt::new_from_u128(exponent))
        );

        // The same logarithm with too few operations for either method is refused, by the size
        // of the factor that would need them.
        let small = DiscreteLogBudget {
            max_group_operations: 1 << 20,
            ..DiscreteLogBudget::default()
        };
        assert_eq!(
            discrete_log(&base, &target, &small, &mut rng),
            DiscreteLog::BudgetExceeded {
                largest_factor_bits: 41
            }
        );
    }

    #[test]
    fn test_a_target_outside_the_subgroup_is_reported() {
        let mut rng = StdRng::seed_from_u64(41);
        let budget = DiscreteLogBudget::default();
        // 2 generates GF(13)*, 4 the squares, and 2 is not a square.
        let (two, four) = (Zp13::new(2), Zp13::new(4));
        assert_eq!(
            discrete_log(&four, &two, &budget, &mut rng),
            DiscreteLog::NotInSubgroup
        );
        assert_eq!(
            discrete_log(&two, &four, &budget, &mut rng),
            DiscreteLog::Log(BigUInt::new_from_u64(2))
        );
        assert_eq!(
            discrete_log(&four, &Zp13::new(3), &budget, &mut rng).log(),
            Some(BigUInt::new_from_u64(2))
        );
        assert_eq!(
            discrete_log(&four, &two, &budget, &mut rng).log(),
            None,
            "no logarithm"
        );
    }

    #[test]
    fn test_zero_is_outside_the_group_and_one_has_logarithm_zero() {
        let mut rng = StdRng::seed_from_u64(43);
        let budget = DiscreteLogBudget::default();
        let (zero, one, a) = (Gf256::zero(), Gf256::one(), Gf256::new(0x53));
        assert_eq!(
            discrete_log(&a, &zero, &budget, &mut rng),
            DiscreteLog::NotInSubgroup
        );
        assert_eq!(
            discrete_log(&zero, &a, &budget, &mut rng),
            DiscreteLog::NotInSubgroup
        );
        assert_eq!(
            discrete_log(&zero, &zero, &budget, &mut rng),
            DiscreteLog::NotInSubgroup
        );
        assert_eq!(
            discrete_log(&a, &one, &budget, &mut rng),
            DiscreteLog::Log(BigUInt::zero())
        );
        assert_eq!(
            discrete_log(&one, &one, &budget, &mut rng),
            DiscreteLog::Log(BigUInt::zero())
        );
        assert_eq!(
            discrete_log(&one, &a, &budget, &mut rng),
            DiscreteLog::NotInSubgroup
        );
    }

    /// A base of smooth order over BN254's scalar field has its logarithms found without `r - 1`
    /// being factored, and the returned exponent is wider than a `u128` would hold only when the
    /// order is.
    #[test]
    fn test_a_smooth_subgroup_of_a_four_limb_field_needs_no_factoring() {
        let mut rng = StdRng::seed_from_u64(47);
        let budget = trial_division_only();
        let large = BigUInt::from_dec_str(BN254_LARGE).unwrap();
        for _ in 0..3 {
            // Order dividing 2^28 * 3^2 * 13 * 29 * 983 * 11003.
            let base = Bn254Fr::random(&mut rng).pow_limbs(large.as_le_words());
            let exponent = [rng.next_u64(), rng.next_u64()];
            let target = base.pow_limbs(&exponent);
            let DiscreteLog::Log(x) = discrete_log(&base, &target, &budget, &mut rng) else {
                panic!("no logarithm in the smooth subgroup");
            };
            assert_eq!(base.pow_limbs(x.as_le_words()), target);
        }
    }

    /// A generic BN254 element's order involves the part of `r - 1` no small budget splits.
    #[test]
    fn test_an_unfactored_group_order_is_a_typed_outcome() {
        let mut rng = StdRng::seed_from_u64(53);
        let base = Bn254Fr::new(5);
        let target = base.pow(1 << 40);
        assert_eq!(
            discrete_log(&base, &target, &trial_division_only(), &mut rng),
            DiscreteLog::BudgetExceeded {
                largest_factor_bits: 191
            }
        );
    }
}
