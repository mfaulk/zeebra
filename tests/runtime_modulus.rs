//! Replacing the runtime modulus between solves (#1344). One test, in its own process: the modulus
//! is process state, so a second test here would race it.

use zeebra::fields::{ModulusError, PrimeFieldElement64, RuntimePrimeField};
use zeebra::grobner::{differential::polynomial_to_string, f4};
use zeebra::{FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn basis<F: FiniteField>() -> Vec<String> {
    let names = ["x", "y", "z"];
    let system: Vec<MultivariatePolynomial<3, F>> = ["x^2+y*z+3", "y^2+2*x*z+1", "z^2+x*y+4*x+5"]
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names).unwrap())
        .collect();
    let mut text: Vec<String> = f4(&system, GREVLEX)
        .unwrap()
        .iter()
        .map(|p| polynomial_to_string(p, &names, GREVLEX))
        .collect();
    text.sort();
    text
}

#[test]
fn test_each_replaced_modulus_is_the_one_computed_with() {
    // SAFETY (every call below): this test is the process's only user of the field, and no element
    // or worker thread outlives the solve before the next call.
    unsafe {
        RuntimePrimeField::set_modulus(65521).unwrap();
        assert_eq!(
            basis::<RuntimePrimeField>(),
            basis::<PrimeFieldElement64<65521>>()
        );

        RuntimePrimeField::replace_modulus(7919).unwrap();
        assert_eq!(RuntimePrimeField::modulus(), Some(7919));
        assert_eq!(RuntimePrimeField::order_u128(), Some(7919));
        assert_eq!(RuntimePrimeField::new(7920).value(), 1);
        assert_eq!(
            basis::<RuntimePrimeField>(),
            basis::<PrimeFieldElement64<7919>>()
        );

        // A refused replacement leaves the modulus in force.
        assert_eq!(
            RuntimePrimeField::replace_modulus(7921),
            Err(ModulusError::NotPrime(7921))
        );
        assert_eq!(RuntimePrimeField::modulus(), Some(7919));
        // `set_modulus` still refuses to change one.
        assert_eq!(
            RuntimePrimeField::set_modulus(65521),
            Err(ModulusError::AlreadySet {
                current: 7919,
                requested: 65521
            })
        );

        RuntimePrimeField::replace_modulus(2_147_483_647).unwrap();
        assert_eq!(
            basis::<RuntimePrimeField>(),
            basis::<PrimeFieldElement64<2_147_483_647>>()
        );
    }
}
