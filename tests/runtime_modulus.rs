//! Replacing the runtime modulus between solves (#1344). One test, in its own process: the modulus
//! is process state, so a second test here would race it.

use zeebra::fields::{ModulusError, PrimeFieldElement64, RuntimePrimeField};
use zeebra::grobner::{
    differential::polynomial_to_string, f4, f4_resumable, CheckpointError, F4Checkpoint, F4Limits,
    F4Options, ResumableError,
};
use zeebra::{FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

const NAMES: [&str; 3] = ["x", "y", "z"];

fn system<F: FiniteField>() -> Vec<MultivariatePolynomial<3, F>> {
    ["x^2+y*z+3", "y^2+2*x*z+1", "z^2+x*y+4*x+5"]
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, NAMES).unwrap())
        .collect()
}

/// The bytes of an F4 checkpoint taken after one batch.
fn checkpoint_bytes() -> Vec<u8> {
    let options = (F4Options::default()).configured(|options| {
        options.limits = F4Limits {
            max_batches: Some(1),
            ..F4Limits::default()
        };
    });
    match f4_resumable(&system::<RuntimePrimeField>(), GREVLEX, &options, None).0 {
        Err(ResumableError::Stopped { checkpoint, .. }) => checkpoint.to_bytes(),
        other => panic!("expected a resumable stop, got {other:?}"),
    }
}

fn basis<F: FiniteField>() -> Vec<String> {
    let mut text: Vec<String> = f4(&system::<F>(), GREVLEX)
        .unwrap()
        .iter()
        .map(|p| polynomial_to_string(p, &NAMES, GREVLEX))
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

        let saved = checkpoint_bytes();
        let read = F4Checkpoint::<3, RuntimePrimeField>::from_bytes;
        assert!(read(&saved).is_ok());

        RuntimePrimeField::replace_modulus(7919).unwrap();
        assert_eq!(RuntimePrimeField::modulus(), Some(7919));
        assert_eq!(RuntimePrimeField::order_u128(), Some(7919));
        assert_eq!(RuntimePrimeField::new(7920).value(), 1);
        assert_eq!(
            basis::<RuntimePrimeField>(),
            basis::<PrimeFieldElement64<7919>>()
        );

        // A checkpoint of another modulus is refused, though the Rust type is the same (#1532).
        assert!(matches!(
            read(&saved),
            Err(CheckpointError::Mismatch { what: "field", .. })
        ));
        assert!(read(&checkpoint_bytes()).is_ok());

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
