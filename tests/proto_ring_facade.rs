//! PROTOTYPE for #2358: what a notebook user does with a ring chosen at run time.

use zeebra::ring::{Field, PolynomialRing};
use zeebra::MonomialOrder;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

#[test]
fn test_rings_over_two_primes_coexist_and_print_with_their_names() {
    let r7 = PolynomialRing::new(Field::Prime(7), &["x", "y"], GREVLEX);
    let r11 = PolynomialRing::new(Field::Prime(11), &["s", "t", "u"], GREVLEX);
    let a = r7.parse("x + 6*y").unwrap();
    // The runtime modulus is now 11.
    let b = r11.parse("s*t + 21").unwrap();
    assert_eq!(b.to_string(), r11.parse("s*t + 10").unwrap().to_string());
    // An element made under 7 is used after the modulus moved to 11 and back.
    let square = r7.mul(&a, &a).unwrap();
    assert_eq!(
        square.to_string(),
        r7.parse("x^2 + 5*x*y + y^2").unwrap().to_string()
    );
    let sum = r11.add(&b, &b).unwrap();
    assert_eq!(sum.to_string(), r11.parse("2*s*t + 9").unwrap().to_string());
    println!("{} | {} | {}", a, square, sum);
}

#[test]
fn test_a_basis_and_a_saturation_at_a_width_chosen_at_run_time() {
    for field in [Field::Prime(32003), Field::Bn254Fr] {
        for width in [2usize, 5] {
            let names: Vec<String> = (0..width).map(|i| format!("v{}", i)).collect();
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            let ring = PolynomialRing::new(field, &names, GREVLEX);
            let product = ring.parse("v0*v1").unwrap();
            let basis = ring.groebner_basis(&[product.clone()]).unwrap();
            assert_eq!(basis.len(), 1);
            // <v0*v1> : v0^infinity = <v1>.
            let by = ring.parse("v0").unwrap();
            let saturated = ring.saturate(&[product], &by).unwrap();
            assert_eq!(saturated.len(), 1);
            assert_eq!(saturated[0].to_string(), "v1");
        }
    }
}

#[test]
fn test_a_width_past_the_dispatch_is_an_error_and_not_a_panic() {
    let names: Vec<String> = (0..15).map(|i| format!("v{}", i)).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let ring = PolynomialRing::new(Field::Prime(7), &names, GREVLEX);
    assert!(ring.parse("v0").is_err());
}
