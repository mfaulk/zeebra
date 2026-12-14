//! Check the actual private build with arithmetic checks disabled in rustc.
use zeebra::Monomial;

#[test]
#[should_panic(expected = "monomial exponent overflow")]
fn overflow_in_full_key_still_panics() {
    let mut e = [0; 16];
    e[15] = u32::MAX;
    let mut shift = [0; 16];
    shift[15] = 1;
    let _ = Monomial::new(&e) * Monomial::new(&shift);
}
