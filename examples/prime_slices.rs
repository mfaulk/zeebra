//! Run with `cargo run --release --example prime_slices`.

use zeebra::fields::PrimeFieldContext;

fn main() {
    let field = PrimeFieldContext::new(101).expect("101 is prime");
    let left = [100, 2, 3];
    let right = [3, 4, 5];
    let mut output = [0; 3];
    field.mul_slices(&left, &right, &mut output).unwrap();
    assert_eq!(output, [98, 8, 15]);
    field.pow_slices(&right, -1, &mut output).unwrap();
    assert_eq!(output, [34, 76, 81]);
    println!("GF(101) reciprocals: {output:?}");
}
