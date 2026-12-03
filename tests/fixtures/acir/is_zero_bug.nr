// is_zero without the check that x * out = 0.
unconstrained fn inverse_or_zero(x: Field) -> Field {
    if x == 0 { 0 } else { 1 / x }
}

fn main(x: Field) -> pub Field {
    // Safety: deliberately missing the second constraint.
    let inv = unsafe { inverse_or_zero(x) };
    1 - x * inv
}
