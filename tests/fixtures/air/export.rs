//! Writes each AIR's base-field constraints as Plonky3 serializes them.
//!
//!     cargo run --release -- <output directory>

use std::{env, fs, path::PathBuf};

use p3_air::{
    AirBuilder, AirLayout, SymbolicAirBuilder, SymbolicExpression, WindowAccess,
    capture_symbolic_constraints,
};
use p3_baby_bear::BabyBear;
use p3_field::Field;
use p3_mersenne_31::Mersenne31;

fn export<F: Field>(
    name: &str,
    layout: AirLayout,
    eval: impl FnOnce(&mut SymbolicAirBuilder<F, F>),
) {
    let captured = capture_symbolic_constraints::<F, F>(layout, eval);
    assert!(captured.extension_constraints().is_empty());
    let json = serde_json::to_string(captured.base_constraints()).unwrap();
    let directory = PathBuf::from(env::args().nth(1).expect("an output directory"));
    fs::write(directory.join(format!("{name}.json")), json + "\n").unwrap();
}

fn expression<F: Field>(value: impl Into<SymbolicExpression<F>>) -> SymbolicExpression<F> {
    value.into()
}

/// Columns a, b. Public values: the first a, the first b, the last b.
fn fibonacci<F: Field>(builder: &mut SymbolicAirBuilder<F, F>) {
    let main = builder.main();
    let [a, b] = [0, 1].map(|i| main.current(i).unwrap());
    let [next_a, next_b] = [0, 1].map(|i| main.next(i).unwrap());
    let public = builder.public_values().to_vec();
    builder.when_first_row().assert_eq(a, public[0]);
    builder.when_first_row().assert_eq(b, public[1]);
    builder.when_transition().assert_eq(next_a, b);
    builder.when_transition().assert_eq(next_b, expression(a) + expression(b));
    builder.when_last_row().assert_eq(b, public[2]);
}

/// Columns x, inverse, out. `sound` adds the constraint that forces out.
fn is_zero<F: Field>(builder: &mut SymbolicAirBuilder<F, F>, sound: bool) {
    let main = builder.main();
    let [x, inverse, out] = [0, 1, 2].map(|i| expression(main.current(i).unwrap()));
    builder.assert_eq(out.clone(), expression(F::ONE) - x.clone() * inverse);
    if sound {
        builder.assert_zero(x * out);
    }
}

/// One column x: x' = s*(x + k)^3 + 5*(1 - s), with s preprocessed and k periodic.
fn rounds<F: Field>(builder: &mut SymbolicAirBuilder<F, F>) {
    let main = builder.main();
    let next = main.next(0).unwrap();
    let s = expression(builder.preprocessed().current(0).unwrap());
    let k = expression(builder.periodic_values()[0]);
    let sum = expression(main.current(0).unwrap()) + k;
    let cube = sum.clone() * sum.clone() * sum;
    let five = expression(F::from_u64(5));
    builder
        .when_transition()
        .assert_eq(next, cube * s.clone() + (-s + expression(F::ONE)) * five);
}

fn main() {
    let layout = |main_width, num_public_values| AirLayout {
        main_width,
        num_public_values,
        ..Default::default()
    };
    let rounds_layout = AirLayout {
        main_width: 1,
        preprocessed_width: 1,
        num_periodic_columns: 1,
        ..Default::default()
    };
    export::<BabyBear>("fibonacci", layout(2, 3), fibonacci);
    export::<BabyBear>("is_zero", layout(3, 0), |b| is_zero(b, true));
    export::<BabyBear>("is_zero_bug", layout(3, 0), |b| is_zero(b, false));
    // The same AIR over a field whose constants are written in Montgomery form, and one's that are not.
    export::<BabyBear>("rounds_baby_bear", rounds_layout, rounds);
    export::<Mersenne31>("rounds_mersenne31", rounds_layout, rounds);
}
