//! Writes each AIR's base-field constraints as Plonky3 serializes them.
//!
//!     cargo run --release -- <output directory> [--poseidon2 [--chain-rows N]]

use std::{env, fs, path::PathBuf};

use p3_air::{
    Air, AirBuilder, AirLayout, BaseAir, SymbolicAirBuilder, SymbolicExpression, WindowAccess,
    capture_symbolic_constraints,
};
use p3_baby_bear::{
    BABYBEAR_POSEIDON2_RC_16_EXTERNAL_FINAL, BABYBEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL,
    BABYBEAR_POSEIDON2_RC_16_INTERNAL, BabyBear, GenericPoseidon2LinearLayersBabyBear,
    default_babybear_poseidon2_16,
};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_mersenne_31::Mersenne31;
use p3_poseidon2_air::{Poseidon2Air, RoundConstants, generate_trace_rows};
use p3_symmetric::Permutation;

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
    builder
        .when_transition()
        .assert_eq(next_b, expression(a) + expression(b));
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

/// Plonky3's own Poseidon2 AIR, width 16 over BabyBear with its published constants, and the trace of
/// one permutation of 0, 1, ..., 15. The chain's trace has four rows unless `--chain-rows N` asks for
/// more (a power of two): the first four are the same either way.
fn poseidon2() {
    let args: Vec<_> = env::args().collect();
    let rows = args
        .iter()
        .position(|a| a == "--chain-rows")
        .map_or(4, |i| args[i + 1].parse().expect("--chain-rows N"));
    let constants = RoundConstants::new(
        BABYBEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL,
        BABYBEAR_POSEIDON2_RC_16_INTERNAL,
        BABYBEAR_POSEIDON2_RC_16_EXTERNAL_FINAL,
    );
    type Layers = GenericPoseidon2LinearLayersBabyBear;
    let permutation = default_babybear_poseidon2_16();
    let input = std::array::from_fn(|i| BabyBear::from_u64(i as u64));
    let inputs: Vec<_> =
        std::iter::successors(Some(input), |state| Some(permutation.permute(*state)))
            .take(rows)
            .collect();
    let trace = generate_trace_rows::<_, Layers, 16, 7, 1, 4, 13>(inputs.clone(), &constants, 0);

    let air = Poseidon2Air::<BabyBear, Layers, 16, 7, 1, 4, 13>::new(constants);
    let layout = AirLayout {
        main_width: BaseAir::<BabyBear>::width(&air),
        ..Default::default()
    };
    let width = layout.main_width;
    for (row, input) in trace.values.chunks_exact(width).zip(inputs) {
        assert_eq!(row[..16], input);
        assert_eq!(row[width - 16..], permutation.permute(input));
    }

    export::<BabyBear>("poseidon2", layout, |builder| air.eval(builder));
    let chain_layout = AirLayout {
        num_public_values: 16,
        ..layout
    };
    export::<BabyBear>("poseidon2_chain", chain_layout, |builder| {
        air.eval(builder);
        let public = builder.public_values().to_vec();
        let main = builder.main();
        for (i, input) in public.into_iter().enumerate() {
            builder
                .when_first_row()
                .assert_eq(main.current(i).unwrap(), input);
            builder
                .when_transition()
                .assert_eq(main.next(i).unwrap(), main.current(width - 16 + i).unwrap());
        }
    });
    let directory = PathBuf::from(env::args().nth(1).expect("an output directory"));
    for (name, trace) in [
        ("poseidon2.trace.txt", &trace.values[..width]),
        ("poseidon2_chain.trace.txt", trace.values.as_slice()),
    ] {
        let cells: String = trace
            .iter()
            .map(|v| format!("{}\n", v.as_canonical_u32()))
            .collect();
        fs::write(directory.join(name), cells).unwrap();
    }
}

fn main() {
    // 3.6 MB, so not kept as a fixture.
    if env::args().any(|a| a == "--poseidon2") {
        poseidon2();
    }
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
