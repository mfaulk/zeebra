//! Recover the producer witnesses from the inputs alone, with no branch budget.
use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    acir::Acir,
    air::{Air, ConstantForm, TraceShape},
    fields::{BabyBear, Bn254Fr, PallasFq},
    grobner::{
        first_point::Complete,
        transform::{propagation::propagate, Specialization},
    },
    halo2::Halo2,
    r1cs::{ImportLimits, R1cs},
    FiniteField, KnownOrder, MultivariatePolynomial,
};

fn check<const N: usize, F: KnownOrder>(
    rows: &[MultivariatePolynomial<N, F>],
    inputs: &[(usize, u64)],
    expected: [F; N],
) {
    let pins: Vec<_> = inputs.iter().map(|&(i, x)| (i, F::new(x))).collect();
    let system = Specialization::new(&pins).unwrap().apply(rows);
    let report = propagate(&system, 0, &mut StdRng::seed_from_u64(1983));
    let Complete::Found(point) = report.outcome else {
        panic!("expected a point, got {:?}", report.outcome)
    };
    assert_eq!(point.point(), &expected);
}

#[test]
fn importer_witnesses() {
    let limits = ImportLimits::default();
    let circuit =
        R1cs::<Bn254Fr>::parse(include_bytes!("fixtures/r1cs/multiplier.r1cs"), &limits).unwrap();
    check(
        &circuit.expand().unwrap().polynomials,
        &[(1, 3), (2, 5)],
        [15, 3, 5].map(Bn254Fr::new),
    );
    let circuit =
        Acir::<Bn254Fr>::parse(include_str!("fixtures/acir/cubic.acir"), &limits).unwrap();
    check(
        &circuit.ccs().expand().unwrap().polynomials,
        &[(0, 3)],
        [3, 35, 9].map(Bn254Fr::new),
    );
    let circuit = Halo2::<PallasFq>::parse(
        include_str!("fixtures/halo2/is_zero.cs.json"),
        include_str!("fixtures/halo2/is_zero.layout.json"),
        &limits,
    )
    .unwrap();
    let seven = PallasFq::new(7);
    check(
        &circuit.ccs().expand().unwrap().polynomials,
        &[(1, 7)],
        [PallasFq::new(0), seven, seven.inverse()],
    );
    let air = Air::<BabyBear>::parse(
        include_str!("fixtures/air/fibonacci.json"),
        ConstantForm::Montgomery32,
        &limits,
    )
    .unwrap();
    let system = air
        .lower(
            &TraceShape {
                height: 4,
                width: 2,
                public_values: 3,
                preprocessed: vec![],
                periodic: vec![],
            },
            &limits,
        )
        .unwrap();
    check(
        &system.ccs().expand().unwrap().polynomials,
        &[(0, 0), (1, 1)],
        [0, 1, 3, 0, 1, 1, 1, 1, 2, 2, 3].map(BabyBear::new),
    );
}
