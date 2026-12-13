use crate::{
    fields::Zp2,
    linalg::{
        concurrent::{reduce, Config, Schedule},
        sparse::SparseMatrix,
    },
    test_support::matrix::{assert_all_kernels_agree, canonical},
};
use std::sync::atomic::AtomicBool;

// A digest-pinned live F4 matrix preserves its complete row space under every measured worker count.
#[test]
fn captured_corpus_row_space() {
    use crate::{
        fields::Mersenne31,
        grobner::{
            benchmark_systems::katsura,
            f4::{
                matrix_corpus::{capture_matrix, corpus, BatchSelector},
                F4Options,
            },
        },
        MonomialOrder,
    };
    let label = "katsura-7/grevlex/m31/default";
    let mut captured = capture_matrix(
        label,
        &katsura::<7, Mersenne31>(),
        MonomialOrder::GradedReverseLexicographic,
        &F4Options::default(),
        BatchSelector::Prefix(4),
    )
    .unwrap();
    let specs = corpus();
    let spec = specs.iter().find(|spec| spec.label == label).unwrap();
    assert_eq!(captured.fingerprint, spec.fingerprint);
    let split = captured.matrix.partition_reducers_first();
    let input = captured.matrix.matrix().clone();
    let expected = canonical(input.clone());
    for workers in [1, 2, 4, 8, 16, 32, 64] {
        for schedule in [Schedule::Static, Schedule::Dynamic] {
            let mut matrix = input.clone();
            reduce(
                &mut matrix,
                split,
                &Config {
                    workers,
                    schedule,
                    ..Config::default()
                },
                &AtomicBool::new(false),
            )
            .unwrap();
            assert_eq!(canonical(matrix), expected);
        }
    }
}

/// The packed kernels agree with the generic kernel on the Macaulay matrices F4 builds for a
/// Boolean system with its field equations.
#[test]
fn test_rref_agrees_on_characteristic_two_f4_matrices() {
    use crate::{
        grobner::{
            benchmark_systems::katsura,
            f4::{
                f4_observed, options::F4Options, symbolic::MonicBasis, BatchObserver,
                MacaulayMatrix,
            },
            field_equations::with_field_equations,
            pairs::CriticalPair,
        },
        MonomialOrder,
    };

    struct Collect(Vec<SparseMatrix<Zp2>>);
    impl BatchObserver<4, Zp2> for Collect {
        fn batch(&mut self, _: &MonicBasis<4, Zp2>, _: &[CriticalPair<4>]) {}
        fn matrix(&mut self, matrix: &MacaulayMatrix<4, Zp2>) {
            self.0.push(matrix.matrix().clone());
        }
    }

    let system = with_field_equations(&katsura::<4, Zp2>()).expect("GF(2) has an order");
    let mut collect = Collect(Vec::new());
    f4_observed(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        &F4Options::default(),
        &mut collect,
    )
    .expect("katsura-4 over GF(2) solves");
    assert!(!collect.0.is_empty());
    for matrix in &collect.0 {
        assert_all_kernels_agree(matrix);
    }
}
