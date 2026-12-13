use crate::{fields::Zp13, linalg::work::measure};

// Passive full-F4 observation preserves the basis and reconciles batch pivot applications with existing counters.
#[test]
fn f4_observation_preserves_trajectory_and_batch_work() {
    use crate::{
        grobner::{f4_with_options, F4Options},
        MonomialOrder, MultivariatePolynomial,
    };
    let names = ["x", "y", "z"];
    let system: Vec<MultivariatePolynomial<3, Zp13>> = ["x^2 + y", "x*y + z", "z^2 + x"]
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names).unwrap())
        .collect();
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::default();
    let (basis, statistics) = f4_with_options(&system, order, &options).unwrap();
    let ((observed_basis, observed), report) =
        measure(|| f4_with_options(&system, order, &options).unwrap());
    assert_eq!(basis, observed_basis);
    assert_eq!(statistics.row_operations, observed.row_operations);
    assert_eq!(statistics.step_degrees, observed.step_degrees);
    assert_eq!(report.batches.len(), statistics.batches);
    assert_eq!(
        report
            .batches
            .iter()
            .map(|batch| batch.forward.pivot_applications + batch.backward.pivot_applications)
            .sum::<usize>(),
        statistics.row_operations
    );
    for batch in report.batches {
        assert_eq!(
            batch.backward.pivot_applications,
            batch.backward.reducer_target_operations + batch.backward.pair_target_operations
        );
        assert!(batch.peak_sparse_capacity_entries >= batch.initial_entries);
    }
}

// An elimination-budget refusal does not leave a failed batch active during a later solve in the same scope.
#[test]
fn refused_batch_does_not_contaminate_later_solve() {
    use crate::{
        grobner::{f4_with_options, F4Options},
        MonomialOrder, MultivariatePolynomial,
    };
    let names = ["x", "y", "z"];
    let system: Vec<MultivariatePolynomial<3, Zp13>> = ["x^2+y^2", "x^2+x*z+y*z+z^2"]
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names).unwrap())
        .collect();
    let order = MonomialOrder::GradedReverseLexicographic;
    let bounded = F4Options::default().configured(|o| o.limits.max_live_nonzeros = 6);
    let expected = f4_with_options(&system, order, &F4Options::default())
        .unwrap()
        .0;
    let (basis, report) = measure(|| {
        assert!(f4_with_options(&system, order, &bounded).is_err());
        f4_with_options(&system, order, &F4Options::default())
            .unwrap()
            .0
    });
    assert_eq!(basis, expected);
    assert_eq!(report.batches.len(), 2);
    assert!(!report.batches[0].completed);
    assert!(report.batches[1].completed);
}
