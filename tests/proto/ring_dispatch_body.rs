// PROTOTYPE for #2358: one test through the shared dispatch, which compiles the solver at every
// (field, width) the dispatch lists. Included by the lib (feature `proto-ring-harness-test`) and by
// `tests/proto_ring_dispatch.rs`, to read what the same instantiations cost in each binary.

use std::time::Duration;

use zeebra::grobner::external::{Limits, Measurement, RunStatus, Task, ZeebraSolver};
use zeebra::ring::{with_ring, Field, RingJob};
use zeebra::{KnownOrder, MonomialOrder};

struct Solve<'a> {
    solver: &'a ZeebraSolver,
    variables: &'a [String],
    system: &'a [String],
    limits: &'a Limits,
}

impl RingJob for Solve<'_> {
    type Output = (RunStatus, Measurement);

    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
        self.solver.run_over::<N, F>(
            self.variables,
            self.system,
            MonomialOrder::GradedReverseLexicographic,
            Task::ReducedGrobnerBasis,
            self.limits,
        )
    }
}

#[test]
fn test_one_dispatch_serves_every_field_at_run_time() {
    let solver = ZeebraSolver::new();
    let limits = Limits::wall(Duration::from_secs(60));
    let variables = vec!["x".to_string(), "y".to_string()];
    let system = vec!["x*y - 1".to_string(), "x - y".to_string()];
    for field in [
        Field::Prime(7),
        Field::Prime(65521),
        Field::Goldilocks,
        Field::Bn254Fr,
        Field::Bls12_381Fr,
    ] {
        let job = Solve {
            solver: &solver,
            variables: &variables,
            system: &system,
            limits: &limits,
        };
        let (status, _) = with_ring(field, 2, job).unwrap();
        let basis = match status {
            RunStatus::Complete(answer) | RunStatus::Verified(answer, _) => answer.basis.unwrap(),
            _ => panic!("no basis over {:?}", field),
        };
        assert_eq!(basis.len(), 2, "{:?}: {:?}", field, basis);
    }
}
