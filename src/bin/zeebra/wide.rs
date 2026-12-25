//! The fields past the runtime prime's range that this binary compiles: Goldilocks and the
//! pairing-curve scalar fields (#1345).
//!
//! The binary dispatches on the modulus written out in decimal, because a 255-bit characteristic
//! does not fit the `u64` an [`Instance`](zeebra::grobner::external::Instance) carries.

use zeebra::fields::{
    Bls12_381Fr, Bn254Fr, Zp18446744069414584321, BLS12_381_FR_MODULUS_DECIMAL,
    BN254_FR_MODULUS_DECIMAL,
};
use zeebra::grobner::external::{Limits, Measurement, RunStatus, Task, ZeebraSolver};
use zeebra::ring::{at_width, RingJob};
use zeebra::{KnownOrder, MonomialOrder};

/// Goldilocks, `2^64 - 2^32 + 1`.
const GOLDILOCKS_DECIMAL: &str = "18446744069414584321";

/// Each compiled wide field: its name and its modulus.
pub const FIELDS: [(&str, &str); 3] = [
    ("Goldilocks", GOLDILOCKS_DECIMAL),
    ("BN254 scalar field", BN254_FR_MODULUS_DECIMAL),
    ("BLS12-381 scalar field", BLS12_381_FR_MODULUS_DECIMAL),
];

/// The most variables a wide field is served at.
///
/// Each (field, width) pair is a copy of F4 and FGLM, so the range is shorter than the runtime
/// prime's 14.
pub const MAX_WIDTH: usize = 10;

/// A system and what to compute from it, with no field attached.
pub struct Problem<'a> {
    pub variables: &'a [String],
    pub system: &'a [String],
    pub order: MonomialOrder,
    pub task: Task,
}

struct Solve<'a> {
    solver: &'a ZeebraSolver,
    problem: &'a Problem<'a>,
    limits: &'a Limits,
}

impl RingJob for Solve<'_> {
    type Output = (RunStatus, Measurement);

    fn run<const N: usize, const M: usize, F: KnownOrder>(self) -> Self::Output {
        self.solver.run_over::<N, F>(
            self.problem.variables,
            self.problem.system,
            self.problem.order,
            self.problem.task,
            self.limits,
        )
    }
}

fn run_over<F: KnownOrder>(
    solver: &ZeebraSolver,
    problem: &Problem,
    limits: &Limits,
) -> Option<(RunStatus, Measurement)> {
    let job = Solve {
        solver,
        problem,
        limits,
    };
    at_width::<F, _>(problem.variables.len(), MAX_WIDTH, job)
}

/// Solve over the wide field of this `modulus`, or `None` if the pair is not compiled.
pub fn run(
    solver: &ZeebraSolver,
    modulus: &str,
    problem: &Problem,
    limits: &Limits,
) -> Option<(RunStatus, Measurement)> {
    match modulus {
        GOLDILOCKS_DECIMAL => run_over::<Zp18446744069414584321>(solver, problem, limits),
        BN254_FR_MODULUS_DECIMAL => run_over::<Bn254Fr>(solver, problem, limits),
        BLS12_381_FR_MODULUS_DECIMAL => run_over::<Bls12_381Fr>(solver, problem, limits),
        _ => None,
    }
}
