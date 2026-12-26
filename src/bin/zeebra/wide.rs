//! The fields past the runtime prime's range that this binary compiles: Goldilocks and the
//! pairing-curve scalar fields (#1345).
//!
//! The binary dispatches on the modulus written out in decimal, because a 255-bit characteristic
//! does not fit the `u64` an [`Instance`](zeebra::grobner::external::Instance) carries.

use zeebra::fields::{BLS12_381_FR_MODULUS_DECIMAL, BN254_FR_MODULUS_DECIMAL};
use zeebra::grobner::external::{Limits, Measurement, RunStatus, Task, ZeebraSolver};
use zeebra::runtime_ring::{
    with_ring, Field, RingError, RingJob, ServedField, GOLDILOCKS_MODULUS_DECIMAL, MAX_WIDE_WIDTH,
};
use zeebra::MonomialOrder;

/// The most variables a wide field is served at.
///
/// Each (field, width) pair is a copy of F4 and FGLM, so the range is shorter than the runtime
/// prime's 14.
pub const MAX_WIDTH: usize = MAX_WIDE_WIDTH;

/// Each compiled wide field: its name and its modulus.
pub const FIELDS: [(&str, &str); 3] = [
    ("Goldilocks", GOLDILOCKS_MODULUS_DECIMAL),
    ("BN254 scalar field", BN254_FR_MODULUS_DECIMAL),
    ("BLS12-381 scalar field", BLS12_381_FR_MODULUS_DECIMAL),
];

/// A system and what to compute from it, with no field attached.
pub struct Problem<'a> {
    pub variables: &'a [String],
    pub system: &'a [String],
    pub order: MonomialOrder,
    pub task: Task,
}

/// The solver's own entry point at the width and field the dispatch picks.
struct Solve<'a> {
    solver: &'a ZeebraSolver,
    problem: &'a Problem<'a>,
    limits: &'a Limits,
}

impl RingJob for Solve<'_> {
    type Output = (RunStatus, Measurement);

    fn run<const N: usize, const M: usize, F: ServedField>(self) -> Self::Output {
        self.solver.run_over::<N, F>(
            self.problem.variables,
            self.problem.system,
            self.problem.order,
            self.problem.task,
            self.limits,
        )
    }
}

/// Solve over `field` at the width of the problem, through the library's one dispatch.
pub fn run_in(
    field: Field,
    solver: &ZeebraSolver,
    problem: &Problem,
    limits: &Limits,
) -> Result<(RunStatus, Measurement), RingError> {
    let job = Solve {
        solver,
        problem,
        limits,
    };
    with_ring(field, problem.variables.len(), job)
}

/// Solve over the wide field of this `modulus`, or `None` if the pair is not compiled.
pub fn run(
    solver: &ZeebraSolver,
    modulus: &str,
    problem: &Problem,
    limits: &Limits,
) -> Option<(RunStatus, Measurement)> {
    let field = Field::from_decimal(modulus).filter(|field| Field::WIDE.contains(field))?;
    run_in(field, solver, problem, limits).ok()
}
