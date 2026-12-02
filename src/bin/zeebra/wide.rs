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

fn run_over<F: KnownOrder>(
    solver: &ZeebraSolver,
    problem: &Problem,
    limits: &Limits,
) -> Option<(RunStatus, Measurement)> {
    macro_rules! widths {
        ($($n:literal),+) => {
            match problem.variables.len() {
                $( $n => Some(solver.run_over::<$n, F>(
                    problem.variables,
                    problem.system,
                    problem.order,
                    problem.task,
                    limits,
                )), )+
                _ => None,
            }
        };
    }
    widths!(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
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
