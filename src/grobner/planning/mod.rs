//! Deciding *how* to solve a system, and reporting what the decision cost.
//!
//! Separate from the solvers themselves, which keep their existing contracts exactly. Everything
//! here is either a diagnostic or an opt-in policy; nothing in `solve_zero_dimensional` changes
//! behaviour because this module exists.
//!
//! The split follows the knowledge boundary rather than the call graph. [`analysis`] is what can be
//! known before a Gröbner basis — counts and structure, with [`structure`] adding the
//! equation–variable incidence and the linear part, and [`support`] the monomial supports and
//! initial leading monomials, and [`mod@multigrading`] the exact multidegrees under a declared
//! block split, no dimension claims. Quotient dimension,
//! staircase shape, and therefore every real feasibility question are only answerable *after* a
//! basis exists, and a planner that forgets which side of that line it is on will infer dimension
//! from equation counts. §3.1 of `docs/research/resource-aware-solving-findings.md` is the argument.

pub mod analysis;
pub mod multigrading;
pub mod policy;
pub mod report;
pub mod structure;
pub mod support;

pub use analysis::{analyze, monomials_up_to_degree, SystemShape};
pub use multigrading::{
    multigrading, BlockSplit, BlockSplitError, GeneratorMultidegree, MultigradedStructure,
};
pub use policy::{solve_one_planned, PlanBudget, PlanObjective, PlannedSolveOptions, SolvePolicy};
pub use report::{Attempt, Choice, Opening, OutcomeClass, SolvePlan};
pub use structure::{
    incidence, linear_subsystem, scalar_substitutions, IncidenceComponent, IncidenceStructure,
    LinearSubsystem, ScalarSubstitution, DEFAULT_WIDTH_WORK,
};
pub use support::{
    leading_profile, support_profile, LeadingProfile, SupportProfile, DEFAULT_OVERLAP_WORK,
    DEFAULT_PAIR_SAMPLE,
};
