//! Monomial-order conversion for zero-dimensional ideals, by the FGLM algorithm.
//!
//! A lex Gröbner basis is what solving needs and the most expensive one to compute directly. For a
//! zero-dimensional ideal, `R/I` is a finite-dimensional vector space, and FGLM converts a basis
//! under a cheaper order — grevlex, which M16 made F4's best — into the lex basis by linear
//! algebra over that space rather than by more Gröbner computation.
//!
//! The design, the measured baseline it is justified by, and the cases where conversion is the
//! wrong choice are in `docs/MILESTONE-FGLM-SOLVING.md`.

mod batch;
mod block_wiedemann;
mod border;
mod checkpoint;
mod control;
mod conversion;
mod crew;
mod dependence_team;
mod errors;
mod incremental_span;
mod isolated;
mod matrix_generator;
mod module_census;
mod multiplication;
mod options;
mod product_team;
mod quotient_algebra;
mod quotient_basis;
pub mod shape;
mod spectra;
mod statistics;
mod wiedemann;

/// Lexicographic bases from Singular, for the differential tests. Test-only: it is reference data,
/// not library code.
#[cfg(test)]
mod reference_bases;

pub use batch::{
    measure_border_reduction, BatchOverflow, BorderBatch, BorderBatchSize, BorderBatchStatistics,
    BorderReduction, ClosureRows,
};
pub use block_wiedemann::BlockWiedemannFallback;
pub use border::{BorderIndex, ColumnTarget};
pub use checkpoint::{
    fglm_to_lex_checkpointed, fglm_to_lex_resumable, FglmResumableError, WiedemannCheckpoint,
};
pub use control::{FglmControl, FglmStage, PARKED_CELLS_PER_WORKER, SAFE_POINT_STRIDE};
pub use conversion::{
    fglm_to_lex, fglm_to_lex_checked, fglm_to_lex_with_control, fglm_to_lex_with_options,
    is_grobner_basis,
};
pub use errors::FglmError;
pub use incremental_span::{Dependence, IncrementalSpan};
pub use isolated::{fglm_to_lex_with_isolated_factors, IsolatedFactorStatistics};
pub use module_census::{module_census, ModuleCensus};
pub use multiplication::MultiplicationOperator;
pub use options::{
    largest_quotient_dimension_within, ConversionStrategy, DenseOperatorRule, DependenceTeam,
    FglmOptions, OperatorConstruction, OperatorStorage, DEPENDENCE_TEAM_DIMENSION,
    DEPENDENCE_TEAM_NARROW_DIMENSION, RECOMMENDED_MAX_QUOTIENT_DIMENSION,
    RECOMMENDED_MAX_SPAN_ENTRIES,
};
pub use quotient_algebra::{QuotientAlgebra, QuotientStatistics};
pub use quotient_basis::{classify_ideal, krull_dimension, IdealClass, QuotientBasis};
pub use shape::{separating_variables, shape_lex_basis, shape_report, ShapeError, ShapeReport};
pub use spectra::{SpectralError, SpectralOptions, SpectralStatistics};
pub use statistics::{BorderStatistics, FglmMemory, FglmStageTimings, FglmStatistics};

#[cfg(test)]
pub(crate) use batch::closure_bytes;
pub(crate) use wiedemann::dimension_ceiling;
pub use wiedemann::{ConversionRoute, WiedemannFallback};

#[cfg(feature = "research-work")]
pub use batch::{measure_border_reduction_with, BorderReductionResult, BorderReductionTask};
