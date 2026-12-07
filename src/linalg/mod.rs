//! Linear algebra over finite fields: dense matrices and vectors, and the elimination kernels the
//! Gröbner engines run on.
//!
//! Where each thing lives, so a new consumer finds the existing kernel before writing one:
//!
//! | Need | Module | Entry point |
//! |---|---|---|
//! | Dense matrix and vector arithmetic | `matrix`, `vector` | `Matrix`, `Vector` |
//! | Row echelon of a sparse matrix, backend chosen by density | `echelon` | `row_echelon_with`, `Backend` |
//! | Reduce rows against existing pivots | `echelon` | `reduce_rows_against_pivots_with` |
//! | Sparse rows and the sparse elimination F4 was built on | `sparse` | `SparseMatrix`, `SparseRow` |
//! | Dense rows, and a dense scratch row over sparse pivots | `dense` | `DenseRows`, `DenseAccumulator` |
//! | Word-lane elimination with delayed reduction, prime fields | `lane` | reached through a field's lane hook |
//! | Bit-packed elimination over GF(2) | `gf2` | chosen by F4's density dispatch |
//! | Elimination on several workers | `concurrent` | used by F4's parallel reduction |
//! | Textbook LU and Gauss-Jordan on a dense `Matrix` | `crout`, `gauss_jordan` | `crout_lu`, `gauss_jordan_elimination` |
//!
//! `Backend` chooses among sparse, dense and adaptive only. Which lane, the GF(2) path and the
//! worker count are chosen by the engines in `grobner::f4` and `grobner::sigf4`, not here.
//!
//! Not production: `blocked` is a prototype no engine calls, and `selective`, `work` and `multirow`
//! are research instruments behind their features.

pub mod blocked;
pub mod concurrent;
mod crout;
pub mod dense;
pub mod echelon;
#[cfg(feature = "research-multirow")]
pub mod multirow {
    //! Research-only multirow sparse pivot reuse (#715); not a production path.
    pub use super::dense::band::{
        census, mode, take_census, with_mode, Census, MatrixCensus, Mode,
    };
}
mod gauss_jordan;
pub mod gf2;
pub mod lane;
mod matrix;
mod pivots;
#[cfg(feature = "research-work")]
pub mod selective;
pub mod sparse;
mod vector;
mod vector_indexing;
mod vector_ops;
mod vector_scalar_ops;
#[cfg(feature = "research-work")]
pub mod work;

pub use crout::{crout_lu, crout_lu_pivoting};
pub use dense::{DenseAccumulator, DenseRows};
pub use echelon::{reduce_rows_against_pivots_with, row_echelon_with, Backend};
pub use gauss_jordan::gauss_jordan_elimination;
pub use matrix::*;
pub(crate) use pivots::PivotIndex;
pub use vector::{Vector, VectorParams};
