//! A ring chosen at run time: a coefficient field and a variable count that are values, served
//! by the one dispatch onto the const-generic types (#2392).

mod dispatch;
mod extension;
#[cfg(feature = "runtime-ring")]
mod ideal;
#[cfg(feature = "runtime-ring")]
mod ring;

pub use dispatch::{
    at_wide_width, at_width, with_field, with_ring, Field, FieldJob, RingError, RingJob,
    ServedField, GOLDILOCKS_MODULUS_DECIMAL, MAX_WIDE_WIDTH, MAX_WIDTH,
};
pub use extension::{
    is_a_sum, parse_expression, write_in_generator, ExpressionError, ExpressionProblem,
};
#[cfg(feature = "runtime-ring")]
pub use ideal::{IdealOptions, RingIdeal};
#[cfg(feature = "runtime-ring")]
pub use ring::{NameProblem, PolynomialRing, PolynomialRingError, RingElement};
