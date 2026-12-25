//! A ring chosen at run time: a coefficient field and a variable count that are values, served
//! by the one dispatch onto the const-generic types (#2392).

mod dispatch;

pub use dispatch::{
    at_wide_width, at_width, with_field, with_ring, Field, FieldJob, RingError, RingJob,
    GOLDILOCKS_MODULUS_DECIMAL, MAX_WIDE_WIDTH, MAX_WIDTH,
};
