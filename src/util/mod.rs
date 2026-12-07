//! Helpers shared across the crate that are not algebra. Check here before writing another.
//!
//! - Measurement records: `Json` (integer-only, insertion-ordered), `build_profile` and
//!   `isa_floor` (how this artifact was built), `peak_resident_bytes`, `resident_bytes`.
//! - Instance identity and seeded generation: `Sha256`, `sha256_hex`, `Shake128`.
//! - Worker threads: `team` (crate-private), a scoped team joined before its call returns.
//! - Operator boilerplate: the `impl_*_variants!` macros derive the by-value and by-reference
//!   forms of an arithmetic operator from one implementation.

mod build_profile;
mod duplicates;
mod impl_add_variants;
mod impl_div_variants;
mod impl_left_scalar_mul;
mod impl_mul_variants;
mod impl_rem_variants;
mod impl_sub_variants;
mod isa_floor;
mod json;
mod peak_memory;
mod sha256;
mod shake128;
pub(crate) mod team;

pub use build_profile::build_profile;
pub use duplicates::contains_duplicates;
pub use isa_floor::{has_isa_floor, isa_floor};
pub use json::{Json, JsonError};
pub use peak_memory::{peak_resident_bytes, resident_bytes};
pub use sha256::{sha256_hex, Sha256};
pub use shake128::Shake128;
