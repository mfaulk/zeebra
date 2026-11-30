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
// Compiled here only for its tests; `build.rs` is its one caller.
#[cfg(test)]
mod lab_registry;
mod peak_memory;
mod sha256;
mod shake128;
pub(crate) mod team;

pub use build_profile::build_profile;
pub use duplicates::contains_duplicates;
pub use isa_floor::{has_isa_floor, isa_floor};
pub use json::{Json, JsonError};
pub use peak_memory::peak_resident_bytes;
pub use sha256::{sha256_hex, Sha256};
pub use shake128::Shake128;
