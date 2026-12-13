use crate::{BuildMonomialHasher, Monomial};
use std::hash::BuildHasher;

pub(crate) fn hash_of<const N: usize>(monomial: &Monomial<N>) -> u64 {
    BuildMonomialHasher.hash_one(monomial)
}

/// The occupied-bucket count and the longest bucket load, for a table sized as `hashbrown`
/// would size one holding these keys, with the number of buckets a uniform hash would be
/// expected to occupy.
///
/// The expectation is analytic rather than measured against `RandomState`. SipHash is seeded
/// per process, so its own bucket count moves from run to run and an assertion against it is a
/// random assertion: on a 35-monomial support it read 22 buckets against 26 one run and passed
/// the next.
fn bucket_profile(hashes: &[u64]) -> (usize, usize, f64) {
    let capacity = (hashes.len() * 8 / 7 + 1).next_power_of_two();
    let mut loads = vec![0usize; capacity];
    for hash in hashes {
        loads[(*hash as usize) & (capacity - 1)] += 1;
    }
    let expected =
        capacity as f64 * (1.0 - (1.0 - 1.0 / capacity as f64).powi(hashes.len() as i32));
    (
        loads.iter().filter(|load| **load > 0).count(),
        loads.iter().copied().max().unwrap_or(0),
        expected,
    )
}

/// The deepest bucket tolerated. A uniform hash's worst bucket at these table loads is around
/// five and has been observed at seven; what this catches is the hash without its finalizer,
/// whose low bits barely move and which clusters by orders of magnitude, not by a slot.
const MAX_BUCKET_LOAD: usize = 10;

/// No full-width collisions, bucket occupancy within a tenth of a uniform hash's expectation,
/// and no bucket deeper than [`MAX_BUCKET_LOAD`].
pub(crate) fn assert_spreads_like_a_uniform_hash<const N: usize>(
    support: &[Monomial<N>],
    what: &str,
) {
    let hashes: Vec<u64> = support.iter().map(hash_of).collect();
    assert_eq!(
        hashes
            .iter()
            .copied()
            .collect::<std::collections::HashSet<u64>>()
            .len(),
        support.len(),
        "{what}: full-width hash collision over {} monomials",
        support.len()
    );

    let (occupied, longest, expected) = bucket_profile(&hashes);
    assert!(
        occupied as f64 >= 0.9 * expected,
        "{what}: {occupied} buckets occupied of the {expected:.0} a uniform hash would fill"
    );
    assert!(
        longest <= MAX_BUCKET_LOAD,
        "{what}: longest bucket {longest}, above {MAX_BUCKET_LOAD}"
    );
}
