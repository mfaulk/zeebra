//! Hashing for monomial keys.
//!
//! Monomial-keyed maps are the representation of a sparse multivariate polynomial, so every
//! arithmetic operation hashes once per term. The keys are `[u32; N]` of small exponents and they
//! come from the caller's own polynomial system, never from the network: a caller who can choose
//! the monomials can already choose the ideal, so `SipHash-1-3`'s resistance to chosen keys buys
//! nothing here and costs more per key than the work it guards.

use std::{
    collections::{HashMap, HashSet},
    hash::{BuildHasher, Hasher},
};

use crate::poly::Monomial;

/// A map keyed by monomials, hashed the cheap way. See [`MonomialHasher`].
pub type MonomialMap<const N: usize, V> = HashMap<Monomial<N>, V, BuildMonomialHasher>;

/// A set of monomials, hashed the cheap way. See [`MonomialHasher`].
pub type MonomialSet<const N: usize> = HashSet<Monomial<N>, BuildMonomialHasher>;

/// A multiplicative hash over machine words, for keys that are a handful of integers.
///
/// The construction is the one `rustc` uses for its own interned-key maps: rotate, xor the next
/// word in, multiply by an odd constant.
#[derive(Clone, Copy, Debug, Default)]
pub struct MonomialHasher {
    hash: u64,
}

/// An odd 64-bit constant with a well-mixed bit pattern, from `rustc`'s `FxHasher`.
const HASH_MULTIPLIER: u64 = 0x517c_c1b7_2722_0a95;

impl MonomialHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(HASH_MULTIPLIER);
    }
}

impl Hasher for MonomialHasher {
    /// Eight bytes at a time.
    ///
    /// This is the path a monomial actually takes: `[u32; N]` hashes through the standard library's
    /// `hash_slice` for integers, which hands the whole exponent array over as one byte slice. A
    /// byte-at-a-time loop here turns a 28-byte key into 28 rounds and was measured to be *slower*
    /// than the SipHash it replaced.
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        // `as_chunks` rather than `chunks_exact`: the chunk size is a constant, so the array
        // length is known to the compiler and `from_le_bytes` needs no fallible conversion.
        let (words, tail) = bytes.as_chunks::<8>();
        for word in words {
            self.add(u64::from_le_bytes(*word));
        }
        if !tail.is_empty() {
            let mut padded = [0u8; 8];
            padded[..tail.len()].copy_from_slice(tail);
            self.add(u64::from_le_bytes(padded));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    /// The accumulator, with its high entropy folded down.
    ///
    /// The fold is not optional. A multiplicative accumulator leaves the *low* bits of the product
    /// depending only on the low bits of the inputs, and `hashbrown` takes the bucket index from
    /// exactly those bits — so returning the accumulator raw makes small exponent vectors collide
    /// in droves. Measured, it doubled the cost of the stage it was meant to cheapen. The finalizer
    /// is `splitmix64`'s: two shifts and a multiply.
    #[inline]
    fn finish(&self) -> u64 {
        let mut hash = self.hash;
        hash ^= hash >> 32;
        hash = hash.wrapping_mul(0xd6e8_feb8_6659_fd93);
        hash ^= hash >> 32;
        hash
    }
}

/// Builds a [`MonomialHasher`].
///
/// Unlike `RandomState` this carries no per-process seed, so the iteration order of a
/// [`MonomialMap`] is a function of its keys alone. Callers that must not depend on iteration
/// order still must not: see `SparseMultiPoly::leading_term`, which sorts.
#[derive(Clone, Copy, Debug, Default)]
pub struct BuildMonomialHasher;

impl BuildHasher for BuildMonomialHasher {
    type Hasher = MonomialHasher;

    #[inline]
    fn build_hasher(&self) -> MonomialHasher {
        MonomialHasher::default()
    }
}

#[cfg(test)]
mod tests {
    use super::{BuildMonomialHasher, MonomialMap, MonomialSet};
    use crate::{
        test_support::hash_spread::{assert_spreads_like_a_uniform_hash, hash_of},
        Monomial,
    };
    use std::hash::BuildHasher;

    /// Equal monomials hash equally, which is the only thing `Hash` actually requires.
    #[test]
    fn test_equal_monomials_hash_equally() {
        for a in 0..8u32 {
            for b in 0..8u32 {
                let monomial = Monomial::<4>::new(&[a, b, (a + b) % 5, 0]);
                let rebuilt = Monomial::<4>::new(monomial.exponents());
                assert_eq!(hash_of(&monomial), hash_of(&rebuilt));
            }
        }
    }

    /// The hash is a function of the key alone: two independently built builders agree, which is
    /// what `RandomState` does not promise and what makes map iteration order reproducible.
    #[test]
    fn test_hash_is_seed_independent() {
        let monomial = Monomial::<6>::new(&[3, 0, 1, 4, 1, 5]);
        let one = BuildMonomialHasher;
        let another = BuildMonomialHasher;
        assert_eq!(one.hash_one(monomial), another.hash_one(monomial));
    }

    /// Exponent order matters: x^2*y and x*y^2 are different keys and hash differently.
    #[test]
    fn test_permuted_exponents_hash_differently() {
        assert_ne!(
            hash_of(&Monomial::<3>::new(&[2, 1, 0])),
            hash_of(&Monomial::<3>::new(&[1, 2, 0]))
        );
        assert_ne!(
            hash_of(&Monomial::<3>::new(&[0, 0, 1])),
            hash_of(&Monomial::<3>::new(&[1, 0, 0]))
        );
    }

    /// A `MonomialMap` round-trips: insert, lookup by an equal-but-rebuilt key, overwrite, remove.
    #[test]
    fn test_monomial_map_round_trips() {
        let mut map: MonomialMap<5, u64> = MonomialMap::default();
        let keys: Vec<Monomial<5>> = (0..64)
            .map(|i| Monomial::new(&[i % 7, i / 7, (i * 3) % 5, 0, i % 2]))
            .collect();
        for (index, key) in keys.iter().enumerate() {
            map.insert(*key, index as u64);
        }
        for (index, key) in keys.iter().enumerate() {
            let rebuilt = Monomial::<5>::new(key.exponents());
            assert_eq!(map.get(&rebuilt), Some(&(index as u64)));
        }
        assert_eq!(map.len(), keys.len());
        map.insert(keys[3], 999);
        assert_eq!(map.len(), keys.len());
        assert_eq!(map.get(&keys[3]), Some(&999));
        assert_eq!(map.remove(&keys[3]), Some(999));
        assert_eq!(map.get(&keys[3]), None);
        assert_eq!(map.len(), keys.len() - 1);
    }

    /// A `MonomialSet` deduplicates equal monomials and keeps distinct ones apart.
    #[test]
    fn test_monomial_set_deduplicates() {
        let mut set: MonomialSet<4> = MonomialSet::default();
        for i in 0..32u32 {
            set.insert(Monomial::new(&[i % 4, i / 4, 0, 1]));
            set.insert(Monomial::new(&[i % 4, i / 4, 0, 1]));
        }
        assert_eq!(set.len(), 32);
        assert!(set.contains(&Monomial::new(&[3, 7, 0, 1])));
        assert!(!set.contains(&Monomial::new(&[3, 7, 1, 1])));
    }

    /// Check bucket spread over the exponent shapes the crate uses: the dense simplex of total degree <= d,
    /// for arities from 2 to 12, which is where a weak-avalanche hash loses.
    #[test]
    fn test_bucket_spread_on_dense_simplices() {
        fn check<const N: usize>(degree: u32) {
            let mut exponents = [0u32; N];
            let mut support: Vec<Monomial<N>> = Vec::new();
            fill_simplex::<N>(0, degree, &mut exponents, &mut support);
            assert_spreads_like_a_uniform_hash(
                &support,
                &format!("degree-{degree} simplex in {N}"),
            );
        }

        fn fill_simplex<const N: usize>(
            index: usize,
            remaining: u32,
            exponents: &mut [u32; N],
            support: &mut Vec<Monomial<N>>,
        ) {
            if index == N {
                support.push(Monomial::new(exponents));
                return;
            }
            for e in 0..=remaining {
                exponents[index] = e;
                fill_simplex::<N>(index + 1, remaining - e, exponents, support);
            }
            exponents[index] = 0;
        }

        check::<2>(40);
        check::<3>(14);
        check::<4>(9);
        check::<6>(6);
        check::<8>(4);
        check::<12>(3);
    }
}
