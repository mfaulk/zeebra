//! Forward elimination over a prime field in machine-word lanes with delayed reduction (#945,
//! #1183, #1408).
//!
//! A cell holds the field's raw representative, possibly unreduced. Multiplying a raw pivot entry
//! by a canonical multiplier gives the raw form of the product in both canonical and Montgomery
//! representations, so a row operation is integer multiply-adds with no modular reduction.
//!
//! Three widths share the kernels:
//!
//! - the small lane (#945), for primes up to [`MAX_LANE_PRIME`]: `u16` pivot values, `u32` cells;
//! - the 31-bit lane (#1183), for primes up to [`MAX_LANE31_PRIME`]: `u32` pivot values, `u64`
//!   cells. Mersenne31, BabyBear and KoalaBear are in range;
//! - the 64-bit lane (#1408), for primes below 2^64: `u64` pivot values, `u128` cells. Goldilocks
//!   and 2^64 - 59 are in range.
//!
//! A fourth, for 4-limb Montgomery primes, is its own kernel in [`wide`] and not a [`Lane`].
//!
//! Invariant of the two narrow lanes: every cell is below `bound`, a multiple of `p` with
//! `bound + (p - 1)^2` inside the cell and `bound >= (p - 1)^2`. One branchless conditional
//! subtract per product restores it. When `p + columns * (p - 1)^2` fits the cell, which holds for
//! GF(31) at any realistic width, the subtract is compiled out. The proof for every admitted prime
//! is in `docs/research/31-bit-lane.md`.
//!
//! The 64-bit lane has no invariant beyond the type, and its accumulation count is unbounded. With
//! `K = 2^128 mod p`:
//!
//! - a cell is any `u128` congruent to the entry's raw representative;
//! - a product `raw(v) * (p - f)`, `raw(v) <= p - 1` and `f` canonical in `[1, p - 1]`, is at most
//!   `(p - 1)^2`;
//! - when `cell + product` carries out of 128 bits, the true sum is the wrapped `sum + 2^128`, so
//!   adding `K` restores the congruence. The wrapped sum is at most
//!   `(2^128 - 1) + (p - 1)^2 - 2^128 = (p - 1)^2 - 1`, and `(p - 1)^2 - 1 + K < p^2 < 2^128`
//!   because `K < p`, so the correction never carries a second time;
//! - a read reduces the whole `u128` modulo `p` once per column, by the field's own `fold`.
//!
//! Pivots are stored dense from just after their lead to their tail once their span density
//! reaches [`LaneKernel::dense_percent`], and sparse otherwise. The output matches
//! [`crate::linalg::reduce_rows_against_pivots_with`] entry for entry; `peak_nonzeros` is sampled
//! at row boundaries only.

use crate::{
    linalg::{
        sparse::{EliminationStatistics, SparseMatrix, SparseRow},
        Halt, Stop,
    },
    FiniteField,
};

/// The largest prime the small lane accepts: above it, `2 (p - 1)^2 + p` overflows a `u32`.
pub const MAX_LANE_PRIME: u32 = 46_337;

/// The largest prime the 31-bit lane accepts, 2^31 - 1. `2 (p - 1)^2 + p` stays below 2^63.
pub const MAX_LANE31_PRIME: u32 = (1 << 31) - 1;

/// The smallest prime a field offers the 64-bit lane for, 2^32: below it the 31-bit lane's or the
/// field's own `u64` products are cheaper. [`Lane::new_64`] itself is exact from 2 up.
pub const MIN_LANE64_PRIME: u64 = 1 << 32;

/// The largest prime the byte lane accepts with `u32` cells (#1792): its values fit a byte.
pub const MAX_BYTE_PRIME: u32 = 251;

/// The largest prime the byte lane accepts with `u16` cells: above it, `2 (p - 1)^2 + p`
/// overflows a `u16`.
pub const MAX_BYTE16_PRIME: u32 = 181;

/// The cell width of a byte lane (#1792's prototype; [`Lane::byte_for`]). Values are `u8` in both.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteCells {
    /// `u16` cells with a conditional subtract per product, up to [`MAX_BYTE16_PRIME`].
    U16,
    /// `u32` cells, up to [`MAX_BYTE_PRIME`]; at GF(31) the subtract is compiled out.
    U32,
}

pub(crate) mod annihilator;
mod band;
#[cfg(feature = "research-fused-band")]
pub mod fused;
pub mod wide;

#[cfg(test)]
pub(crate) use band::FORCE_PORTABLE as FORCE_PORTABLE_BAND;
pub(crate) use band::{BandLead, BandRow, LaneBand, BAND_ROWS, MAX_BAND_ROWS};

const NONE: u32 = u32::MAX;

/// Which pair of widths a lane computes in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Small,
    ThirtyOne,
    SixtyFour,
    /// `u8` values, `u32` cells (#1792).
    Byte,
    /// `u8` values, `u16` cells (#1792).
    Byte16,
}

/// The maps between a field element and its residue of width `R`.
struct Conversions<F, R> {
    raw: fn(&F) -> R,
    element: fn(R) -> F,
    canonical: fn(&F) -> R,
}

impl<F, R> Clone for Conversions<F, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F, R> Copy for Conversions<F, R> {}

impl<F, R> Conversions<F, R> {
    /// The other width's maps, never called: a lane computes in one width.
    fn absent() -> Self {
        Self {
            raw: |_: &F| -> R { unreachable!("a conversion of the lane's other width") },
            element: |_: R| -> F { unreachable!("a conversion of the lane's other width") },
            canonical: |_: &F| -> R { unreachable!("a conversion of the lane's other width") },
        }
    }
}

/// A prime field viewed as machine-word lanes. Selected through [`super::dispatch::LaneOptions`].
pub struct Lane<F> {
    modulus: u64,
    kind: Kind,
    /// The narrow lanes' cell bound, a multiple of `modulus`. The 64-bit lane's `K = 2^128 mod p`.
    bound: u64,
    /// Small lane: Lemire's `2^64 / p`, rounded up. 31-bit lane: Barrett's `(2^64 - 1) / p`.
    magic: u64,
    /// The narrow lanes' maps.
    narrow: Conversions<F, u32>,
    /// The 64-bit lane's maps.
    wide: Conversions<F, u64>,
    /// The 64-bit lane's read: `t mod p` for every `t`.
    fold: fn(u128) -> u64,
    /// The maps are `F::word_representation`'s, so a kernel may call that map statically.
    field_maps: bool,
}

impl<F> Clone for Lane<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for Lane<F> {}

impl<F> std::fmt::Debug for Lane<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Lane")
            .field("modulus", &self.modulus)
            .field("kind", &self.kind)
            .finish()
    }
}

/// The 64-bit lane's read in a narrow lane, never called.
fn no_fold(_: u128) -> u64 {
    unreachable!("a 64-bit read in a narrow lane")
}

impl<F> Lane<F> {
    pub(crate) fn is_31_bit(&self) -> bool {
        self.kind == Kind::ThirtyOne
    }

    /// This lane, declaring its maps the ones `F::word_representation` offers.
    pub(crate) fn with_field_maps(self) -> Self {
        Self {
            field_maps: true,
            ..self
        }
    }

    /// A small lane for the prime `modulus`, or `None` above [`MAX_LANE_PRIME`].
    ///
    /// `raw` and `element` must be inverse bijections on `[0, modulus)`, linear in the sense that
    /// `raw(a * b) == raw(a) * canonical(b) mod modulus`.
    pub fn new(
        modulus: u32,
        raw: fn(&F) -> u32,
        element: fn(u32) -> F,
        canonical: fn(&F) -> u32,
    ) -> Option<Self> {
        if !(2..=MAX_LANE_PRIME).contains(&modulus) {
            return None;
        }
        let square = (modulus - 1) * (modulus - 1);
        let bound = (u32::MAX - square) / modulus * modulus;
        debug_assert!(bound >= square);
        Some(Self {
            modulus: u64::from(modulus),
            kind: Kind::Small,
            bound: u64::from(bound),
            magic: u64::MAX / u64::from(modulus) + 1,
            narrow: Conversions {
                raw,
                element,
                canonical,
            },
            wide: Conversions::absent(),
            fold: no_fold,
            field_maps: false,
        })
    }

    /// A byte lane for the prime `modulus` with `cells`, or `None` above that width's largest
    /// prime ([`MAX_BYTE_PRIME`], [`MAX_BYTE16_PRIME`]). The conversions are as for [`Self::new`].
    ///
    /// #1792's prototype: no dispatcher offers it, so only a caller that asks for it runs in it.
    pub fn new_byte(
        modulus: u32,
        raw: fn(&F) -> u32,
        element: fn(u32) -> F,
        canonical: fn(&F) -> u32,
        cells: ByteCells,
    ) -> Option<Self> {
        let (kind, largest, ceiling) = match cells {
            ByteCells::U32 => (Kind::Byte, MAX_BYTE_PRIME, u32::MAX),
            ByteCells::U16 => (Kind::Byte16, MAX_BYTE16_PRIME, u32::from(u16::MAX)),
        };
        if !(2..=largest).contains(&modulus) {
            return None;
        }
        let square = (modulus - 1) * (modulus - 1);
        let bound = (ceiling - square) / modulus * modulus;
        debug_assert!(bound >= square);
        Some(Self {
            modulus: u64::from(modulus),
            kind,
            bound: u64::from(bound),
            magic: u64::MAX / u64::from(modulus) + 1,
            narrow: Conversions {
                raw,
                element,
                canonical,
            },
            wide: Conversions::absent(),
            fold: no_fold,
            field_maps: false,
        })
    }

    /// The byte lane of `F` with `cells`, or `None` if `F` has no small-word representation in
    /// that width's range.
    pub fn byte_for(cells: ByteCells) -> Option<Self>
    where
        F: FiniteField,
    {
        match F::word_representation()? {
            crate::fields::WordRepresentation::U32 {
                modulus,
                small: true,
                raw,
                element,
                canonical,
            } => Self::new_byte(modulus, raw, element, canonical, cells),
            _ => None,
        }
    }

    /// A 31-bit lane for the prime `modulus`, or `None` above [`MAX_LANE31_PRIME`]. The
    /// conversions are as for [`Self::new`].
    ///
    /// Any `modulus` from 2 up is exact here; the dispatcher offers it only above
    /// [`MAX_LANE_PRIME`], so a field has at most one lane.
    pub fn new_31(
        modulus: u32,
        raw: fn(&F) -> u32,
        element: fn(u32) -> F,
        canonical: fn(&F) -> u32,
    ) -> Option<Self> {
        if !(2..=MAX_LANE31_PRIME).contains(&modulus) {
            return None;
        }
        let p = u64::from(modulus);
        let square = (p - 1) * (p - 1);
        let bound = (u64::MAX - square) / p * p;
        debug_assert!(bound >= square);
        Some(Self {
            modulus: p,
            kind: Kind::ThirtyOne,
            bound,
            magic: u64::MAX / p,
            narrow: Conversions {
                raw,
                element,
                canonical,
            },
            wide: Conversions::absent(),
            fold: no_fold,
            field_maps: false,
        })
    }

    /// A 64-bit lane for the prime `modulus`, or `None` below 2. The conversions are as for
    /// [`Self::new`], and `fold(t)` must be `t mod modulus` for every `u128` `t`: it reads a cell.
    ///
    /// Any `modulus` from 2 up is exact here; the dispatcher offers it only from
    /// [`MIN_LANE64_PRIME`], so a field has at most one lane.
    pub fn new_64(
        modulus: u64,
        raw: fn(&F) -> u64,
        element: fn(u64) -> F,
        canonical: fn(&F) -> u64,
        fold: fn(u128) -> u64,
    ) -> Option<Self> {
        if modulus < 2 {
            return None;
        }
        let p = u128::from(modulus);
        let r = (1u128 << 64) % p;
        Some(Self {
            modulus,
            kind: Kind::SixtyFour,
            bound: (r * r % p) as u64,
            magic: 0,
            narrow: Conversions::absent(),
            wide: Conversions {
                raw,
                element,
                canonical,
            },
            fold,
            field_maps: false,
        })
    }

    /// The prime.
    pub fn modulus(&self) -> u64 {
        self.modulus
    }

    /// The narrow lanes' cell bound, or the 64-bit lane's `K`. For #1572's standalone screen
    /// (`examples/sparse_arm_screen`); not an API.
    #[doc(hidden)]
    pub fn cell_bound(&self) -> u64 {
        self.bound
    }

    /// The canonical representative of `x`, in `[0, p)`.
    pub fn canonical(&self, x: &F) -> u64 {
        match self.kind {
            Kind::SixtyFour => (self.wide.canonical)(x),
            Kind::Small | Kind::ThirtyOne | Kind::Byte | Kind::Byte16 => {
                u64::from((self.narrow.canonical)(x))
            }
        }
    }

    /// The storage policy for this lane's rows: [`LaneKernel::default`] in the narrow lanes. A
    /// 64-bit lane's pivot goes dense only from [`LaneKernel::DENSE_PERCENT_64`] of its span, and a
    /// `u16`-cell byte lane's from [`LaneKernel::DENSE_PERCENT_BYTE16`].
    pub fn kernel(&self) -> LaneKernel {
        match self.kind {
            Kind::Small | Kind::ThirtyOne | Kind::Byte => LaneKernel::default(),
            Kind::Byte16 => LaneKernel {
                dense_percent: LaneKernel::DENSE_PERCENT_BYTE16,
            },
            Kind::SixtyFour => LaneKernel {
                dense_percent: LaneKernel::DENSE_PERCENT_64,
            },
        }
    }

    /// Whether a [`LaneBand`] reduces in this lane (#1607): the 31-bit lane only.
    pub(crate) fn bands(&self) -> bool {
        self.kind == Kind::ThirtyOne
    }

    /// Bytes one working-row cell takes: 4 in the small lane, 8 in the 31-bit lane, 16 in the
    /// 64-bit lane, 4 or 2 in a byte lane.
    pub fn cell_bytes(&self) -> usize {
        match self.kind {
            Kind::Small | Kind::Byte => size_of::<u32>(),
            Kind::Byte16 => size_of::<u16>(),
            Kind::ThirtyOne => size_of::<u64>(),
            Kind::SixtyFour => size_of::<u128>(),
        }
    }

    /// `x mod p` by Lemire's multiply-high, exact for every `u32`. Small and byte lanes only.
    #[inline(always)]
    fn reduce(&self, x: u32) -> u32 {
        let low = self.magic.wrapping_mul(u64::from(x));
        ((u128::from(low) * u128::from(self.modulus)) >> 64) as u32
    }

    /// `x mod p` by Barrett reduction, exact for every `u64`. 31-bit lane only.
    ///
    /// With `m = floor((2^64 - 1) / p) >= 2^64 / p - 1`, the quotient estimate
    /// `q = floor(x m / 2^64)` is at most `floor(x / p)` and above `x / p - 2`, so `x - q p` is
    /// below `2p` and one subtract finishes.
    #[inline(always)]
    fn reduce_wide(&self, x: u64) -> u32 {
        let p = self.modulus;
        let q = ((u128::from(x) * u128::from(self.magic)) >> 64) as u64;
        let r = x - q * p;
        (if r >= p { r - p } else { r }) as u32
    }

    /// Whether `columns` row operations on one cell could leave the cell's width. Never in the
    /// 64-bit lane, whose carry correction is unconditional.
    fn needs_correction(&self, columns: usize) -> bool {
        let ceiling = match self.kind {
            Kind::Small | Kind::Byte => u128::from(u32::MAX),
            Kind::Byte16 => u128::from(u16::MAX),
            Kind::ThirtyOne => u128::from(u64::MAX),
            Kind::SixtyFour => return false,
        };
        let square = u128::from(self.modulus - 1).pow(2);
        (columns as u128)
            .checked_mul(square)
            .and_then(|total| total.checked_add(u128::from(self.modulus)))
            .is_none_or(|total| total > ceiling)
    }
}

/// One pivot row, its unit lead omitted, with values of width `V`.
#[derive(Clone, Debug)]
enum Pivot<V> {
    Sparse { columns: Vec<u32>, values: Vec<V> },
    Dense { start: u32, values: Vec<V> },
}

impl<V: Copy + Default + Eq> Pivot<V> {
    fn empty() -> Self {
        Pivot::Sparse {
            columns: Vec::new(),
            values: Vec::new(),
        }
    }

    fn tail(&self) -> usize {
        match self {
            Pivot::Sparse { columns, .. } => columns.last().map_or(0, |&c| c as usize + 1),
            Pivot::Dense { start, values } => *start as usize + values.len(),
        }
    }

    /// `(column, raw)` for every stored nonzero, in column order.
    fn entries(&self) -> Box<dyn Iterator<Item = (usize, V)> + '_> {
        match self {
            Pivot::Sparse { columns, values } => {
                Box::new(columns.iter().zip(values).map(|(&c, &v)| (c as usize, v)))
            }
            Pivot::Dense { start, values } => Box::new(
                values
                    .iter()
                    .enumerate()
                    .filter(|(_, &v)| v != V::default())
                    .map(move |(k, &v)| (*start as usize + k, v)),
            ),
        }
    }

    /// Bytes the pivot holds on the heap.
    fn bytes(&self) -> usize {
        match self {
            Pivot::Sparse { columns, values } => {
                columns.len() * size_of::<u32>() + values.len() * size_of::<V>()
            }
            Pivot::Dense { values, .. } => values.len() * size_of::<V>(),
        }
    }
}

/// A [`LaneRow`]'s body in its lane's width.
#[derive(Clone, Debug)]
enum Body<F> {
    Small(Pivot<u16>),
    Byte(Pivot<u8>),
    ThirtyOne(Pivot<u32>),
    SixtyFour(Pivot<u64>),
    Shared31(Shared31<F>),
}

/// A lane's widths and the arithmetic between them; the kernels are generic over it.
trait Word {
    /// A pivot value, below `p`.
    type Value: Copy + Default + Eq + std::fmt::Debug;
    /// A working-row cell: below the lane's bound in a narrow lane, any value in the 64-bit lane.
    type Cell: Copy + Default + Eq;
    /// A residue or multiplier, below `p`.
    type Residue: Copy + Default + Eq + From<u32>;

    fn raw<F>(lane: &Lane<F>, x: &F) -> Self::Residue;
    fn element<F>(lane: &Lane<F>, raw: Self::Residue) -> F;
    fn canonical<F>(lane: &Lane<F>, x: &F) -> Self::Residue;
    fn value(raw: Self::Residue) -> Self::Value;
    fn residue(value: Self::Value) -> Self::Residue;
    fn cell(raw: Self::Residue) -> Self::Cell;
    /// What [`Self::step`] takes as `bound`: the narrow lanes' bound, or the 64-bit lane's `K`.
    fn bound<F>(lane: &Lane<F>) -> Self::Cell;
    /// `x mod p`.
    fn reduce<F>(lane: &Lane<F>, x: Self::Cell) -> Self::Residue;
    /// `a b mod p` for `a, b < p`.
    fn product<F>(lane: &Lane<F>, a: Self::Residue, b: Self::Residue) -> Self::Residue;
    /// `p - canonical(element(raw))`, the multiplier that cancels a nonzero `raw`.
    fn negated<F>(lane: &Lane<F>, raw: Self::Residue) -> Self::Residue;
    /// `cell += value * negated`, then below `bound` again when `CORRECT`.
    fn step<const CORRECT: bool>(
        cell: &mut Self::Cell,
        value: Self::Value,
        negated: Self::Residue,
        bound: Self::Cell,
    );
    fn wrap<F>(pivot: Pivot<Self::Value>) -> Body<F>;
    fn unwrap<F>(body: &Body<F>) -> &Pivot<Self::Value>;
}

/// The small lane: `u16` values, `u32` cells.
struct Small;

/// The 31-bit lane: `u32` values, `u64` cells.
struct Wide;

/// The 64-bit lane: `u64` values, `u128` cells.
struct Long;

/// The byte lane (#1792): `u8` values, `u32` cells.
struct Byte;

/// The byte lane (#1792): `u8` values, `u16` cells.
struct Byte16;

impl Word for Byte {
    type Value = u8;
    type Cell = u32;
    type Residue = u32;

    #[inline(always)]
    fn raw<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.raw)(x)
    }

    #[inline(always)]
    fn element<F>(lane: &Lane<F>, raw: u32) -> F {
        (lane.narrow.element)(raw)
    }

    #[inline(always)]
    fn canonical<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.canonical)(x)
    }

    #[inline(always)]
    fn value(raw: u32) -> u8 {
        raw as u8
    }

    #[inline(always)]
    fn residue(value: u8) -> u32 {
        u32::from(value)
    }

    #[inline(always)]
    fn cell(raw: u32) -> u32 {
        raw
    }

    #[inline(always)]
    fn bound<F>(lane: &Lane<F>) -> u32 {
        lane.bound as u32
    }

    #[inline(always)]
    fn reduce<F>(lane: &Lane<F>, x: u32) -> u32 {
        lane.reduce(x)
    }

    #[inline(always)]
    fn product<F>(lane: &Lane<F>, a: u32, b: u32) -> u32 {
        lane.reduce(a * b)
    }

    #[inline(always)]
    fn negated<F>(lane: &Lane<F>, raw: u32) -> u32 {
        lane.modulus as u32 - Self::canonical(lane, &Self::element(lane, raw))
    }

    #[inline(always)]
    fn step<const CORRECT: bool>(cell: &mut u32, value: u8, negated: u32, bound: u32) {
        let sum = *cell + u32::from(value) * negated;
        *cell = if CORRECT {
            sum.min(sum.wrapping_sub(bound))
        } else {
            sum
        };
    }

    fn wrap<F>(pivot: Pivot<u8>) -> Body<F> {
        Body::Byte(pivot)
    }

    #[inline(always)]
    fn unwrap<F>(body: &Body<F>) -> &Pivot<u8> {
        match body {
            Body::Byte(pivot) => pivot,
            _ => unreachable!("another lane's pivot in a byte lane"),
        }
    }
}

impl Word for Byte16 {
    type Value = u8;
    type Cell = u16;
    type Residue = u32;

    #[inline(always)]
    fn raw<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.raw)(x)
    }

    #[inline(always)]
    fn element<F>(lane: &Lane<F>, raw: u32) -> F {
        (lane.narrow.element)(raw)
    }

    #[inline(always)]
    fn canonical<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.canonical)(x)
    }

    #[inline(always)]
    fn value(raw: u32) -> u8 {
        raw as u8
    }

    #[inline(always)]
    fn residue(value: u8) -> u32 {
        u32::from(value)
    }

    #[inline(always)]
    fn cell(raw: u32) -> u16 {
        raw as u16
    }

    #[inline(always)]
    fn bound<F>(lane: &Lane<F>) -> u16 {
        lane.bound as u16
    }

    #[inline(always)]
    fn reduce<F>(lane: &Lane<F>, x: u16) -> u32 {
        lane.reduce(u32::from(x))
    }

    #[inline(always)]
    fn product<F>(lane: &Lane<F>, a: u32, b: u32) -> u32 {
        lane.reduce(a * b)
    }

    #[inline(always)]
    fn negated<F>(lane: &Lane<F>, raw: u32) -> u32 {
        lane.modulus as u32 - Self::canonical(lane, &Self::element(lane, raw))
    }

    /// `value * negated <= (p - 1)^2` and the cell is below `bound`, so the sum fits a `u16`
    /// (`MAX_BYTE16_PRIME`), and every operand stays 16 bits wide for the vector units.
    #[inline(always)]
    fn step<const CORRECT: bool>(cell: &mut u16, value: u8, negated: u32, bound: u16) {
        let sum = *cell + u16::from(value) * negated as u16;
        *cell = if CORRECT {
            sum.min(sum.wrapping_sub(bound))
        } else {
            sum
        };
    }

    fn wrap<F>(pivot: Pivot<u8>) -> Body<F> {
        Body::Byte(pivot)
    }

    #[inline(always)]
    fn unwrap<F>(body: &Body<F>) -> &Pivot<u8> {
        match body {
            Body::Byte(pivot) => pivot,
            _ => unreachable!("another lane's pivot in a byte lane"),
        }
    }
}

impl Word for Small {
    type Value = u16;
    type Cell = u32;
    type Residue = u32;

    #[inline(always)]
    fn raw<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.raw)(x)
    }

    #[inline(always)]
    fn element<F>(lane: &Lane<F>, raw: u32) -> F {
        (lane.narrow.element)(raw)
    }

    #[inline(always)]
    fn canonical<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.canonical)(x)
    }

    #[inline(always)]
    fn value(raw: u32) -> u16 {
        raw as u16
    }

    #[inline(always)]
    fn residue(value: u16) -> u32 {
        u32::from(value)
    }

    #[inline(always)]
    fn cell(raw: u32) -> u32 {
        raw
    }

    #[inline(always)]
    fn bound<F>(lane: &Lane<F>) -> u32 {
        lane.bound as u32
    }

    #[inline(always)]
    fn reduce<F>(lane: &Lane<F>, x: u32) -> u32 {
        lane.reduce(x)
    }

    #[inline(always)]
    fn product<F>(lane: &Lane<F>, a: u32, b: u32) -> u32 {
        lane.reduce(a * b)
    }

    #[inline(always)]
    fn negated<F>(lane: &Lane<F>, raw: u32) -> u32 {
        lane.modulus as u32 - Self::canonical(lane, &Self::element(lane, raw))
    }

    #[inline(always)]
    fn step<const CORRECT: bool>(cell: &mut u32, value: u16, negated: u32, bound: u32) {
        let sum = *cell + u32::from(value) * negated;
        *cell = if CORRECT {
            sum.min(sum.wrapping_sub(bound))
        } else {
            sum
        };
    }

    fn wrap<F>(pivot: Pivot<u16>) -> Body<F> {
        Body::Small(pivot)
    }

    #[inline(always)]
    fn unwrap<F>(body: &Body<F>) -> &Pivot<u16> {
        match body {
            Body::Small(pivot) => pivot,
            _ => unreachable!("another lane's pivot in a small lane"),
        }
    }
}

impl Word for Wide {
    type Value = u32;
    type Cell = u64;
    type Residue = u32;

    #[inline(always)]
    fn raw<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.raw)(x)
    }

    #[inline(always)]
    fn element<F>(lane: &Lane<F>, raw: u32) -> F {
        (lane.narrow.element)(raw)
    }

    #[inline(always)]
    fn canonical<F>(lane: &Lane<F>, x: &F) -> u32 {
        (lane.narrow.canonical)(x)
    }

    #[inline(always)]
    fn value(raw: u32) -> u32 {
        raw
    }

    #[inline(always)]
    fn residue(value: u32) -> u32 {
        value
    }

    #[inline(always)]
    fn cell(raw: u32) -> u64 {
        u64::from(raw)
    }

    #[inline(always)]
    fn bound<F>(lane: &Lane<F>) -> u64 {
        lane.bound
    }

    #[inline(always)]
    fn reduce<F>(lane: &Lane<F>, x: u64) -> u32 {
        lane.reduce_wide(x)
    }

    #[inline(always)]
    fn product<F>(lane: &Lane<F>, a: u32, b: u32) -> u32 {
        lane.reduce_wide(u64::from(a) * u64::from(b))
    }

    #[inline(always)]
    fn negated<F>(lane: &Lane<F>, raw: u32) -> u32 {
        lane.modulus as u32 - Self::canonical(lane, &Self::element(lane, raw))
    }

    #[inline(always)]
    fn step<const CORRECT: bool>(cell: &mut u64, value: u32, negated: u32, bound: u64) {
        let sum = *cell + u64::from(value) * u64::from(negated);
        *cell = if CORRECT {
            sum.min(sum.wrapping_sub(bound))
        } else {
            sum
        };
    }

    fn wrap<F>(pivot: Pivot<u32>) -> Body<F> {
        Body::ThirtyOne(pivot)
    }

    #[inline(always)]
    fn unwrap<F>(body: &Body<F>) -> &Pivot<u32> {
        match body {
            Body::ThirtyOne(pivot) => pivot,
            _ => unreachable!("another lane's pivot in a 31-bit lane"),
        }
    }
}

impl Word for Long {
    type Value = u64;
    type Cell = u128;
    type Residue = u64;

    #[inline(always)]
    fn raw<F>(lane: &Lane<F>, x: &F) -> u64 {
        (lane.wide.raw)(x)
    }

    #[inline(always)]
    fn element<F>(lane: &Lane<F>, raw: u64) -> F {
        (lane.wide.element)(raw)
    }

    #[inline(always)]
    fn canonical<F>(lane: &Lane<F>, x: &F) -> u64 {
        (lane.wide.canonical)(x)
    }

    #[inline(always)]
    fn value(raw: u64) -> u64 {
        raw
    }

    #[inline(always)]
    fn residue(value: u64) -> u64 {
        value
    }

    #[inline(always)]
    fn cell(raw: u64) -> u128 {
        u128::from(raw)
    }

    #[inline(always)]
    fn bound<F>(lane: &Lane<F>) -> u128 {
        u128::from(lane.bound)
    }

    #[inline(always)]
    fn reduce<F>(lane: &Lane<F>, x: u128) -> u64 {
        (lane.fold)(x)
    }

    #[inline(always)]
    fn product<F>(lane: &Lane<F>, a: u64, b: u64) -> u64 {
        (lane.fold)(u128::from(a) * u128::from(b))
    }

    #[inline(always)]
    fn negated<F>(lane: &Lane<F>, raw: u64) -> u64 {
        lane.modulus - Self::canonical(lane, &Self::element(lane, raw))
    }

    /// `cell += value * negated` modulo `p`, `bound` being `K = 2^128 mod p`. `CORRECT` does not
    /// apply: the carry correction is the whole of it, and by the module's proof the second add
    /// never carries, so a debug build would panic on a broken bound.
    #[inline(always)]
    fn step<const CORRECT: bool>(cell: &mut u128, value: u64, negated: u64, k: u128) {
        let (sum, carry) = cell.overflowing_add(u128::from(value) * u128::from(negated));
        *cell = sum + if carry { k } else { 0 };
    }

    fn wrap<F>(pivot: Pivot<u64>) -> Body<F> {
        Body::SixtyFour(pivot)
    }

    #[inline(always)]
    fn unwrap<F>(body: &Body<F>) -> &Pivot<u64> {
        match body {
            Body::SixtyFour(pivot) => pivot,
            _ => unreachable!("another lane's pivot in a 64-bit lane"),
        }
    }
}

/// The kernel's one tuning knob.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LaneKernel {
    /// A pivot is stored dense when its nonzeros are at least this percentage of its span. `0`
    /// stores every pivot dense; above `100` stores none.
    pub dense_percent: u32,
}

impl Default for LaneKernel {
    fn default() -> Self {
        Self { dense_percent: 25 }
    }
}

impl LaneKernel {
    /// The 64-bit lane's density threshold, from [`Lane::kernel`]. From half its span a dense row
    /// of `u64` values takes no more bytes than the `(u32, u64)` field row it replaces. At the
    /// default 25%, Katsura-12 over Goldilocks took 1.3x the field route's peak RSS and ran 1.35x
    /// slower than at 50% (#1408): cells for the zeros cost 16 bytes and an add each.
    pub const DENSE_PERCENT_64: u32 = 50;

    /// The `u16`-cell byte lane's density threshold, from [`Lane::kernel`] (#1792). Its dense
    /// loop runs eight cells to a 128-bit vector, so a pivot pays dense from a tenth of its span:
    /// on the GF(31) MQ-18 and MQ-20 captures the forward pass took 0.68-0.71 of its time at 25%.
    pub const DENSE_PERCENT_BYTE16: u32 = 10;

    /// [`crate::linalg::reduce_rows_against_pivots_with`] through a lane.
    ///
    /// # Panics
    /// If an upper row is not normalized, or two upper rows share a lead.
    ///
    /// # Errors
    /// The live entry count, sampled at row boundaries, that crossed `max_nonzeros`.
    pub fn reduce_rows_against_pivots<F: FiniteField>(
        &self,
        lane: &Lane<F>,
        matrix: &mut SparseMatrix<F>,
        split: usize,
        max_nonzeros: usize,
    ) -> Result<EliminationStatistics, usize> {
        self.reduce_rows_against_pivots_stoppable(lane, matrix, split, max_nonzeros, Stop::NEVER)
            .map_err(Halt::entries)
    }

    /// [`Self::reduce_rows_against_pivots`], reading `stop` before every target row (#2603).
    pub(crate) fn reduce_rows_against_pivots_stoppable<F: FiniteField>(
        &self,
        lane: &Lane<F>,
        matrix: &mut SparseMatrix<F>,
        split: usize,
        max_nonzeros: usize,
        stop: Stop<'_>,
    ) -> Result<EliminationStatistics, Halt> {
        let (m, s, n) = (matrix, split, max_nonzeros);
        match lane.kind {
            Kind::Small => self.reduce_rows::<Small, F>(lane, m, s, n, stop),
            Kind::ThirtyOne => self.reduce_rows::<Wide, F>(lane, m, s, n, stop),
            Kind::SixtyFour => self.reduce_rows::<Long, F>(lane, m, s, n, stop),
            Kind::Byte => self.reduce_rows::<Byte, F>(lane, m, s, n, stop),
            Kind::Byte16 => self.reduce_rows::<Byte16, F>(lane, m, s, n, stop),
        }
    }

    fn reduce_rows<W: Word, F: FiniteField>(
        &self,
        lane: &Lane<F>,
        matrix: &mut SparseMatrix<F>,
        split: usize,
        max_nonzeros: usize,
        stop: Stop<'_>,
    ) -> Result<EliminationStatistics, Halt> {
        assert!(
            split <= matrix.num_rows(),
            "a split of {split} in a matrix of {} rows",
            matrix.num_rows()
        );
        let columns = matrix.num_columns();
        assert!(
            columns < NONE as usize,
            "{columns} columns do not fit a u32 index"
        );
        let initial_nonzeros = matrix.nonzeros();
        let mut statistics = EliminationStatistics {
            initial_nonzeros,
            peak_nonzeros: initial_nonzeros,
            ..Default::default()
        };
        if initial_nonzeros > max_nonzeros {
            return Err(Halt::Entries(initial_nonzeros));
        }

        let mut pivot_at = vec![NONE; columns];
        let mut pivot_row = Vec::new();
        let mut pivots: Vec<Pivot<W::Value>> = Vec::new();
        let mut scratch: Vec<(u32, W::Value)> = Vec::new();
        for index in 0..split {
            let row = matrix.row(index);
            let Some(lead) = row.leading_column() else {
                statistics.zero_rows += 1;
                continue;
            };
            assert_eq!(
                row.leading_coefficient(),
                Some(F::ONE),
                "pivot row {index} is not normalized"
            );
            if pivot_at[lead] != NONE {
                panic!(
                    "pivot rows {} and {index} both lead with column {lead}",
                    pivot_row[pivot_at[lead] as usize]
                );
            }
            scratch.clear();
            scratch.extend(
                row.entries()[1..]
                    .iter()
                    .map(|(c, v)| (*c as u32, W::value(W::raw(lane, v)))),
            );
            pivot_at[lead] = pivots.len() as u32;
            pivot_row.push(index);
            pivots.push(self.pivot(lead, &scratch));
            statistics.rank += 1;
        }

        let correct = lane.needs_correction(columns);
        let bound = W::bound(lane);
        let zero = W::Cell::default();
        let nought = W::Residue::default();
        let one = W::raw(lane, &F::ONE);
        let mut cells = vec![zero; columns];
        let mut resident = initial_nonzeros;
        // (row index, lead, nonzeros) for each pair row that became a pivot.
        let mut finished: Vec<(usize, usize, usize, usize)> = Vec::new();
        for index in split..matrix.num_rows() {
            if stop.requested() {
                return Err(Halt::Stopped);
            }
            let row = std::mem::take(&mut matrix.rows_mut()[index]);
            resident -= row.nonzeros();
            let (Some(mut column), Some(last)) = (row.leading_column(), row.trailing_column())
            else {
                statistics.zero_rows += 1;
                continue;
            };
            let mut tail = last + 1;
            for (c, v) in row.entries() {
                cells[*c] = W::cell(W::raw(lane, v));
            }
            drop(row);

            let mut lead = None;
            while column < tail {
                let x = cells[column];
                if x != zero {
                    let r = W::reduce(lane, x);
                    if r != nought {
                        let slot = pivot_at[column];
                        if slot == NONE {
                            lead = Some((column, r));
                            break;
                        }
                        let pivot = &pivots[slot as usize];
                        let negated = W::negated(lane, r);
                        if correct {
                            apply::<W, true>(&mut cells, pivot, negated, bound);
                        } else {
                            apply::<W, false>(&mut cells, pivot, negated, bound);
                        }
                        statistics.row_operations += 1;
                        tail = tail.max(pivot.tail());
                    }
                    cells[column] = zero;
                }
                column += 1;
            }

            let Some((lead, r)) = lead else {
                statistics.zero_rows += 1;
                continue;
            };
            if r != one {
                statistics.pivot_inversions += 1;
            }
            let inverse = W::canonical(lane, &W::element(lane, r).inverse());
            cells[lead] = zero;
            scratch.clear();
            for (c, cell) in cells.iter_mut().enumerate().take(tail).skip(lead + 1) {
                let x = std::mem::take(cell);
                if x != zero {
                    let v = W::reduce(lane, x);
                    if v != nought {
                        scratch.push((c as u32, W::value(W::product(lane, v, inverse))));
                    }
                }
            }
            let nonzeros = scratch.len() + 1;
            resident += nonzeros;
            statistics.peak_nonzeros = statistics.peak_nonzeros.max(resident);
            if resident > max_nonzeros {
                return Err(Halt::Entries(resident));
            }
            pivot_at[lead] = pivots.len() as u32;
            finished.push((index, lead, nonzeros, pivots.len()));
            pivot_row.push(index);
            pivots.push(self.pivot(lead, &scratch));
            statistics.rank += 1;
        }

        // Back to field elements one pivot at a time, so both copies are never whole at once.
        for (index, lead, nonzeros, slot) in finished {
            let pivot = std::mem::replace(&mut pivots[slot], Pivot::empty());
            let mut entries = Vec::with_capacity(nonzeros);
            entries.push((lead, F::ONE));
            entries.extend(
                pivot
                    .entries()
                    .map(|(c, v)| (c, W::element(lane, W::residue(v)))),
            );
            debug_assert_eq!(entries.len(), nonzeros);
            // Ascending columns from the lead, zeros skipped: canonical by construction.
            matrix.rows_mut()[index] = SparseRow::from_sorted_unchecked(entries);
        }
        statistics.final_nonzeros = resident;
        debug_assert_eq!(statistics.final_nonzeros, matrix.nonzeros());
        debug_assert_eq!(statistics.rank + statistics.zero_rows, matrix.num_rows());
        Ok(statistics)
    }

    /// A pivot from its strictly-right-of-lead `(column, raw)` entries, dense if dense enough.
    fn pivot<V: Copy + Default + Eq>(&self, lead: usize, entries: &[(u32, V)]) -> Pivot<V> {
        let Some(&(last, _)) = entries.last() else {
            return Pivot::empty();
        };
        let start = lead + 1;
        let span = last as usize + 1 - start;
        if entries.len() as u64 * 100 >= u64::from(self.dense_percent) * span as u64 {
            let mut values = vec![V::default(); span];
            for &(c, v) in entries {
                values[c as usize - start] = v;
            }
            Pivot::Dense {
                start: start as u32,
                values,
            }
        } else {
            // #2250: the band's sparse step bounds every column by the last.
            assert!(
                entries.windows(2).all(|w| w[0].0 < w[1].0),
                "a pivot's columns ascend"
            );
            Pivot::Sparse {
                columns: entries.iter().map(|e| e.0).collect(),
                values: entries.iter().map(|e| e.1).collect(),
            }
        }
    }
}

/// Batch-local handles for a shared lane reducer, including its lead.
#[derive(Clone, Debug)]
pub(crate) enum SharedLaneColumns {
    Wide(Vec<u32>),
    Narrow(Vec<u16>),
}

impl SharedLaneColumns {
    fn bounds(&self) -> (u32, u32, usize) {
        match self {
            Self::Wide(c) => (c[0], c[c.len() - 1], c.len()),
            Self::Narrow(c) => (u32::from(c[0]), u32::from(c[c.len() - 1]), c.len()),
        }
    }

    fn bytes(&self) -> usize {
        match self {
            Self::Wide(c) => size_of_val(c.as_slice()),
            Self::Narrow(c) => size_of_val(c.as_slice()),
        }
    }

    fn tail(&self) -> usize {
        self.bounds().1 as usize + 1
    }
}

#[derive(Clone, Debug)]
struct Shared31<F> {
    columns: SharedLaneColumns,
    coefficients: std::sync::Arc<[F]>,
}

impl<F> Shared31<F> {
    /// Each entry right of the lead with its raw 31-bit residue. The lane's map is a `fn` pointer,
    /// an indirect call a product; the field's own resolves at compile time and inlines (#1595).
    #[inline(always)]
    fn for_each_raw(&self, lane: &Lane<F>, mut step: impl FnMut(usize, u32))
    where
        F: FiniteField,
    {
        if lane.field_maps {
            let Some(crate::fields::WordRepresentation::U32 { raw, .. }) = F::word_representation()
            else {
                unreachable!("a 31-bit lane over a field without a 32-bit word")
            };
            self.for_each(|c, v| step(c, raw(v)));
        } else {
            let raw = lane.narrow.raw;
            self.for_each(|c, v| step(c, raw(v)));
        }
    }

    #[inline(always)]
    fn for_each(&self, mut step: impl FnMut(usize, &F)) {
        let values = &self.coefficients[1..];
        match &self.columns {
            SharedLaneColumns::Wide(c) => {
                for (&column, value) in c[1..].iter().zip(values) {
                    step(column as usize, value);
                }
            }
            SharedLaneColumns::Narrow(c) => {
                for (&column, value) in c[1..].iter().zip(values) {
                    step(column as usize, value);
                }
            }
        }
    }
}

/// A monic row in lane form for [`LaneWorkspace`], its unit lead omitted.
#[derive(Clone, Debug)]
pub struct LaneRow<F> {
    lead: u32,
    body: Body<F>,
    nonzeros: u64,
}

impl<F> LaneRow<F> {
    /// `row`, whose first entry is its lead with coefficient one, stored under `kernel`'s policy.
    pub fn from_monic(lane: &Lane<F>, kernel: LaneKernel, row: &[(u32, F)]) -> Self
    where
        F: FiniteField,
    {
        debug_assert!(row.first().is_some_and(|e| e.1 == F::ONE), "a monic row");
        match lane.kind {
            Kind::Small => Self::build::<Small>(lane, kernel, row),
            Kind::ThirtyOne => Self::build::<Wide>(lane, kernel, row),
            Kind::SixtyFour => Self::build::<Long>(lane, kernel, row),
            Kind::Byte => Self::build::<Byte>(lane, kernel, row),
            Kind::Byte16 => Self::build::<Byte16>(lane, kernel, row),
        }
    }

    /// Keep sparse 31-bit reducers in their element's coefficient storage.
    pub(crate) fn from_shared(
        lane: &Lane<F>,
        columns: SharedLaneColumns,
        coefficients: std::sync::Arc<[F]>,
    ) -> Self
    where
        F: FiniteField,
    {
        let kernel = lane.kernel();
        let (lead, last, entries) = columns.bounds();
        debug_assert_eq!(entries, coefficients.len());
        let nonzeros = (entries - 1) as u64;
        if lane.kind == Kind::ThirtyOne
            && (nonzeros == 0
                || nonzeros * 100 < u64::from(kernel.dense_percent) * u64::from(last - lead))
        {
            Self {
                lead,
                body: Body::Shared31(Shared31 {
                    columns,
                    coefficients,
                }),
                nonzeros,
            }
        } else {
            let shared = Shared31 {
                columns,
                coefficients,
            };
            let mut row = vec![(lead, F::ONE)];
            shared.for_each(|column, value| row.push((column as u32, *value)));
            Self::from_monic(lane, kernel, &row)
        }
    }

    fn build<W: Word>(lane: &Lane<F>, kernel: LaneKernel, row: &[(u32, F)]) -> Self {
        let entries: Vec<(u32, W::Value)> = row
            .iter()
            .skip(1)
            .map(|(c, v)| (*c, W::value(W::raw(lane, v))))
            .collect();
        let lead = row.first().map_or(0, |e| e.0 as usize);
        Self {
            lead: lead as u32,
            nonzeros: entries.len() as u64,
            body: W::wrap(kernel.pivot(lead, &entries)),
        }
    }

    /// The lead column.
    pub fn lead(&self) -> u32 {
        self.lead
    }

    /// The monic field row this was made from.
    pub fn to_field(&self, lane: &Lane<F>) -> Vec<(u32, F)>
    where
        F: FiniteField,
    {
        if let Body::Shared31(shared) = &self.body {
            let mut row = vec![(self.lead, F::ONE)];
            shared.for_each(|column, value| row.push((column as u32, *value)));
            return row;
        }
        match lane.kind {
            Kind::Small => self.to_field_in::<Small>(lane),
            Kind::ThirtyOne => self.to_field_in::<Wide>(lane),
            Kind::SixtyFour => self.to_field_in::<Long>(lane),
            Kind::Byte => self.to_field_in::<Byte>(lane),
            Kind::Byte16 => self.to_field_in::<Byte16>(lane),
        }
    }

    fn to_field_in<W: Word>(&self, lane: &Lane<F>) -> Vec<(u32, F)>
    where
        F: FiniteField,
    {
        let mut row = Vec::with_capacity(self.nonzeros as usize + 1);
        row.push((self.lead, F::ONE));
        row.extend(
            W::unwrap(&self.body)
                .entries()
                .map(|(c, v)| (c as u32, W::element(lane, W::residue(v)))),
        );
        row
    }

    /// Whether the row is stored as columns and values, and not as a dense span (#1607).
    pub(crate) fn is_sparse(&self) -> bool {
        matches!(
            &self.body,
            Body::Small(Pivot::Sparse { .. })
                | Body::Byte(Pivot::Sparse { .. })
                | Body::ThirtyOne(Pivot::Sparse { .. })
                | Body::SixtyFour(Pivot::Sparse { .. })
                | Body::Shared31(_)
        )
    }

    /// Nonzeros right of the lead: the products one application costs.
    pub fn nonzeros(&self) -> u64 {
        self.nonzeros
    }

    /// #1542's count: of [`Self::bytes`], those holding column indices (a sparse row's).
    #[cfg(any(test, feature = "research-sigf4"))]
    pub fn index_bytes(&self) -> usize {
        let columns = match &self.body {
            Body::Shared31(shared) => return shared.columns.bytes(),
            Body::Small(Pivot::Sparse { columns, .. }) => columns.len(),
            Body::Byte(Pivot::Sparse { columns, .. }) => columns.len(),
            Body::ThirtyOne(Pivot::Sparse { columns, .. }) => columns.len(),
            Body::SixtyFour(Pivot::Sparse { columns, .. }) => columns.len(),
            _ => 0,
        };
        columns * size_of::<u32>()
    }

    /// Bytes the row holds on the heap.
    pub fn bytes(&self) -> usize {
        match &self.body {
            Body::Small(pivot) => pivot.bytes(),
            Body::Byte(pivot) => pivot.bytes(),
            Body::ThirtyOne(pivot) => pivot.bytes(),
            Body::SixtyFour(pivot) => pivot.bytes(),
            Body::Shared31(shared) => shared.columns.bytes(),
        }
    }
}

/// A working row in its lane's cell width.
#[derive(Clone, Debug)]
enum Cells {
    Small(Vec<u32>),
    Byte(Vec<u32>),
    Byte16(Vec<u16>),
    ThirtyOne(Vec<u64>),
    SixtyFour(Vec<u128>),
}

/// A lane working row that fully reduces, the shape of the signature engine's workspace.
#[derive(Clone, Debug)]
pub struct LaneWorkspace<F> {
    lane: Lane<F>,
    cells: Cells,
    correct: bool,
}

impl<F: FiniteField> LaneWorkspace<F> {
    /// A zero workspace over `columns` columns.
    pub fn new(lane: Lane<F>, columns: usize) -> Self {
        Self {
            correct: lane.needs_correction(columns),
            cells: match lane.kind {
                Kind::Small => Cells::Small(vec![0; columns]),
                Kind::ThirtyOne => Cells::ThirtyOne(vec![0; columns]),
                Kind::SixtyFour => Cells::SixtyFour(vec![0; columns]),
                Kind::Byte => Cells::Byte(vec![0; columns]),
                Kind::Byte16 => Cells::Byte16(vec![0; columns]),
            },
            lane,
        }
    }

    /// Reduces `entries` (ascending columns) column by column with whatever `pivot` offers, and
    /// returns the entries left at unpivoted columns, unnormalized, and the products spent.
    /// `pivot` is consulted once per column that is nonzero when reached, in ascending order.
    pub fn reduce<'p>(
        &mut self,
        entries: &[(u32, F)],
        pivot: impl FnMut(usize) -> Option<&'p LaneRow<F>>,
    ) -> (Vec<(u32, F)>, u64)
    where
        F: 'p,
    {
        match &mut self.cells {
            Cells::Small(cells) => {
                reduce_in::<Small, F>(&self.lane, cells, self.correct, entries, pivot)
            }
            Cells::ThirtyOne(cells) => {
                reduce_in::<Wide, F>(&self.lane, cells, self.correct, entries, pivot)
            }
            Cells::SixtyFour(cells) => {
                reduce_in::<Long, F>(&self.lane, cells, self.correct, entries, pivot)
            }
            Cells::Byte(cells) => {
                reduce_in::<Byte, F>(&self.lane, cells, self.correct, entries, pivot)
            }
            Cells::Byte16(cells) => {
                reduce_in::<Byte16, F>(&self.lane, cells, self.correct, entries, pivot)
            }
        }
    }
}

/// [`LaneWorkspace::reduce`] in one width.
#[inline(always)]
fn reduce_in<'p, W: Word, F: FiniteField + 'p>(
    lane: &Lane<F>,
    cells: &mut [W::Cell],
    correct: bool,
    entries: &[(u32, F)],
    mut pivot: impl FnMut(usize) -> Option<&'p LaneRow<F>>,
) -> (Vec<(u32, F)>, u64) {
    let (Some(&(first, _)), Some(&(last, _))) = (entries.first(), entries.last()) else {
        return (Vec::new(), 0);
    };
    let (zero, nought, bound) = (W::Cell::default(), W::Residue::default(), W::bound(lane));
    for (c, v) in entries {
        cells[*c as usize] = W::cell(W::raw(lane, v));
    }
    let (mut column, mut tail) = (first as usize, last as usize + 1);
    let (mut out, mut products) = (Vec::new(), 0);
    while column < tail {
        let x = std::mem::take(&mut cells[column]);
        if x != zero {
            let r = W::reduce(lane, x);
            if r != nought {
                match pivot(column) {
                    Some(row) => {
                        let negated = W::negated(lane, r);
                        let pivot_tail = if let Body::Shared31(shared) = &row.body {
                            if correct {
                                apply_shared::<W, F, true>(lane, cells, shared, negated, bound);
                            } else {
                                apply_shared::<W, F, false>(lane, cells, shared, negated, bound);
                            }
                            shared.columns.tail()
                        } else {
                            let body = W::unwrap(&row.body);
                            if correct {
                                apply::<W, true>(cells, body, negated, bound);
                            } else {
                                apply::<W, false>(cells, body, negated, bound);
                            }
                            body.tail()
                        };
                        products += row.nonzeros;
                        tail = tail.max(pivot_tail);
                    }
                    None => out.push((column as u32, W::element(lane, r))),
                }
            }
        }
        column += 1;
    }
    (out, products)
}

#[inline]
fn apply_shared<W: Word, F: FiniteField, const CORRECT: bool>(
    lane: &Lane<F>,
    cells: &mut [W::Cell],
    pivot: &Shared31<F>,
    negated: W::Residue,
    bound: W::Cell,
) {
    pivot.for_each_raw(lane, |c, raw| {
        W::step::<CORRECT>(&mut cells[c], W::value(raw.into()), negated, bound);
    });
}

/// A 31-bit lane pivot stored sparse, applied by the shipped `apply` itself: the reference and
/// the "shipped" arm of #1572's standalone screen (`examples/sparse_arm_screen`). Not an API.
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct SparsePivot31(Pivot<u32>);

#[doc(hidden)]
impl SparsePivot31 {
    /// A pivot from its columns right of the lead, strictly ascending, and as many raw values.
    pub fn new(columns: Vec<u32>, values: Vec<u32>) -> Self {
        assert_eq!(columns.len(), values.len(), "one value per column");
        assert!(
            columns.windows(2).all(|w| w[0] < w[1]),
            "columns strictly ascending"
        );
        Self(Pivot::Sparse { columns, values })
    }

    /// The columns, strictly ascending, so the last is the largest.
    pub fn columns(&self) -> &[u32] {
        match &self.0 {
            Pivot::Sparse { columns, .. } => columns,
            Pivot::Dense { .. } => unreachable!("built sparse"),
        }
    }

    /// The raw values, one per column.
    pub fn values(&self) -> &[u32] {
        match &self.0 {
            Pivot::Sparse { values, .. } => values,
            Pivot::Dense { .. } => unreachable!("built sparse"),
        }
    }

    /// `cells += negated * pivot` through the engine's sparse arm with the correction on, as
    /// every 31-bit prime runs it at four columns or more. `bound` is [`Lane::cell_bound`].
    #[inline]
    pub fn apply(&self, cells: &mut [u64], negated: u32, bound: u64) {
        apply::<Wide, true>(cells, &self.0, negated, bound);
    }

    /// The same with the correction compiled out (`CORRECT = false`).
    #[inline]
    pub fn apply_uncorrected(&self, cells: &mut [u64], negated: u32) {
        apply::<Wide, false>(cells, &self.0, negated, 0);
    }
}

/// `cells += negated * pivot`, keeping every cell below `bound` when `CORRECT`.
#[inline(always)]
fn apply<W: Word, const CORRECT: bool>(
    cells: &mut [W::Cell],
    pivot: &Pivot<W::Value>,
    negated: W::Residue,
    bound: W::Cell,
) {
    match pivot {
        Pivot::Dense { start, values } => {
            let start = *start as usize;
            let target = &mut cells[start..start + values.len()];
            for (cell, &value) in target.iter_mut().zip(values) {
                W::step::<CORRECT>(cell, value, negated, bound);
            }
        }
        Pivot::Sparse { columns, values } => {
            for (&c, &value) in columns.iter().zip(values) {
                W::step::<CORRECT>(&mut cells[c as usize], value, negated, bound);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ByteCells, Lane, LaneKernel, LaneRow, LaneWorkspace, Long, Wide, Word, MAX_BYTE16_PRIME,
        MAX_LANE31_PRIME, MAX_LANE_PRIME, MIN_LANE64_PRIME,
    };
    use crate::linalg::dispatch::LaneOptions;
    use crate::{
        fields::{
            BabyBear, KoalaBear, Mersenne31, PrimeFieldElement32, PrimeFieldElement64, Zp13,
            Zp2147483647, Zp31, Zp32003,
        },
        linalg::{
            reduce_rows_against_pivots_with,
            sparse::{EliminationStatistics, SparseMatrix, SparseRow},
            Backend,
        },
        FiniteField, One,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    /// A reducer block with distinct unit leads, then pair rows that fill in under reduction.
    fn block_matrix<F: FiniteField>(
        rng: &mut StdRng,
        columns: usize,
        reducers: usize,
        pairs: usize,
        density: f64,
    ) -> (SparseMatrix<F>, usize) {
        let mut leads: Vec<usize> = (0..columns).collect();
        for k in (1..leads.len()).rev() {
            leads.swap(k, rng.gen_range(0..=k));
        }
        let mut leads: Vec<usize> = leads[..reducers].to_vec();
        leads.sort_unstable();
        let mut rows = Vec::new();
        for &lead in &leads {
            let mut entries = vec![(lead, F::one())];
            for c in lead + 1..columns {
                if rng.gen_bool(density) {
                    entries.push((c, F::new(rng.gen_range(1..u64::MAX))));
                }
            }
            rows.push(SparseRow::new(&entries));
        }
        for _ in 0..pairs {
            let mut entries = Vec::new();
            for c in 0..columns {
                if rng.gen_bool(density) {
                    entries.push((c, F::new(rng.gen_range(0..u64::MAX))));
                }
            }
            rows.push(SparseRow::new(&entries));
        }
        // A duplicate pair row, so some row reduces to zero.
        if pairs > 0 {
            let copy = rows[reducers].clone();
            rows.push(copy);
        }
        (SparseMatrix::new(columns, rows), reducers)
    }

    fn work(statistics: &EliminationStatistics) -> [usize; 6] {
        [
            statistics.rank,
            statistics.zero_rows,
            statistics.initial_nonzeros,
            statistics.final_nonzeros,
            statistics.row_operations,
            statistics.pivot_inversions,
        ]
    }

    /// Whichever lane the field has.
    fn any_lane<F: FiniteField>() -> Lane<F> {
        LaneOptions::SMALL
            .select::<F>()
            .or_else(|| LaneOptions::PRIME31.select::<F>())
            .or_else(|| LaneOptions::PRIME64.select::<F>())
            .expect("a lane prime")
    }

    fn agrees_with_accumulator<F: FiniteField>(seed: u64, kernel: LaneKernel, density: f64) {
        agrees_on_lane(seed, kernel, density, &any_lane::<F>());
    }

    fn agrees_on_lane<F: FiniteField>(seed: u64, kernel: LaneKernel, density: f64, lane: &Lane<F>) {
        let mut rng = StdRng::seed_from_u64(seed);
        let (matrix, split) = block_matrix::<F>(&mut rng, 90, 40, 45, density);
        let mut expected = matrix.clone();
        let reference =
            reduce_rows_against_pivots_with(Backend::Adaptive, &mut expected, split, usize::MAX)
                .unwrap();
        let mut actual = matrix;
        let statistics = kernel
            .reduce_rows_against_pivots(lane, &mut actual, split, usize::MAX)
            .unwrap();
        assert_eq!(actual.rows(), expected.rows(), "seed {seed}, {kernel:?}");
        assert_eq!(work(&statistics), work(&reference), "seed {seed}");
    }

    /// The lane kernel's rows and work counters equal the shipped accumulator's over GF(31).
    #[test]
    fn test_gf31_matches_the_accumulator_kernel() {
        for seed in 0..12 {
            for dense_percent in [0, 25, 101] {
                agrees_with_accumulator::<Zp31>(seed, LaneKernel { dense_percent }, 0.15);
            }
        }
    }

    /// Over GF(32003) the conditional subtract runs on every product, and the result still agrees.
    #[test]
    fn test_gf32003_matches_the_accumulator_kernel() {
        for seed in 0..12 {
            for dense_percent in [0, 25, 101] {
                agrees_with_accumulator::<Zp32003>(seed, LaneKernel { dense_percent }, 0.3);
            }
        }
    }

    /// Hundreds of row operations land on one cell, far past GF(32003)'s four-product headroom.
    #[test]
    fn test_one_cell_survives_many_maximal_products() {
        maximal_products_on_one_cell::<Zp32003>();
    }

    /// The largest supported prime: one cell takes maximal products with one product of headroom.
    #[test]
    fn test_the_largest_lane_prime_is_exact() {
        type F = PrimeFieldElement32<MAX_LANE_PRIME>;
        assert_eq!(
            LaneOptions::SMALL.select::<F>().unwrap().modulus(),
            u64::from(MAX_LANE_PRIME)
        );
        maximal_products_on_one_cell::<F>();
        for seed in 0..6 {
            for dense_percent in [0, 25, 101] {
                agrees_with_accumulator::<F>(seed, LaneKernel { dense_percent }, 0.3);
                agrees_with_reference::<F>(seed, dense_percent);
            }
        }
    }

    /// The first prime above the bound keeps the field route.
    #[test]
    fn test_the_first_prime_above_the_bound_gets_no_lane() {
        assert!(LaneOptions::SMALL
            .select::<PrimeFieldElement32<46_349>>()
            .is_none());
    }

    fn maximal_products_on_one_cell<F: FiniteField>() {
        maximal_products_on_lane(&any_lane::<F>());
    }

    fn maximal_products_on_lane<F: FiniteField>(lane: &Lane<F>) {
        let columns = 400;
        let minus_one = -F::one();
        // Reducer k leads at column k and carries p - 1 in the last column.
        let mut rows: Vec<SparseRow<F>> = (0..columns - 1)
            .map(|k| SparseRow::new(&[(k, F::one()), (columns - 1, minus_one)]))
            .collect();
        rows.push(SparseRow::new(
            &(0..columns).map(|c| (c, minus_one)).collect::<Vec<_>>(),
        ));
        let matrix = SparseMatrix::new(columns, rows);
        let mut expected = matrix.clone();
        reduce_rows_against_pivots_with(Backend::Adaptive, &mut expected, columns - 1, usize::MAX)
            .unwrap();
        let mut actual = matrix;
        LaneKernel::default()
            .reduce_rows_against_pivots(lane, &mut actual, columns - 1, usize::MAX)
            .unwrap();
        assert_eq!(actual.rows(), expected.rows());
    }

    /// A live-entry budget below what the result holds is refused.
    #[test]
    fn test_a_crossed_budget_is_refused() {
        let mut rng = StdRng::seed_from_u64(7);
        let (mut matrix, split) = block_matrix::<Zp31>(&mut rng, 60, 20, 30, 0.2);
        let initial = matrix.nonzeros();
        let lane = LaneOptions::SMALL.select::<Zp31>().unwrap();
        assert!(LaneKernel::default()
            .reduce_rows_against_pivots(&lane, &mut matrix, split, initial)
            .is_err());
    }

    /// Small 32-bit primes get a lane; wide primes and 64-bit types do not.
    #[test]
    fn test_only_small_primes_get_a_lane() {
        assert_eq!(LaneOptions::SMALL.select::<Zp31>().unwrap().modulus(), 31);
        assert_eq!(
            LaneOptions::SMALL.select::<Zp32003>().unwrap().modulus(),
            32003
        );
        assert!(LaneOptions::SMALL.select::<Mersenne31>().is_none());
        assert!(LaneOptions::SMALL.select::<crate::fields::Zp13>().is_none());
        assert!(Lane::<Zp31>::new(MAX_LANE_PRIME + 1, |_| 0, |_| Zp31::one(), |_| 0).is_none());
    }

    /// The fast remainder is exact at the edges of the `u32` range.
    #[test]
    fn test_reduce_is_exact() {
        for lane in [
            LaneOptions::SMALL.select::<Zp31>().unwrap().modulus(),
            LaneOptions::SMALL.select::<Zp32003>().unwrap().modulus(),
            u64::from(MAX_LANE_PRIME),
        ]
        .map(|p| Lane::<Zp31>::new(p as u32, |_| 0, |_| Zp31::one(), |_| 0).unwrap())
        {
            let p = lane.modulus() as u32;
            for x in [
                0,
                1,
                p - 1,
                p,
                p + 1,
                u32::MAX - 1,
                u32::MAX,
                0x8000_0000,
                lane.bound as u32,
            ] {
                assert_eq!(lane.reduce(x), x % p, "{x} mod {p}");
            }
        }
    }
    /// The plain field-arithmetic full reduction the workspace must reproduce.
    fn reference<F: FiniteField>(
        columns: usize,
        entries: &[(u32, F)],
        pivots: &[Option<Vec<(u32, F)>>],
    ) -> (Vec<(u32, F)>, u64) {
        let mut cells = vec![F::zero(); columns];
        for (c, v) in entries {
            cells[*c as usize] = *v;
        }
        let (mut out, mut products) = (Vec::new(), 0);
        for c in 0..columns {
            let v = cells[c];
            if v.is_zero() {
                continue;
            }
            match &pivots[c] {
                Some(row) => {
                    for (cc, w) in &row[1..] {
                        cells[*cc as usize] -= *w * v;
                    }
                    products += (row.len() - 1) as u64;
                }
                None => out.push((c as u32, v)),
            }
        }
        (out, products)
    }

    fn agrees_with_reference<F: FiniteField>(seed: u64, dense_percent: u32) {
        agrees_with_reference_on(seed, dense_percent, any_lane::<F>());
    }

    fn agrees_with_reference_on<F: FiniteField>(seed: u64, dense_percent: u32, lane: Lane<F>) {
        let kernel = LaneKernel { dense_percent };
        let mut rng = StdRng::seed_from_u64(seed);
        let columns = 70;
        let random_tail = |rng: &mut StdRng, from: usize, density: f64| {
            let mut row = Vec::new();
            for c in from..columns {
                if rng.gen_bool(density) {
                    row.push((c as u32, F::new(rng.gen_range(1..u64::MAX))));
                }
            }
            row
        };
        let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
            .map(|c| {
                rng.gen_bool(0.6).then(|| {
                    let mut row = vec![(c as u32, F::one())];
                    let density = if rng.gen_bool(0.5) { 0.9 } else { 0.05 };
                    row.extend(random_tail(&mut rng, c + 1, density));
                    row
                })
            })
            .collect();
        let lanes: Vec<Option<LaneRow<F>>> = pivots
            .iter()
            .map(|p| {
                p.as_ref()
                    .map(|row| LaneRow::from_monic(&lane, kernel, row))
            })
            .collect();
        let mut workspace = LaneWorkspace::new(lane, columns);
        for _ in 0..8 {
            let entries = random_tail(&mut rng, 0, 0.3);
            let mut seen = Vec::new();
            let actual = workspace.reduce(&entries, |c| {
                seen.push(c);
                lanes[c].as_ref()
            });
            assert_eq!(actual, reference(columns, &entries, &pivots), "seed {seed}");
            assert!(seen.windows(2).all(|w| w[0] < w[1]), "ascending, once each");
        }
    }

    /// The workspace's full reduction equals plain field arithmetic, product count included.
    #[test]
    fn test_workspace_matches_a_field_reference() {
        for seed in 0..10 {
            for dense_percent in [0, 25, 101] {
                agrees_with_reference::<Zp31>(seed, dense_percent);
                agrees_with_reference::<Zp32003>(seed, dense_percent);
            }
        }
    }

    /// A dense lane row is smaller than its sparse form, and both report their heap bytes.
    #[test]
    fn test_lane_row_bytes_follow_the_storage_policy() {
        let lane = LaneOptions::SMALL.select::<Zp31>().unwrap();
        let row: Vec<(u32, Zp31)> = (0..101).map(|c| (c, Zp31::one())).collect();
        let dense = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 0 }, &row);
        let sparse = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 101 }, &row);
        assert_eq!(dense.bytes(), 100 * 2);
        assert_eq!(sparse.bytes(), 100 * 6);
    }

    /// A lane row converts back to the monic field row it was made from, under either storage.
    #[test]
    fn test_lane_row_round_trips_to_its_field_row() {
        let lane = LaneOptions::SMALL.select::<Zp32003>().unwrap();
        let mut rng = StdRng::seed_from_u64(3);
        let mut row = vec![(5u32, Zp32003::one())];
        for c in 6..90u32 {
            if rng.gen_bool(0.4) {
                row.push((c, Zp32003::new(rng.gen_range(1..32003))));
            }
        }
        for dense_percent in [0, 101] {
            let lane_row = LaneRow::from_monic(&lane, LaneKernel { dense_percent }, &row);
            assert_eq!(lane_row.lead(), 5);
            assert_eq!(lane_row.to_field(&lane), row);
        }
    }

    // #1183: the 31-bit lane.

    const BABY_BEAR: u32 = 2_013_265_921;
    const KOALA_BEAR: u32 = 2_130_706_433;
    /// The named primes and the edges of the admitted range.
    const THIRTY_ONE_BIT_PRIMES: [u32; 5] = [
        46_349,
        BABY_BEAR,
        KOALA_BEAR,
        2_147_483_629,
        MAX_LANE31_PRIME,
    ];

    /// A 31-bit lane on `p` for its arithmetic alone; its conversions are never called.
    fn arithmetic_31(p: u32) -> Lane<Zp31> {
        Lane::new_31(p, |_| 0, |_| Zp31::one(), |_| 0).unwrap()
    }

    /// A 31-bit lane over `GF(P)` on canonical residues, so the wide kernel can be run at small
    /// primes, where rows cancel to zero often.
    fn canonical_31<const P: u32>() -> Lane<PrimeFieldElement32<P>> {
        Lane::new_31(
            P,
            PrimeFieldElement32::<P>::value,
            |r| PrimeFieldElement32::<P>::new(u64::from(r)),
            PrimeFieldElement32::<P>::value,
        )
        .unwrap()
    }

    /// Fields at 46,337 < p < 2^31 get a 31-bit lane and no small one; every other field none.
    #[test]
    fn test_31_bit_lane_admits_exactly_its_range() {
        assert_eq!(
            LaneOptions::PRIME31
                .select::<Mersenne31>()
                .unwrap()
                .modulus(),
            u64::from(MAX_LANE31_PRIME)
        );
        assert_eq!(
            LaneOptions::PRIME31.select::<BabyBear>().unwrap().modulus(),
            u64::from(BABY_BEAR)
        );
        assert_eq!(
            LaneOptions::PRIME31
                .select::<KoalaBear>()
                .unwrap()
                .modulus(),
            u64::from(KOALA_BEAR)
        );
        assert_eq!(
            LaneOptions::PRIME31
                .select::<Zp2147483647>()
                .unwrap()
                .modulus(),
            u64::from(MAX_LANE31_PRIME)
        );
        assert_eq!(
            LaneOptions::PRIME31
                .select::<PrimeFieldElement32<46_349>>()
                .unwrap()
                .modulus(),
            46_349
        );
        assert!(LaneOptions::SMALL
            .select::<PrimeFieldElement32<46_349>>()
            .is_none());
        assert!(LaneOptions::SMALL.select::<BabyBear>().is_none());
        // The small lane's primes keep it and get no second one.
        assert!(LaneOptions::PRIME31
            .select::<PrimeFieldElement32<MAX_LANE_PRIME>>()
            .is_none());
        assert!(LaneOptions::PRIME31.select::<Zp32003>().is_none());
        assert!(LaneOptions::PRIME31.select::<Zp31>().is_none());
        // Primes above 2^31 get neither.
        assert!(LaneOptions::PRIME31
            .select::<PrimeFieldElement32<2_147_483_659>>()
            .is_none());
        assert!(LaneOptions::PRIME31
            .select::<PrimeFieldElement32<4_294_967_291>>()
            .is_none());
        assert!(LaneOptions::PRIME31
            .select::<PrimeFieldElement64<2_147_483_659>>()
            .is_none());
        assert!(LaneOptions::PRIME31
            .select::<PrimeFieldElement64<18446744069414584321>>()
            .is_none());
        assert!(LaneOptions::PRIME31.select::<Zp13>().is_none());
        assert!(
            Lane::<Zp31>::new_31(MAX_LANE31_PRIME + 1, |_| 0, |_| Zp31::one(), |_| 0).is_none()
        );
        assert!(Lane::<Zp31>::new_31(1, |_| 0, |_| Zp31::one(), |_| 0).is_none());
    }

    /// The overflow proof's arithmetic, exactly: `bound` is a multiple of `p` that holds one more
    /// product inside a `u64`, and is at least a product, so one subtract restores it. Every term
    /// is monotone in `p`, so the largest admitted prime covers the range.
    #[test]
    fn test_31_bit_bound_holds_for_every_admitted_prime() {
        for p in THIRTY_ONE_BIT_PRIMES {
            let bound = u128::from(arithmetic_31(p).bound);
            let p = u128::from(p);
            let square = (p - 1) * (p - 1);
            assert_eq!(bound % p, 0, "{p}");
            assert!(bound >= square, "{p}");
            assert!(bound + square <= u128::from(u64::MAX), "{p}");
            assert!(
                bound >= 1 << 63,
                "{p}: the headroom is about 2^63 even at 2^31 - 1"
            );
        }
    }

    /// A cell at `bound - 1` takes the largest product, `(p - 1)^2`, ten thousand times: no
    /// overflow (a debug build panics on one), the invariant holds and the residue is exact. Then
    /// random cells and products against `u128` arithmetic.
    #[test]
    fn test_31_bit_step_survives_worst_case_products() {
        for p in THIRTY_ONE_BIT_PRIMES {
            let bound = arithmetic_31(p).bound;
            let modulus = u128::from(p);
            let mut cell = bound - 1;
            let mut exact = u128::from(cell) % modulus;
            for _ in 0..10_000 {
                Wide::step::<true>(&mut cell, p - 1, p - 1, bound);
                exact = (exact + u128::from(p - 1) * u128::from(p - 1)) % modulus;
                assert!(cell < bound, "{p}");
                assert_eq!(u128::from(cell) % modulus, exact, "{p}");
            }
            let mut rng = StdRng::seed_from_u64(u64::from(p));
            for _ in 0..10_000 {
                let mut cell = rng.gen_range(0..bound);
                let (value, negated) = (rng.gen_range(0..p), rng.gen_range(0..p));
                let expected =
                    (u128::from(cell) + u128::from(value) * u128::from(negated)) % modulus;
                Wide::step::<true>(&mut cell, value, negated, bound);
                assert!(cell < bound, "{p}");
                assert_eq!(u128::from(cell) % modulus, expected, "{p}");
            }
        }
    }

    /// The 31-bit remainder is exact across the whole `u64` range.
    #[test]
    fn test_31_bit_reduce_is_exact() {
        for p in THIRTY_ONE_BIT_PRIMES.into_iter().chain([2, 3, 31, 32003]) {
            let lane = arithmetic_31(p);
            let q = u64::from(p);
            let mut inputs = vec![
                0,
                1,
                q - 1,
                q,
                q + 1,
                (q - 1) * (q - 1),
                lane.bound - 1,
                lane.bound,
                1 << 63,
                u64::MAX - 1,
                u64::MAX,
            ];
            let mut rng = StdRng::seed_from_u64(q);
            inputs.extend((0..10_000).map(|_| rng.gen::<u64>()));
            for x in inputs {
                assert_eq!(u64::from(lane.reduce_wide(x)), x % q, "{x} mod {p}");
            }
        }
    }

    /// The 31-bit lane's echelon form and work counters equal the accumulator kernel's, under
    /// every storage policy, over 32- and 64-bit field types.
    #[test]
    fn test_31_bit_lane_matches_the_accumulator_kernel() {
        for seed in 0..6 {
            for dense_percent in [0, 25, 101] {
                let kernel = LaneKernel { dense_percent };
                agrees_with_accumulator::<Mersenne31>(seed, kernel, 0.3);
                agrees_with_accumulator::<BabyBear>(seed, kernel, 0.3);
                agrees_with_accumulator::<KoalaBear>(seed, kernel, 0.3);
                agrees_with_accumulator::<Zp2147483647>(seed, kernel, 0.3);
                agrees_with_accumulator::<PrimeFieldElement32<46_349>>(seed, kernel, 0.3);
            }
        }
    }

    /// The wide kernel at small primes, where rows cancel often. At GF(31) the correction is
    /// compiled out; at 2^31 - 1 it runs from five columns on.
    #[test]
    fn test_31_bit_kernel_is_exact_at_small_primes() {
        for seed in 0..8 {
            for dense_percent in [0, 25, 101] {
                let kernel = LaneKernel { dense_percent };
                agrees_on_lane(seed, kernel, 0.3, &canonical_31::<31>());
                agrees_on_lane(seed, kernel, 0.3, &canonical_31::<32003>());
            }
        }
        assert!(!arithmetic_31(31).needs_correction(1 << 20));
        // bounds.py's λ = 4 at 2^31 - 1: four products fit a u64 above a residue, five do not.
        assert!(!arithmetic_31(MAX_LANE31_PRIME).needs_correction(4));
        assert!(arithmetic_31(MAX_LANE31_PRIME).needs_correction(5));
    }

    /// Hundreds of maximal products on one cell at each named 31-bit prime.
    #[test]
    fn test_31_bit_lane_survives_many_maximal_products() {
        maximal_products_on_one_cell::<Mersenne31>();
        maximal_products_on_one_cell::<BabyBear>();
        maximal_products_on_one_cell::<KoalaBear>();
        maximal_products_on_one_cell::<Zp2147483647>();
    }

    /// The 31-bit workspace's full reduction equals plain field arithmetic.
    #[test]
    fn test_31_bit_workspace_matches_a_field_reference() {
        for seed in 0..10 {
            for dense_percent in [0, 25, 101] {
                agrees_with_reference::<Mersenne31>(seed, dense_percent);
                agrees_with_reference::<BabyBear>(seed, dense_percent);
                agrees_with_reference::<KoalaBear>(seed, dense_percent);
                agrees_with_reference::<Zp2147483647>(seed, dense_percent);
            }
        }
    }

    /// A 31-bit lane row stores `u32` values, half a `u64` field's coefficient bytes, and its
    /// working cells are `u64`.
    #[test]
    fn test_31_bit_lane_row_stores_u32_values() {
        let lane = LaneOptions::PRIME31.select::<Zp2147483647>().unwrap();
        let row: Vec<(u32, Zp2147483647)> = (0..101)
            .map(|c| (c, Zp2147483647::new(if c == 0 { 1 } else { 2_147_483_646 })))
            .collect();
        let dense = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 0 }, &row);
        let sparse = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 101 }, &row);
        assert_eq!(dense.bytes(), 100 * 4);
        assert_eq!(sparse.bytes(), 100 * 8);
        assert_eq!(dense.to_field(&lane), row);
        assert_eq!(sparse.to_field(&lane), row);
        assert_eq!(lane.cell_bytes(), 8);
        assert_eq!(LaneOptions::SMALL.select::<Zp31>().unwrap().cell_bytes(), 4);
    }

    /// #1595: the workspace over pivots built by `from_shared`, with four- or two-byte columns,
    /// against plain field arithmetic and the same pivots built by `from_monic`.
    fn shared_agrees_with_reference<F: FiniteField>(seed: u64, narrow: bool, lane: Lane<F>) {
        assert!(lane.is_31_bit());
        let mut rng = StdRng::seed_from_u64(seed);
        let columns = 300;
        let random_tail = |rng: &mut StdRng, from: usize, density: f64| {
            let mut row = Vec::new();
            for c in from..columns {
                if rng.gen_bool(density) {
                    row.push((c as u32, F::new(rng.gen_range(1..u64::MAX))));
                }
            }
            row
        };
        let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
            .map(|c| {
                rng.gen_bool(0.6).then(|| {
                    let mut row = vec![(c as u32, F::one())];
                    let density = if rng.gen_bool(0.2) { 0.9 } else { 0.05 };
                    row.extend(random_tail(&mut rng, c + 1, density));
                    row
                })
            })
            .collect();
        let shared: Vec<Option<LaneRow<F>>> = pivots
            .iter()
            .map(|p| {
                p.as_ref().map(|row| {
                    let handles: Vec<u32> = row.iter().map(|e| e.0).collect();
                    let handles = if narrow {
                        super::SharedLaneColumns::Narrow(
                            handles.iter().map(|&c| c as u16).collect(),
                        )
                    } else {
                        super::SharedLaneColumns::Wide(handles)
                    };
                    let coefficients: std::sync::Arc<[F]> = row.iter().map(|e| e.1).collect();
                    LaneRow::from_shared(&lane, handles, coefficients)
                })
            })
            .collect();
        let owned: Vec<Option<LaneRow<F>>> = pivots
            .iter()
            .map(|p| {
                p.as_ref()
                    .map(|row| LaneRow::from_monic(&lane, lane.kernel(), row))
            })
            .collect();
        assert!(shared
            .iter()
            .flatten()
            .any(|r| matches!(r.body, super::Body::Shared31(_))));
        assert!(
            shared.iter().flatten().any(|r| !r.is_sparse()),
            "a dense row stays owned"
        );
        let mut workspace = LaneWorkspace::new(lane, columns);
        for _ in 0..8 {
            let entries = random_tail(&mut rng, 0, 0.3);
            let expected = workspace.reduce(&entries, |c| owned[c].as_ref());
            assert_eq!(
                expected,
                reference(columns, &entries, &pivots),
                "seed {seed}"
            );
            let actual = workspace.reduce(&entries, |c| shared[c].as_ref());
            assert_eq!(actual, expected, "seed {seed}, narrow {narrow}");
        }
        for (s, o) in shared.iter().flatten().zip(owned.iter().flatten()) {
            assert_eq!(s.to_field(&lane), o.to_field(&lane));
            assert_eq!(s.nonzeros(), o.nonzeros());
        }
    }

    /// #1595: a 31-bit workspace reduces over shared sparse pivots, four- or two-byte columns, to
    /// the same entries and product count as over lane-owned pivots and a field reference.
    #[test]
    fn test_31_bit_shared_pivots_match_owned_pivots() {
        assert!(any_lane::<Mersenne31>().field_maps);
        assert!(!canonical_31::<46_349>().field_maps);
        for seed in 0..6 {
            for narrow in [false, true] {
                shared_agrees_with_reference(seed, narrow, any_lane::<Mersenne31>());
                shared_agrees_with_reference(seed, narrow, any_lane::<BabyBear>());
                shared_agrees_with_reference(seed, narrow, any_lane::<Zp2147483647>());
                // Maps of its own, not the field's: read through the lane's `fn` pointers.
                shared_agrees_with_reference(seed, narrow, canonical_31::<46_349>());
            }
        }
    }

    // #1408: the 64-bit lane.

    type Goldilocks = PrimeFieldElement64<GOLDILOCKS>;
    type Gf59 = PrimeFieldElement64<W59>;
    type Above32 = PrimeFieldElement64<ABOVE_32>;
    const GOLDILOCKS: u64 = 0xFFFF_FFFF_0000_0001;
    /// 2^64 - 59, the largest prime below 2^64.
    const W59: u64 = 18_446_744_073_709_551_557;
    /// 2^32 + 15, the first prime above 2^32.
    const ABOVE_32: u64 = 4_294_967_311;

    /// Each named prime's field-offered lane, its conversions dropped.
    fn lanes_64() -> [(u64, Lane<()>); 3] {
        fn erase<F>(lane: Lane<F>) -> Lane<()> {
            Lane::new_64(lane.modulus, |_| 0, |_| (), |_| 0, lane.fold).unwrap()
        }
        [
            (
                GOLDILOCKS,
                erase(LaneOptions::PRIME64.select::<Goldilocks>().unwrap()),
            ),
            (W59, erase(LaneOptions::PRIME64.select::<Gf59>().unwrap())),
            (
                ABOVE_32,
                erase(LaneOptions::PRIME64.select::<Above32>().unwrap()),
            ),
        ]
    }

    /// A 64-bit lane over `GF(P)` held canonically, read by a plain remainder, so the kernel can
    /// be run at small primes, where rows cancel to zero often.
    fn canonical_64<const P: u64>() -> Lane<PrimeFieldElement64<P>> {
        Lane::new_64(
            P,
            PrimeFieldElement64::<P>::value,
            PrimeFieldElement64::<P>::new,
            PrimeFieldElement64::<P>::value,
            |t| (t % u128::from(P)) as u64,
        )
        .unwrap()
    }

    /// Goldilocks, 2^64 - 59 and the first prime above 2^32 get the 64-bit lane and no other;
    /// primes below 2^32 do not get it.
    #[test]
    fn test_64_bit_lane_admits_exactly_its_range() {
        assert_eq!(
            LaneOptions::PRIME64
                .select::<Goldilocks>()
                .unwrap()
                .modulus(),
            GOLDILOCKS
        );
        assert_eq!(
            LaneOptions::PRIME64.select::<Gf59>().unwrap().modulus(),
            W59
        );
        assert_eq!(
            LaneOptions::PRIME64.select::<Above32>().unwrap().modulus(),
            ABOVE_32
        );
        assert_eq!(MIN_LANE64_PRIME, 1 << 32);
        assert!(
            LaneOptions::SMALL.select::<Goldilocks>().is_none()
                && LaneOptions::PRIME31.select::<Goldilocks>().is_none()
        );
        assert!(
            LaneOptions::SMALL.select::<Gf59>().is_none()
                && LaneOptions::PRIME31.select::<Gf59>().is_none()
        );
        assert!(
            LaneOptions::SMALL.select::<Above32>().is_none()
                && LaneOptions::PRIME31.select::<Above32>().is_none()
        );
        assert!(LaneOptions::PRIME64
            .select::<PrimeFieldElement64<4_294_967_291>>()
            .is_none());
        assert!(LaneOptions::PRIME64.select::<Zp2147483647>().is_none());
        assert!(LaneOptions::PRIME64.select::<Zp13>().is_none());
        assert!(LaneOptions::PRIME64.select::<Mersenne31>().is_none());
        assert!(LaneOptions::PRIME64
            .select::<PrimeFieldElement32<4_294_967_291>>()
            .is_none());
        assert!(Lane::<()>::new_64(1, |_| 0, |_| (), |_| 0, |_| 0).is_none());
    }

    /// `K = 2^128 mod p`, against values derived by hand: for Goldilocks 2^64 = 2^32 - 1, so
    /// 2^128 = 2^64 - 2^33 + 1 = -2^32; for 2^64 - 59, 59^2; for 2^32 + 15, 15^4.
    #[test]
    fn test_64_bit_k_is_two_to_the_128_mod_p() {
        let [(_, goldilocks), (_, w59), (_, above)] = lanes_64();
        assert_eq!(goldilocks.bound, GOLDILOCKS - (1 << 32));
        assert_eq!(w59.bound, 59 * 59);
        assert_eq!(above.bound, 15u64.pow(4));
        for (p, lane) in lanes_64() {
            assert!(lane.bound < p);
            assert_eq!(
                (u128::MAX % u128::from(p) + 1) % u128::from(p),
                u128::from(lane.bound),
                "{p}"
            );
        }
    }

    /// The carry proof's arithmetic, exactly: the largest wrapped sum is `(p - 1)^2 - 1`, and
    /// that plus `K` is below `p^2`, which fits a `u128`.
    #[test]
    fn test_64_bit_carry_bound_holds() {
        for (p, lane) in lanes_64() {
            let p = u128::from(p);
            let square = (p - 1) * (p - 1);
            let (wrapped, carry) = u128::MAX.overflowing_add(square);
            assert!(carry, "{p}");
            assert_eq!(wrapped, square - 1, "{p}");
            let corrected = wrapped.checked_add(u128::from(lane.bound)).unwrap();
            assert!(corrected < p.checked_mul(p).unwrap(), "{p}");
        }
    }

    /// The step at its edges: a cell at `2^128 - 1` takes the largest product `(p - 1)^2`, which
    /// carries with the largest wrapped sum; then ten thousand maximal products on one cell; then
    /// random cells and products. The residue is exact throughout, and a debug build would panic
    /// on a second carry.
    #[test]
    fn test_64_bit_step_survives_worst_case_products() {
        for (p, lane) in lanes_64() {
            let (k, modulus) = (Long::bound(&lane), u128::from(p));
            let square = (modulus - 1) * (modulus - 1);
            let residue = |x: u128| x % modulus;
            let mut cell = u128::MAX;
            let expected = (residue(u128::MAX) + residue(square)) % modulus;
            Long::step::<true>(&mut cell, p - 1, p - 1, k);
            assert_eq!(cell, square - 1 + k, "{p}");
            assert_eq!(residue(cell), expected, "{p}");

            let mut cell = u128::MAX;
            let mut exact = residue(cell);
            for _ in 0..10_000 {
                Long::step::<true>(&mut cell, p - 1, p - 1, k);
                exact = (exact + residue(square)) % modulus;
                assert_eq!(residue(cell), exact, "{p}");
            }
            let mut rng = StdRng::seed_from_u64(p);
            for _ in 0..10_000 {
                let mut cell = rng.gen::<u128>();
                let (value, negated) = (rng.gen_range(0..p), rng.gen_range(1..p));
                let expected =
                    (residue(cell) + residue(u128::from(value) * u128::from(negated))) % modulus;
                Long::step::<false>(&mut cell, value, negated, k);
                assert_eq!(residue(cell), expected, "{p}");
            }
        }
    }

    /// Each field's read is `t mod p` over the whole `u128` range: products at `(p - 1)^2`, cells
    /// at 2^128 - 1, and high words below, at and above `p`.
    #[test]
    fn test_64_bit_read_is_exact() {
        for (p, lane) in lanes_64() {
            let modulus = u128::from(p);
            let mut inputs = vec![
                0,
                1,
                modulus - 1,
                modulus,
                modulus + 1,
                (modulus - 1) * (modulus - 1),
                (modulus - 1) * (modulus - 1) - 1 + u128::from(lane.bound),
                u128::from(u64::MAX),
                1 << 64,
                u128::MAX - 1,
                u128::MAX,
            ];
            for high in [0, 1, p - 1, p, p + 1, u64::MAX - 1, u64::MAX] {
                for low in [0, 1, p - 1, u64::MAX] {
                    inputs.push((u128::from(high) << 64) | u128::from(low));
                }
            }
            let mut rng = StdRng::seed_from_u64(p);
            inputs.extend((0..10_000).map(|_| rng.gen::<u128>()));
            for t in inputs {
                assert_eq!(u128::from((lane.fold)(t)), t % modulus, "{t} mod {p}");
            }
        }
    }

    /// The 64-bit lane's echelon form and work counters equal the accumulator kernel's, under
    /// every storage policy.
    #[test]
    fn test_64_bit_lane_matches_the_accumulator_kernel() {
        for seed in 0..6 {
            for dense_percent in [0, 25, 101] {
                let kernel = LaneKernel { dense_percent };
                agrees_with_accumulator::<Goldilocks>(seed, kernel, 0.3);
                agrees_with_accumulator::<Gf59>(seed, kernel, 0.3);
                agrees_with_accumulator::<Above32>(seed, kernel, 0.3);
            }
        }
    }

    /// The 64-bit kernel at small primes, where rows cancel often.
    #[test]
    fn test_64_bit_kernel_is_exact_at_small_primes() {
        for seed in 0..8 {
            for dense_percent in [0, 25, 101] {
                let kernel = LaneKernel { dense_percent };
                agrees_on_lane(seed, kernel, 0.3, &canonical_64::<31>());
                agrees_on_lane(seed, kernel, 0.3, &canonical_64::<2_147_483_647>());
            }
        }
    }

    /// Hundreds of maximal products on one cell, in the kernel.
    #[test]
    fn test_64_bit_lane_survives_many_maximal_products() {
        maximal_products_on_one_cell::<Goldilocks>();
        maximal_products_on_one_cell::<Gf59>();
        maximal_products_on_one_cell::<Above32>();
    }

    /// The 64-bit workspace's full reduction equals plain field arithmetic on random rows.
    #[test]
    fn test_64_bit_workspace_matches_a_field_reference() {
        for seed in 0..10 {
            for dense_percent in [0, 25, 101] {
                agrees_with_reference::<Goldilocks>(seed, dense_percent);
                agrees_with_reference::<Gf59>(seed, dense_percent);
                agrees_with_reference::<Above32>(seed, dense_percent);
            }
        }
    }

    /// The workspace in `lane` over `columns` columns against the field reference on all-maximum
    /// rows (every entry `p - 1`) and on rows of length 0 and 1, against pivots that are all
    /// `p - 1` or a lead alone.
    fn edge_rows_agree<F: FiniteField>(lane: Lane<F>, columns: usize) {
        let minus_one = -F::one();
        let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
            .map(|c| {
                (c < columns - 3).then(|| {
                    let mut row = vec![(c as u32, F::one())];
                    if c % 5 != 0 {
                        row.extend((c + 1..columns).map(|cc| (cc as u32, minus_one)));
                    }
                    row
                })
            })
            .collect();
        // All p - 1 cancels with multiplier 1; all ones takes multiplier p - 1, so its products
        // against an all-(p - 1) pivot are (p - 1)^2, the largest.
        let full = |v: F| (0..columns as u32).map(|c| (c, v)).collect::<Vec<_>>();
        let rows = [
            Vec::new(),
            vec![(0, minus_one)],
            vec![(5, F::one())],
            vec![(7, minus_one)],
            vec![(columns as u32 - 1, minus_one)],
            full(minus_one),
            full(F::one()),
        ];
        for dense_percent in [0, 101] {
            let kernel = LaneKernel { dense_percent };
            let lanes: Vec<Option<LaneRow<F>>> = pivots
                .iter()
                .map(|p| {
                    p.as_ref()
                        .map(|row| LaneRow::from_monic(&lane, kernel, row))
                })
                .collect();
            let mut workspace = LaneWorkspace::new(lane, columns);
            for entries in &rows {
                let actual = workspace.reduce(entries, |c| lanes[c].as_ref());
                assert_eq!(actual, reference(columns, entries, &pivots), "{entries:?}");
            }
        }
    }

    #[test]
    fn test_64_bit_workspace_is_exact_on_maximal_and_short_rows() {
        edge_rows_agree(LaneOptions::PRIME64.select::<Goldilocks>().unwrap(), 40);
        edge_rows_agree(LaneOptions::PRIME64.select::<Gf59>().unwrap(), 40);
        edge_rows_agree(LaneOptions::PRIME64.select::<Above32>().unwrap(), 40);
    }

    /// #1840: the small lane's workspace, which the final interreduction sweeps in, on the same
    /// rows. At GF(7681) the conditional subtract is compiled out up to 72 columns and in from
    /// 73; GF(13) and GF(31) never need it here, and GF(32003) and the largest lane prime always do.
    #[test]
    fn test_small_workspace_is_exact_on_maximal_and_short_rows() {
        type F7681 = PrimeFieldElement32<7681>;
        type FMax = PrimeFieldElement32<MAX_LANE_PRIME>;
        assert!(!LaneOptions::SMALL
            .select::<F7681>()
            .unwrap()
            .needs_correction(72));
        assert!(LaneOptions::SMALL
            .select::<F7681>()
            .unwrap()
            .needs_correction(73));
        for columns in [40, 72, 73, 200] {
            edge_rows_agree(
                LaneOptions::SMALL
                    .select::<PrimeFieldElement32<13>>()
                    .unwrap(),
                columns,
            );
            edge_rows_agree(LaneOptions::SMALL.select::<Zp31>().unwrap(), columns);
            edge_rows_agree(LaneOptions::SMALL.select::<F7681>().unwrap(), columns);
            edge_rows_agree(LaneOptions::SMALL.select::<Zp32003>().unwrap(), columns);
            edge_rows_agree(LaneOptions::SMALL.select::<FMax>().unwrap(), columns);
        }
    }

    /// A 64-bit lane row stores `u64` values and converts back; its working cells are `u128`.
    #[test]
    fn test_64_bit_lane_row_stores_u64_values() {
        let lane = LaneOptions::PRIME64.select::<Gf59>().unwrap();
        let row: Vec<(u32, Gf59)> = (0..101)
            .map(|c| {
                (
                    c,
                    Gf59::new(if c == 0 { 1 } else { W59 - 1 - u64::from(c) }),
                )
            })
            .collect();
        let dense = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 0 }, &row);
        let sparse = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 101 }, &row);
        assert_eq!(dense.bytes(), 100 * 8);
        assert_eq!(sparse.bytes(), 100 * 12);
        assert_eq!(dense.to_field(&lane), row);
        assert_eq!(sparse.to_field(&lane), row);
        assert_eq!(lane.cell_bytes(), 16);
        assert_eq!(lane.canonical(&Gf59::new(W59 - 1)), W59 - 1);
    }

    /// A 64-bit lane row goes dense only from half its span, where it is no larger than its field
    /// row; the narrow lanes keep the default.
    #[test]
    fn test_64_bit_lane_rows_go_dense_from_half_their_span() {
        let lane = LaneOptions::PRIME64.select::<Goldilocks>().unwrap();
        assert_eq!(lane.kernel().dense_percent, 50);
        assert_eq!(
            LaneOptions::SMALL.select::<Zp31>().unwrap().kernel(),
            LaneKernel::default()
        );
        assert_eq!(
            LaneOptions::PRIME31.select::<BabyBear>().unwrap().kernel(),
            LaneKernel::default()
        );
        // Lead at 0, then 100 columns of span holding 49 or 50 nonzeros.
        let row = |nonzeros: u32| -> Vec<(u32, Goldilocks)> {
            std::iter::once((0, Goldilocks::one()))
                .chain((1..=nonzeros).map(|k| (2 * k - 1, Goldilocks::new(7))))
                .chain(std::iter::once((100, Goldilocks::new(3))))
                .collect()
        };
        let sparse = LaneRow::from_monic(&lane, lane.kernel(), &row(48));
        let dense = LaneRow::from_monic(&lane, lane.kernel(), &row(49));
        assert_eq!(sparse.bytes(), 49 * 12);
        assert_eq!(dense.bytes(), 100 * 8);
        assert!(dense.bytes() <= 50 * std::mem::size_of::<(u32, Goldilocks)>());
    }

    /// The byte lane with both cell widths, for a field the width admits.
    fn byte_lanes<F: FiniteField>() -> Vec<Lane<F>> {
        [ByteCells::U32, ByteCells::U16]
            .into_iter()
            .filter_map(Lane::<F>::byte_for)
            .collect()
    }

    /// `u32` cells admit every prime below 256; `u16` cells only up to [`MAX_BYTE16_PRIME`], the
    /// last at which a cell holds its bound plus one maximal product.
    #[test]
    fn test_byte_lane_admits_exactly_its_range() {
        assert_eq!(MAX_BYTE16_PRIME, 181);
        let square = (MAX_BYTE16_PRIME - 1).pow(2);
        assert!(2 * square + MAX_BYTE16_PRIME <= u32::from(u16::MAX));
        assert!(
            2 * 190u32.pow(2) + 191 > u32::from(u16::MAX),
            "191 is the next prime"
        );
        assert_eq!(byte_lanes::<Zp31>().len(), 2);
        assert_eq!(byte_lanes::<PrimeFieldElement32<181>>().len(), 2);
        assert_eq!(byte_lanes::<PrimeFieldElement32<191>>().len(), 1);
        assert_eq!(byte_lanes::<PrimeFieldElement32<251>>().len(), 1);
        assert!(byte_lanes::<PrimeFieldElement32<257>>().is_empty());
        assert!(byte_lanes::<Zp32003>().is_empty());
        assert!(byte_lanes::<BabyBear>().is_empty());
        for lane in byte_lanes::<Zp31>() {
            assert_eq!(lane.modulus(), 31);
            assert!(!lane.bands());
        }
        // #1792's read: `u16` cells pay from a tenth of the span; `u32` cells keep the default.
        assert_eq!(
            Lane::<Zp31>::byte_for(ByteCells::U16).unwrap().kernel(),
            LaneKernel {
                dense_percent: LaneKernel::DENSE_PERCENT_BYTE16
            }
        );
        assert_eq!(LaneKernel::DENSE_PERCENT_BYTE16, 10);
        assert_eq!(
            Lane::<Zp31>::byte_for(ByteCells::U32).unwrap().kernel(),
            LaneKernel::default()
        );
        assert_eq!(
            Lane::<Zp31>::byte_for(ByteCells::U16).unwrap().cell_bytes(),
            2
        );
        assert_eq!(
            Lane::<Zp31>::byte_for(ByteCells::U32).unwrap().cell_bytes(),
            4
        );
    }

    /// Both byte widths eliminate as the accumulator does, entry for entry and count for count.
    #[test]
    fn test_byte_lanes_match_the_accumulator_kernel() {
        for seed in 0..12 {
            for dense_percent in [0, 25, 101] {
                let kernel = LaneKernel { dense_percent };
                for lane in byte_lanes::<Zp31>() {
                    agrees_on_lane(seed, kernel, 0.15, &lane);
                    agrees_on_lane(seed, kernel, 0.6, &lane);
                }
                for lane in byte_lanes::<PrimeFieldElement32<181>>() {
                    agrees_on_lane(seed, kernel, 0.3, &lane);
                }
                for lane in byte_lanes::<PrimeFieldElement32<251>>() {
                    agrees_on_lane(seed, kernel, 0.3, &lane);
                }
            }
        }
    }

    /// Hundreds of maximal products on one cell, at the largest prime of each width, where the
    /// `u16` cell has exactly one product of headroom.
    #[test]
    fn test_byte_lanes_survive_many_maximal_products() {
        for lane in byte_lanes::<PrimeFieldElement32<181>>() {
            maximal_products_on_lane(&lane);
        }
        for lane in byte_lanes::<PrimeFieldElement32<251>>() {
            maximal_products_on_lane(&lane);
        }
        for lane in byte_lanes::<Zp31>() {
            maximal_products_on_lane(&lane);
        }
    }

    /// The workspace reduces in either byte width as plain field arithmetic does.
    #[test]
    fn test_byte_workspace_matches_a_field_reference() {
        for seed in 0..10 {
            for dense_percent in [0, 25, 101] {
                for lane in byte_lanes::<Zp31>() {
                    agrees_with_reference_on(seed, dense_percent, lane);
                }
                for lane in byte_lanes::<PrimeFieldElement32<181>>() {
                    agrees_with_reference_on(seed, dense_percent, lane);
                }
            }
        }
    }

    /// A byte lane row holds one byte a value and round-trips to its field row.
    #[test]
    fn test_byte_lane_row_stores_u8_values() {
        let row: Vec<(u32, Zp31)> = std::iter::once((0, Zp31::one()))
            .chain((1..=100).map(|c| (c, Zp31::new(u64::from(1 + c % 30)))))
            .collect();
        for lane in byte_lanes::<Zp31>() {
            let dense = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 0 }, &row);
            let sparse = LaneRow::from_monic(&lane, LaneKernel { dense_percent: 101 }, &row);
            assert_eq!(dense.bytes(), 100);
            assert_eq!(sparse.bytes(), 100 * 5);
            assert_eq!(dense.to_field(&lane), row);
            assert_eq!(sparse.to_field(&lane), row);
        }
    }
}
