//! Forward elimination over a 4-limb Montgomery prime field in 9-limb cells with delayed
//! reduction (#1817). Both engines select it behind a switch that is off by default
//! (`SignatureTuning::wide_lane`, `F4Lanes::wide_lane`), and only where [`WideLane::offered`]
//! answers.
//!
//! The field stores `x̃ = x * 2^256 mod p` in four limbs. A cell is nine limbs, an integer `C`
//! below `2^576`, with the invariant
//!
//! ```text
//! C ≡ x * 2^576 (mod p)        where x is the cell's field value.
//! ```
//!
//! - **load**: `x̃` placed in limbs 5 to 8;
//! - **multiplier**, once per pivot application: `m = REDC((p - f̃) * s)` with `s = 2^320 mod p`,
//!   the Montgomery form of `-f * 2^64`;
//! - **step**: `C += ṽ * m`, the unreduced 8-limb product, its carry into limb 8;
//! - **read**: five Montgomery rounds and two conditional subtracts leave `x̃`;
//! - **zero test**: a cell is the integer zero exactly when nothing was loaded or added, so the
//!   kernel keeps no touched bitmap. A cancelled cell is a nonzero integer that reads zero.
//!
//! The bound: the top limb of `p` is below [`TOP_LIMB_BOUND`], and a cell takes at most `2^32`
//! products between a load and a read, which holds because a row applies a pivot at most once and
//! the kernel refuses a matrix of [`MAX_COLUMNS`] columns or more. Then no step carries out of
//! limb 8 and a read is below `3p`. The proof is §3 of `docs/research/bn254-reduction-count.md`
//! (capacity lemma, read lemma, zero test); this file's tests check the inequality in exact
//! integers for every field the crate admits.
//!
//! The kernel has the shape of that note's §4: a pivot is its columns and its Montgomery limbs
//! apart, sparse, with no entry for its unit lead; the walk reads a cell when it reaches it; a new
//! pivot scales its nonzeros only. There is no dense pivot form. The output matches
//! [`crate::linalg::reduce_rows_against_pivots_with`] entry for entry; `peak_nonzeros` is sampled
//! at row boundaries only, as in the word lanes.

use std::marker::PhantomData;

use crate::{
    linalg::sparse::{EliminationStatistics, SparseMatrix, SparseRow},
    FiniteField,
};

/// A stored Montgomery residue, little-endian.
type Limbs = [u64; 4];
/// A working-row cell, little-endian.
type Cell = [u64; 9];

/// Bytes one working-row cell takes: 72.
pub const CELL_BYTES: usize = size_of::<Cell>();

const EMPTY: Cell = [0; 9];
const NOUGHT: Limbs = [0; 4];
const NONE: u32 = u32::MAX;

/// The lane admits an odd modulus whose top limb is below this, `2^63 - 2^30`: every admitted
/// modulus is below `2^255`. BN254's and BLS12-381's scalar fields are inside; a full 256-bit
/// modulus such as secp256k1's is not.
pub const TOP_LIMB_BOUND: u64 = (1 << 63) - (1 << 30);

/// The kernel takes fewer columns than this, so no cell takes `2^32` products and every column
/// fits a `u32` beside the kernel's empty marker.
pub const MAX_COLUMNS: usize = u32::MAX as usize;

/// The engines are offered the lane from a modulus of `2^192`, one whose top limb is nonzero
/// ([`WideLane::offered`]). Below it most of a stored residue's limbs are zero and nothing has
/// measured 72-byte cells against the field's own product: the crate's one such field is the
/// 68-bit Proth68 scalar field.
pub const MIN_OFFERED_BITS: u32 = 192;

/// The 9-limb arithmetic of one modulus.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Arithmetic {
    p: Limbs,
    /// `-p^{-1} mod 2^64`.
    p_prime: u64,
    /// `2^320 mod p`: the Montgomery form of `2^64`.
    shift: Limbs,
    /// `2^256 mod p`: the Montgomery form of one.
    one: Limbs,
}

#[inline(always)]
fn mac(acc: u64, a: u64, b: u64, carry: u64) -> (u64, u64) {
    let wide = (a as u128) * (b as u128) + (acc as u128) + (carry as u128);
    (wide as u64, (wide >> 64) as u64)
}

#[inline(always)]
fn less_than(a: &Limbs, b: &Limbs) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

#[inline(always)]
fn sub_assign(a: &mut Limbs, b: &Limbs) {
    let mut borrow = false;
    for i in 0..4 {
        (a[i], borrow) = a[i].borrowing_sub(b[i], borrow);
    }
}

impl Arithmetic {
    /// The arithmetic of `p`, or `None` if `p` is even, one, or its top limb reaches
    /// [`TOP_LIMB_BOUND`].
    fn new(p: Limbs) -> Option<Self> {
        if p[0] & 1 == 0 || p == [1, 0, 0, 0] || p[3] >= TOP_LIMB_BOUND {
            return None;
        }
        // Newton's iteration doubles the correct low bits: 1, 2, 4, .., 64.
        let mut inverse = 1u64;
        for _ in 0..6 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(p[0].wrapping_mul(inverse)));
        }
        let power = |exponent: u32| {
            let mut x = [1, 0, 0, 0];
            for _ in 0..exponent {
                // `x < p < 2^255`, so doubling cannot carry out of four limbs.
                let mut carry = 0;
                for limb in &mut x {
                    let doubled = (*limb << 1) | carry;
                    carry = *limb >> 63;
                    *limb = doubled;
                }
                if !less_than(&x, &p) {
                    sub_assign(&mut x, &p);
                }
            }
            x
        };
        Some(Self {
            p,
            p_prime: inverse.wrapping_neg(),
            shift: power(320),
            one: power(256),
        })
    }

    /// `rounds` Montgomery rounds over a nine-limb value: the result is in limbs `rounds..`.
    #[inline(always)]
    fn rounds(&self, t: &mut Cell, rounds: usize) {
        for i in 0..rounds {
            let q = t[i].wrapping_mul(self.p_prime);
            let mut carry = 0;
            for j in 0..4 {
                (t[i + j], carry) = mac(t[i + j], q, self.p[j], carry);
            }
            let mut carried = false;
            (t[i + 4], carried) = t[i + 4].carrying_add(carry, carried);
            for limb in &mut t[i + 5..] {
                (*limb, carried) = limb.carrying_add(0, carried);
            }
            debug_assert!(!carried, "the cell bound keeps a read inside limb 8");
        }
    }

    /// `a * b / 2^256 mod p`, reduced, for `a, b < p`: the field's product on Montgomery forms.
    #[inline]
    fn mul(&self, a: &Limbs, b: &Limbs) -> Limbs {
        let mut t = EMPTY;
        madd(&mut t, a, b);
        self.rounds(&mut t, 4);
        debug_assert_eq!(t[8], 0);
        let mut out = [t[4], t[5], t[6], t[7]];
        if !less_than(&out, &self.p) {
            sub_assign(&mut out, &self.p);
        }
        out
    }

    /// The multiplier that subtracts `factor` times a pivot: the Montgomery form of
    /// `-factor * 2^64`, for a nonzero reduced `factor` in Montgomery form.
    #[inline]
    fn multiplier(&self, factor: &Limbs) -> Limbs {
        let mut negated = self.p;
        sub_assign(&mut negated, factor);
        self.mul(&negated, &self.shift)
    }

    /// The reduced Montgomery form of the value a cell holds.
    #[inline(always)]
    fn read(&self, cell: &Cell) -> Limbs {
        let mut t = *cell;
        self.rounds(&mut t, 5);
        let mut out = [t[5], t[6], t[7], t[8]];
        // Below 3p (the note's read lemma), so two conditional subtracts finish.
        for _ in 0..2 {
            if !less_than(&out, &self.p) {
                sub_assign(&mut out, &self.p);
            }
        }
        debug_assert!(less_than(&out, &self.p));
        out
    }
}

/// A cell holding one entry, from its Montgomery form.
#[inline(always)]
fn load(montgomery: &Limbs) -> Cell {
    let [a, b, c, d] = *montgomery;
    [0, 0, 0, 0, 0, a, b, c, d]
}

/// `cell += a * b`, the unreduced 8-limb product.
#[inline(always)]
fn madd(cell: &mut Cell, a: &Limbs, b: &Limbs) {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0;
        for j in 0..4 {
            (t[i + j], carry) = mac(t[i + j], a[i], b[j], carry);
        }
        t[i + 4] = carry;
    }
    let mut carried = false;
    for k in 0..8 {
        (cell[k], carried) = cell[k].carrying_add(t[k], carried);
    }
    let (top, overflowed) = cell[8].overflowing_add(u64::from(carried));
    debug_assert!(!overflowed, "a carry out of limb 8: too many products");
    cell[8] = top;
}

/// The stored Montgomery limbs of `x`, through the field's own map so the call inlines.
#[inline(always)]
fn limbs<F: FiniteField>(x: &F) -> Limbs {
    match F::montgomery_representation() {
        Some(representation) => (representation.limbs)(x),
        None => unreachable!("a wide lane over a field without Montgomery limbs"),
    }
}

/// The element whose stored limbs are `limbs`, which are reduced.
#[inline(always)]
fn element<F: FiniteField>(limbs: Limbs) -> F {
    match F::montgomery_representation() {
        Some(representation) => (representation.element)(limbs),
        None => unreachable!("a wide lane over a field without Montgomery limbs"),
    }
}

/// A monic row right of its unit lead: columns ascending, and as many Montgomery values.
#[derive(Clone, Debug, Default)]
struct Pivot {
    columns: Vec<u32>,
    values: Vec<Limbs>,
}

impl Pivot {
    fn tail(&self) -> usize {
        self.columns.last().map_or(0, |&c| c as usize + 1)
    }
}

/// `cells += multiplier * pivot`, unreduced.
#[inline(always)]
fn apply(cells: &mut [Cell], pivot: &Pivot, multiplier: &Limbs) {
    for (&column, value) in pivot.columns.iter().zip(&pivot.values) {
        madd(&mut cells[column as usize], value, multiplier);
    }
}

/// A 4-limb Montgomery prime field viewed as 9-limb cells. From [`Self::for_field`].
pub struct WideLane<F> {
    arithmetic: Arithmetic,
    field: PhantomData<fn() -> F>,
}

impl<F> Clone for WideLane<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for WideLane<F> {}

impl<F> std::fmt::Debug for WideLane<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WideLane")
            .field("modulus", &self.arithmetic.p)
            .finish()
    }
}

impl<F: FiniteField> WideLane<F> {
    /// The field's lane: `Some` when `F` stores four Montgomery limbs
    /// ([`FiniteField::montgomery_representation`]) and its modulus is odd with a top limb below
    /// [`TOP_LIMB_BOUND`].
    ///
    /// The arithmetic is exact for any such modulus, a two-limb one included; whether the lane
    /// repays its 72-byte cells there is the selecting engine's question.
    pub fn for_field() -> Option<Self> {
        let representation = F::montgomery_representation()?;
        Some(Self {
            arithmetic: Arithmetic::new(representation.modulus)?,
            field: PhantomData,
        })
    }

    /// The lane as an engine may select it: [`Self::for_field`] where the modulus is at least
    /// `2^`[`MIN_OFFERED_BITS`]. [`Self::for_field`] stays exact below that; this is a rule about
    /// where 72-byte cells are worth offering, not about correctness.
    pub fn offered() -> Option<Self> {
        Self::for_field().filter(|lane| lane.arithmetic.p[3] != 0)
    }

    /// The prime, as little-endian limbs.
    pub fn modulus(&self) -> [u64; 4] {
        self.arithmetic.p
    }

    /// Bytes one working-row cell takes: 72.
    pub fn cell_bytes(&self) -> usize {
        CELL_BYTES
    }

    /// [`crate::linalg::reduce_rows_against_pivots_with`] through the lane: the contract of
    /// [`super::LaneKernel::reduce_rows_against_pivots`].
    ///
    /// # Panics
    /// If an upper row is not normalized, two upper rows share a lead, or the matrix has
    /// [`MAX_COLUMNS`] columns or more.
    ///
    /// # Errors
    /// The live entry count, sampled at row boundaries, that crossed `max_nonzeros`.
    pub fn reduce_rows_against_pivots(
        &self,
        matrix: &mut SparseMatrix<F>,
        split: usize,
        max_nonzeros: usize,
    ) -> Result<EliminationStatistics, usize> {
        assert!(
            split <= matrix.num_rows(),
            "a split of {split} in a matrix of {} rows",
            matrix.num_rows()
        );
        let columns = matrix.num_columns();
        // A row applies a pivot at most once, so no cell takes more products than there are
        // columns: below 2^32, the count the bound is proved for.
        assert!(
            columns < MAX_COLUMNS,
            "{columns} columns are past the lane's bound"
        );
        let arithmetic = &self.arithmetic;
        let initial_nonzeros = matrix.nonzeros();
        let mut statistics = EliminationStatistics {
            initial_nonzeros,
            peak_nonzeros: initial_nonzeros,
            ..Default::default()
        };
        if initial_nonzeros > max_nonzeros {
            return Err(initial_nonzeros);
        }

        let mut pivot_at = vec![NONE; columns];
        let mut pivot_row = Vec::new();
        let mut pivots: Vec<Pivot> = Vec::new();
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
            let entries = &row.entries()[1..];
            pivot_at[lead] = pivots.len() as u32;
            pivot_row.push(index);
            pivots.push(Pivot {
                columns: entries.iter().map(|(c, _)| *c as u32).collect(),
                values: entries.iter().map(|(_, v)| limbs(v)).collect(),
            });
            statistics.rank += 1;
        }

        let mut cells = vec![EMPTY; columns];
        let mut resident = initial_nonzeros;
        // (row index, lead, pivot slot) for each target that became a pivot.
        let mut finished: Vec<(usize, usize, usize)> = Vec::new();
        for index in split..matrix.num_rows() {
            let row = std::mem::take(&mut matrix.rows_mut()[index]);
            resident -= row.nonzeros();
            let (Some(first), Some(last)) = (row.leading_column(), row.trailing_column()) else {
                statistics.zero_rows += 1;
                continue;
            };
            for (column, value) in row.entries() {
                cells[*column] = load(&limbs(value));
            }
            drop(row);

            let (mut column, mut tail) = (first, last + 1);
            let mut lead = None;
            while column < tail {
                // The integer zero test: a cell is all zeros exactly when nothing was loaded
                // or added. A cancelled cell is not, and its read below is the residue zero.
                let cell = std::mem::replace(&mut cells[column], EMPTY);
                if cell != EMPTY {
                    let residue = arithmetic.read(&cell);
                    if residue != NOUGHT {
                        let slot = pivot_at[column];
                        if slot == NONE {
                            lead = Some(residue);
                            break;
                        }
                        let pivot = &pivots[slot as usize];
                        apply(&mut cells, pivot, &arithmetic.multiplier(&residue));
                        statistics.row_operations += 1;
                        tail = tail.max(pivot.tail());
                    }
                }
                column += 1;
            }

            let Some(residue) = lead else {
                statistics.zero_rows += 1;
                continue;
            };
            let scale = (residue != arithmetic.one).then(|| {
                statistics.pivot_inversions += 1;
                limbs(&element::<F>(residue).inverse())
            });
            let mut pivot = Pivot::default();
            for (later, cell) in cells.iter_mut().enumerate().take(tail).skip(column + 1) {
                let cell = std::mem::replace(cell, EMPTY);
                if cell != EMPTY {
                    let value = arithmetic.read(&cell);
                    if value != NOUGHT {
                        pivot.columns.push(later as u32);
                        pivot.values.push(match &scale {
                            Some(scale) => arithmetic.mul(&value, scale),
                            None => value,
                        });
                    }
                }
            }
            resident += pivot.columns.len() + 1;
            statistics.peak_nonzeros = statistics.peak_nonzeros.max(resident);
            if resident > max_nonzeros {
                return Err(resident);
            }
            pivot_at[column] = pivots.len() as u32;
            finished.push((index, column, pivots.len()));
            pivot_row.push(index);
            pivots.push(pivot);
            statistics.rank += 1;
        }

        // Back to field elements one pivot at a time, so both copies are never whole at once.
        for (index, lead, slot) in finished {
            let pivot = std::mem::take(&mut pivots[slot]);
            let mut entries = Vec::with_capacity(pivot.columns.len() + 1);
            entries.push((lead, F::ONE));
            entries.extend(
                pivot
                    .columns
                    .iter()
                    .zip(&pivot.values)
                    .map(|(c, v)| (*c as usize, element::<F>(*v))),
            );
            // Ascending columns from the lead, zeros skipped: canonical by construction.
            matrix.rows_mut()[index] = SparseRow::from_sorted_unchecked(entries);
        }
        statistics.final_nonzeros = resident;
        debug_assert_eq!(statistics.final_nonzeros, matrix.nonzeros());
        debug_assert_eq!(statistics.rank + statistics.zero_rows, matrix.num_rows());
        Ok(statistics)
    }
}

/// A monic row in lane form for [`WideWorkspace`]: its columns and Montgomery limbs right of the
/// lead, the unit lead omitted.
pub struct WideRow<F> {
    lead: u32,
    pivot: Pivot,
    field: PhantomData<fn() -> F>,
}

impl<F> Clone for WideRow<F> {
    fn clone(&self) -> Self {
        Self {
            lead: self.lead,
            pivot: self.pivot.clone(),
            field: PhantomData,
        }
    }
}

impl<F> std::fmt::Debug for WideRow<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WideRow")
            .field("lead", &self.lead)
            .field("nonzeros", &self.pivot.columns.len())
            .finish()
    }
}

impl<F: FiniteField> WideRow<F> {
    /// `row`, whose first entry is its lead with coefficient one and whose columns ascend. The
    /// lane is the proof that `F` is admitted.
    pub fn from_monic(_lane: &WideLane<F>, row: &[(u32, F)]) -> Self {
        debug_assert!(row.first().is_some_and(|e| e.1 == F::ONE), "a monic row");
        debug_assert!(row.windows(2).all(|w| w[0].0 < w[1].0), "columns ascend");
        let entries = row.get(1..).unwrap_or_default();
        Self {
            lead: row.first().map_or(0, |e| e.0),
            pivot: Pivot {
                columns: entries.iter().map(|(c, _)| *c).collect(),
                values: entries.iter().map(|(_, v)| limbs(v)).collect(),
            },
            field: PhantomData,
        }
    }

    /// The lead column.
    pub fn lead(&self) -> u32 {
        self.lead
    }

    /// The monic field row this was made from.
    pub fn to_field(&self) -> Vec<(u32, F)> {
        let mut row = Vec::with_capacity(self.pivot.columns.len() + 1);
        row.push((self.lead, F::ONE));
        row.extend(
            self.pivot
                .columns
                .iter()
                .zip(&self.pivot.values)
                .map(|(c, v)| (*c, element::<F>(*v))),
        );
        row
    }

    /// Nonzeros right of the lead: the products one application costs.
    pub fn nonzeros(&self) -> u64 {
        self.pivot.columns.len() as u64
    }

    /// Bytes the row holds on the heap: 36 an entry right of the lead.
    pub fn bytes(&self) -> usize {
        size_of_val(self.pivot.columns.as_slice()) + size_of_val(self.pivot.values.as_slice())
    }
}

/// A monic pivot held as the field holds it, lead first, for [`WideWorkspace::reduce_field`]: the
/// stored coefficients are already the Montgomery limbs the lane multiplies, so a field row is
/// applied where it lies and no row is converted.
#[derive(Debug)]
pub enum FieldPivot<'p, F> {
    /// `(column, coefficient)` entries.
    Entries(&'p [(u32, F)]),
    /// Columns and coefficients apart, as many of each.
    Columns(&'p [u32], &'p [F]),
    /// The same with two-byte columns.
    Narrow(&'p [u16], &'p [F]),
}

impl<F> Clone for FieldPivot<'_, F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for FieldPivot<'_, F> {}

/// A pivot a [`WideWorkspace`] applies.
trait Applied {
    /// `cells += multiplier * self` right of the lead, unreduced. Returns the products spent and
    /// one past the last column the pivot holds.
    fn apply(&self, cells: &mut [Cell], multiplier: &Limbs) -> (u64, usize);
}

impl<F: FiniteField> Applied for &WideRow<F> {
    #[inline(always)]
    fn apply(&self, cells: &mut [Cell], multiplier: &Limbs) -> (u64, usize) {
        apply(cells, &self.pivot, multiplier);
        (self.nonzeros(), self.pivot.tail())
    }
}

/// `cells += multiplier * (columns, values)`, unreduced, over a field pivot right of its lead.
#[inline(always)]
fn apply_apart<F: FiniteField, C: Copy + Into<u32>>(
    cells: &mut [Cell],
    columns: &[C],
    values: &[F],
    multiplier: &Limbs,
) -> (u64, usize) {
    debug_assert_eq!(columns.len(), values.len(), "a coefficient per column");
    let (Some(tail), Some(values)) = (columns.get(1..), values.get(1..)) else {
        return (0, 0);
    };
    for (&column, value) in tail.iter().zip(values) {
        madd(
            &mut cells[column.into() as usize],
            &limbs(value),
            multiplier,
        );
    }
    let last = columns.last().map_or(0, |&c| c.into() as usize + 1);
    (tail.len() as u64, last)
}

impl<F: FiniteField> Applied for FieldPivot<'_, F> {
    #[inline(always)]
    fn apply(&self, cells: &mut [Cell], multiplier: &Limbs) -> (u64, usize) {
        match *self {
            FieldPivot::Entries(row) => {
                let Some(tail) = row.get(1..) else {
                    return (0, 0);
                };
                for (column, value) in tail {
                    madd(&mut cells[*column as usize], &limbs(value), multiplier);
                }
                let last = row.last().map_or(0, |e| e.0 as usize + 1);
                (tail.len() as u64, last)
            }
            FieldPivot::Columns(columns, values) => apply_apart(cells, columns, values, multiplier),
            FieldPivot::Narrow(columns, values) => apply_apart(cells, columns, values, multiplier),
        }
    }
}

/// A 9-limb working row that fully reduces: [`super::LaneWorkspace`] for a [`WideLane`].
#[derive(Clone, Debug)]
pub struct WideWorkspace<F> {
    lane: WideLane<F>,
    cells: Vec<Cell>,
}

impl<F: FiniteField> WideWorkspace<F> {
    /// A zero workspace over `columns` columns.
    ///
    /// # Panics
    /// At [`MAX_COLUMNS`] columns or more.
    pub fn new(lane: WideLane<F>, columns: usize) -> Self {
        assert!(
            columns < MAX_COLUMNS,
            "{columns} columns are past the lane's bound"
        );
        Self {
            lane,
            cells: vec![EMPTY; columns],
        }
    }

    /// Reduces `entries` (ascending columns) column by column with whatever `pivot` offers, and
    /// returns the entries left at unpivoted columns, unnormalized, and the products spent.
    /// `pivot` is consulted once per column that is nonzero when reached, in ascending order: the
    /// contract of [`super::LaneWorkspace::reduce`].
    pub fn reduce<'p>(
        &mut self,
        entries: &[(u32, F)],
        pivot: impl FnMut(usize) -> Option<&'p WideRow<F>>,
    ) -> (Vec<(u32, F)>, u64)
    where
        F: 'p,
    {
        self.reduce_by(entries, pivot)
    }

    /// [`Self::reduce`] against monic pivots in field form, lead first. A pivot's unit lead is
    /// not read, and the products counted are its entries right of the lead.
    pub fn reduce_field<'p>(
        &mut self,
        entries: &[(u32, F)],
        pivot: impl FnMut(usize) -> Option<FieldPivot<'p, F>>,
    ) -> (Vec<(u32, F)>, u64)
    where
        F: 'p,
    {
        self.reduce_by(entries, pivot)
    }

    #[inline(always)]
    fn reduce_by<P: Applied>(
        &mut self,
        entries: &[(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<P>,
    ) -> (Vec<(u32, F)>, u64) {
        let (Some(&(first, _)), Some(&(last, _))) = (entries.first(), entries.last()) else {
            return (Vec::new(), 0);
        };
        let arithmetic = &self.lane.arithmetic;
        let cells = &mut self.cells[..];
        for (column, value) in entries {
            cells[*column as usize] = load(&limbs(value));
        }
        let (mut column, mut tail) = (first as usize, last as usize + 1);
        let (mut out, mut products) = (Vec::new(), 0);
        while column < tail {
            let cell = std::mem::replace(&mut cells[column], EMPTY);
            if cell != EMPTY {
                let residue = arithmetic.read(&cell);
                if residue != NOUGHT {
                    match pivot(column) {
                        Some(row) => {
                            let (spent, reached) =
                                row.apply(cells, &arithmetic.multiplier(&residue));
                            products += spent;
                            tail = tail.max(reached);
                        }
                        None => out.push((column as u32, element::<F>(residue))),
                    }
                }
            }
            column += 1;
        }
        (out, products)
    }
}

#[cfg(test)]
mod tests {
    use rand::{rngs::StdRng, Rng, SeedableRng};

    use super::{
        load, madd, Arithmetic, Cell, FieldPivot, Limbs, WideLane, WideRow, WideWorkspace, EMPTY,
        MAX_COLUMNS, MIN_OFFERED_BITS, NOUGHT, TOP_LIMB_BOUND,
    };
    use crate::{
        fields::{
            Bls12_377Fr, Bls12_381Fq, Bls12_381Fr, Bn254Fq, Bn254Fr, Curve25519Fq, Curve25519Fr,
            PallasFr, PrimeFieldElement64, Proth68Fr, Secp256k1Fq, Secp256k1Fr, VestaFr, Zp31,
        },
        grobner::{
            benchmark_systems::katsura,
            f4::{f4_observed, BatchObserver, MacaulayMatrix, MonicBasis},
            CriticalPair, F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
        },
        integers::big_uint::BigUInt,
        linalg::{
            reduce_rows_against_pivots_with,
            sparse::{EliminationStatistics, SparseMatrix, SparseRow},
            Backend,
        },
        FiniteField, MonomialOrder, One,
    };

    /// Runs `$test::<F>()` over every 4-limb field of the crate the lane admits.
    macro_rules! every_admitted_field {
        ($test:ident) => {
            $test::<Bn254Fr>();
            $test::<Bls12_381Fr>();
            $test::<Bn254Fq>();
            $test::<Bls12_377Fr>();
            $test::<PallasFr>();
            $test::<VestaFr>();
            $test::<Curve25519Fr>();
            $test::<Proth68Fr>();
        };
    }

    fn lane<F: FiniteField>() -> WideLane<F> {
        WideLane::for_field().expect("an admitted field")
    }

    fn limbs<F: FiniteField>(x: &F) -> Limbs {
        (F::montgomery_representation().unwrap().limbs)(x)
    }

    fn element<F: FiniteField>(limbs: Limbs) -> F {
        (F::montgomery_representation().unwrap().element)(limbs)
    }

    fn top<F: FiniteField>() -> F {
        -F::ONE
    }

    fn nonzero<F: FiniteField>(rng: &mut StdRng) -> F {
        loop {
            let x = F::random(rng);
            if !x.is_zero() {
                return x;
            }
        }
    }

    // --- admission ---

    // The crate's 4-limb fields below the top-limb bound get a lane; a full 256-bit modulus,
    // 2^255 - 19, a six-limb field and the word fields do not.
    #[test]
    fn test_the_lane_is_offered_to_exactly_the_fields_under_the_bound() {
        fn admitted<F: FiniteField>() {
            let lane = WideLane::<F>::for_field().expect("an admitted field");
            assert_eq!(
                lane.modulus(),
                F::montgomery_representation().unwrap().modulus
            );
            assert!(lane.modulus()[3] < TOP_LIMB_BOUND);
            assert_eq!(lane.cell_bytes(), 72);
        }
        every_admitted_field!(admitted);
        assert!(WideLane::<Secp256k1Fq>::for_field().is_none());
        assert!(WideLane::<Secp256k1Fr>::for_field().is_none());
        assert!(WideLane::<Curve25519Fq>::for_field().is_none());
        assert!(WideLane::<Bls12_381Fq>::for_field().is_none());
        assert!(WideLane::<PrimeFieldElement64<18446744069414584321>>::for_field().is_none());
        assert!(WideLane::<Zp31>::for_field().is_none());
    }

    // An engine is offered the lane from 2^192: every admitted field of the crate but the 68-bit
    // Proth68 scalar field, and no field the lane refuses.
    #[test]
    fn test_the_lane_is_offered_to_engines_from_a_modulus_of_2_to_the_192() {
        fn offered<F: FiniteField>() {
            let lane = WideLane::<F>::offered().expect("a modulus from 2^192");
            assert!(big(&lane.modulus()) >= &BigUInt::one() << MIN_OFFERED_BITS as usize);
        }
        offered::<Bn254Fr>();
        offered::<Bls12_381Fr>();
        offered::<Bn254Fq>();
        offered::<Bls12_377Fr>();
        offered::<PallasFr>();
        offered::<VestaFr>();
        offered::<Curve25519Fr>();
        let proth = WideLane::<Proth68Fr>::for_field().expect("admitted, and exact");
        assert!(big(&proth.modulus()) < &BigUInt::one() << MIN_OFFERED_BITS as usize);
        assert!(WideLane::<Proth68Fr>::offered().is_none());
        assert!(WideLane::<Secp256k1Fq>::offered().is_none());
        assert!(WideLane::<Secp256k1Fr>::offered().is_none());
        assert!(WideLane::<Curve25519Fq>::offered().is_none());
        assert!(WideLane::<Bls12_381Fq>::offered().is_none());
        assert!(WideLane::<PrimeFieldElement64<18446744069414584321>>::offered().is_none());
        assert!(WideLane::<Zp31>::offered().is_none());
    }

    // The refusal is the top limb's: the first limb at the bound is out, the last below it is in,
    // and an even modulus is out whatever its size.
    #[test]
    fn test_a_modulus_is_refused_from_the_top_limb_bound() {
        assert_eq!(TOP_LIMB_BOUND, (1 << 63) - (1 << 30));
        assert!(Arithmetic::new([1, 0, 0, TOP_LIMB_BOUND]).is_none());
        assert!(Arithmetic::new([u64::MAX, u64::MAX, u64::MAX, TOP_LIMB_BOUND]).is_none());
        assert!(Arithmetic::new([u64::MAX; 4]).is_none());
        assert!(Arithmetic::new([u64::MAX, u64::MAX, u64::MAX, TOP_LIMB_BOUND - 1]).is_some());
        assert!(Arithmetic::new([2, 0, 0, 1]).is_none());
        assert!(Arithmetic::new([7, 0, 0, 0]).is_some());
    }

    fn big(limbs: &[u64]) -> BigUInt {
        BigUInt::new(limbs)
    }

    /// The note's capacity and read lemmas in exact integers for the modulus `p`, at the kernel's
    /// largest product count.
    fn capacity_holds(p: Limbs) {
        let p = big(&p);
        let one = BigUInt::one();
        let top = &p - &one;
        let products = big(&[MAX_COLUMNS as u64 + 1]);
        assert_eq!(products, &one << 32);
        // The largest cell: a load of p - 1 and 2^32 products of (p - 1)^2.
        let cell = &(&top << 320) + &(&(&top * &top) * &products);
        // A step never carries out of limb 8, nor does the read's addition of Q p, Q < 2^320.
        let q = &(&one << 320) - &one;
        let reduced = &cell + &(&q * &p);
        assert!(reduced < &one << 576, "the cell bound");
        // The read leaves four limbs below 3p.
        let read = &(&reduced + &q) / &(&one << 320);
        assert!(read < &one << 256, "the read fits four limbs");
        assert!(read < &p * &big(&[3]), "two subtracts finish the read");
    }

    // Every admitted field of the crate, and the largest modulus the bound lets in, satisfies the
    // capacity and read inequalities exactly.
    #[test]
    fn test_every_admitted_modulus_has_the_capacity() {
        fn field<F: FiniteField>() {
            capacity_holds(lane::<F>().modulus());
        }
        every_admitted_field!(field);
        capacity_holds([u64::MAX, u64::MAX, u64::MAX, TOP_LIMB_BOUND - 1]);
    }

    // The constants are what the note names: -1/p mod 2^64, 2^320 mod p and 2^256 mod p.
    #[test]
    fn test_the_constants_are_the_notes() {
        fn field<F: FiniteField>() {
            let arithmetic = lane::<F>().arithmetic;
            let p = big(&arithmetic.p);
            assert_eq!(arithmetic.p[0].wrapping_mul(arithmetic.p_prime), u64::MAX);
            assert_eq!(big(&arithmetic.shift), &(&BigUInt::one() << 320) % &p);
            assert_eq!(big(&arithmetic.one), &(&BigUInt::one() << 256) % &p);
            assert_eq!(arithmetic.one, limbs(&F::ONE));
        }
        every_admitted_field!(field);
    }

    // --- cell arithmetic ---

    // The lane's reduced product is the field's, on random and extreme operands.
    #[test]
    fn test_the_reduced_product_is_the_fields() {
        fn field<F: FiniteField>() {
            let arithmetic = lane::<F>().arithmetic;
            let mut rng = StdRng::seed_from_u64(3);
            let mut cases: Vec<(F, F)> = (0..100)
                .map(|_| (F::random(&mut rng), F::random(&mut rng)))
                .collect();
            cases.extend([
                (top(), top()),
                (F::ONE, top()),
                (F::zero(), top()),
                (F::ONE, F::ONE),
            ]);
            for (a, b) in cases {
                assert_eq!(element::<F>(arithmetic.mul(&limbs(&a), &limbs(&b))), a * b);
            }
        }
        every_admitted_field!(field);
    }

    /// `start - sum(value * factor)` through one cell, against the field. Returns the cell.
    fn cell_reads<F: FiniteField>(start: Option<F>, steps: &[(F, F)]) -> Cell {
        let arithmetic = lane::<F>().arithmetic;
        let mut cell = start.map_or(EMPTY, |x| load(&limbs(&x)));
        let mut expected = start.unwrap_or(F::zero());
        for (value, factor) in steps {
            madd(
                &mut cell,
                &limbs(value),
                &arithmetic.multiplier(&limbs(factor)),
            );
            expected -= *value * *factor;
        }
        assert_eq!(element::<F>(arithmetic.read(&cell)), expected);
        cell
    }

    // A cell read after a run of 1 to 300 unreduced products holds the field's value, loaded or
    // not, past what eight limbs admit (4 products at BLS12-381 Fr, 27 at BN254 Fr).
    #[test]
    fn test_a_cell_reads_the_field_value_after_a_run_of_products() {
        fn field<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(5);
            cell_reads::<F>(Some(nonzero(&mut rng)), &[]);
            cell_reads::<F>(Some(top()), &[]);
            cell_reads::<F>(None, &[(top(), F::ONE)]);
            let mut lengths = vec![1, 2, 4, 5, 27, 28, 300];
            lengths.extend((0..6).map(|_| rng.gen_range(1..=300)));
            for length in lengths {
                let steps: Vec<(F, F)> = (0..length)
                    .map(|_| (nonzero(&mut rng), nonzero(&mut rng)))
                    .collect();
                cell_reads(Some(nonzero(&mut rng)), &steps);
                cell_reads(None, &steps);
            }
        }
        every_admitted_field!(field);
    }

    // 5,000 products of p - 1 into a load of p - 1, by the multipliers for factors one and
    // p - 1 and by the largest multiplier there is, the integer p - 1: the carry limb fills
    // fastest. The debug build panics on a carry out of limb 8.
    #[test]
    fn test_a_cell_survives_5000_maximal_products() {
        fn field<F: FiniteField>() {
            let arithmetic = lane::<F>().arithmetic;
            cell_reads(Some(top::<F>()), &[(top(), F::ONE); 5_000]);
            cell_reads(Some(top::<F>()), &[(top(), top()); 5_000]);
            let mut largest = arithmetic.p;
            largest[0] -= 1;
            // A product `v~ * m` adds `v * element(m) / 2^64` to the cell's value.
            let two_to_64 = F::new(1 << 63) * F::new(2);
            let step = top::<F>() * element::<F>(largest) * two_to_64.inverse();
            let value = limbs(&top::<F>());
            let mut cell = load(&value);
            let mut expected = top::<F>();
            for _ in 0..5_000 {
                madd(&mut cell, &value, &largest);
                expected += step;
            }
            assert_eq!(element::<F>(arithmetic.read(&cell)), expected);
        }
        every_admitted_field!(field);
    }

    // A cell that takes a product and its negation is a nonzero integer and reads as zero: the
    // kernel's zero test is the integer's, and the residue's comes after the read.
    #[test]
    fn test_a_cancelled_cell_reads_zero_and_is_not_empty() {
        fn field<F: FiniteField>() {
            let arithmetic = lane::<F>().arithmetic;
            let mut rng = StdRng::seed_from_u64(9);
            for _ in 0..20 {
                let (value, factor): (F, F) = (nonzero(&mut rng), nonzero(&mut rng));
                let cell = cell_reads(Some(value * factor), &[(value, factor)]);
                assert_ne!(cell, EMPTY);
                assert_eq!(arithmetic.read(&cell), NOUGHT);
                // Unloaded: a product and the product that cancels it.
                let cell = cell_reads(None, &[(value, factor), (value, -factor)]);
                assert_ne!(cell, EMPTY);
                assert_eq!(arithmetic.read(&cell), NOUGHT);
            }
            assert_eq!(arithmetic.read(&EMPTY), NOUGHT);
        }
        every_admitted_field!(field);
    }

    // A carry out of limb 8 is a debug panic, not a wrapped cell.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "limb 8")]
    fn test_a_carry_out_of_the_cell_panics_in_debug() {
        let mut cell = [u64::MAX; 9];
        madd(&mut cell, &[1, 0, 0, 0], &[1, 0, 0, 0]);
    }

    // --- the matrix kernel ---

    /// A reducer block with distinct unit leads, then pair rows that fill in under reduction, an
    /// empty row and a duplicate that reduces to zero.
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
            let mut entries = vec![(lead, F::ONE)];
            for c in lead + 1..columns {
                if rng.gen_bool(density) {
                    entries.push((c, nonzero(rng)));
                }
            }
            rows.push(SparseRow::new(&entries));
        }
        for _ in 0..pairs {
            let mut entries = Vec::new();
            for c in 0..columns {
                if rng.gen_bool(density) {
                    entries.push((c, nonzero(rng)));
                }
            }
            rows.push(SparseRow::new(&entries));
        }
        if pairs > 0 {
            rows.push(SparseRow::default());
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

    /// The lane's rows and work counters equal the shipped accumulator kernel's on `matrix`.
    fn agrees<F: FiniteField>(matrix: SparseMatrix<F>, split: usize, what: &str) {
        let mut expected = matrix.clone();
        let reference =
            reduce_rows_against_pivots_with(Backend::Adaptive, &mut expected, split, usize::MAX)
                .unwrap();
        let mut actual = matrix;
        let statistics = lane::<F>()
            .reduce_rows_against_pivots(&mut actual, split, usize::MAX)
            .unwrap();
        assert_eq!(actual.rows(), expected.rows(), "{what}");
        assert_eq!(work(&statistics), work(&reference), "{what}");
        assert!(statistics.peak_nonzeros >= statistics.final_nonzeros);
        assert!(statistics.peak_nonzeros >= statistics.initial_nonzeros);
    }

    // Random sparse and dense blocks: rows that become pivots and are applied to later rows, rows
    // that reduce to zero, an empty row, no reducers, no targets.
    #[test]
    fn test_the_kernel_matches_the_accumulator_kernel_on_random_blocks() {
        fn field<F: FiniteField>() {
            for seed in 0..4 {
                for (columns, reducers, pairs, density) in [
                    (60, 25, 30, 0.08),
                    (60, 25, 30, 0.9),
                    (40, 0, 30, 0.3),
                    (40, 40, 12, 0.5),
                    (30, 10, 0, 0.5),
                    (1, 0, 3, 1.0),
                    (1, 1, 3, 1.0),
                ] {
                    let mut rng = StdRng::seed_from_u64(seed);
                    let (matrix, split) =
                        block_matrix::<F>(&mut rng, columns, reducers, pairs, density);
                    agrees(
                        matrix,
                        split,
                        &format!("seed {seed}, {columns} x {reducers}+{pairs} at {density}"),
                    );
                }
            }
        }
        every_admitted_field!(field);
    }

    // A matrix with no rows, one with no columns, and one whose rows are all empty.
    #[test]
    fn test_the_kernel_matches_on_degenerate_matrices() {
        fn field<F: FiniteField>() {
            agrees(SparseMatrix::<F>::new(5, Vec::new()), 0, "no rows");
            agrees(
                SparseMatrix::<F>::new(0, vec![SparseRow::default(); 3]),
                0,
                "no columns",
            );
            agrees(
                SparseMatrix::<F>::new(4, vec![SparseRow::default(); 3]),
                0,
                "empty rows",
            );
            // A target that is already monic costs no inversion; one that is not costs one.
            let rows = vec![
                SparseRow::new(&[(0, F::ONE), (2, top::<F>())]),
                SparseRow::new(&[(1, F::ONE), (2, F::new(5))]),
                SparseRow::new(&[(0, F::new(3)), (1, top::<F>()), (3, F::new(7))]),
                SparseRow::new(&[(2, F::new(2)), (3, F::ONE)]),
            ];
            agrees(SparseMatrix::new(4, rows), 1, "monic and not");
        }
        every_admitted_field!(field);
    }

    // One pivot is applied to every later row, and one cell takes a maximal product from each of
    // 399 pivots, far past what eight limbs admit.
    #[test]
    fn test_one_cell_survives_a_product_from_every_pivot() {
        fn field<F: FiniteField>() {
            let columns = 400;
            // Reducer k leads at column k and carries p - 1 in the last column.
            let mut rows: Vec<SparseRow<F>> = (0..columns - 1)
                .map(|k| SparseRow::new(&[(k, F::ONE), (columns - 1, top())]))
                .collect();
            for value in [top::<F>(), F::ONE] {
                rows.push(SparseRow::new(
                    &(0..columns).map(|c| (c, value)).collect::<Vec<_>>(),
                ));
            }
            agrees(SparseMatrix::new(columns, rows), columns - 1, "one cell");
            // The same pivots found during the pass: every row is a target.
            let mut rng = StdRng::seed_from_u64(1);
            let rows: Vec<SparseRow<F>> = (0..30)
                .map(|_| {
                    SparseRow::new(&(0..12).map(|c| (c, nonzero(&mut rng))).collect::<Vec<_>>())
                })
                .collect();
            agrees(SparseMatrix::new(12, rows), 0, "all targets");
        }
        field::<Bn254Fr>();
        field::<Bls12_381Fr>();
    }

    // A live-entry budget below what the pass holds is refused, at the start or part-way.
    #[test]
    fn test_a_crossed_budget_is_refused() {
        let mut rng = StdRng::seed_from_u64(7);
        let (matrix, split) = block_matrix::<Bn254Fr>(&mut rng, 60, 20, 30, 0.2);
        let initial = matrix.nonzeros();
        let lane = lane::<Bn254Fr>();
        assert_eq!(
            lane.reduce_rows_against_pivots(&mut matrix.clone(), split, initial - 1),
            Err(initial)
        );
        let crossed = lane
            .reduce_rows_against_pivots(&mut matrix.clone(), split, initial)
            .expect_err("the rows fill in");
        assert!(crossed > initial);
    }

    #[test]
    #[should_panic(expected = "is not normalized")]
    fn test_an_unnormalized_upper_row_panics() {
        let rows = vec![SparseRow::new(&[(0, Bn254Fr::new(2))])];
        let _ = lane().reduce_rows_against_pivots(&mut SparseMatrix::new(1, rows), 1, usize::MAX);
    }

    #[test]
    #[should_panic(expected = "both lead with column 0")]
    fn test_two_upper_rows_with_one_lead_panic() {
        let rows = vec![SparseRow::new(&[(0, Bn254Fr::ONE)]); 2];
        let _ = lane().reduce_rows_against_pivots(&mut SparseMatrix::new(1, rows), 2, usize::MAX);
    }

    // 2^32 - 1 columns would let a cell take 2^32 products and collide with the empty marker.
    #[test]
    #[should_panic(expected = "columns")]
    fn test_the_kernel_refuses_a_matrix_too_wide_for_the_bound() {
        let mut matrix = SparseMatrix::<Bn254Fr>::new(MAX_COLUMNS, Vec::new());
        let _ = lane().reduce_rows_against_pivots(&mut matrix, 0, usize::MAX);
    }

    #[test]
    #[should_panic(expected = "columns")]
    fn test_the_workspace_refuses_a_row_too_wide_for_the_bound() {
        let _ = WideWorkspace::new(lane::<Bn254Fr>(), MAX_COLUMNS);
    }

    /// Replays every batch of a conventional F4 run through the lane.
    struct Replay<F> {
        lane: WideLane<F>,
        batches: usize,
        operations: usize,
    }

    impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Replay<F> {
        fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

        fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
            let mut matrix = matrix.clone();
            let split = matrix.partition_reducers_first();
            let mut expected = matrix.matrix().clone();
            let reference = reduce_rows_against_pivots_with(
                Backend::Adaptive,
                &mut expected,
                split,
                usize::MAX,
            )
            .unwrap();
            let mut actual = matrix.matrix().clone();
            let statistics = self
                .lane
                .reduce_rows_against_pivots(&mut actual, split, usize::MAX)
                .unwrap();
            assert_eq!(actual.rows(), expected.rows(), "batch {}", self.batches);
            assert_eq!(work(&statistics), work(&reference));
            self.batches += 1;
            self.operations += statistics.row_operations;
        }
    }

    // The forward pass of every batch of a real F4 run (Katsura-5) comes out the same.
    #[test]
    fn test_the_kernel_matches_on_the_batches_of_an_f4_run() {
        fn field<F: FiniteField>() {
            let options = F4Options::conventional().configured(|options| {
                options.parallel = F4Parallel {
                    forward: ParallelForward::Serial,
                    symbolic: ParallelSymbolic::Serial,
                };
            });
            let mut replay = Replay {
                lane: lane::<F>(),
                batches: 0,
                operations: 0,
            };
            f4_observed(
                &katsura::<6, F>(),
                MonomialOrder::GradedReverseLexicographic,
                &options,
                &mut replay,
            )
            .unwrap();
            assert!(replay.batches > 1 && replay.operations > 100);
        }
        field::<Bn254Fr>();
        field::<Bls12_381Fr>();
    }

    // --- the single-row primitive ---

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

    fn wide_rows<F: FiniteField>(pivots: &[Option<Vec<(u32, F)>>]) -> Vec<Option<WideRow<F>>> {
        let lane = lane::<F>();
        pivots
            .iter()
            .map(|p| p.as_ref().map(|row| WideRow::from_monic(&lane, row)))
            .collect()
    }

    // The workspace's full reduction equals plain field arithmetic, product count included, and
    // it consults the pivot lookup once per nonzero column, ascending. The workspace is reused.
    #[test]
    fn test_the_workspace_matches_a_field_reference() {
        fn field<F: FiniteField>() {
            for seed in 0..4 {
                let mut rng = StdRng::seed_from_u64(seed);
                let columns = 70;
                let random_tail = |rng: &mut StdRng, from: usize, density: f64| {
                    let mut row = Vec::new();
                    for c in from..columns {
                        if rng.gen_bool(density) {
                            row.push((c as u32, nonzero::<F>(rng)));
                        }
                    }
                    row
                };
                let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
                    .map(|c| {
                        rng.gen_bool(0.6).then(|| {
                            let mut row = vec![(c as u32, F::ONE)];
                            let density = if rng.gen_bool(0.5) { 0.9 } else { 0.05 };
                            row.extend(random_tail(&mut rng, c + 1, density));
                            row
                        })
                    })
                    .collect();
                let rows = wide_rows(&pivots);
                let mut workspace = WideWorkspace::new(lane::<F>(), columns);
                for _ in 0..8 {
                    let entries = random_tail(&mut rng, 0, 0.3);
                    let mut seen = Vec::new();
                    let actual = workspace.reduce(&entries, |c| {
                        seen.push(c);
                        rows[c].as_ref()
                    });
                    assert_eq!(actual, reference(columns, &entries, &pivots), "seed {seed}");
                    assert!(seen.windows(2).all(|w| w[0] < w[1]), "ascending, once each");
                }
            }
        }
        every_admitted_field!(field);
    }

    // Pivots held as field rows, in each of the three forms, give the rows and the product count
    // that lane rows give: a field row is applied where it lies.
    #[test]
    fn test_field_pivots_reduce_as_lane_rows_do() {
        fn field<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(11);
            let columns = 70;
            let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
                .map(|c| {
                    rng.gen_bool(0.6).then(|| {
                        let mut row = vec![(c as u32, F::ONE)];
                        let density = if rng.gen_bool(0.5) { 0.9 } else { 0.05 };
                        for cc in c + 1..columns {
                            if rng.gen_bool(density) {
                                row.push((cc as u32, nonzero::<F>(&mut rng)));
                            }
                        }
                        row
                    })
                })
                .collect();
            type Apart<F> = (Vec<u32>, Vec<u16>, Vec<F>);
            let apart: Vec<Option<Apart<F>>> = pivots
                .iter()
                .map(|p| {
                    p.as_ref().map(|row| {
                        (
                            row.iter().map(|e| e.0).collect(),
                            row.iter().map(|e| e.0 as u16).collect(),
                            row.iter().map(|e| e.1).collect(),
                        )
                    })
                })
                .collect();
            let rows = wide_rows(&pivots);
            let mut workspace = WideWorkspace::new(lane::<F>(), columns);
            for round in 0..8 {
                let mut entries = Vec::new();
                for c in 0..columns {
                    if rng.gen_bool(0.3) {
                        entries.push((c as u32, nonzero::<F>(&mut rng)));
                    }
                }
                let expected = workspace.reduce(&entries, |c| rows[c].as_ref());
                assert_eq!(expected, reference(columns, &entries, &pivots));
                let by_entries = workspace
                    .reduce_field(&entries, |c| pivots[c].as_deref().map(FieldPivot::Entries));
                assert_eq!(by_entries, expected, "round {round}");
                let by_columns = workspace.reduce_field(&entries, |c| {
                    apart[c]
                        .as_ref()
                        .map(|(wide, _, values)| FieldPivot::Columns(wide, values))
                });
                assert_eq!(by_columns, expected, "round {round}");
                let by_narrow = workspace.reduce_field(&entries, |c| {
                    apart[c]
                        .as_ref()
                        .map(|(_, narrow, values)| FieldPivot::Narrow(narrow, values))
                });
                assert_eq!(by_narrow, expected, "round {round}");
            }
            // A pivot that is its lead alone costs nothing and changes nothing else.
            let lone = [(3u32, F::ONE)];
            let reduced = workspace.reduce_field(&[(3, top::<F>()), (5, F::ONE)], |c| {
                (c == 3).then_some(FieldPivot::Entries(&lone))
            });
            assert_eq!(reduced, (vec![(5, F::ONE)], 0));
        }
        every_admitted_field!(field);
    }

    // Empty, one-entry, all-(p - 1) and all-one rows against all-(p - 1) pivots: the largest
    // products, and rows that cancel exactly.
    #[test]
    fn test_the_workspace_is_exact_on_maximal_and_short_rows() {
        fn field<F: FiniteField>() {
            let columns = 40;
            let pivots: Vec<Option<Vec<(u32, F)>>> = (0..columns)
                .map(|c| {
                    (c < columns - 3).then(|| {
                        let mut row = vec![(c as u32, F::ONE)];
                        if c % 5 != 0 {
                            row.extend((c + 1..columns).map(|cc| (cc as u32, top())));
                        }
                        row
                    })
                })
                .collect();
            let full = |v: F| (0..columns as u32).map(|c| (c, v)).collect::<Vec<_>>();
            let rows = wide_rows(&pivots);
            let mut workspace = WideWorkspace::new(lane::<F>(), columns);
            for entries in [
                Vec::new(),
                vec![(0, top())],
                vec![(5, F::ONE)],
                vec![(7, top())],
                vec![(columns as u32 - 1, top())],
                full(top()),
                full(F::ONE),
            ] {
                let actual = workspace.reduce(&entries, |c| rows[c].as_ref());
                assert_eq!(actual, reference(columns, &entries, &pivots), "{entries:?}");
            }
        }
        every_admitted_field!(field);
    }

    // A lane row converts back to the monic field row it was made from, and reports 36 bytes an
    // entry right of the lead.
    #[test]
    fn test_a_wide_row_round_trips_to_its_field_row() {
        fn field<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(3);
            let mut row = vec![(5u32, F::ONE)];
            for c in 6..90u32 {
                if rng.gen_bool(0.4) {
                    row.push((c, nonzero(&mut rng)));
                }
            }
            let wide = WideRow::from_monic(&lane::<F>(), &row);
            assert_eq!(wide.lead(), 5);
            assert_eq!(wide.nonzeros(), row.len() as u64 - 1);
            assert_eq!(wide.bytes(), (row.len() - 1) * 36);
            assert_eq!(wide.to_field(), row);
            let lone = WideRow::from_monic(&lane::<F>(), &[(3, F::ONE)]);
            assert_eq!((lone.nonzeros(), lone.bytes()), (0, 0));
            assert_eq!(lone.to_field(), vec![(3, F::ONE)]);
        }
        every_admitted_field!(field);
    }
}
