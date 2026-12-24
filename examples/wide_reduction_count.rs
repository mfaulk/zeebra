//! #1801's count: what a delayed-reduction lane would keep of the reductions forward elimination
//! pays over a 4-limb prime field.
//!
//! ```text
//! cargo run --release --example wide_reduction_count -- <system> <field> [--reps 3]
//!     system: katsura-9 | mq-dense-8 | mq-dense-10 | mq-dense-12      field: bn254 | bls12-381
//! ```
//!
//! Runs conventional F4 at one worker and, on every batch matrix it is handed before elimination,
//! puts the reducer block first as the engine does and replays the forward pass three ways:
//!
//! - **shipped**: `reduce_rows_against_pivots_with(Backend::Adaptive, ..)`, timed;
//! - **count**: a replica of that kernel which counts, per cell of the working row, the products
//!   accumulated before the cell is read. Untimed, and its rows are compared with the shipped
//!   kernel's entry for entry;
//! - **unit costs**: the shipped step, the lane's multiply-add and the lane's read, each over 256
//!   cache-resident cells;
//! - **lane**: the prototype, [`lane_forward`], held to the shipped rows entry for entry. Its
//!   conversions between field elements and Montgomery limbs are clocked apart: the public API
//!   reaches limbs only through canonical residues, which a kernel inside the library would not
//!   pay;
//! - **shape**: the control, [`shape_forward`]. The lane's loop with the field's own reduced
//!   product in it, so the lane's ratio splits into what delaying the reduction buys and what
//!   the loop's shape buys;
//! - **library**: #1817's kernel, `WideLane::reduce_rows_against_pivots`, which reads the stored
//!   Montgomery limbs and so has no conversion to clock apart. Held to the shipped rows too.
//!
//! The four timed arms rotate their order every repetition.
//!
//! The batches are conventional F4's, the route the count's evidence was taken on. The default
//! graded route is the signature engine, which reduces far fewer rows: the report carries that
//! route's call time at one worker (`default_route_call_ns`) so the two are not confused.
//!
//! The lane arithmetic is [`wide`]: a 9-limb cell, unreduced 8-limb products, and one 5-round
//! Montgomery reduction per read. Its bound is in `docs/research/bn254-reduction-count.md`.
//! The prototype is on the public API only; the library arm is the kernel #1817 built from it.

use std::{
    hint::black_box,
    time::{Duration, Instant},
};

use zeebra::{
    fields::{Bls12_381Fr, Bn254Fr},
    grobner::{
        benchmark_systems::katsura,
        f4::{f4_observed, BatchObserver, MacaulayMatrix, MonicBasis},
        f4_reported, CriticalPair, F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    linalg::{
        lane::wide::WideLane,
        reduce_rows_against_pivots_with,
        sparse::{SparseMatrix, SparseRow},
        Backend,
    },
    util::Json,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The lane's arithmetic for a prime below 2^255 in four limbs.
///
/// A cell is nine limbs and congruent to `value * 2^576`. A loaded entry is its Montgomery form
/// (`value * 2^256`) placed in limbs 5 to 8. A product is the Montgomery form of a pivot entry
/// times the Montgomery form of `multiplier * 2^64`, added unreduced. Five Montgomery rounds
/// divide by `2^320` and leave the Montgomery form of the value, below `3p`.
mod wide {
    pub type Limbs = [u64; 4];
    pub type Cell = [u64; 9];

    /// The most products one cell may take: every bound below is proved for this count.
    pub const MAX_PRODUCTS: u64 = 1 << 32;

    #[derive(Clone, Copy, Debug)]
    pub struct Modulus {
        pub p: Limbs,
        /// `-p^{-1} mod 2^64`.
        p_prime: u64,
        /// `2^512 mod p`: the Montgomery form of `2^256`.
        r_squared: Limbs,
        /// `2^320 mod p`: the Montgomery form of `2^64`.
        shift: Limbs,
    }

    #[inline(always)]
    fn mac(acc: u64, a: u64, b: u64, carry: u64) -> (u64, u64) {
        let wide = (a as u128) * (b as u128) + (acc as u128) + (carry as u128);
        (wide as u64, (wide >> 64) as u64)
    }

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

    impl Modulus {
        /// # Panics
        /// If `p` is even or its top limb reaches `2^63 - 2^30`, where the cell bound fails.
        pub fn new(p: Limbs) -> Self {
            assert!(p[0] & 1 == 1, "an odd modulus");
            assert!(p[3] < (1 << 63) - (1 << 30), "a modulus below 2^255");
            let mut inverse = p[0];
            for _ in 0..6 {
                inverse = inverse.wrapping_mul(2u64.wrapping_sub(p[0].wrapping_mul(inverse)));
            }
            let power = |exponent: u32| {
                let mut x = [1, 0, 0, 0];
                for _ in 0..exponent {
                    // `x < p < 2^255`, so doubling cannot carry out of four limbs.
                    let mut carry = false;
                    for limb in &mut x {
                        let doubled = (*limb << 1) | u64::from(carry);
                        carry = *limb >> 63 == 1;
                        *limb = doubled;
                    }
                    if !less_than(&x, &p) {
                        sub_assign(&mut x, &p);
                    }
                }
                x
            };
            Self {
                p,
                p_prime: inverse.wrapping_neg(),
                r_squared: power(512),
                shift: power(320),
            }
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
                debug_assert!(!carried, "the cell bound keeps the sum inside nine limbs");
            }
        }

        /// `a * b / 2^256 mod p`, reduced.
        pub fn mul(&self, a: &Limbs, b: &Limbs) -> Limbs {
            let mut t = [0; 9];
            madd(&mut t, a, b);
            self.rounds(&mut t, 4);
            let mut out = [t[4], t[5], t[6], t[7]];
            debug_assert_eq!(t[8], 0);
            if !less_than(&out, &self.p) {
                sub_assign(&mut out, &self.p);
            }
            out
        }

        /// The Montgomery form of a canonical residue.
        pub fn montgomery(&self, canonical: &Limbs) -> Limbs {
            self.mul(canonical, &self.r_squared)
        }

        /// The canonical residue of a Montgomery form.
        pub fn canonical(&self, montgomery: &Limbs) -> Limbs {
            self.mul(montgomery, &[1, 0, 0, 0])
        }

        /// The lane multiplier that subtracts `factor` times a pivot: the Montgomery form of
        /// `-factor * 2^64`, for a nonzero reduced `factor` in Montgomery form.
        pub fn multiplier(&self, factor: &Limbs) -> Limbs {
            let mut negated = self.p;
            sub_assign(&mut negated, factor);
            self.mul(&negated, &self.shift)
        }

        /// The reduced Montgomery form of the value a cell holds.
        #[inline(always)]
        pub fn read(&self, cell: &Cell) -> Limbs {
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

    /// A cell holding one loaded entry, in Montgomery form.
    #[inline(always)]
    pub fn load(montgomery: &Limbs) -> Cell {
        let [a, b, c, d] = *montgomery;
        [0, 0, 0, 0, 0, a, b, c, d]
    }

    /// `cell += a * b`, the unreduced eight-limb product.
    #[inline(always)]
    pub fn madd(cell: &mut Cell, a: &Limbs, b: &Limbs) {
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
        debug_assert!(!overflowed, "more than MAX_PRODUCTS products in one cell");
        cell[8] = top;
    }
}

use wide::{Cell, Limbs, Modulus};

/// A 4-limb prime field the instrument can move in and out of limbs.
trait Wide: KnownOrder {
    const NAME: &'static str;
    fn limbs(&self) -> Limbs;
    fn from_limbs(limbs: Limbs) -> Self;

    fn modulus() -> Modulus {
        let order = Self::order_limbs();
        Modulus::new([order[0], order[1], order[2], order[3]])
    }
}

impl Wide for Bn254Fr {
    const NAME: &'static str = "bn254";
    fn limbs(&self) -> Limbs {
        self.canonical_limbs()
    }
    fn from_limbs(limbs: Limbs) -> Self {
        Self::from_canonical_limbs(limbs).expect("a reduced residue")
    }
}

impl Wide for Bls12_381Fr {
    const NAME: &'static str = "bls12-381";
    fn limbs(&self) -> Limbs {
        self.canonical_limbs()
    }
    fn from_limbs(limbs: Limbs) -> Self {
        Self::from_canonical_limbs(limbs).expect("a reduced residue")
    }
}

/// SplitMix64.
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A nonzero element whose residue fills the field's width.
    fn element<F: FiniteField>(&mut self) -> F {
        loop {
            let mut x = F::new(self.next());
            for _ in 0..4 {
                x = x * F::new(self.next()) + F::new(self.next());
            }
            if !x.is_zero() {
                return x;
            }
        }
    }
}

/// `2N` quadratics in `N` variables carrying every monomial of degree at most two, with the
/// constants chosen so a random point is a common root: the shape of the corpus's `mq-dense` rows,
/// whose generator takes a word-sized characteristic.
fn dense_mq<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let mut mix = Mix(seed);
    let point: Vec<F> = (0..N).map(|_| mix.element()).collect();
    let mut monomials: Vec<([u32; N], F)> = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut exponents = [0; N];
            exponents[i] += 1;
            exponents[j] += 1;
            monomials.push((exponents, point[i] * point[j]));
        }
    }
    for i in 0..N {
        let mut exponents = [0; N];
        exponents[i] = 1;
        monomials.push((exponents, point[i]));
    }
    (0..2 * N)
        .map(|_| {
            let mut sum = F::zero();
            let mut terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|(exponents, value)| {
                    let coefficient: F = mix.element();
                    sum += coefficient * *value;
                    (Monomial::new(exponents), coefficient)
                })
                .collect();
            terms.push((Monomial::one(), F::zero() - sum));
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// The upper edge of each bucket of accumulations per read; the last is open.
const BUCKETS: [u32; 12] = [0, 1, 2, 3, 4, 8, 16, 27, 64, 256, 1024, u32::MAX];

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Count {
    batches: u64,
    /// Rows below the reducer block.
    targets: u64,
    zero_rows: u64,
    widest: u64,
    /// Pivot applications; each is one multiplier.
    applications: u64,
    /// Coefficient products of the shipped kernel, which also multiplies a pivot's lead.
    products: u64,
    loaded: u64,
    /// Cells read holding a loaded entry or at least one product: a lane reduces each once.
    reads: u64,
    /// Reads by accumulations since the cell was loaded or cleared, bucketed by [`BUCKETS`].
    reads_by_accumulations: [u64; BUCKETS.len()],
    /// Products that landed in the cells of each bucket.
    products_by_accumulations: [u64; BUCKETS.len()],
    most_accumulations: u32,
    /// Cells the shipped kernel scales when a row becomes a pivot: its whole span.
    normalized_cells: u64,
    output_entries: u64,
}

impl Count {
    fn read(&mut self, accumulations: u32) {
        let bucket = BUCKETS
            .iter()
            .position(|&edge| accumulations <= edge)
            .expect("the last bucket is open");
        self.reads += 1;
        self.reads_by_accumulations[bucket] += 1;
        self.products_by_accumulations[bucket] += u64::from(accumulations);
        self.most_accumulations = self.most_accumulations.max(accumulations);
    }
}

/// The shipped accumulator kernel's forward pass over rows `[split..]`, counting as it goes.
/// Returns the rewritten rows.
fn count_forward<F: FiniteField>(
    matrix: &SparseMatrix<F>,
    split: usize,
    count: &mut Count,
) -> Vec<SparseRow<F>> {
    let width = matrix.num_columns();
    let mut pivot_of = vec![usize::MAX; width];
    for (index, row) in matrix.rows()[..split].iter().enumerate() {
        pivot_of[row.leading_column().expect("a nonzero reducer")] = index;
    }
    let mut cells = vec![F::zero(); width];
    let mut accumulations = vec![0u32; width];
    let mut touched = vec![false; width];
    let mut lower: Vec<SparseRow<F>> = Vec::with_capacity(matrix.num_rows() - split);
    count.batches += 1;
    count.widest = count.widest.max(width as u64);

    for index in split..matrix.num_rows() {
        let row = matrix.row(index);
        count.targets += 1;
        count.loaded += row.nonzeros() as u64;
        for &(column, value) in row.entries() {
            cells[column] = value;
            touched[column] = true;
        }
        let mut column = row.leading_column().unwrap_or(width);
        let mut tail = row.trailing_column().map_or(0, |c| c + 1);
        let mut entries: Vec<(usize, F)> = Vec::new();
        while column < tail {
            if !std::mem::take(&mut touched[column]) {
                column += 1;
                continue;
            }
            count.read(std::mem::take(&mut accumulations[column]));
            let value = std::mem::replace(&mut cells[column], F::zero());
            if value.is_zero() {
                column += 1;
                continue;
            }
            if pivot_of[column] == usize::MAX {
                // The row leads here: gather it, scale it and make it a pivot.
                entries.push((column, value));
                for later in column + 1..tail {
                    if std::mem::take(&mut touched[later]) {
                        count.read(std::mem::take(&mut accumulations[later]));
                        let cell = std::mem::replace(&mut cells[later], F::zero());
                        if !cell.is_zero() {
                            entries.push((later, cell));
                        }
                    }
                }
                if value != F::ONE {
                    let inverse = value.inverse();
                    for entry in &mut entries {
                        entry.1 *= inverse;
                    }
                    count.normalized_cells += (tail - column) as u64;
                }
                pivot_of[column] = index;
                break;
            }
            let pivot = match pivot_of[column] {
                upper if upper < split => matrix.row(upper),
                earlier => &lower[earlier - split],
            };
            debug_assert!(pivot.entries()[0] == (column, F::ONE), "a monic pivot");
            let factor = value.prepare_factor();
            for (target, coefficient) in &pivot.entries()[1..] {
                cells[*target] -= coefficient.mul_prepared(&factor);
                accumulations[*target] += 1;
                touched[*target] = true;
            }
            count.applications += 1;
            count.products += pivot.nonzeros() as u64;
            tail = tail.max(pivot.trailing_column().map_or(0, |c| c + 1));
            column += 1;
        }
        count.zero_rows += u64::from(entries.is_empty());
        count.output_entries += entries.len() as u64;
        lower.push(SparseRow::from_sorted(entries).expect("columns ascend and no entry is zero"));
    }
    lower
}

/// A pivot's entries right of its lead, in Montgomery limbs.
#[derive(Default)]
struct LanePivot {
    columns: Vec<u32>,
    values: Vec<Limbs>,
}

impl LanePivot {
    fn of<F: Wide>(modulus: &Modulus, row: &SparseRow<F>) -> Self {
        let entries = &row.entries()[1..];
        Self {
            columns: entries.iter().map(|(c, _)| *c as u32).collect(),
            values: entries
                .iter()
                .map(|(_, v)| modulus.montgomery(&v.limbs()))
                .collect(),
        }
    }

    fn tail(&self) -> usize {
        self.columns.last().map_or(0, |c| *c as usize + 1)
    }
}

/// The control for [`lane_forward`]: the same walk, pivot layout and bookkeeping, with field
/// cells and the field's reduced product. Returns the rewritten rows and the time spent.
fn shape_forward<F: FiniteField>(
    matrix: &SparseMatrix<F>,
    split: usize,
) -> (Vec<SparseRow<F>>, Duration) {
    const NONE: u32 = u32::MAX;
    struct Pivot<F> {
        columns: Vec<u32>,
        values: Vec<F>,
    }
    let width = matrix.num_columns();
    let started = Instant::now();
    let mut pivot_at = vec![NONE; width];
    let mut pivots: Vec<Pivot<F>> = Vec::with_capacity(matrix.num_rows());
    for row in &matrix.rows()[..split] {
        pivot_at[row.leading_column().expect("a nonzero reducer")] = pivots.len() as u32;
        let entries = &row.entries()[1..];
        pivots.push(Pivot {
            columns: entries.iter().map(|(c, _)| *c as u32).collect(),
            values: entries.iter().map(|(_, v)| *v).collect(),
        });
    }
    let mut cells = vec![F::zero(); width];
    let mut finished: Vec<Option<(usize, usize)>> = Vec::new();
    for row in &matrix.rows()[split..] {
        let (Some(first), Some(last)) = (row.leading_column(), row.trailing_column()) else {
            finished.push(None);
            continue;
        };
        for (column, value) in row.entries() {
            cells[*column] = *value;
        }
        let (mut column, mut tail) = (first, last + 1);
        let mut lead = None;
        while column < tail {
            let value = std::mem::replace(&mut cells[column], F::zero());
            if !value.is_zero() {
                let slot = pivot_at[column];
                if slot == NONE {
                    lead = Some(value);
                    break;
                }
                let pivot = &pivots[slot as usize];
                let factor = value.prepare_factor();
                for (target, coefficient) in pivot.columns.iter().zip(&pivot.values) {
                    cells[*target as usize] -= coefficient.mul_prepared(&factor);
                }
                tail = tail.max(pivot.columns.last().map_or(0, |c| *c as usize + 1));
            }
            column += 1;
        }
        let Some(value) = lead else {
            finished.push(None);
            continue;
        };
        let scale = (value != F::ONE).then(|| value.inverse());
        let mut pivot = Pivot {
            columns: Vec::new(),
            values: Vec::new(),
        };
        for (later, cell) in cells.iter_mut().enumerate().take(tail).skip(column + 1) {
            let cell = std::mem::replace(cell, F::zero());
            if !cell.is_zero() {
                pivot.columns.push(later as u32);
                pivot.values.push(scale.map_or(cell, |scale| cell * scale));
            }
        }
        pivot_at[column] = pivots.len() as u32;
        finished.push(Some((column, pivots.len())));
        pivots.push(pivot);
    }
    let lower = finished
        .into_iter()
        .map(|row| {
            let Some((lead, slot)) = row else {
                return SparseRow::default();
            };
            let pivot = &pivots[slot];
            let mut entries = Vec::with_capacity(pivot.columns.len() + 1);
            entries.push((lead, F::ONE));
            entries.extend(
                pivot
                    .columns
                    .iter()
                    .zip(&pivot.values)
                    .map(|(c, v)| (*c as usize, *v)),
            );
            SparseRow::from_sorted(entries).expect("columns ascend and no entry is zero")
        })
        .collect();
    (lower, started.elapsed())
}

/// What the prototype spent, the conversions apart from the elimination.
#[derive(Clone, Copy, Debug, Default)]
struct LaneTimes {
    convert: Duration,
    kernel: Duration,
}

/// The forward pass of [`count_forward`] on 9-limb cells: a product is an unreduced multiply-add
/// and a cell is reduced once, when the walk reaches it. Returns the rewritten rows.
fn lane_forward<F: Wide>(
    modulus: &Modulus,
    matrix: &SparseMatrix<F>,
    split: usize,
) -> (Vec<SparseRow<F>>, LaneTimes) {
    const NONE: u32 = u32::MAX;
    const EMPTY: Cell = [0; 9];
    let width = matrix.num_columns();
    // A row applies a pivot at most once, so no cell takes more products than there are columns.
    assert!((width as u64) < wide::MAX_PRODUCTS.min(u64::from(NONE)));

    let started = Instant::now();
    let mut pivot_at = vec![NONE; width];
    let mut pivots: Vec<LanePivot> = Vec::with_capacity(matrix.num_rows());
    for row in &matrix.rows()[..split] {
        pivot_at[row.leading_column().expect("a nonzero reducer")] = pivots.len() as u32;
        pivots.push(LanePivot::of(modulus, row));
    }
    let targets: Vec<Vec<(usize, Limbs)>> = matrix.rows()[split..]
        .iter()
        .map(|row| {
            row.entries()
                .iter()
                .map(|(c, v)| (*c, modulus.montgomery(&v.limbs())))
                .collect()
        })
        .collect();
    let one = modulus.montgomery(&[1, 0, 0, 0]);
    let mut convert = started.elapsed();

    let started = Instant::now();
    let mut cells = vec![EMPTY; width];
    // The lead and pivot slot of each target that became a pivot.
    let mut finished: Vec<Option<(usize, usize)>> = Vec::with_capacity(targets.len());
    for row in &targets {
        let (Some(&(first, _)), Some(&(last, _))) = (row.first(), row.last()) else {
            finished.push(None);
            continue;
        };
        for (column, value) in row {
            cells[*column] = wide::load(value);
        }
        let (mut column, mut tail) = (first, last + 1);
        let mut lead = None;
        while column < tail {
            // Products are positive integers and the bound keeps their sum inside the cell, so
            // a cell is all zeros exactly when nothing was loaded or added.
            let cell = std::mem::replace(&mut cells[column], EMPTY);
            if cell != EMPTY {
                let residue = modulus.read(&cell);
                if residue != [0; 4] {
                    let slot = pivot_at[column];
                    if slot == NONE {
                        lead = Some(residue);
                        break;
                    }
                    let pivot = &pivots[slot as usize];
                    let multiplier = modulus.multiplier(&residue);
                    for (target, value) in pivot.columns.iter().zip(&pivot.values) {
                        wide::madd(&mut cells[*target as usize], value, &multiplier);
                    }
                    tail = tail.max(pivot.tail());
                }
            }
            column += 1;
        }
        let Some(residue) = lead else {
            finished.push(None);
            continue;
        };
        let scale = (residue != one).then(|| {
            let inverse = F::from_limbs(modulus.canonical(&residue)).inverse();
            modulus.montgomery(&inverse.limbs())
        });
        let mut pivot = LanePivot::default();
        for (later, cell) in cells.iter_mut().enumerate().take(tail).skip(column + 1) {
            let cell = std::mem::replace(cell, EMPTY);
            if cell != EMPTY {
                let value = modulus.read(&cell);
                if value != [0; 4] {
                    pivot.columns.push(later as u32);
                    pivot
                        .values
                        .push(scale.map_or(value, |scale| modulus.mul(&value, &scale)));
                }
            }
        }
        pivot_at[column] = pivots.len() as u32;
        finished.push(Some((column, pivots.len())));
        pivots.push(pivot);
    }
    let kernel = started.elapsed();

    let started = Instant::now();
    let lower = finished
        .into_iter()
        .map(|row| {
            let Some((lead, slot)) = row else {
                return SparseRow::default();
            };
            let pivot = &pivots[slot];
            let mut entries = Vec::with_capacity(pivot.columns.len() + 1);
            entries.push((lead, F::ONE));
            entries.extend(
                pivot
                    .columns
                    .iter()
                    .zip(&pivot.values)
                    .map(|(c, v)| (*c as usize, F::from_limbs(modulus.canonical(v)))),
            );
            SparseRow::from_sorted(entries).expect("columns ascend and no entry is zero")
        })
        .collect();
    convert += started.elapsed();
    (lower, LaneTimes { convert, kernel })
}

/// Seconds per step, the best of `reps`, of `steps` calls to `step` over 256 cells.
fn unit_cost(reps: usize, mut pass: impl FnMut()) -> f64 {
    const PASSES: usize = 4_000;
    (0..reps.max(3))
        .map(|_| {
            let started = Instant::now();
            for _ in 0..PASSES {
                pass();
            }
            started.elapsed().as_secs_f64() / (PASSES * CELLS) as f64
        })
        .fold(f64::INFINITY, f64::min)
}

const CELLS: usize = 256;

#[derive(Clone, Copy, Debug)]
struct UnitCosts {
    /// The shipped step, `cell -= value.mul_prepared(&factor)`.
    field: f64,
    /// The lane step, `cell += value * multiplier` unreduced.
    madd: f64,
    /// The lane's read of one cell.
    read: f64,
}

// `a - b` rather than `-=`: the `Sub` the shipped step calls.
#[allow(clippy::assign_op_pattern)]
fn unit_costs<F: Wide>(reps: usize) -> UnitCosts {
    let modulus = F::modulus();
    let mut mix = Mix(1801);
    let values: Vec<F> = (0..CELLS).map(|_| mix.element()).collect();
    let mut field_cells: Vec<F> = (0..CELLS).map(|_| mix.element()).collect();
    let factor = mix.element::<F>();
    let prepared = factor.prepare_factor();
    let field = unit_cost(reps, || {
        for (cell, value) in field_cells.iter_mut().zip(black_box(&values)) {
            *cell = *cell - value.mul_prepared(&prepared);
        }
    });
    black_box(&field_cells);

    let raw: Vec<Limbs> = values
        .iter()
        .map(|value| modulus.montgomery(&value.limbs()))
        .collect();
    let multiplier = modulus.multiplier(&modulus.montgomery(&factor.limbs()));
    let mut lane_cells: Vec<Cell> = raw.iter().map(wide::load).collect();
    let madd = unit_cost(reps, || {
        for (cell, value) in lane_cells.iter_mut().zip(black_box(&raw)) {
            wide::madd(cell, value, black_box(&multiplier));
        }
    });
    let mut sink = 0u64;
    let read = unit_cost(reps, || {
        for cell in black_box(&lane_cells) {
            sink ^= modulus.read(cell)[0];
        }
    });
    black_box(sink);
    UnitCosts { field, madd, read }
}

/// Counts and times every batch it is handed.
struct Census {
    reps: usize,
    modulus: Modulus,
    count: Count,
    shipped: Duration,
    shape: Duration,
    lane: LaneTimes,
    /// The library's kernel, `WideLane::reduce_rows_against_pivots`.
    library: Duration,
}

impl Census {
    fn new<F: Wide>(reps: usize) -> Self {
        Self {
            reps,
            modulus: F::modulus(),
            count: Count::default(),
            shipped: Duration::ZERO,
            shape: Duration::ZERO,
            lane: LaneTimes::default(),
            library: Duration::ZERO,
        }
    }
}

impl<const N: usize, F: Wide> BatchObserver<N, F> for Census {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let mut matrix = matrix.clone();
        let split = matrix.partition_reducers_first();
        let applications = self.count.applications;
        let lower = count_forward(matrix.matrix(), split, &mut self.count);
        let applications = self.count.applications - applications;
        let mut best = Duration::MAX;
        let mut shape = Duration::MAX;
        let mut lane = LaneTimes {
            convert: Duration::MAX,
            kernel: Duration::MAX,
        };
        let mut library = Duration::MAX;
        let wide = WideLane::<F>::for_field().expect("a field the lane admits");
        for rep in 0..self.reps {
            // Rotating order, so no arm always runs on another's warm cache.
            for arm in (0..4).map(|k| (rep + k) % 4) {
                if arm == 3 {
                    let mut reduced = matrix.matrix().clone();
                    let started = Instant::now();
                    let statistics = wide
                        .reduce_rows_against_pivots(&mut reduced, split, usize::MAX)
                        .expect("no budget");
                    library = library.min(started.elapsed());
                    assert!(
                        reduced.rows()[split..] == lower[..],
                        "the library lane left the shipped kernel's rows"
                    );
                    assert_eq!(statistics.row_operations as u64, applications);
                } else if arm == 1 {
                    let (rows, time) = shape_forward(matrix.matrix(), split);
                    assert!(
                        rows[..] == lower[..],
                        "the control left the shipped kernel's rows"
                    );
                    shape = shape.min(time);
                } else if arm == 0 {
                    let mut shipped = matrix.matrix().clone();
                    let started = Instant::now();
                    let statistics = reduce_rows_against_pivots_with(
                        Backend::Adaptive,
                        &mut shipped,
                        split,
                        usize::MAX,
                    )
                    .expect("no budget");
                    best = best.min(started.elapsed());
                    assert!(
                        shipped.rows()[split..] == lower[..],
                        "the counting replica left the shipped kernel's rows"
                    );
                    assert_eq!(statistics.row_operations as u64, applications);
                } else {
                    let (rows, times) = lane_forward(&self.modulus, matrix.matrix(), split);
                    assert!(
                        rows[..] == lower[..],
                        "the lane left the shipped kernel's rows"
                    );
                    lane.convert = lane.convert.min(times.convert);
                    lane.kernel = lane.kernel.min(times.kernel);
                }
            }
        }
        self.shipped += best;
        self.shape += shape;
        self.lane.convert += lane.convert;
        self.lane.kernel += lane.kernel;
        self.library += library;
    }
}

fn options() -> F4Options {
    serial(F4Options::conventional())
}

fn serial(options: F4Options) -> F4Options {
    options.configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    })
}

/// The crate's `Json` has no float.
fn fl(x: f64) -> Json {
    Json::string(format!("{x:.4}"))
}

fn ints(values: impl IntoIterator<Item = u64>) -> Json {
    Json::Array(values.into_iter().map(Json::int).collect())
}

/// The note's ceiling: the shipped forward time over what a lane's arithmetic would leave of it.
fn ceiling(count: &Count, costs: &UnitCosts, shipped: f64) -> f64 {
    let saved = count.products as f64 * (costs.field - costs.madd)
        - count.reads as f64 * costs.read
        - count.applications as f64 * costs.field;
    shipped / (shipped - saved)
}

fn run<const N: usize, F: Wide>(
    name: &str,
    system: Vec<MultivariatePolynomial<N, F>>,
    reps: usize,
) -> Json {
    let costs = unit_costs::<F>(reps);
    let mut census = Census::new::<F>(reps);
    let (basis, _) = f4_observed(&system, ORDER, &options(), &mut census).expect("F4 completes");
    let started = Instant::now();
    let (default_basis, default_route) =
        f4_reported(&system, ORDER, &serial(F4Options::recommended()));
    let default_call = started.elapsed();
    assert_eq!(default_basis.expect("the default route completes"), basis);
    let count = &census.count;
    let shipped = census.shipped.as_secs_f64();
    let products = count.products as f64;
    Json::object([
        ("system", Json::string(name)),
        ("field", Json::string(F::NAME)),
        ("basis_elements", Json::size(basis.len())),
        ("reps", Json::size(reps)),
        ("batches", Json::int(count.batches)),
        ("widest_matrix_columns", Json::int(count.widest)),
        ("targets", Json::int(count.targets)),
        ("zero_rows", Json::int(count.zero_rows)),
        ("applications", Json::int(count.applications)),
        ("products", Json::int(count.products)),
        ("loaded_entries", Json::int(count.loaded)),
        ("reads", Json::int(count.reads)),
        ("bucket_upper_edges", ints(BUCKETS.map(u64::from))),
        ("reads_by_accumulations", ints(count.reads_by_accumulations)),
        (
            "products_by_accumulations",
            ints(count.products_by_accumulations),
        ),
        (
            "most_accumulations",
            Json::int(u64::from(count.most_accumulations)),
        ),
        ("normalized_cells", Json::int(count.normalized_cells)),
        ("output_entries", Json::int(count.output_entries)),
        ("shipped_forward_ns", Json::nanos(census.shipped)),
        ("unit_field_ns", fl(costs.field * 1e9)),
        ("unit_madd_ns", fl(costs.madd * 1e9)),
        ("unit_read_ns", fl(costs.read * 1e9)),
        (
            "lane_reductions_per_product",
            fl((count.reads + count.applications) as f64 / products),
        ),
        ("products_per_read", fl(products / count.reads as f64)),
        (
            "share_multiply_accumulate",
            fl(products * costs.madd / shipped),
        ),
        (
            "share_reduction",
            fl(products * (costs.field - costs.madd) / shipped),
        ),
        (
            "share_outside_arithmetic",
            fl(1.0 - products * costs.field / shipped),
        ),
        ("ceiling", fl(ceiling(count, &costs, shipped))),
        (
            "default_route",
            Json::string(
                default_route
                    .graded_route
                    .map_or("none".to_string(), |dispatch| {
                        format!("{:?}", dispatch.route)
                    }),
            ),
        ),
        ("default_route_call_ns", Json::nanos(default_call)),
        ("shape_control_ns", Json::nanos(census.shape)),
        ("lane_kernel_ns", Json::nanos(census.lane.kernel)),
        ("lane_convert_ns", Json::nanos(census.lane.convert)),
        (
            "ratio_shape_alone",
            fl(shipped / census.shape.as_secs_f64()),
        ),
        (
            "ratio_delay_alone",
            fl(census.shape.as_secs_f64() / census.lane.kernel.as_secs_f64()),
        ),
        (
            "ratio_lane_kernel",
            fl(shipped / census.lane.kernel.as_secs_f64()),
        ),
        (
            "ratio_lane_with_conversions",
            fl(shipped / (census.lane.kernel + census.lane.convert).as_secs_f64()),
        ),
        ("library_lane_ns", Json::nanos(census.library)),
        (
            "ratio_library_lane",
            fl(shipped / census.library.as_secs_f64()),
        ),
        (
            "library_over_prototype",
            fl(census.library.as_secs_f64() / census.lane.kernel.as_secs_f64()),
        ),
    ])
}

fn dispatch<F: Wide>(system: &str, reps: usize) -> Option<Json> {
    Some(match system {
        "katsura-4" => run(system, katsura::<5, F>(), reps),
        "katsura-9" => run(system, katsura::<10, F>(), reps),
        "mq-dense-4" => run(system, dense_mq::<4, F>(4), reps),
        "mq-dense-8" => run(system, dense_mq::<8, F>(8), reps),
        "mq-dense-10" => run(system, dense_mq::<10, F>(10), reps),
        "mq-dense-12" => run(system, dense_mq::<12, F>(12), reps),
        _ => return None,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let reps = match args.get(2..4) {
        Some([flag, n]) if flag == "--reps" => n.parse().expect("--reps takes an integer"),
        _ => 3,
    };
    let report = match (args.first().map(String::as_str), args.get(1)) {
        (Some(system), Some(field)) if field == "bn254" => dispatch::<Bn254Fr>(system, reps),
        (Some(system), Some(field)) if field == "bls12-381" => {
            dispatch::<Bls12_381Fr>(system, reps)
        }
        _ => None,
    };
    let Some(report) = report else {
        eprintln!(
            "usage: wide_reduction_count <katsura-9|mq-dense-8|mq-dense-10|mq-dense-12> \
             <bn254|bls12-381> [--reps 3]"
        );
        std::process::exit(64);
    };
    println!("{}", report.to_json().replace('\n', ""));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn top<F: Wide>() -> F {
        F::zero() - F::ONE
    }

    fn montgomery_product_matches<F: Wide>() {
        let modulus = F::modulus();
        let mut mix = Mix(3);
        let mut cases: Vec<(F, F)> = (0..200).map(|_| (mix.element(), mix.element())).collect();
        cases.extend([
            (top(), top()),
            (F::ONE, top()),
            (F::zero(), top()),
            (F::ONE, F::ONE),
        ]);
        for (a, b) in cases {
            let product = modulus.mul(
                &modulus.montgomery(&a.limbs()),
                &modulus.montgomery(&b.limbs()),
            );
            assert_eq!(F::from_limbs(modulus.canonical(&product)), a * b);
        }
    }

    // The instrument's Montgomery product agrees with the field's on random and extreme operands.
    #[test]
    fn test_montgomery_product_matches_the_field() {
        montgomery_product_matches::<Bn254Fr>();
        montgomery_product_matches::<Bls12_381Fr>();
    }

    /// `start - sum(value * factor)` through one lane cell, against the field.
    fn lane_cell<F: Wide>(start: Option<F>, steps: &[(F, F)]) {
        let modulus = F::modulus();
        let raw = |x: &F| modulus.montgomery(&x.limbs());
        let mut cell = start.map_or([0; 9], |x| wide::load(&raw(&x)));
        let mut expected = start.unwrap_or(F::zero());
        for (value, factor) in steps {
            wide::madd(&mut cell, &raw(value), &modulus.multiplier(&raw(factor)));
            expected -= *value * *factor;
        }
        let read = modulus.read(&cell);
        assert_eq!(F::from_limbs(modulus.canonical(&read)), expected);
    }

    fn lane_cells<F: Wide>() {
        let mut mix = Mix(5);
        lane_cell::<F>(Some(mix.element()), &[]);
        lane_cell::<F>(Some(top()), &[]);
        lane_cell::<F>(None, &[(top(), F::ONE)]);
        for length in [1, 2, 5, 27, 28, 300] {
            let steps: Vec<(F, F)> = (0..length)
                .map(|_| (mix.element(), mix.element()))
                .collect();
            lane_cell(Some(mix.element()), &steps);
            lane_cell(None, &steps);
        }
        // The largest product, `(p - 1) * (p - 1)` with the multiplier's residue at its largest
        // for factor one, into the largest load: the carry limb fills fastest.
        lane_cell(Some(top::<F>()), &[(top(), F::ONE); 5_000]);
        lane_cell(Some(top::<F>()), &[(top(), top()); 5_000]);
    }

    // A lane cell read after any run of unreduced products holds the field's value, including
    // runs past what eight limbs admit and the extreme operands.
    #[test]
    fn test_a_lane_cell_reads_the_field_value() {
        lane_cells::<Bn254Fr>();
        lane_cells::<Bls12_381Fr>();
    }

    // A cell that takes a product and its negation reads zero, which is how the lane tests a cell.
    #[test]
    fn test_a_cancelled_cell_reads_zero() {
        let mut mix = Mix(9);
        let (value, factor): (Bn254Fr, Bn254Fr) = (mix.element(), mix.element());
        lane_cell(Some(value * factor), &[(value, factor)]);
        let modulus = Bn254Fr::modulus();
        let raw = |x: &Bn254Fr| modulus.montgomery(&x.limbs());
        let mut cell = wide::load(&raw(&(value * factor)));
        wide::madd(&mut cell, &raw(&value), &modulus.multiplier(&raw(&factor)));
        assert_eq!(modulus.read(&cell), [0; 4]);
    }

    // The constructor refuses a modulus whose top limb leaves the cell bound no room.
    #[test]
    #[should_panic(expected = "a modulus below 2^255")]
    fn test_a_modulus_at_255_bits_is_refused() {
        Modulus::new([1, 0, 0, (1 << 63) - (1 << 30)]);
    }

    // The dense system is 2N quadratics, each carrying every monomial of degree at most two.
    #[test]
    fn test_dense_mq_shape() {
        let system = dense_mq::<4, Bn254Fr>(4);
        assert_eq!(system.len(), 8);
        for polynomial in &system {
            assert_eq!(polynomial.terms().len(), 10 + 4 + 1);
        }
    }

    // On a small system the replica, the control, the lane and the library's kernel match the
    // shipped rows (asserted per batch in every arm order) and the
    // counters are consistent: every product lands in a read cell, and every multiplier is a read.
    #[test]
    fn test_the_census_counters_are_consistent() {
        for system in ["katsura-4", "mq-dense-4"] {
            let mut census = Census::new::<Bn254Fr>(3);
            match system {
                "katsura-4" => {
                    f4_observed(&katsura::<5, Bn254Fr>(), ORDER, &options(), &mut census).unwrap();
                }
                _ => {
                    f4_observed(&dense_mq::<4, Bn254Fr>(4), ORDER, &options(), &mut census)
                        .unwrap();
                }
            }
            let count = &census.count;
            assert!(count.batches > 0 && count.applications > 0, "{system}");
            assert_eq!(
                count.reads,
                count.reads_by_accumulations.iter().sum::<u64>()
            );
            // The replica skips each pivot's lead; every other product is read exactly once.
            assert_eq!(
                count.products_by_accumulations.iter().sum::<u64>(),
                count.products - count.applications,
                "{system}"
            );
            assert!(count.reads >= count.loaded.min(count.reads), "{system}");
            assert!(count.reads >= count.applications, "{system}");
        }
    }

    // Over the second field, whose modulus leaves the cell the least room, the lane and the
    // replica both reproduce the shipped rows: the observer asserts it on every batch.
    #[test]
    fn test_the_lane_matches_the_shipped_rows_over_bls12_381() {
        let mut census = Census::new::<Bls12_381Fr>(1);
        f4_observed(&katsura::<5, Bls12_381Fr>(), ORDER, &options(), &mut census).unwrap();
        f4_observed(
            &dense_mq::<5, Bls12_381Fr>(5),
            ORDER,
            &options(),
            &mut census,
        )
        .unwrap();
        assert!(census.count.applications > 0);
        assert!(census.lane.kernel > Duration::ZERO && census.shape > Duration::ZERO);
        assert!(census.library > Duration::ZERO);
    }

    // The ceiling is the declared formula: no saving is a ceiling of one.
    #[test]
    fn test_the_ceiling_formula() {
        let count = Count {
            products: 1_000,
            reads: 100,
            applications: 10,
            ..Count::default()
        };
        let costs = UnitCosts {
            field: 20e-9,
            madd: 10e-9,
            read: 20e-9,
        };
        // saved = 1000 * 10 - 100 * 20 - 10 * 20 = 7800 ns of 20000 ns.
        let c = ceiling(&count, &costs, 20_000e-9);
        assert!((c - 20_000.0 / 12_200.0).abs() < 1e-9);
        let flat = UnitCosts {
            field: 10e-9,
            madd: 10e-9,
            read: 0.0,
        };
        let none = Count {
            products: 1_000,
            ..Count::default()
        };
        assert!((ceiling(&none, &flat, 1e-3) - 1.0).abs() < 1e-12);
    }
}
