//! Plonkish circuits, read from the two JSON files halo2 (zcash) renders under its
//! `unstable-circuit-fixtures` feature and lowered to [`Ccs`] (#1368). See `docs/guide/r1cs.md`,
//! *halo2 circuits*.
//!
//! Fixed cells are substituted and copied cells share one column, so what is left is the advice and
//! public-input cells that a gate or a lookup reads. Gates hold on every row and lookups on the usable
//! ones, as halo2 enforces them.

use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    fmt,
    time::Instant,
};

use crate::{
    ccs::Ccs,
    integers::{big_uint::BigUInt, bit},
    lowering::{accumulate, add, constant, multiply, read_json, to_ccs, Expanded, Json},
    r1cs::ImportLimits,
    KnownOrder,
};

/// A rejected file, assignment or resource boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Halo2Error {
    /// The field is an extension field.
    NonPrimeField,
    /// A file is not the JSON this reads.
    Syntax {
        /// The byte offset in that file.
        offset: usize,
        /// What was expected there.
        expected: &'static str,
    },
    /// The constraint system is not one this reads.
    System(&'static str),
    /// The layout is not one this reads, or not one of this constraint system.
    Layout(&'static str),
    /// A constant at or above the field's modulus, so the circuit is over another field.
    ConstantRange,
    /// A lookup into a table that depends on the witness or the public inputs.
    UnsupportedLookup {
        /// The lookup.
        lookup: usize,
    },
    /// No value was given for this cell.
    MissingCell(Cell),
    /// Two cells the circuit makes equal were given different values. A copy of a fixed cell names
    /// itself twice.
    BrokenCopy {
        /// The cell.
        cell: Cell,
        /// The cell it copies.
        copy: Cell,
    },
    /// An [`ImportLimits`] bound would be crossed.
    Limit {
        /// What was counted.
        resource: &'static str,
        /// The bound.
        limit: usize,
    },
    /// The cooperative deadline in [`ImportLimits::timeout`] expired.
    Deadline,
}

impl fmt::Display for Halo2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "halo2: {self:?}")
    }
}

impl std::error::Error for Halo2Error {}

/// A cell of the circuit's matrix that is not fixed.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Cell {
    /// A public input.
    Instance {
        /// The instance column.
        column: usize,
        /// The row.
        row: usize,
    },
    /// A witness cell.
    Advice {
        /// The advice column.
        column: usize,
        /// The row.
        row: usize,
    },
}

/// What a column of the lowered system holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Column {
    /// Column 0, the constant one.
    One,
    /// This cell and every copy of it. A public input stands for its copies.
    Cell(Cell),
    /// A bit of a lookup's input, where the table is a range.
    Bit,
    /// Whether a lookup's input is one row of its table: 1 or 0.
    Selector,
}

/// What a row of the lowered system comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Source {
    /// A gate polynomial on a row.
    Gate {
        /// The polynomial, counted through all the gates.
        gate: usize,
        /// The row.
        row: usize,
    },
    /// A lookup on a row.
    Lookup {
        /// The lookup.
        lookup: usize,
        /// The row.
        row: usize,
    },
    /// Two unequal fixed cells that the circuit makes equal, so it has no witness.
    Copy,
}

/// How an introduced column's value follows from the cells.
#[derive(Clone, Debug)]
enum Definition<F> {
    BitOf(Expanded<F>, usize),
    /// 1 where every polynomial is zero.
    AllZero(Vec<Expanded<F>>),
}

/// A lowered circuit, with its cells and rows.
#[derive(Clone, Debug)]
pub struct Halo2<F: KnownOrder> {
    ccs: Ccs<F>,
    columns: Vec<Column>,
    /// One per introduced column, in column order.
    definitions: Vec<Definition<F>>,
    rows: Vec<Source>,
    classes: Classes<F>,
}

impl<F: KnownOrder> Halo2<F> {
    /// Read `render_cs_json` and `render_layout_json` of one `CircuitFixtureRecorder` and lower the
    /// circuit. The files do not name their field, so the caller does, by `F`.
    ///
    /// `limits` bounds the input bytes of both files, the columns (`max_wires`), the system rows
    /// (`max_constraints`), the products formed and the terms kept (`max_products`,
    /// `max_expanded_terms`), and the time.
    ///
    /// # Errors
    /// A [`Halo2Error`]; nothing is skipped to get past one.
    pub fn parse(system: &str, layout: &str, limits: &ImportLimits) -> Result<Self, Halo2Error> {
        if F::order_limbs() != F::characteristic_limbs() {
            return Err(Halo2Error::NonPrimeField);
        }
        let bytes = system.len().saturating_add(layout.len());
        bound(bytes, limits.max_input_bytes, "input bytes")?;
        let started = Instant::now();
        let json = |text| {
            read_json(text).map_err(|(offset, expected)| Halo2Error::Syntax { offset, expected })
        };
        let system = System::read(&json(system)?)?;
        check_deadline(started, limits)?;
        let layout = Layout::read(&json(layout)?, &system)?;
        Lowering {
            system: &system,
            layout: &layout,
            limits,
            started,
            products: 0,
            kept: 0,
            introduced: Vec::new(),
            rows: Vec::new(),
            polynomials: Vec::new(),
        }
        .run()
    }

    /// The constraint system: column 0 the constant one, then the cells, public inputs first, then
    /// the introduced columns.
    pub fn ccs(&self) -> &Ccs<F> {
        &self.ccs
    }

    /// What each column holds.
    pub fn columns(&self) -> &[Column] {
        &self.columns
    }

    /// The column that holds a cell. `None` for a cell that nothing reads, or a copy of a fixed cell.
    pub fn column_of(&self, cell: Cell) -> Option<usize> {
        let Class::Cell(cell) = self.classes.of(cell) else {
            return None;
        };
        self.columns.iter().position(|c| *c == Column::Cell(cell))
    }

    /// What each row of the system comes from. A gate that is identically zero on a row has no system
    /// row there.
    pub fn rows(&self) -> &[Source] {
        &self.rows
    }

    /// The assignment for [`Ccs::evaluate_assignment`] that these cell values determine, the
    /// introduced columns filled in. halo2 gives an unassigned cell the value zero. A lookup input
    /// outside its table leaves a nonzero residual.
    ///
    /// # Errors
    /// [`Halo2Error::MissingCell`] where `value` returns `None`, and [`Halo2Error::BrokenCopy`] where
    /// it gives a cell and its copy different values.
    pub fn assignment(&self, value: impl Fn(Cell) -> Option<F>) -> Result<Vec<F>, Halo2Error> {
        let value = |cell| value(cell).ok_or(Halo2Error::MissingCell(cell));
        for (&cell, class) in &self.classes.members {
            let (expected, copy) = match class {
                Class::Constant(c) => (*c, cell),
                Class::Cell(copy) => (value(*copy)?, *copy),
            };
            if value(cell)? != expected {
                return Err(Halo2Error::BrokenCopy { cell, copy });
            }
        }
        let mut z: Vec<F> = Vec::with_capacity(self.columns.len());
        let mut definitions = self.definitions.iter();
        for column in &self.columns {
            let next = match column {
                Column::One => F::one(),
                Column::Cell(cell) => value(*cell)?,
                Column::Bit | Column::Selector => {
                    let set = match definitions.next().expect("one definition per column") {
                        Definition::BitOf(input, index) => {
                            let value = residue(&evaluate(input, &z));
                            index / 64 < value.as_le_words().len()
                                && bit(value.as_le_words(), *index)
                        }
                        Definition::AllZero(inputs) => {
                            inputs.iter().all(|input| evaluate(input, &z).is_zero())
                        }
                    };
                    if set {
                        F::one()
                    } else {
                        F::zero()
                    }
                }
            };
            z.push(next);
        }
        Ok(z)
    }
}

fn evaluate<F: KnownOrder>(polynomial: &Expanded<F>, z: &[F]) -> F {
    polynomial.iter().fold(F::zero(), |sum, (monomial, c)| {
        sum + monomial
            .iter()
            .fold(*c, |p, column| p * z[*column as usize])
    })
}

/// The canonical residue, which a prime field displays in decimal.
fn residue<F: KnownOrder>(value: &F) -> BigUInt {
    BigUInt::from_dec_str(&value.to_string()).expect("a prime field displays a decimal residue")
}

fn bound(value: usize, limit: usize, resource: &'static str) -> Result<(), Halo2Error> {
    if value > limit {
        Err(Halo2Error::Limit { resource, limit })
    } else {
        Ok(())
    }
}

fn check_deadline(started: Instant, limits: &ImportLimits) -> Result<(), Halo2Error> {
    if started.elapsed() > limits.timeout {
        Err(Halo2Error::Deadline)
    } else {
        Ok(())
    }
}

// === the files ===

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Advice,
    Fixed,
    Instance,
}

/// An expression over a row's cells, each a column and a rotation.
#[derive(Debug)]
enum Expression<F> {
    Constant(F),
    Cell(Kind, usize, i64),
    Negated(Box<Expression<F>>),
    Sum(Box<Expression<F>>, Box<Expression<F>>),
    Product(Box<Expression<F>>, Box<Expression<F>>),
    Scaled(Box<Expression<F>>, F),
}

#[derive(Debug)]
struct Lookup<F> {
    inputs: Vec<Expression<F>>,
    tables: Vec<Expression<F>>,
}

/// What `lean_dump_cs_fixture_json` writes (`plonk/circuit/fixture.rs`).
#[derive(Debug)]
struct System<F> {
    advice: usize,
    fixed: usize,
    instance: usize,
    gates: Vec<Expression<F>>,
    lookups: Vec<Lookup<F>>,
    /// Rows at the end that halo2 keeps for blinding, and the one before them.
    unusable: usize,
}

type Queries = Vec<(usize, i64)>;

/// A decimal residue below the modulus.
fn field_element<F: KnownOrder>(digits: &str) -> Option<Result<F, Halo2Error>> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    // A value the field reduced does not come back as written.
    Some(match F::from_str(digits) {
        Ok(value) if value.to_string() == digits => Ok(value),
        _ => Err(Halo2Error::ConstantRange),
    })
}

fn array<'a, 'b>(json: &'b Json<'a>, name: &str) -> Option<&'b [Json<'a>]> {
    match json.field(name) {
        Some(Json::Array(items)) => Some(items),
        _ => None,
    }
}

impl<F: KnownOrder> System<F> {
    fn read(json: &Json<'_>) -> Result<Self, Halo2Error> {
        let count = |name| {
            let count = json.field(name).and_then(Json::as_number::<usize>);
            count.ok_or(Halo2Error::System("a column count"))
        };
        let advice = count("numAdviceColumns")?;
        let fixed = count("numFixedColumns")?;
        let instance = count("numInstanceColumns")?;
        let queries = |name, columns| {
            let query = |query: &Json<'_>| match query {
                Json::Array(pair) => match pair.as_slice() {
                    [column, rotation] => {
                        let column = column.as_number::<usize>().filter(|c| *c < columns)?;
                        Some((column, i64::from(rotation.as_number::<i32>()?)))
                    }
                    _ => None,
                },
                _ => None,
            };
            let found: Option<Queries> =
                array(json, name).and_then(|queries| queries.iter().map(query).collect());
            found.ok_or(Halo2Error::System("a query layout over its columns"))
        };
        let queries = [
            queries("adviceQueryLayout", advice)?,
            queries("fixedQueryLayout", fixed)?,
            queries("instanceQueryLayout", instance)?,
        ];
        let list = |json: &Json<'_>, name, expected| {
            let items = array(json, name).ok_or(Halo2Error::System(expected))?;
            let read = items.iter().map(|item| expression(item, &queries));
            read.collect::<Result<Vec<_>, _>>()
        };
        let lookups = array(json, "lookups").ok_or(Halo2Error::System("lookups"))?;
        let lookups = lookups.iter().map(|lookup| {
            let inputs = list(lookup, "inputs", "a lookup's inputs")?;
            let tables = list(lookup, "tables", "a lookup's tables")?;
            if inputs.len() != tables.len() {
                return Err(Halo2Error::System("one table column for each lookup input"));
            }
            Ok(Lookup { inputs, tables })
        });
        // `ConstraintSystem::blinding_factors`, whose per-column counts are the distinct queries.
        let mut counts = BTreeMap::new();
        for (column, _) in &queries[0] {
            *counts.entry(column).or_insert(0usize) += 1;
        }
        let most = counts.into_values().max().unwrap_or(0);
        Ok(Self {
            advice,
            fixed,
            instance,
            gates: list(json, "gates", "gates")?,
            lookups: lookups.collect::<Result<_, _>>()?,
            unusable: most.max(3) + 3,
        })
    }
}

fn expression<F: KnownOrder>(
    json: &Json<'_>,
    queries: &[Queries; 3],
) -> Result<Expression<F>, Halo2Error> {
    let Json::Array(items) = json else {
        return Err(Halo2Error::System("an expression"));
    };
    let boxed = |item| expression(item, queries).map(Box::new);
    let element =
        |digits| field_element(digits).unwrap_or(Err(Halo2Error::System("a constant in decimal")));
    let query = |kind, queries: &Queries, index: &Json<'_>| {
        let found = index.as_number::<usize>().and_then(|i| queries.get(i));
        let (column, rotation) = found.ok_or(Halo2Error::System("a query in its layout"))?;
        Ok(Expression::Cell(kind, *column, *rotation))
    };
    match items.as_slice() {
        [Json::String("c"), Json::String(digits)] => Ok(Expression::Constant(element(digits)?)),
        [Json::String("a"), index] => query(Kind::Advice, &queries[0], index),
        [Json::String("f"), index] => query(Kind::Fixed, &queries[1], index),
        [Json::String("i"), index] => query(Kind::Instance, &queries[2], index),
        [Json::String("neg"), x] => Ok(Expression::Negated(boxed(x)?)),
        [Json::String("+"), x, y] => Ok(Expression::Sum(boxed(x)?, boxed(y)?)),
        [Json::String("*"), x, y] => Ok(Expression::Product(boxed(x)?, boxed(y)?)),
        [Json::String("s"), x, Json::String(digits)] => {
            Ok(Expression::Scaled(boxed(x)?, element(digits)?))
        }
        // A selector is compressed into a fixed column before the file is written.
        _ => Err(Halo2Error::System("c, a, f, i, neg, +, * or s")),
    }
}

/// What a cell's value is.
#[derive(Clone, Copy, Debug)]
enum Class<F> {
    Constant(F),
    /// The cell that stands for the class.
    Cell(Cell),
}

#[derive(Clone, Debug)]
struct Classes<F> {
    /// The copied cells, each with its class.
    members: BTreeMap<Cell, Class<F>>,
}

impl<F: KnownOrder> Classes<F> {
    fn of(&self, cell: Cell) -> Class<F> {
        self.members
            .get(&cell)
            .copied()
            .unwrap_or(Class::Cell(cell))
    }
}

/// What `render_layout_json` writes (`dev/circuit_fixture.rs`). `sigma` and `constants` repeat what
/// `copyList` and `fixed` say, and are not read.
#[derive(Debug)]
struct Layout<F> {
    rows: usize,
    usable: usize,
    /// By column and row; a cell left out is zero.
    fixed: BTreeMap<(usize, usize), F>,
    classes: Classes<F>,
    /// The classes that hold two unequal fixed cells, as their differences.
    contradictions: Vec<F>,
}

impl<F: KnownOrder> Layout<F> {
    fn read(json: &Json<'_>, system: &System<F>) -> Result<Self, Halo2Error> {
        let shape = Halo2Error::Layout("n = 2^k, with room for the blinding rows");
        let number = |name| json.field(name).and_then(Json::as_number::<usize>);
        let rows = number("k")
            .filter(|k| *k < 32)
            .map(|k| 1usize << k)
            .filter(|rows| number("n") == Some(*rows) && *rows > system.unusable)
            .ok_or(shape)?;
        let usable = rows - system.unusable;

        let mut fixed = BTreeMap::new();
        for entry in array(json, "fixed").ok_or(Halo2Error::Layout("fixed"))? {
            let cell = match entry {
                Json::Array(entry) => match entry.as_slice() {
                    [column, row, Json::Number(digits)] => column
                        .as_number::<usize>()
                        .filter(|c| *c < system.fixed)
                        .zip(row.as_number::<usize>().filter(|r| *r < rows))
                        .zip(field_element(digits)),
                    _ => None,
                },
                _ => None,
            };
            let (cell, value) = cell.ok_or(Halo2Error::Layout("a fixed cell and its value"))?;
            // A later assignment replaces an earlier one.
            fixed.insert(cell, value?);
        }

        let mut columns = Vec::new();
        for column in array(json, "permColumns").ok_or(Halo2Error::Layout("permColumns"))? {
            let found = match column {
                Json::Array(column) => match column.as_slice() {
                    [Json::String(kind), index] => {
                        let (kind, count) = match *kind {
                            "advice" => (Some(Kind::Advice), system.advice),
                            "fixed" => (Some(Kind::Fixed), system.fixed),
                            "instance" => (Some(Kind::Instance), system.instance),
                            _ => (None, 0),
                        };
                        kind.zip(index.as_number::<usize>().filter(|i| *i < count))
                    }
                    _ => None,
                },
                _ => None,
            };
            columns.push(found.ok_or(Halo2Error::Layout("a column of the permutation"))?);
        }

        let mut groups = Groups::default();
        for copy in array(json, "copyList").ok_or(Halo2Error::Layout("copyList"))? {
            let ends = match copy {
                Json::Array(copy) => copy
                    .iter()
                    .map(Json::as_number::<usize>)
                    .collect::<Option<Vec<_>>>(),
                _ => None,
            };
            let cell = |column: usize, row: usize| {
                let (kind, column) = *columns.get(column)?;
                (row < usable).then_some((kind, column, row))
            };
            let ends = ends.and_then(|ends| match ends[..] {
                [column, row, other, other_row] => {
                    Some([cell(column, row)?, cell(other, other_row)?])
                }
                _ => None,
            });
            let expected = "a copy between usable cells of the permutation";
            groups.join(ends.ok_or(Halo2Error::Layout(expected))?);
        }

        let mut members = BTreeMap::new();
        let mut contradictions = Vec::new();
        for group in groups.members.into_values() {
            let (mut constant, mut cells) = (None, BTreeSet::new());
            for (kind, column, row) in group {
                match kind {
                    Kind::Advice => cells.insert(Cell::Advice { column, row }),
                    Kind::Instance => cells.insert(Cell::Instance { column, row }),
                    Kind::Fixed => {
                        let value = fixed.get(&(column, row)).copied().unwrap_or(F::zero());
                        let first = *constant.get_or_insert(value);
                        if first != value {
                            contradictions.push(value - first);
                        }
                        continue;
                    }
                };
            }
            // Public inputs sort first.
            let class = constant
                .map(Class::Constant)
                .or_else(|| cells.first().copied().map(Class::Cell));
            if let Some(class) = class {
                members.extend(cells.into_iter().map(|cell| (cell, class)));
            }
        }
        Ok(Self {
            rows,
            usable,
            fixed,
            classes: Classes { members },
            contradictions,
        })
    }
}

type AnyCell = (Kind, usize, usize);

/// Disjoint sets, the smaller one relabelled at each join.
#[derive(Default)]
struct Groups {
    label: BTreeMap<(u8, usize, usize), usize>,
    members: BTreeMap<usize, Vec<AnyCell>>,
}

impl Groups {
    fn join(&mut self, ends: [AnyCell; 2]) {
        let key = |(kind, column, row): AnyCell| (kind as u8, column, row);
        let [mut kept, mut moved] = ends.map(|cell| {
            let fresh = self.label.len();
            let label = *self.label.entry(key(cell)).or_insert(fresh);
            self.members.entry(label).or_insert_with(|| vec![cell]);
            label
        });
        if kept == moved {
            return;
        }
        if self.members[&kept].len() < self.members[&moved].len() {
            std::mem::swap(&mut kept, &mut moved);
        }
        let cells = self.members.remove(&moved).expect("a labelled group");
        for cell in &cells {
            self.label.insert(key(*cell), kept);
        }
        let group = self.members.get_mut(&kept).expect("a labelled group");
        group.extend(cells);
    }
}

// === the lowering ===

/// Column ids while lowering: a cell's position in the matrix, public inputs first, then from here the
/// introduced columns. The final columns keep their order.
const INTRODUCED: u32 = 1 << 31;

struct Lowering<'a, F: KnownOrder> {
    system: &'a System<F>,
    layout: &'a Layout<F>,
    limits: &'a ImportLimits,
    started: Instant,
    products: usize,
    kept: usize,
    introduced: Vec<(Column, Definition<F>)>,
    rows: Vec<Source>,
    polynomials: Vec<Expanded<F>>,
}

impl<F: KnownOrder> Lowering<'_, F> {
    fn run(mut self) -> Result<Halo2<F>, Halo2Error> {
        let (system, layout) = (self.system, self.layout);
        let cells = system.advice.checked_add(system.instance);
        let cells = cells.and_then(|columns| columns.checked_mul(layout.rows));
        bound(
            cells.unwrap_or(usize::MAX),
            INTRODUCED as usize - 1,
            "cells",
        )?;
        for difference in &layout.contradictions {
            self.push(Source::Copy, constant(*difference))?;
        }
        for row in 0..layout.rows {
            for (gate, polynomial) in system.gates.iter().enumerate() {
                let value = self.evaluate(polynomial, row)?;
                self.push(Source::Gate { gate, row }, value)?;
            }
        }
        for (lookup, Lookup { inputs, tables }) in system.lookups.iter().enumerate() {
            let table = self.table(lookup, tables)?;
            let distinct: HashSet<&[F]> = table.iter().map(Vec::as_slice).collect();
            for row in 0..layout.usable {
                let inputs = inputs
                    .iter()
                    .map(|input| self.evaluate(input, row))
                    .collect::<Result<Vec<_>, _>>()?;
                self.lookup(Source::Lookup { lookup, row }, &inputs, &table, &distinct)?;
            }
        }
        self.finish()
    }

    fn push(&mut self, source: Source, polynomial: Expanded<F>) -> Result<(), Halo2Error> {
        if polynomial.is_empty() {
            return Ok(());
        }
        let rows = self.rows.len() + 1;
        bound(rows, self.limits.max_constraints, "system rows")?;
        self.kept = self.kept.saturating_add(polynomial.len());
        bound(self.kept, self.limits.max_expanded_terms, "expanded terms")?;
        self.rows.push(source);
        self.polynomials.push(polynomial);
        Ok(())
    }

    fn multiply(&mut self, x: &Expanded<F>, y: &Expanded<F>) -> Result<Expanded<F>, Halo2Error> {
        let products = x.len().saturating_mul(y.len());
        self.products = self.products.saturating_add(products);
        bound(self.products, self.limits.max_products, "products")?;
        Ok(multiply(x, y))
    }

    /// The id of a cell that stands for its class.
    fn id(&self, cell: Cell) -> u32 {
        let rows = self.layout.rows;
        let id = match cell {
            Cell::Instance { column, row } => column * rows + row,
            Cell::Advice { column, row } => {
                self.system.instance * rows + row * self.system.advice + column
            }
        };
        1 + id as u32
    }

    fn cell(&self, id: u32) -> Cell {
        let (id, rows) = (id as usize - 1, self.layout.rows);
        match id.checked_sub(self.system.instance * rows) {
            None => Cell::Instance {
                column: id / rows,
                row: id % rows,
            },
            Some(id) => Cell::Advice {
                column: id % self.system.advice,
                row: id / self.system.advice,
            },
        }
    }

    fn evaluate(
        &mut self,
        expression: &Expression<F>,
        row: usize,
    ) -> Result<Expanded<F>, Halo2Error> {
        check_deadline(self.started, self.limits)?;
        let value = match expression {
            Expression::Constant(c) => constant(*c),
            Expression::Cell(kind, column, rotation) => {
                let column = *column;
                let row = (row as i64 + rotation).rem_euclid(self.layout.rows as i64) as usize;
                let cell = match kind {
                    Kind::Fixed => {
                        let value = self.layout.fixed.get(&(column, row));
                        return Ok(constant(value.copied().unwrap_or(F::zero())));
                    }
                    Kind::Advice => Cell::Advice { column, row },
                    Kind::Instance => Cell::Instance { column, row },
                };
                match self.layout.classes.of(cell) {
                    Class::Constant(c) => constant(c),
                    Class::Cell(cell) => Expanded::from([(vec![self.id(cell)], F::one())]),
                }
            }
            Expression::Negated(x) => add(Expanded::new(), &self.evaluate(x, row)?, -F::one()),
            Expression::Scaled(x, c) => add(Expanded::new(), &self.evaluate(x, row)?, *c),
            Expression::Sum(x, y) => {
                let x = self.evaluate(x, row)?;
                add(x, &self.evaluate(y, row)?, F::one())
            }
            Expression::Product(x, y) => {
                let x = self.evaluate(x, row)?;
                // A selector that is off.
                if x.is_empty() {
                    return Ok(x);
                }
                let y = self.evaluate(y, row)?;
                self.multiply(&x, &y)?
            }
        };
        bound(
            value.len(),
            self.limits.max_expanded_terms,
            "expanded terms",
        )?;
        Ok(value)
    }

    /// The table's distinct rows, in order. It is read on the usable rows alone.
    fn table(
        &mut self,
        lookup: usize,
        tables: &[Expression<F>],
    ) -> Result<Vec<Vec<F>>, Halo2Error> {
        let (mut table, mut seen) = (Vec::new(), HashSet::new());
        for row in 0..self.layout.usable {
            let mut entry = Vec::with_capacity(tables.len());
            for expression in tables {
                let value = as_constant(&self.evaluate(expression, row)?);
                entry.push(value.ok_or(Halo2Error::UnsupportedLookup { lookup })?);
            }
            if seen.insert(entry.clone()) {
                table.push(entry);
            }
        }
        Ok(table)
    }

    /// The input is a row of the table.
    ///
    /// The constant inputs pick the rows that can match. What is left is an equation for one row, bits
    /// for one column that holds `0..2^b`, and else a selector `s_t` per row `t`:
    /// `s_t·(input − t) = 0` and `Σ s_t = 1`.
    fn lookup(
        &mut self,
        source: Source,
        inputs: &[Expanded<F>],
        table: &[Vec<F>],
        distinct: &HashSet<&[F]>,
    ) -> Result<(), Halo2Error> {
        let constants: Vec<Option<F>> = inputs.iter().map(as_constant).collect();
        if let Some(entry) = constants.iter().copied().collect::<Option<Vec<F>>>() {
            let found = distinct.contains(entry.as_slice());
            return self.push(
                source,
                if found {
                    Expanded::new()
                } else {
                    constant(F::one())
                },
            );
        }
        let open: Vec<usize> = (0..inputs.len())
            .filter(|j| constants[*j].is_none())
            .collect();
        // Rows that agree on the constants differ on the open columns.
        let entries: Vec<&Vec<F>> = table
            .iter()
            .filter(|entry| {
                let mut pairs = entry.iter().zip(&constants);
                pairs.all(|(value, constant)| constant.is_none_or(|c| c == *value))
            })
            .collect();
        let difference = |j: usize, value: F| {
            let mut difference = inputs[j].clone();
            accumulate(&mut difference, Vec::new(), -value);
            difference
        };

        match entries[..] {
            [] => return self.push(source, constant(F::one())),
            [entry] => {
                for &j in &open {
                    self.push(source, difference(j, entry[j]))?;
                }
                return Ok(());
            }
            _ => {}
        }
        if let [j] = open[..] {
            let size = BigUInt::new_from_u64(entries.len() as u64);
            if entries.len().is_power_of_two() && entries.iter().all(|e| residue(&e[j]) < size) {
                let bits = entries.len().trailing_zeros() as usize;
                return self.range(source, &inputs[j], bits);
            }
        }
        let mut sum = constant(-F::one());
        for entry in entries {
            let differences: Vec<_> = open.iter().map(|&j| difference(j, entry[j])).collect();
            let definition = Definition::AllZero(differences.clone());
            let selector = self.introduce(Column::Selector, definition)?;
            for difference in &differences {
                let product = self.multiply(&selector, difference)?;
                self.push(source, product)?;
            }
            sum = add(sum, &selector, F::one());
        }
        self.push(source, sum)
    }

    fn range(
        &mut self,
        source: Source,
        input: &Expanded<F>,
        bits: usize,
    ) -> Result<(), Halo2Error> {
        let mut sum = add(Expanded::new(), input, -F::one());
        let mut power = F::one();
        for index in 0..bits {
            let bit = self.introduce(Column::Bit, Definition::BitOf(input.clone(), index))?;
            let square = self.multiply(&bit, &bit)?;
            self.push(source, add(square, &bit, -F::one()))?;
            sum = add(sum, &bit, power);
            power = power.double();
        }
        self.push(source, sum)
    }

    fn introduce(
        &mut self,
        kind: Column,
        definition: Definition<F>,
    ) -> Result<Expanded<F>, Halo2Error> {
        let limit = self.limits.max_wires.min(INTRODUCED as usize);
        bound(self.introduced.len() + 2, limit, "columns")?;
        let id = INTRODUCED + self.introduced.len() as u32;
        self.introduced.push((kind, definition));
        Ok(Expanded::from([(vec![id], F::one())]))
    }

    /// Number the cells that a row reads, and those that stand for copies, from 1 up.
    fn finish(self) -> Result<Halo2<F>, Halo2Error> {
        let monomials = self.polynomials.iter().flat_map(BTreeMap::keys);
        let mut cells: BTreeSet<u32> = monomials.flatten().copied().collect();
        cells.retain(|id| *id < INTRODUCED);
        cells.extend(
            self.layout
                .classes
                .members
                .values()
                .filter_map(|class| match class {
                    Class::Cell(cell) => Some(self.id(*cell)),
                    Class::Constant(_) => None,
                }),
        );
        let width = 1 + cells.len() + self.introduced.len();
        bound(width, self.limits.max_wires, "columns")?;

        let mut columns = vec![Column::One];
        columns.extend(cells.iter().map(|id| Column::Cell(self.cell(*id))));
        let first = columns.len() as u32;
        let column_of: BTreeMap<u32, u32> = cells.into_iter().zip(1..).collect();
        let renumber = |polynomial: Expanded<F>| -> Expanded<F> {
            let column = |id: u32| match id.checked_sub(INTRODUCED) {
                Some(index) => first + index,
                None => column_of[&id],
            };
            let terms = polynomial.into_iter();
            terms
                .map(|(monomial, c)| (monomial.into_iter().map(column).collect(), c))
                .collect()
        };
        let mut definitions = Vec::with_capacity(self.introduced.len());
        for (kind, definition) in self.introduced {
            columns.push(kind);
            definitions.push(match definition {
                Definition::BitOf(input, index) => Definition::BitOf(renumber(input), index),
                Definition::AllZero(inputs) => {
                    Definition::AllZero(inputs.into_iter().map(renumber).collect())
                }
            });
        }
        let polynomials: Vec<_> = self.polynomials.into_iter().map(renumber).collect();
        Ok(Halo2 {
            ccs: to_ccs(&polynomials, width).expect("the rows are built to the system's shape"),
            columns,
            definitions,
            rows: self.rows,
            classes: self.layout.classes.clone(),
        })
    }
}

fn as_constant<F: KnownOrder>(polynomial: &Expanded<F>) -> Option<F> {
    match polynomial.len() {
        0 => Some(F::zero()),
        1 => polynomial.get(&Vec::new()).copied(),
        _ => None,
    }
}
