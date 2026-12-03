//! AIR constraints, read from the JSON Plonky3 serializes its symbolic expressions to and lowered to
//! [`Ccs`] over a trace of fixed height (#1368). See `docs/guide/r1cs.md`, *Plonky3 AIRs*.
//!
//! The file holds the base-field assertions and nothing else. The trace height, the preprocessed
//! rows, the periodic columns and the public-value count are the caller's, as a [`TraceShape`].

use std::{collections::BTreeMap, fmt, time::Instant};

use crate::{
    ccs::Ccs,
    lowering::{add, constant, multiply, read_json, to_ccs, Expanded, Json},
    r1cs::ImportLimits,
    KnownOrder,
};

/// A rejected file, trace shape or resource boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AirError {
    /// The field is an extension field, or its modulus is above 64 bits.
    UnsupportedField,
    /// The text is not the JSON this reads.
    Syntax {
        /// The byte offset.
        offset: usize,
        /// What was expected there.
        expected: &'static str,
    },
    /// A node is not one this reads.
    Node {
        /// The constraint.
        constraint: usize,
        /// The node's index in it.
        node: usize,
        /// What was expected of it.
        expected: &'static str,
    },
    /// A constant at or above the field's modulus, so the AIR is over another field.
    ConstantRange {
        /// The constraint.
        constraint: usize,
        /// The node's index in it.
        node: usize,
    },
    /// A trace shape that no trace has.
    Shape(&'static str),
    /// A node reads a column or a public value the [`TraceShape`] does not have.
    MissingColumn {
        /// The constraint.
        constraint: usize,
        /// The node's index in it.
        node: usize,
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

impl fmt::Display for AirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AIR: {self:?}")
    }
}

impl std::error::Error for AirError {}

/// How the file writes a field constant. The file does not say; the producing field type decides.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConstantForm {
    /// The residue itself: `Mersenne31`, `Goldilocks`.
    Canonical,
    /// The residue times `2^32`: `MontyField31`, so `BabyBear` and `KoalaBear`.
    Montgomery32,
}

/// A trace's dimensions and the values the AIR fixes in advance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TraceShape<F> {
    /// Rows. The row after the last is the first.
    pub height: usize,
    /// Main columns.
    pub width: usize,
    /// Public values.
    pub public_values: usize,
    /// The preprocessed trace, `height` rows of equal width, or empty.
    pub preprocessed: Vec<Vec<F>>,
    /// The periodic columns. Each one's length divides `height`.
    pub periodic: Vec<Vec<F>>,
}

#[derive(Clone, Copy, Debug)]
enum Node<F> {
    Constant(F),
    Main { offset: usize, index: usize },
    Preprocessed { offset: usize, index: usize },
    Periodic(usize),
    Public(usize),
    IsFirstRow,
    IsLastRow,
    IsTransition,
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Neg(usize),
}

/// An AIR's base-field constraints. Each one holds on every row.
#[derive(Clone, Debug)]
pub struct Air<F: KnownOrder> {
    /// Nodes in an order where each operand comes before its user, the root last.
    constraints: Vec<Vec<Node<F>>>,
}

/// An AIR lowered over one trace shape.
#[derive(Clone, Debug)]
pub struct AirSystem<F: KnownOrder> {
    ccs: Ccs<F>,
    width: usize,
    public_values: usize,
    rows: Vec<(usize, usize)>,
}

impl<F: KnownOrder> AirSystem<F> {
    /// The constraint system: column 0 the constant one, then the public values, then the trace row
    /// by row.
    pub fn ccs(&self) -> &Ccs<F> {
        &self.ccs
    }

    /// The column of a public value.
    pub fn public_column(&self, index: usize) -> usize {
        1 + index
    }

    /// The column of a trace cell.
    pub fn main_column(&self, row: usize, column: usize) -> usize {
        1 + self.public_values + row * self.width + column
    }

    /// Each system row's trace row and constraint. A constraint that is identically zero on a row,
    /// such as a transition constraint on the last one, has no system row there.
    pub fn rows(&self) -> &[(usize, usize)] {
        &self.rows
    }
}

impl<F: KnownOrder> Air<F> {
    /// Read `serde_json::to_string` of a slice of Plonky3 `SymbolicExpression`s. `limits` bounds the
    /// input bytes, the constraints and the time.
    ///
    /// # Errors
    /// An [`AirError`]; nothing is skipped to get past one.
    pub fn parse(
        text: &str,
        constants: ConstantForm,
        limits: &ImportLimits,
    ) -> Result<Self, AirError> {
        let [modulus] = F::order_limbs() else {
            return Err(AirError::UnsupportedField);
        };
        if F::order_limbs() != F::characteristic_limbs() {
            return Err(AirError::UnsupportedField);
        }
        bound(text.len(), limits.max_input_bytes, "input bytes")?;
        let started = Instant::now();
        let root =
            read_json(text).map_err(|(offset, expected)| AirError::Syntax { offset, expected })?;
        let Json::Array(constraints) = root else {
            return Err(AirError::Syntax {
                offset: 0,
                expected: "an array of constraints",
            });
        };
        bound(constraints.len(), limits.max_constraints, "constraints")?;
        let scale = match constants {
            ConstantForm::Canonical => F::one(),
            ConstantForm::Montgomery32 => F::new(1 << 32).inverse(),
        };
        let mut read = Vec::with_capacity(constraints.len());
        for (constraint, nodes) in constraints.iter().enumerate() {
            check_deadline(started, limits)?;
            let nodes = match nodes {
                Json::Array(nodes) if !nodes.is_empty() => nodes,
                _ => return Err(node_error(constraint, 0, "a nonempty array of nodes")),
            };
            let parsed = nodes.iter().enumerate().map(|(i, node)| {
                read_node(node, i, *modulus, scale).map_err(|fault| match fault {
                    Fault::Expected(expected) => node_error(constraint, i, expected),
                    Fault::ConstantRange => AirError::ConstantRange {
                        constraint,
                        node: i,
                    },
                })
            });
            read.push(parsed.collect::<Result<Vec<_>, _>>()?);
        }
        Ok(Self { constraints: read })
    }

    /// The number of constraints.
    pub fn constraints(&self) -> usize {
        self.constraints.len()
    }

    /// The system over every trace of this shape, one row per constraint and trace row. The selectors
    /// are 0 and 1, as in Plonky3's `check_constraints`.
    ///
    /// `limits` bounds the columns (`max_wires`), the system rows (`max_constraints`), the products
    /// formed and the terms kept (`max_products`, `max_expanded_terms`), and the time.
    ///
    /// # Errors
    /// An [`AirError`].
    pub fn lower(
        &self,
        shape: &TraceShape<F>,
        limits: &ImportLimits,
    ) -> Result<AirSystem<F>, AirError> {
        check_shape(shape)?;
        let started = Instant::now();
        let cells = shape.height.saturating_mul(shape.width);
        let columns = cells.saturating_add(shape.public_values).saturating_add(1);
        bound(columns, limits.max_wires.min(u32::MAX as usize), "columns")?;
        let count = shape.height.saturating_mul(self.constraints.len());
        bound(count, limits.max_constraints, "system rows")?;

        let (mut products, mut kept) = (0usize, 0usize);
        let (mut rows, mut polynomials) = (Vec::new(), Vec::new());
        for row in 0..shape.height {
            for (constraint, nodes) in self.constraints.iter().enumerate() {
                let mut values: Vec<Expanded<F>> = Vec::with_capacity(nodes.len());
                let mut live = 0usize;
                for (i, node) in nodes.iter().enumerate() {
                    check_deadline(started, limits)?;
                    if let Node::Mul(x, y) = node {
                        let pairs = values[*x].len().saturating_mul(values[*y].len());
                        products = products.saturating_add(pairs);
                        bound(products, limits.max_products, "products")?;
                    }
                    let value = evaluate(node, &values, shape, row).ok_or({
                        AirError::MissingColumn {
                            constraint,
                            node: i,
                        }
                    })?;
                    live += value.len();
                    let terms = kept.saturating_add(live);
                    bound(terms, limits.max_expanded_terms, "expanded terms")?;
                    values.push(value);
                }
                let polynomial = values.pop().expect("a constraint has a root");
                if !polynomial.is_empty() {
                    kept += polynomial.len();
                    rows.push((row, constraint));
                    polynomials.push(polynomial);
                }
            }
        }
        Ok(AirSystem {
            ccs: to_ccs(&polynomials, columns).expect("the rows are built to the system's shape"),
            width: shape.width,
            public_values: shape.public_values,
            rows,
        })
    }
}

fn check_shape<F>(shape: &TraceShape<F>) -> Result<(), AirError> {
    let TraceShape {
        height,
        preprocessed,
        periodic,
        ..
    } = shape;
    if *height == 0 {
        return Err(AirError::Shape("a trace has at least one row"));
    }
    if !preprocessed.is_empty()
        && (preprocessed.len() != *height
            || preprocessed
                .iter()
                .any(|r| r.len() != preprocessed[0].len()))
    {
        return Err(AirError::Shape(
            "the preprocessed trace has `height` rows of equal width",
        ));
    }
    if periodic
        .iter()
        .any(|c| c.is_empty() || height % c.len() != 0)
    {
        return Err(AirError::Shape("a period divides the height"));
    }
    Ok(())
}

/// A node's value on a trace row, or `None` for a column the shape does not have.
fn evaluate<F: KnownOrder>(
    node: &Node<F>,
    values: &[Expanded<F>],
    shape: &TraceShape<F>,
    row: usize,
) -> Option<Expanded<F>> {
    let at = |offset: usize| (row + offset) % shape.height;
    let selector = |set: bool| constant(if set { F::one() } else { F::zero() });
    let column = |column: usize| BTreeMap::from([(vec![column as u32], F::one())]);
    let last = shape.height - 1;
    Some(match *node {
        Node::Constant(c) => constant(c),
        Node::Main { offset, index } => {
            if index >= shape.width {
                return None;
            }
            column(1 + shape.public_values + at(offset) * shape.width + index)
        }
        Node::Preprocessed { offset, index } => {
            constant(*shape.preprocessed.get(at(offset))?.get(index)?)
        }
        Node::Periodic(index) => {
            let values = shape.periodic.get(index)?;
            constant(values[row % values.len()])
        }
        Node::Public(index) => {
            if index >= shape.public_values {
                return None;
            }
            column(1 + index)
        }
        Node::IsFirstRow => selector(row == 0),
        Node::IsLastRow => selector(row == last),
        Node::IsTransition => selector(row != last),
        Node::Add(x, y) => add(values[x].clone(), &values[y], F::one()),
        Node::Sub(x, y) => add(values[x].clone(), &values[y], -F::one()),
        Node::Neg(x) => add(Expanded::new(), &values[x], -F::one()),
        Node::Mul(x, y) => multiply(&values[x], &values[y]),
    })
}

fn bound(value: usize, limit: usize, resource: &'static str) -> Result<(), AirError> {
    if value > limit {
        Err(AirError::Limit { resource, limit })
    } else {
        Ok(())
    }
}

fn check_deadline(started: Instant, limits: &ImportLimits) -> Result<(), AirError> {
    if started.elapsed() > limits.timeout {
        Err(AirError::Deadline)
    } else {
        Ok(())
    }
}

// === the nodes ===

enum Fault {
    Expected(&'static str),
    ConstantRange,
}

fn node_error(constraint: usize, node: usize, expected: &'static str) -> AirError {
    AirError::Node {
        constraint,
        node,
        expected,
    }
}

/// Node `position` of its constraint, as `air/src/symbolic/flatten.rs` writes it.
fn read_node<F: KnownOrder>(
    json: &Json<'_>,
    position: usize,
    modulus: u64,
    scale: F,
) -> Result<Node<F>, Fault> {
    let (kind, body) = json.variant().ok_or(Fault::Expected("a node"))?;
    let operand = |name| match body.number(name) {
        Some(i) if i < position as u64 => Ok(i as usize),
        _ => Err(Fault::Expected("an earlier node as operand")),
    };
    Ok(match kind {
        "Add" => Node::Add(operand("x")?, operand("y")?),
        "Sub" => Node::Sub(operand("x")?, operand("y")?),
        "Mul" => Node::Mul(operand("x")?, operand("y")?),
        "Neg" => Node::Neg(operand("x")?),
        "Leaf" => return read_leaf(body, modulus, scale),
        _ => return Err(Fault::Expected("Leaf, Add, Sub, Mul or Neg")),
    })
}

fn read_leaf<F: KnownOrder>(json: &Json<'_>, modulus: u64, scale: F) -> Result<Node<F>, Fault> {
    match json {
        Json::String("IsFirstRow") => return Ok(Node::IsFirstRow),
        Json::String("IsLastRow") => return Ok(Node::IsLastRow),
        Json::String("IsTransition") => return Ok(Node::IsTransition),
        _ => {}
    }
    match json.variant() {
        Some(("Constant", c @ Json::Number(_))) => match c.as_number::<u64>() {
            Some(c) if c < modulus => Ok(Node::Constant(F::new(c) * scale)),
            _ => Err(Fault::ConstantRange),
        },
        Some(("Variable", variable)) => {
            let index = variable.number("index").map(|i| i as usize);
            let index = index.ok_or(Fault::Expected("a variable's index"))?;
            let entry = variable.field("entry");
            if let Some(Json::String(entry)) = entry {
                match *entry {
                    "Public" => return Ok(Node::Public(index)),
                    "Periodic" => return Ok(Node::Periodic(index)),
                    _ => {}
                }
            }
            let (kind, body) = entry
                .and_then(Json::variant)
                .ok_or(Fault::Expected("a variable's entry"))?;
            let offset = match body.number("offset") {
                Some(offset @ 0..=1) => offset as usize,
                _ => return Err(Fault::Expected("a row offset of 0 or 1")),
            };
            match kind {
                "Main" => Ok(Node::Main { offset, index }),
                "Preprocessed" => Ok(Node::Preprocessed { offset, index }),
                _ => Err(Fault::Expected("Main, Preprocessed, Periodic or Public")),
            }
        }
        _ => Err(Fault::Expected("a base-field leaf")),
    }
}
