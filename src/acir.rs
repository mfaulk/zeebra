//! Noir circuits, read from the text `nargo compile --print-acir` prints and lowered to
//! [`Ccs`] (#1368). See `docs/guide/r1cs.md`, *Noir circuits*.
//!
//! The reader takes the `main` circuit of one program. It lowers `ASSERT`, and `RANGE`, `AND` and
//! `XOR` by bit decomposition. A `BRILLIG CALL` is an unconstrained hint: it adds no row, and its
//! outputs are witnesses like any other. Every other opcode is refused, because dropping one would
//! leave a system with more solutions than the circuit has.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    time::Instant,
};

use crate::{
    ccs::{Ccs, CcsError, SparseMatrix, Term},
    integers::{big_uint::BigUInt, bit, highest_set_bit},
    r1cs::ImportLimits,
    KnownOrder,
};

/// A rejected program, assignment or resource boundary. Lines count from one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AcirError {
    /// The field is an extension field; ACIR is over a prime field.
    NonPrimeField,
    /// A line is not the ACIR text this reads, or a header line is missing or out of order.
    Syntax {
        /// The line, or the line past the last.
        line: usize,
        /// What was expected there.
        expected: &'static str,
    },
    /// The text holds a second program.
    SecondProgram {
        /// Its first line.
        line: usize,
    },
    /// An opcode with no lowering here.
    UnsupportedOpcode {
        /// The line.
        line: usize,
        /// The opcode's name.
        opcode: String,
    },
    /// An integer at or above the field's modulus, so the circuit is over another field.
    IntegerRange {
        /// The line.
        line: usize,
    },
    /// An `AND` or `XOR` as wide as the field, or a constant operand wider than its width.
    BitWidth {
        /// The line.
        line: usize,
    },
    /// No value was given for this witness.
    MissingWitness(u32),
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

impl fmt::Display for AcirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ACIR: {self:?}")
    }
}

impl std::error::Error for AcirError {}

/// What a column of the lowered system holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Column {
    /// Column 0, the constant one.
    One,
    /// The circuit's witness `w<index>`.
    Witness(u32),
    /// A bit the lowering of `RANGE`, `AND` or `XOR` introduced.
    Bit,
}

/// A bit of an operand: a constant, or a column constrained to 0 and 1.
#[derive(Clone, Copy, Debug)]
enum Bit {
    Constant(bool),
    Column(u32),
}

/// How an introduced bit's value follows from earlier columns.
#[derive(Clone, Copy, Debug)]
enum Definition {
    BitOf { column: u32, bit: usize },
    And(Bit, Bit),
    Xor(Bit, Bit),
}

/// `Σ c·x·y + Σ c·x = 0`.
#[derive(Clone, Debug)]
struct Row<F> {
    line: usize,
    products: Vec<(F, u32, u32)>,
    linear: Vec<(F, u32)>,
}

/// A lowered circuit, with the circuit's own witnesses and lines.
#[derive(Clone, Debug)]
pub struct Acir<F: KnownOrder> {
    ccs: Ccs<F>,
    columns: Vec<Column>,
    /// One per [`Column::Bit`], in column order.
    definitions: Vec<Definition>,
    row_lines: Vec<usize>,
    private_parameters: Vec<u32>,
    public_parameters: Vec<u32>,
    return_values: Vec<u32>,
    hint_outputs: Vec<u32>,
}

impl<F: KnownOrder> Acir<F> {
    /// Read and lower the `main` circuit. The text does not name its field, so the caller does, by
    /// `F`. Noir's default is the BN254 scalar field.
    ///
    /// `limits` bounds the input bytes, the columns (`max_wires`), the rows (`max_constraints`) and
    /// the time.
    ///
    /// # Errors
    /// An [`AcirError`]; nothing is skipped to get past one.
    pub fn parse(text: &str, limits: &ImportLimits) -> Result<Self, AcirError> {
        if F::order_limbs() != F::characteristic_limbs() {
            return Err(AcirError::NonPrimeField);
        }
        bound(text.len(), limits.max_input_bytes, "input bytes")?;
        let started = Instant::now();
        let source = Source::<F>::read(text, limits, started)?;
        Lowering::run(source, limits, started)
    }

    /// The constraint system: column 0 the constant one, then the circuit's witnesses in increasing
    /// order, then the introduced bits.
    pub fn ccs(&self) -> &Ccs<F> {
        &self.ccs
    }

    /// What each column holds.
    pub fn columns(&self) -> &[Column] {
        &self.columns
    }

    /// The column of witness `w<witness>`, if the circuit mentions it.
    pub fn column_of(&self, witness: u32) -> Option<usize> {
        self.columns
            .iter()
            .position(|c| *c == Column::Witness(witness))
    }

    /// The line of the text that each row of the system comes from.
    pub fn row_lines(&self) -> &[usize] {
        &self.row_lines
    }

    /// The private parameters' witnesses.
    pub fn private_parameters(&self) -> &[u32] {
        &self.private_parameters
    }

    /// The public parameters' witnesses.
    pub fn public_parameters(&self) -> &[u32] {
        &self.public_parameters
    }

    /// The return values' witnesses, which are public.
    pub fn return_values(&self) -> &[u32] {
        &self.return_values
    }

    /// The witnesses that unconstrained functions produce. Only the rows constrain them.
    pub fn hint_outputs(&self) -> &[u32] {
        &self.hint_outputs
    }

    /// The assignment for [`Ccs::evaluate_assignment`] that these witness values determine, the
    /// introduced bits filled in. A value outside its `RANGE` leaves a nonzero residual.
    ///
    /// # Errors
    /// [`AcirError::MissingWitness`] where `value` returns `None`.
    pub fn assignment(&self, value: impl Fn(u32) -> Option<F>) -> Result<Vec<F>, AcirError> {
        let mut z: Vec<F> = Vec::with_capacity(self.columns.len());
        let mut definitions = self.definitions.iter();
        for column in &self.columns {
            z.push(match column {
                Column::One => F::one(),
                Column::Witness(w) => value(*w).ok_or(AcirError::MissingWitness(*w))?,
                Column::Bit => {
                    let definition = definitions.next().expect("one definition per bit");
                    let bit = |b: &Bit| match b {
                        Bit::Constant(b) => *b,
                        Bit::Column(c) => z[*c as usize].is_one(),
                    };
                    let set = match definition {
                        Definition::BitOf { column, bit: index } => {
                            bit_of(&residue(&z[*column as usize]), *index)
                        }
                        Definition::And(a, b) => bit(a) && bit(b),
                        Definition::Xor(a, b) => bit(a) != bit(b),
                    };
                    if set {
                        F::one()
                    } else {
                        F::zero()
                    }
                }
            });
        }
        Ok(z)
    }
}

/// The canonical residue, which a prime field displays in decimal.
fn residue<F: KnownOrder>(value: &F) -> BigUInt {
    BigUInt::from_dec_str(&value.to_string()).expect("a prime field displays a decimal residue")
}

fn bit_of(value: &BigUInt, index: usize) -> bool {
    index / 64 < value.as_le_words().len() && bit(value.as_le_words(), index)
}

fn bound(value: usize, limit: usize, resource: &'static str) -> Result<(), AcirError> {
    if value > limit {
        Err(AcirError::Limit { resource, limit })
    } else {
        Ok(())
    }
}

fn check_deadline(started: Instant, limits: &ImportLimits) -> Result<(), AcirError> {
    if started.elapsed() > limits.timeout {
        Err(AcirError::Deadline)
    } else {
        Ok(())
    }
}

// === the text ===

/// `w<index>` or an integer.
#[derive(Clone, Copy, Debug)]
enum Operand<F> {
    Witness(u32),
    Constant(F),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Gate {
    And,
    Xor,
}

#[derive(Clone, Debug)]
enum Opcode<F> {
    /// `(coefficient, witnesses)`, at most two witnesses, summing to zero.
    Assert(Vec<(F, Vec<u32>)>),
    Range(Operand<F>, usize),
    Gate {
        gate: Gate,
        operands: [Operand<F>; 2],
        output: u32,
        bits: usize,
    },
}

#[derive(Debug)]
struct Source<F> {
    private: Vec<u32>,
    public: Vec<u32>,
    returns: Vec<u32>,
    hints: Vec<u32>,
    witnesses: BTreeSet<u32>,
    opcodes: Vec<(usize, Opcode<F>)>,
}

/// The tokens of one line: words (`[A-Za-z0-9_]+`) and single characters.
struct Line<'a> {
    number: usize,
    tokens: Vec<&'a str>,
    next: usize,
}

impl<'a> Line<'a> {
    fn new(number: usize, text: &'a str) -> Self {
        let mut tokens = Vec::new();
        let mut rest = text.trim_start();
        while let Some(first) = rest.chars().next() {
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let end = if word(first) {
                rest.find(|c| !word(c)).unwrap_or(rest.len())
            } else {
                first.len_utf8()
            };
            tokens.push(&rest[..end]);
            rest = rest[end..].trim_start();
        }
        Self {
            number,
            tokens,
            next: 0,
        }
    }

    fn fail<T>(&self, expected: &'static str) -> Result<T, AcirError> {
        Err(AcirError::Syntax {
            line: self.number,
            expected,
        })
    }

    fn peek(&self) -> Option<&'a str> {
        self.tokens.get(self.next).copied()
    }

    fn eat(&mut self, token: &str) -> bool {
        let found = self.peek() == Some(token);
        self.next += usize::from(found);
        found
    }

    fn expect(&mut self, tokens: &[&'static str]) -> Result<(), AcirError> {
        for token in tokens {
            if !self.eat(token) {
                return self.fail(token);
            }
        }
        Ok(())
    }

    fn end(&self) -> Result<(), AcirError> {
        match self.peek() {
            None => Ok(()),
            Some(_) => self.fail("the end of the line"),
        }
    }

    /// `w` and digits.
    fn witness(&mut self) -> Option<u32> {
        let digits = self.peek()?.strip_prefix('w')?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let index = digits.parse().ok()?;
        self.next += 1;
        Some(index)
    }

    /// Digits, as a residue below the modulus.
    fn integer<F: KnownOrder>(&mut self) -> Result<Option<F>, AcirError> {
        let Some(digits) = self
            .peek()
            .filter(|t| t.bytes().all(|b| b.is_ascii_digit()))
        else {
            return Ok(None);
        };
        self.next += 1;
        let digits = match digits.trim_start_matches('0') {
            "" => "0",
            trimmed => trimmed,
        };
        match F::from_str(digits) {
            // A value the field reduced does not come back as written.
            Ok(value) if value.to_string() == digits => Ok(Some(value)),
            _ => Err(AcirError::IntegerRange { line: self.number }),
        }
    }

    fn operand<F: KnownOrder>(&mut self) -> Result<Operand<F>, AcirError> {
        if let Some(witness) = self.witness() {
            return Ok(Operand::Witness(witness));
        }
        let negative = self.eat("-");
        match self.integer::<F>()? {
            Some(value) => Ok(Operand::Constant(if negative { -value } else { value })),
            None => self.fail("a witness or an integer"),
        }
    }

    fn bits(&mut self) -> Result<usize, AcirError> {
        self.expect(&["bits", ":"])?;
        match self.peek().and_then(|t| t.parse::<u32>().ok()) {
            Some(bits) => {
                self.next += 1;
                Ok(bits as usize)
            }
            None => self.fail("a bit count"),
        }
    }

    /// `[w0, w1, ...]`.
    fn witnesses(&mut self) -> Result<Vec<u32>, AcirError> {
        self.expect(&["["])?;
        let mut found = Vec::new();
        while !self.eat("]") {
            match self.witness() {
                Some(witness) => found.push(witness),
                None => return self.fail("a witness"),
            }
            if !self.eat(",") && self.peek() != Some("]") {
                return self.fail("a comma or a closing bracket");
            }
        }
        Ok(found)
    }

    /// A sum of terms `c`, `c*w`, `c*w*w`, `w` and `w*w`, each scaled by `sign`.
    fn sum<F: KnownOrder>(
        &mut self,
        sign: F,
        terms: &mut Vec<(F, Vec<u32>)>,
    ) -> Result<(), AcirError> {
        let mut coefficient = sign;
        if self.eat("-") {
            coefficient = -sign;
        }
        loop {
            // A negative coefficient is printed after the operator too: `w0 + -3*w1`.
            while self.eat("-") {
                coefficient = -coefficient;
            }
            let integer = self.integer::<F>()?;
            let mut factors = Vec::new();
            if integer.is_none() || self.eat("*") {
                loop {
                    match self.witness() {
                        Some(witness) => factors.push(witness),
                        None => return self.fail("a witness or an integer"),
                    }
                    if factors.len() == 2 || !self.eat("*") {
                        break;
                    }
                }
            }
            if let Some(integer) = integer {
                coefficient *= integer;
            }
            terms.push((coefficient, factors));
            if self.eat("+") {
                coefficient = sign;
            } else if self.eat("-") {
                coefficient = -sign;
            } else {
                return Ok(());
            }
        }
    }
}

impl<F: KnownOrder> Source<F> {
    fn read(text: &str, limits: &ImportLimits, started: Instant) -> Result<Self, AcirError> {
        // Comments carry assertion messages.
        let mut lines = text
            .lines()
            .enumerate()
            .map(|(i, l)| Line::new(i + 1, l.split("//").next().unwrap_or("")))
            .filter(|l| !l.tokens.is_empty())
            .peekable();
        let last = text.lines().count() + 1;

        if lines.peek().is_some_and(|l| l.tokens[0] == "Compiled") {
            lines.next();
        }
        if lines.peek().is_some_and(|l| l.tokens == ["func", "0"]) {
            lines.next();
        }
        let mut header = |words: [&'static str; 2]| {
            let Some(mut line) = lines.next() else {
                return Err(AcirError::Syntax {
                    line: last,
                    expected: words[0],
                });
            };
            line.expect(&[words[0], words[1], ":"])?;
            let witnesses = line.witnesses()?;
            line.end()?;
            Ok(witnesses)
        };
        let private = header(["private", "parameters"])?;
        let public = header(["public", "parameters"])?;
        let returns = header(["return", "values"])?;
        let mut source = Self {
            witnesses: [&private, &public, &returns]
                .into_iter()
                .flatten()
                .copied()
                .collect(),
            private,
            public,
            returns,
            hints: Vec::new(),
            opcodes: Vec::new(),
        };

        for mut line in lines.by_ref() {
            check_deadline(started, limits)?;
            // What follows `main` is other circuits, which only a `CALL` reaches, and the bodies of
            // unconstrained functions.
            if line.tokens[0] == "func" || line.tokens.starts_with(&["unconstrained", "func"]) {
                break;
            }
            if line.tokens[0] == "Compiled" {
                return Err(AcirError::SecondProgram { line: line.number });
            }
            source.opcode(&mut line)?;
            bound(source.opcodes.len(), limits.max_constraints, "constraints")?;
        }
        if let Some(second) = lines.find(|l| l.tokens[0] == "Compiled") {
            return Err(AcirError::SecondProgram {
                line: second.number,
            });
        }
        Ok(source)
    }

    fn opcode(&mut self, line: &mut Line<'_>) -> Result<(), AcirError> {
        let name = line.tokens[0];
        line.next = 1;
        let opcode = match name {
            "ASSERT" => {
                let mut terms = Vec::new();
                line.sum(F::one(), &mut terms)?;
                line.expect(&["="])?;
                line.sum(-F::one(), &mut terms)?;
                Opcode::Assert(terms)
            }
            "BLACKBOX" => {
                line.expect(&[":", ":"])?;
                let function = line.peek().unwrap_or("");
                line.next += 1;
                let gate = match function {
                    "RANGE" => None,
                    "AND" => Some(Gate::And),
                    "XOR" => Some(Gate::Xor),
                    _ => {
                        return Err(AcirError::UnsupportedOpcode {
                            line: line.number,
                            opcode: format!("BLACKBOX::{function}"),
                        })
                    }
                };
                if let Some(gate) = gate {
                    line.expect(&["lhs", ":"])?;
                    let left = line.operand()?;
                    line.expect(&[",", "rhs", ":"])?;
                    let right = line.operand()?;
                    line.expect(&[",", "output", ":"])?;
                    let Some(output) = line.witness() else {
                        return line.fail("a witness");
                    };
                    line.expect(&[","])?;
                    Opcode::Gate {
                        gate,
                        operands: [left, right],
                        output,
                        bits: line.bits()?,
                    }
                } else {
                    line.expect(&["input", ":"])?;
                    let input = line.operand()?;
                    line.expect(&[","])?;
                    Opcode::Range(input, line.bits()?)
                }
            }
            "BRILLIG" => {
                line.expect(&["CALL", "func", ":"])?;
                let Some(outputs) = line.tokens.iter().rposition(|t| *t == "outputs") else {
                    return line.fail("outputs");
                };
                line.next = outputs + 1;
                line.expect(&[":", "["])?;
                // Witnesses and lists of them, to the closing bracket.
                let mut depth = 1;
                while depth > 0 {
                    if let Some(witness) = line.witness() {
                        self.hints.push(witness);
                        self.witnesses.insert(witness);
                    } else if line.eat("[") {
                        depth += 1;
                    } else if line.eat("]") {
                        depth -= 1;
                    } else if !line.eat(",") {
                        return line.fail("a witness");
                    }
                }
                return line.end();
            }
            "INIT" | "READ" | "WRITE" | "CALL" => {
                return Err(AcirError::UnsupportedOpcode {
                    line: line.number,
                    opcode: name.to_owned(),
                })
            }
            _ => return line.fail("an opcode"),
        };
        line.end()?;
        match &opcode {
            Opcode::Assert(terms) => {
                self.witnesses.extend(terms.iter().flat_map(|(_, w)| w));
            }
            Opcode::Range(input, _) => self.mention(input),
            Opcode::Gate {
                operands, output, ..
            } => {
                operands.iter().for_each(|o| self.mention(o));
                self.witnesses.insert(*output);
            }
        }
        self.opcodes.push((line.number, opcode));
        Ok(())
    }

    fn mention(&mut self, operand: &Operand<F>) {
        if let Operand::Witness(witness) = operand {
            self.witnesses.insert(*witness);
        }
    }
}

// === the lowering ===

/// One row's entries in one matrix, unmerged.
type Entries<'a, F> = &'a dyn Fn(&Row<F>) -> Vec<(F, u32)>;

struct Lowering<'a, F: KnownOrder> {
    limits: &'a ImportLimits,
    columns: Vec<Column>,
    definitions: Vec<Definition>,
    rows: Vec<Row<F>>,
    /// The bits of a column already decomposed at a width.
    decomposed: BTreeMap<(u32, usize), Vec<Bit>>,
}

impl<F: KnownOrder> Lowering<'_, F> {
    fn run(
        source: Source<F>,
        limits: &ImportLimits,
        started: Instant,
    ) -> Result<Acir<F>, AcirError> {
        bound(source.witnesses.len() + 1, limits.max_wires, "wires")?;
        let column_of: BTreeMap<u32, u32> = source.witnesses.iter().copied().zip(1..).collect();
        let mut columns = vec![Column::One];
        columns.extend(source.witnesses.iter().map(|w| Column::Witness(*w)));
        let mut lowering = Lowering {
            limits,
            columns,
            definitions: Vec::new(),
            rows: Vec::new(),
            decomposed: BTreeMap::new(),
        };
        // Every width below this one has 2^bits <= p; from it up, every residue fits.
        let field_bits = highest_set_bit(F::order_limbs()).map_or(0, |b| b + 1);

        for (line, opcode) in source.opcodes {
            check_deadline(started, limits)?;
            match opcode {
                Opcode::Assert(terms) => {
                    let mut row = Row {
                        line,
                        products: Vec::new(),
                        linear: Vec::new(),
                    };
                    for (coefficient, witnesses) in terms {
                        match witnesses[..] {
                            [] => row.linear.push((coefficient, 0)),
                            [w] => row.linear.push((coefficient, column_of[&w])),
                            [v, w, ..] => {
                                row.products
                                    .push((coefficient, column_of[&v], column_of[&w]));
                            }
                        }
                    }
                    lowering.push(row)?;
                }
                // Every residue is in range.
                Opcode::Range(_, bits) if bits >= field_bits => {}
                Opcode::Range(input, bits) => {
                    lowering.decompose(line, &input, bits, &column_of)?;
                }
                Opcode::Gate { bits, .. } if bits >= field_bits => {
                    return Err(AcirError::BitWidth { line });
                }
                Opcode::Gate {
                    gate,
                    operands,
                    output,
                    bits,
                } => {
                    let left = lowering.decompose(line, &operands[0], bits, &column_of)?;
                    let right = lowering.decompose(line, &operands[1], bits, &column_of)?;
                    let mut result = Vec::with_capacity(bits);
                    for (a, b) in left.into_iter().zip(right) {
                        result.push(lowering.gate(line, gate, a, b)?);
                    }
                    lowering.recompose(line, &result, column_of[&output])?;
                    lowering
                        .decomposed
                        .entry((column_of[&output], bits))
                        .or_insert(result);
                }
            }
        }
        Ok(Acir {
            ccs: lowering.system(),
            columns: lowering.columns,
            definitions: lowering.definitions,
            row_lines: lowering.rows.iter().map(|r| r.line).collect(),
            private_parameters: source.private,
            public_parameters: source.public,
            return_values: source.returns,
            hint_outputs: source.hints,
        })
    }

    fn push(&mut self, row: Row<F>) -> Result<(), AcirError> {
        bound(
            self.rows.len() + 1,
            self.limits.max_constraints,
            "constraints",
        )?;
        self.rows.push(row);
        Ok(())
    }

    fn new_bit(&mut self, definition: Definition) -> Result<u32, AcirError> {
        bound(self.columns.len() + 1, self.limits.max_wires, "wires")?;
        self.columns.push(Column::Bit);
        self.definitions.push(definition);
        Ok(self.columns.len() as u32 - 1)
    }

    /// The `bits` low bits of `operand`, with the rows that make it equal their sum.
    fn decompose(
        &mut self,
        line: usize,
        operand: &Operand<F>,
        bits: usize,
        column_of: &BTreeMap<u32, u32>,
    ) -> Result<Vec<Bit>, AcirError> {
        let column = match operand {
            Operand::Constant(value) => {
                let value = residue(value);
                if highest_set_bit(value.as_le_words()).is_some_and(|b| b >= bits) {
                    return Err(AcirError::BitWidth { line });
                }
                return Ok((0..bits)
                    .map(|i| Bit::Constant(bit_of(&value, i)))
                    .collect());
            }
            Operand::Witness(witness) => column_of[witness],
        };
        if let Some(known) = self.decomposed.get(&(column, bits)) {
            return Ok(known.clone());
        }
        let mut result = Vec::with_capacity(bits);
        for index in 0..bits {
            // A one-bit value is its own bit.
            let bit = if bits == 1 {
                column
            } else {
                self.new_bit(Definition::BitOf { column, bit: index })?
            };
            self.push(Row {
                line,
                products: vec![(F::one(), bit, bit)],
                linear: vec![(-F::one(), bit)],
            })?;
            result.push(Bit::Column(bit));
        }
        if bits != 1 {
            self.recompose(line, &result, column)?;
        }
        self.decomposed.insert((column, bits), result.clone());
        Ok(result)
    }

    /// `Σ 2^i·bit_i = column`.
    fn recompose(&mut self, line: usize, bits: &[Bit], column: u32) -> Result<(), AcirError> {
        let mut linear = vec![(-F::one(), column)];
        let mut power = F::one();
        for bit in bits {
            match bit {
                Bit::Constant(false) => {}
                Bit::Constant(true) => linear.push((power, 0)),
                Bit::Column(c) => linear.push((power, *c)),
            }
            power += power;
        }
        self.push(Row {
            line,
            products: Vec::new(),
            linear,
        })
    }

    fn gate(&mut self, line: usize, gate: Gate, a: Bit, b: Bit) -> Result<Bit, AcirError> {
        match (gate, a, b) {
            (Gate::And, Bit::Constant(false), _) | (Gate::And, _, Bit::Constant(false)) => {
                return Ok(Bit::Constant(false))
            }
            (Gate::And, Bit::Constant(true), other) | (Gate::And, other, Bit::Constant(true)) => {
                return Ok(other)
            }
            (Gate::Xor, Bit::Constant(x), Bit::Constant(y)) => return Ok(Bit::Constant(x != y)),
            (Gate::Xor, Bit::Constant(false), other) | (Gate::Xor, other, Bit::Constant(false)) => {
                return Ok(other)
            }
            _ => {}
        }
        let one = F::one();
        let output = self.new_bit(match gate {
            Gate::And => Definition::And(a, b),
            Gate::Xor => Definition::Xor(a, b),
        })?;
        let (mut products, mut linear) = (Vec::new(), vec![(-one, output)]);
        match (gate, a, b) {
            // 1 - c
            (_, Bit::Constant(_), Bit::Column(c)) | (_, Bit::Column(c), Bit::Constant(_)) => {
                linear.extend([(one, 0), (-one, c)]);
            }
            (Gate::And, Bit::Column(a), Bit::Column(b)) => products.push((one, a, b)),
            // a + b - 2ab
            (Gate::Xor, Bit::Column(a), Bit::Column(b)) => {
                linear.extend([(one, a), (one, b)]);
                products.push((-(one + one), a, b));
            }
            (_, Bit::Constant(_), Bit::Constant(_)) => unreachable!("two constants fold above"),
        }
        self.push(Row {
            line,
            products,
            linear,
        })?;
        Ok(Bit::Column(output))
    }

    /// Matrix 0 holds the linear parts; matrices `2k + 1` and `2k + 2` the two factors of each
    /// row's `k`-th product.
    fn system(&self) -> Ccs<F> {
        let width = self.columns.len();
        let matrix = |entries: Entries<'_, F>| {
            let rows = self.rows.iter().map(|row| {
                let mut sums = BTreeMap::new();
                for (value, column) in entries(row) {
                    *sums.entry(column).or_insert(F::zero()) += value;
                }
                sums.into_iter().filter(|(_, v)| !v.is_zero()).collect()
            });
            SparseMatrix::new(width, rows.collect())
        };
        let most = self.rows.iter().map(|r| r.products.len()).max();
        let build = || -> Result<Ccs<F>, CcsError> {
            let mut matrices = vec![matrix(&|row| row.linear.clone())?];
            let mut terms = vec![Term {
                coefficient: F::one(),
                matrices: vec![0],
            }];
            for k in 0..most.unwrap_or(0) {
                let product = |row: &Row<F>| row.products.get(k).copied();
                matrices.push(matrix(&|row| {
                    product(row).map(|(c, a, _)| (c, a)).into_iter().collect()
                })?);
                matrices.push(matrix(&|row| {
                    product(row)
                        .map(|(_, _, b)| (F::one(), b))
                        .into_iter()
                        .collect()
                })?);
                terms.push(Term {
                    coefficient: F::one(),
                    matrices: vec![2 * k + 1, 2 * k + 2],
                });
            }
            Ccs::new(self.rows.len(), width, matrices, terms)
        };
        build().expect("the lowering builds ordered rows of one shape")
    }
}
