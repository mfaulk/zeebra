//! #2742: one constraint-system question at a time, for Zeebra and as SMT-LIB `QF_FF` for cvc5.
//!
//! ```text
//! constraint_rows list                 one JSON line a question, with its constructed truth
//! constraint_rows selftest             the truths, against the constructions and enumeration
//! constraint_rows smt <id>             the question as SMT-LIB
//! constraint_rows solve <id>           Zeebra's answer, as one JSON line
//! constraint_rows check <id>           a witness on stdin, one decimal value a variable
//! ```
//!
//! An `<id>` is `fixture/question`. Copy this file into `examples/` to build it.

use std::{collections::BTreeMap, io::Read, time::Instant};

use rand::{rngs::StdRng, Rng, SeedableRng};
use zeebra::{
    acir::Acir,
    air::{Air, ConstantForm, TraceShape},
    ccs::{Ccs, SparseMatrix, Term},
    fields::{BabyBear, Bn254Fr, Mersenne31, PallasFq, Zp7},
    grobner::{solve_one_with_outcome, F4Options, SolveError, SolveOptions, SolveOutcome},
    halo2::{Cell, Halo2},
    r1cs::{Expansion, ImportLimits, R1cs},
    uniqueness::{unique_at, unique_everywhere, Uniqueness},
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial,
};

const QUESTIONS: [&str; 5] = ["witness", "invert", "invert-none", "at", "everywhere"];

/// A constraint system, its interface and what is known about it by construction. Variable `i` is
/// wire `i + 1`.
struct Fixture<F: KnownOrder> {
    ccs: Ccs<F>,
    inputs: Vec<usize>,
    output: usize,
    /// One solution.
    witness: Vec<F>,
    /// Another solution with the same inputs and another output, if the circuit has the bug.
    second: Option<Vec<F>>,
    /// Ask for inputs that give the witness's output.
    invert: bool,
    /// An output value no input gives.
    unreachable: Option<F>,
}

impl<F: KnownOrder> Fixture<F> {
    fn new(ccs: Ccs<F>, inputs: &[usize], output: usize, witness: Vec<F>) -> Self {
        Self {
            ccs,
            inputs: inputs.to_vec(),
            output,
            witness,
            second: None,
            invert: true,
            unreachable: None,
        }
    }

    /// Whether the question has an answer over the field (`sat`), or `None` if it is not asked.
    fn truth(&self, question: &str) -> Option<bool> {
        match question {
            "witness" => Some(true),
            "invert" => self.invert.then_some(true),
            "invert-none" => self.unreachable.map(|_| false),
            _ => Some(self.second.is_some()),
        }
    }

    /// The variables a one-copy question holds fixed.
    fn pins(&self, question: &str) -> Vec<(usize, F)> {
        match question {
            "invert" => vec![(self.output, self.witness[self.output])],
            "invert-none" => vec![(self.output, self.unreachable.expect("asked"))],
            _ => self.inputs.iter().map(|&i| (i, self.witness[i])).collect(),
        }
    }

    fn holds(&self, point: &[F]) -> bool {
        let z: Vec<F> = std::iter::once(F::one())
            .chain(point.iter().copied())
            .collect();
        self.ccs
            .evaluate_assignment(&z)
            .unwrap()
            .iter()
            .all(|r| r.is_zero())
    }

    /// Whether these values answer the question with `sat`, on the original constraint rows.
    fn accepts(&self, question: &str, values: &[F]) -> bool {
        let n = self.witness.len();
        if question == "everywhere" {
            let (a, b) = values.split_at(n);
            return b.len() == n
                && self.holds(a)
                && self.holds(b)
                && self.inputs.iter().all(|&i| a[i] == b[i])
                && a[self.output] != b[self.output];
        }
        values.len() == n
            && self.holds(values)
            && self.pins(question).iter().all(|&(i, v)| values[i] == v)
            && (question != "at" || values[self.output] != self.witness[self.output])
    }
}

// === the fixtures ===

fn limits() -> ImportLimits {
    ImportLimits {
        max_wires: 1_000,
        ..ImportLimits::default()
    }
}

/// A sparse linear combination over the wires, wire 0 being one.
type Row<F> = Vec<(u32, F)>;

/// `(A·z)(B·z) = C·z`, a row a triple.
fn r1cs<F: KnownOrder>(variables: usize, rows: Vec<[Row<F>; 3]>) -> Ccs<F> {
    let matrix = |k: usize| {
        let rows = rows.iter().map(|row| {
            let mut sum = BTreeMap::<u32, F>::new();
            for &(wire, c) in &row[k] {
                *sum.entry(wire).or_insert(F::zero()) += c;
            }
            sum.into_iter().filter(|(_, c)| !c.is_zero()).collect()
        });
        SparseMatrix::new(variables + 1, rows.collect()).unwrap()
    };
    let term = |coefficient, matrices: &[usize]| Term {
        coefficient,
        matrices: matrices.to_vec(),
    };
    let terms = vec![term(F::one(), &[0, 1]), term(-F::one(), &[2])];
    Ccs::new(
        rows.len(),
        variables + 1,
        vec![matrix(0), matrix(1), matrix(2)],
        terms,
    )
    .unwrap()
}

/// `x = Σ 2^i b_i` with every `b_i` a bit. Without `b_1`'s own constraint, `b_0` can flip.
/// Variables `x, b_0, …`; the output is `b_0`.
fn bits<F: KnownOrder>(n: usize, x: u64, bug: bool) -> Fixture<F> {
    let one = F::one();
    let wire = |i: usize| (i + 2) as u32;
    let mut rows: Vec<[Row<F>; 3]> = (0..n)
        .filter(|i| !(bug && *i == 1))
        .map(|i| {
            [
                vec![(wire(i), one)],
                vec![(wire(i), one), (0, -one)],
                vec![],
            ]
        })
        .collect();
    let sum = (0..n).map(|i| (wire(i), F::new(1 << i))).collect();
    rows.push([sum, vec![(0, one)], vec![(1, one)]]);
    let digits = |x: u64| -> Vec<F> { (0..n).map(|i| F::new(x >> i & 1)).collect() };
    let witness = [vec![F::new(x)], digits(x)].concat();
    let mut fixture = Fixture::new(r1cs(n + 1, rows), &[0], 1, witness.clone());
    if bug {
        let mut second = witness;
        let flipped = one - second[1];
        let change = (second[1] - flipped) * F::new(2).inverse();
        second[1] = flipped;
        second[2] += change;
        fixture.second = Some(second);
    }
    fixture
}

/// 31 bits over BabyBear, where `x` and `x + p` are both 31-bit integers: every constraint is
/// there, and the small `x` still have two decompositions.
fn aliased_bits() -> Fixture<BabyBear> {
    const P: u64 = 2_013_265_921;
    let mut fixture = bits::<BabyBear>(31, 5, false);
    let second = bits::<BabyBear>(31, 5 + P, false).witness;
    fixture.second = Some(second);
    fixture
}

/// `w_i = (w_{i-1} + c_i)²` from `x`, seeded constants. The bug writes the middle row as
/// `(w − u)(w + u) = 0`, which also admits the other sign.
fn chain<F: KnownOrder>(k: usize, non_residue: F, bug: bool) -> Fixture<F> {
    let one = F::one();
    let middle = k / 2;
    let run = |constants: &[F], sign: F| {
        let mut values = vec![F::new(3)];
        for (i, &c) in constants.iter().enumerate() {
            let u = values[i] + c;
            values.push(if bug && i == middle { sign * u } else { u * u });
        }
        values
    };
    // The first seed at which the two signs give two outputs. Over GF(7) they can meet again.
    let constants = (2742 + k as u64..)
        .map(|seed| {
            let mut rng = StdRng::seed_from_u64(seed);
            (0..k)
                .map(|_| F::new(rng.gen_range(1..1 << 30)))
                .collect::<Vec<F>>()
        })
        .find(|c| !bug || run(c, one)[k] != run(c, -one)[k])
        .expect("an endless range");
    let mut rows = vec![];
    for (i, &c) in constants.iter().enumerate() {
        let (previous, next) = (i as u32 + 1, i as u32 + 2);
        let u = vec![(previous, one), (0, c)];
        rows.push(if bug && i == middle {
            let minus = vec![(next, one), (previous, -one), (0, -c)];
            let plus = vec![(next, one), (previous, one), (0, c)];
            [minus, plus, vec![]]
        } else {
            [u.clone(), u, vec![(next, one)]]
        });
    }
    let mut fixture = Fixture::new(r1cs(k + 1, rows), &[0], k, run(&constants, one));
    if bug {
        fixture.second = Some(run(&constants, -one));
    } else {
        fixture.unreachable = Some(non_residue);
    }
    fixture
}

/// A seeded circuit of `k` products of short linear forms over inputs `a, b, c` and a first gate
/// `q`. Sound: `q = a·b`. The bug is the unchecked division `q·b = a`, free at `a = b = 0`.
fn random<F: KnownOrder>(k: usize, bug: bool) -> Fixture<F> {
    let one = F::one();
    let mut rng = StdRng::seed_from_u64(27420 + k as u64);
    let (a, b, q) = (vec![(1, one)], vec![(2, one)], vec![(4, one)]);
    let mut rows = vec![if bug { [q, b, a] } else { [a, b, q] }];
    for gate in 0..k as u32 {
        let newest = 4 + gate;
        let mut form = |first: u32| -> Row<F> {
            let mut coefficient = || F::new(rng.gen_range(1..1 << 30));
            let (x, y) = (coefficient(), coefficient());
            vec![(first, x), (rng.gen_range(1..=newest), y), (0, one)]
        };
        // The newest wire is always used, so the output depends on every gate.
        rows.push([form(newest), form(1 + gate % 3), vec![(newest + 1, one)]]);
    }
    let run = |inputs: [u64; 3], q: F| {
        let mut z = vec![one];
        z.extend(inputs.map(F::new));
        z.push(q);
        for row in &rows[1..] {
            let at = |l: &Row<F>| l.iter().fold(F::zero(), |s, &(w, c)| s + c * z[w as usize]);
            let product = at(&row[0]) * at(&row[1]);
            z.push(product);
        }
        z.split_off(1)
    };
    let (witness, second) = if bug {
        (run([0, 0, 7], F::zero()), Some(run([0, 0, 7], one)))
    } else {
        (run([3, 5, 7], F::new(15)), None)
    };
    let mut fixture = Fixture::new(r1cs(k + 4, rows), &[0, 1, 2], k + 3, witness);
    fixture.second = second;
    fixture
}

/// `y·(y² − c·x²) = 0` for a non-square `c`: `y = 0` over the field, and two other values over its
/// quadratic extension. Variables `x, y, x², y²`.
fn extension_only<F: KnownOrder>(c: F) -> Fixture<F> {
    let one = F::one();
    let (x, y) = (vec![(1, one)], vec![(2, one)]);
    let rows = vec![
        [x.clone(), x, vec![(3, one)]],
        [y.clone(), y.clone(), vec![(4, one)]],
        [vec![(3, -c), (4, one)], y, vec![]],
    ];
    let witness = vec![one, F::zero(), one, F::zero()];
    Fixture::new(r1cs(4, rows), &[0], 1, witness)
}

fn noir<F: KnownOrder>(text: &str, witnesses: &[F], inputs: &[u32], output: u32) -> Fixture<F> {
    let circuit = Acir::<F>::parse(text, &limits()).unwrap();
    let mut z = circuit
        .assignment(|w| witnesses.get(w as usize).copied())
        .unwrap();
    let variable = |w: u32| circuit.column_of(w).unwrap() - 1;
    let inputs: Vec<usize> = inputs.iter().map(|&w| variable(w)).collect();
    Fixture::new(
        circuit.ccs().clone(),
        &inputs,
        variable(output),
        z.split_off(1),
    )
}

macro_rules! text {
    ($($path:literal),+) => {
        include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/", $($path),+))
    };
}

fn noir_is_zero<F: KnownOrder>() -> Fixture<F> {
    let x = F::new(5);
    noir(
        text!("acir/is_zero.acir"),
        &[x, F::zero(), x.inverse(), F::zero()],
        &[0],
        1,
    )
}

fn noir_is_zero_bug<F: KnownOrder>() -> Fixture<F> {
    let x = F::new(5);
    let text = text!("acir/is_zero_bug.acir");
    let mut fixture = noir(text, &[x, F::zero(), x.inverse()], &[0], 1);
    fixture.second = Some(vec![x, F::one(), F::zero()]);
    fixture
}

/// Small field values, for circuits whose witnesses are machine integers.
fn words(values: &[u64]) -> Vec<Bn254Fr> {
    values.iter().map(|&v| Bn254Fr::new(v)).collect()
}

fn circom(bytes: &[u8], witness: &[u64], inputs: &[usize]) -> Fixture<Bn254Fr> {
    let system = R1cs::<Bn254Fr>::parse(bytes, &limits()).unwrap();
    Fixture::new(Ccs::from_r1cs(&system), inputs, 0, words(witness))
}

fn plonky3<F: KnownOrder>(
    text: &str,
    form: ConstantForm,
    shape: &TraceShape<F>,
    witness: Vec<F>,
    inputs: &[usize],
    output: usize,
) -> Fixture<F> {
    let air = Air::<F>::parse(text, form, &limits()).unwrap();
    let system = air.lower(shape, &limits()).unwrap();
    Fixture::new(system.ccs().clone(), inputs, output, witness)
}

fn trace<F>(height: usize, width: usize, public_values: usize) -> TraceShape<F> {
    TraceShape {
        height,
        width,
        public_values,
        preprocessed: vec![],
        periodic: vec![],
    }
}

fn air_is_zero(text: &str, bug: bool) -> Fixture<BabyBear> {
    let (x, zero, one) = (BabyBear::new(7), BabyBear::new(0), BabyBear::new(1));
    let witness = vec![x, x.inverse(), zero];
    let form = ConstantForm::Montgomery32;
    let mut fixture = plonky3(text, form, &trace(1, 3, 0), witness, &[0], 2);
    fixture.second = bug.then(|| vec![x, zero, one]);
    fixture
}

fn air_fibonacci() -> Fixture<BabyBear> {
    let witness = [0, 1, 3, 0, 1, 1, 1, 1, 2, 2, 3]
        .map(BabyBear::new)
        .to_vec();
    let (text, form) = (text!("air/fibonacci.json"), ConstantForm::Montgomery32);
    plonky3(text, form, &trace(4, 2, 3), witness, &[0, 1], 2)
}

fn air_rounds<F: KnownOrder>(text: &str, form: ConstantForm) -> Fixture<F> {
    let (s, k) = ([1u64, 0, 1, 1], [2u64, 9]);
    let shape = TraceShape {
        preprocessed: s.iter().map(|s| vec![F::new(*s)]).collect(),
        periodic: vec![k.iter().map(|k| F::new(*k)).collect()],
        ..trace(4, 1, 0)
    };
    let mut witness = vec![F::new(3)];
    for row in 0..3 {
        let sum = witness[row] + F::new(k[row % 2]);
        witness.push(if s[row] == 1 {
            sum * sum * sum
        } else {
            F::new(5)
        });
    }
    plonky3(text, form, &shape, witness, &[0], 3)
}

fn halo2(
    (system, layout, witness): (&str, &str, &str),
    inputs: &[Cell],
    output: Cell,
) -> Fixture<PallasFq> {
    let circuit = Halo2::<PallasFq>::parse(system, layout, &limits()).unwrap();
    let mut cells = BTreeMap::new();
    let mut is_advice = true;
    for line in witness.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let [column, row, value] = fields[..] else {
            is_advice = line == "advice";
            continue;
        };
        let (column, row) = (column.parse().unwrap(), row.parse().unwrap());
        let cell = if is_advice {
            Cell::Advice { column, row }
        } else {
            Cell::Instance { column, row }
        };
        cells.insert(cell, PallasFq::from_str(value).unwrap());
    }
    let value = |cell| Some(cells.get(&cell).copied().unwrap_or_default());
    let mut z = circuit.assignment(value).unwrap();
    let variable = |cell| circuit.column_of(cell).unwrap() - 1;
    let inputs: Vec<usize> = inputs.iter().map(|&c| variable(c)).collect();
    Fixture::new(
        circuit.ccs().clone(),
        &inputs,
        variable(output),
        z.split_off(1),
    )
}

macro_rules! halo2_files {
    ($name:literal) => {
        (
            text!("halo2/", $name, ".cs.json"),
            text!("halo2/", $name, ".layout.json"),
            text!("halo2/", $name, ".witness.txt"),
        )
    };
}

const fn advice(column: usize, row: usize) -> Cell {
    Cell::Advice { column, row }
}

const PUBLIC: Cell = Cell::Instance { column: 0, row: 0 };

/// What is done with a fixture, at its width.
trait Visitor {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        name: &str,
        field: &str,
        fixture: Fixture<F>,
    );
}

/// Calls the visitor on every fixture, or on the one named.
fn fixtures(only: Option<&str>, v: &mut impl Visitor) {
    macro_rules! row {
        ($name:expr, $field:ty, $n:literal, $fixture:expr) => {
            if only.is_none_or(|only| only == $name) {
                v.visit::<$field, $n, { $n + 1 }, { 2 * $n }>($name, stringify!($field), $fixture);
            }
        };
    }
    // Committed circuits.
    row!("noir-is-zero", Bn254Fr, 4, noir_is_zero());
    row!("noir-is-zero-bug", Bn254Fr, 3, noir_is_zero_bug());
    row!(
        "noir-cubic",
        Bn254Fr,
        3,
        noir(text!("acir/cubic.acir"), &words(&[3, 35, 9]), &[0], 1)
    );
    row!("noir-memory", Bn254Fr, 9, {
        noir(
            text!("acir/memory.acir"),
            &words(&[11, 12, 13, 1, 12, 12]),
            &[0, 1, 2, 3],
            4,
        )
    });
    row!("noir-sum", Bn254Fr, 28, {
        noir(
            text!("acir/sum.acir"),
            &words(&[100, 55, 155, 155]),
            &[0, 1],
            2,
        )
    });
    row!("noir-logic", Bn254Fr, 39, {
        let values = words(&[9, 12, 5, 0, 249, 5, 5]);
        noir(text!("acir/logic.acir"), &values, &[0, 1], 2)
    });
    row!("circom-multiplier", Bn254Fr, 3, {
        let bytes = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/r1cs/multiplier.r1cs"
        ));
        circom(bytes, &[15, 3, 5], &[1, 2])
    });
    row!("circom-roles", Bn254Fr, 4, {
        let bytes = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/r1cs/roles-o0.r1cs"
        ));
        circom(bytes, &[81, 3, 4, 9], &[1, 2])
    });
    row!(
        "air-is-zero",
        BabyBear,
        3,
        air_is_zero(text!("air/is_zero.json"), false)
    );
    row!(
        "air-is-zero-bug",
        BabyBear,
        3,
        air_is_zero(text!("air/is_zero_bug.json"), true)
    );
    row!("air-fibonacci", BabyBear, 11, air_fibonacci());
    row!("air-rounds-bb", BabyBear, 4, {
        air_rounds(
            text!("air/rounds_baby_bear.json"),
            ConstantForm::Montgomery32,
        )
    });
    row!("air-rounds-m31", Mersenne31, 4, {
        air_rounds(text!("air/rounds_mersenne31.json"), ConstantForm::Canonical)
    });
    row!(
        "halo2-is-zero",
        PallasFq,
        3,
        halo2(halo2_files!("is_zero"), &[advice(0, 0)], PUBLIC)
    );
    row!("halo2-is-zero-bug", PallasFq, 3, {
        let mut fixture = halo2(halo2_files!("is_zero_bug"), &[advice(0, 0)], PUBLIC);
        let seven = fixture.witness[1];
        fixture.second = Some(vec![PallasFq::new(1), seven, PallasFq::new(0)]);
        fixture
    });
    row!("halo2-gadget", PallasFq, 141, {
        let inputs = [advice(0, 0), advice(1, 0)];
        let mut fixture = halo2(halo2_files!("poseidon"), &inputs, PUBLIC);
        fixture.invert = false;
        fixture
    });
    // Small enough to enumerate.
    row!("gf7-is-zero", Zp7, 4, noir_is_zero());
    row!("gf7-is-zero-bug", Zp7, 3, noir_is_zero_bug());
    row!("gf7-bits-2", Zp7, 3, bits(2, 2, false));
    row!("gf7-bits-2-bug", Zp7, 3, bits(2, 2, true));
    row!("gf7-chain-3", Zp7, 4, chain(3, Zp7::new(3), false));
    row!("gf7-chain-3-bug", Zp7, 4, chain(3, Zp7::new(3), true));
    row!("gf7-extension", Zp7, 4, extension_only(Zp7::new(3)));
    // Seeded, with a sound control beside each bug.
    row!("bb-bits-4", BabyBear, 5, bits(4, 11, false));
    row!("bb-bits-6", BabyBear, 7, bits(6, 45, false));
    row!("bb-bits-8", BabyBear, 9, bits(8, 181, false));
    row!("bb-bits-8-bug", BabyBear, 9, bits(8, 181, true));
    row!("bb-bits-16", BabyBear, 17, bits(16, 46_005, false));
    row!("bb-bits-16-bug", BabyBear, 17, bits(16, 46_005, true));
    row!("bb-bits-30", BabyBear, 31, bits(30, 46_005, false));
    row!("bb-bits-31-alias", BabyBear, 32, aliased_bits());
    row!("bn-bits-4", Bn254Fr, 5, bits(4, 11, false));
    row!("bn-bits-6", Bn254Fr, 7, bits(6, 45, false));
    row!("bn-bits-8", Bn254Fr, 9, bits(8, 181, false));
    row!("bn-bits-8-bug", Bn254Fr, 9, bits(8, 181, true));
    row!("bn-bits-16", Bn254Fr, 17, bits(16, 46_005, false));
    row!("bn-bits-16-bug", Bn254Fr, 17, bits(16, 46_005, true));
    row!("bn-bits-32", Bn254Fr, 33, bits(32, 46_005, false));
    row!(
        "bb-chain-4",
        BabyBear,
        5,
        chain(4, BabyBear::new(31), false)
    );
    row!(
        "bb-chain-4-bug",
        BabyBear,
        5,
        chain(4, BabyBear::new(31), true)
    );
    row!(
        "bb-chain-8",
        BabyBear,
        9,
        chain(8, BabyBear::new(31), false)
    );
    row!(
        "bb-chain-8-bug",
        BabyBear,
        9,
        chain(8, BabyBear::new(31), true)
    );
    row!("bn-chain-4", Bn254Fr, 5, chain(4, Bn254Fr::new(5), false));
    row!(
        "bn-chain-4-bug",
        Bn254Fr,
        5,
        chain(4, Bn254Fr::new(5), true)
    );
    row!("bn-chain-8", Bn254Fr, 9, chain(8, Bn254Fr::new(5), false));
    row!(
        "bn-chain-8-bug",
        Bn254Fr,
        9,
        chain(8, Bn254Fr::new(5), true)
    );
    row!("bb-random-6", BabyBear, 10, random(6, false));
    row!("bb-random-6-bug", BabyBear, 10, random(6, true));
    row!("bb-random-12", BabyBear, 16, random(12, false));
    row!("bb-random-12-bug", BabyBear, 16, random(12, true));
    row!("bn-random-6", Bn254Fr, 10, random(6, false));
    row!("bn-random-6-bug", Bn254Fr, 10, random(6, true));
    row!("bn-random-12", Bn254Fr, 16, random(12, false));
    row!("bn-random-12-bug", Bn254Fr, 16, random(12, true));
    row!(
        "m31-extension",
        Mersenne31,
        4,
        extension_only(-Mersenne31::new(1))
    );
    row!("bn-extension", Bn254Fr, 4, extension_only(Bn254Fr::new(5)));
}

// === the commands ===

fn expand<F: KnownOrder, const N: usize>(fixture: &Fixture<F>) -> Expansion<N, F> {
    let expansion = fixture.ccs.expand_within::<N>(&limits()).unwrap();
    let wires: Vec<u32> = (1..=N as u32).collect();
    assert_eq!(expansion.variable_to_wire, wires, "the fixture's width");
    expansion
}

struct List;
impl Visitor for List {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        name: &str,
        field: &str,
        fixture: Fixture<F>,
    ) {
        for question in QUESTIONS {
            if let Some(sat) = fixture.truth(question) {
                let (rows, truth) = (fixture.ccs.rows(), if sat { "sat" } else { "unsat" });
                println!(
                    r#"{{"id":"{name}/{question}","fixture":"{name}","question":"{question}","field":"{field}","variables":{N},"rows":{rows},"truth":"{truth}"}}"#
                );
            }
        }
    }
}

struct SelfTest;
impl Visitor for SelfTest {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        name: &str,
        field: &str,
        fixture: Fixture<F>,
    ) {
        let expansion = expand::<F, N>(&fixture);
        let witness = &fixture.witness;
        assert!(fixture.accepts("witness", witness), "{name}: its witness");
        assert!(
            !fixture.accepts("at", witness),
            "{name}: no change is not another"
        );
        let point: [F; N] = witness.clone().try_into().unwrap();
        assert!(expansion
            .polynomials
            .iter()
            .all(|p| p.eval(&point).is_zero()));
        for i in 0..N {
            let mut wrong = point;
            wrong[i] += F::one();
            let expanded = expansion
                .polynomials
                .iter()
                .all(|p| p.eval(&wrong).is_zero());
            assert_eq!(
                fixture.holds(&wrong),
                expanded,
                "{name}: the expansion, at {i}"
            );
        }
        if let Some(second) = &fixture.second {
            assert!(fixture.accepts("at", second), "{name}: its second witness");
            let both = [witness.clone(), second.clone()].concat();
            assert!(
                fixture.accepts("everywhere", &both),
                "{name}: both witnesses"
            );
        }
        if field != "Zp7" {
            println!("{name}: construction");
            return;
        }
        let points = (0..7u64.pow(N as u32)).map(|k| {
            (0..N)
                .map(|i| F::new(k / 7u64.pow(i as u32) % 7))
                .collect::<Vec<F>>()
        });
        let solutions: Vec<Vec<F>> = points.filter(|p| fixture.holds(p)).collect();
        for question in QUESTIONS {
            let Some(truth) = fixture.truth(question) else {
                continue;
            };
            let found = solutions.iter().any(|a| {
                if question != "everywhere" {
                    return fixture.accepts(question, a);
                }
                let pair = |b: &Vec<F>| fixture.accepts(question, &[a.clone(), b.clone()].concat());
                solutions.iter().any(pair)
            });
            assert_eq!(found, truth, "{name}/{question}: enumeration");
        }
        println!(
            "{name}: construction and enumeration ({} solutions)",
            solutions.len()
        );
    }
}

struct Smt<'a>(&'a str);
impl Visitor for Smt<'_> {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        _: &str,
        _: &str,
        fixture: Fixture<F>,
    ) {
        let expansion = expand::<F, N>(&fixture);
        print!("{}", smt(&expansion, &fixture, self.0));
    }
}

/// The question as SMT-LIB. Variable `i` is `x<i>`, and `y<i>` in the second copy `everywhere` has,
/// which shares the inputs.
fn smt<F: KnownOrder, const N: usize>(
    expansion: &Expansion<N, F>,
    fixture: &Fixture<F>,
    question: &str,
) -> String {
    // p − 1 is even for odd p, so its last digit takes one more without a carry.
    let mut modulus = (-F::one()).to_string().into_bytes();
    *modulus.last_mut().unwrap() += 1;
    let modulus = String::from_utf8(modulus).unwrap();
    let constant = |c: F| format!("#f{c}m{modulus}");
    let first = |i: usize| format!("x{i}");
    let second = |i: usize| {
        let shared = fixture.inputs.contains(&i);
        format!("{}{i}", if shared { 'x' } else { 'y' })
    };
    let mut names: Vec<String> = (0..N).map(first).collect();
    let mut asserts = polynomials(expansion, &constant, &first);
    if question == "everywhere" {
        names.extend((0..N).map(second).filter(|name| name.starts_with('y')));
        asserts.extend(polynomials(expansion, &constant, &second));
        asserts.push(format!(
            "(not (= {} {}))",
            first(fixture.output),
            second(fixture.output)
        ));
    } else {
        let pins = fixture.pins(question);
        asserts.extend(
            pins.iter()
                .map(|&(i, v)| format!("(= x{i} {})", constant(v))),
        );
    }
    if question == "at" {
        let value = constant(fixture.witness[fixture.output]);
        asserts.push(format!("(not (= x{} {value}))", fixture.output));
    }
    let mut text = format!(
        "(set-logic QF_FF)\n(set-option :produce-models true)\n\
         (define-sort F () (_ FiniteField {modulus}))\n"
    );
    for name in &names {
        text += &format!("(declare-const {name} F)\n");
    }
    for assert in asserts {
        text += &format!("(assert {assert})\n");
    }
    text + "(check-sat)\n(get-value (" + &names.join(" ") + "))\n"
}

/// `p = 0` for every polynomial of the expansion.
fn polynomials<F: KnownOrder, const N: usize>(
    expansion: &Expansion<N, F>,
    constant: &impl Fn(F) -> String,
    name: &impl Fn(usize) -> String,
) -> Vec<String> {
    let term = |(monomial, &coefficient): (&Monomial<N>, &F)| {
        let mut factors = vec![];
        if coefficient != F::one() || monomial.degree() == 0 {
            factors.push(constant(coefficient));
        }
        for (i, &e) in monomial.exponents().iter().enumerate() {
            factors.extend((0..e).map(|_| name(i)));
        }
        operation("ff.mul", factors)
    };
    let nonzero = expansion.polynomials.iter().filter(|p| !p.is_zero());
    nonzero
        .map(|p| {
            let sum = operation("ff.add", p.terms().iter().map(term).collect());
            format!("(= {sum} {})", constant(F::zero()))
        })
        .collect()
}

fn operation(name: &str, mut arguments: Vec<String>) -> String {
    if arguments.len() == 1 {
        return arguments.remove(0);
    }
    format!("({name} {})", arguments.join(" "))
}

struct Solve<'a>(&'a str);
impl Visitor for Solve<'_> {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        _: &str,
        _: &str,
        fixture: Fixture<F>,
    ) {
        let expansion = expand::<F, N>(&fixture);
        let options = SolveOptions::default();
        let mut rng = StdRng::seed_from_u64(2742);
        let wires: Vec<u32> = fixture.inputs.iter().map(|&i| i as u32 + 1).collect();
        let output = fixture.output as u32 + 1;
        let start = Instant::now();
        // The status over the field, what the engine said, and a point to check.
        let (status, said, point): (&str, String, Option<Vec<F>>) = match self.0 {
            "everywhere" => {
                let f4 = F4Options::default();
                match unique_everywhere::<N, TWO, F>(&expansion, &wires, output, &f4) {
                    Ok(true) => ("unsat", "true".into(), None),
                    Ok(false) => ("closure-sat", "false".into(), None),
                    Err(e) => ("refused", format!("{e:?}"), None),
                }
            }
            "at" => {
                let witness: [F; N] = fixture.witness.clone().try_into().unwrap();
                let found = unique_at::<N, AT, F, _>(
                    &expansion, &wires, output, &witness, &options, &mut rng,
                );
                match found {
                    Ok(Uniqueness::Forced) => ("unsat", "Forced".into(), None),
                    Ok(Uniqueness::ForcedOverField) => ("unsat", "ForcedOverField".into(), None),
                    Ok(Uniqueness::Another(p)) => ("sat", "Another".into(), Some(p.to_vec())),
                    Ok(Uniqueness::Undecided) => ("unknown", "Undecided".into(), None),
                    Err(e) => ("refused", format!("{e:?}"), None),
                }
            }
            question => {
                let mut system = expansion.polynomials.clone();
                system.extend(fixture.pins(question).into_iter().map(|(i, v)| {
                    let x = (Monomial::univariate(i, 1), F::one());
                    MultivariatePolynomial::new(&[x, (Monomial::one(), -v)])
                }));
                match solve_one_with_outcome(&system, &mut rng, &options) {
                    Ok((SolveOutcome::Point(p), _)) => ("sat", "Point".into(), Some(p.to_vec())),
                    Ok((SolveOutcome::NoBaseFieldPoint, _)) => {
                        ("unsat", "NoBaseFieldPoint".into(), None)
                    }
                    Ok((SolveOutcome::Inconsistent, _)) => ("unsat", "Inconsistent".into(), None),
                    Err(SolveError::PositiveDimensional) => {
                        ("unsupported", "PositiveDimensional".into(), None)
                    }
                    Err(e) => ("refused", format!("{e:?}"), None),
                }
            }
        };
        let seconds = start.elapsed().as_secs_f64();
        let accepted = point.map(|p| fixture.accepts(self.0, &p));
        let accepted = accepted.map_or("null".into(), |a| a.to_string());
        let said = said.replace(['"', '\\'], "'");
        println!(
            r#"{{"status":"{status}","said":"{said}","inner_s":{seconds:.6},"witness_ok":{accepted}}}"#
        );
    }
}

struct Check<'a>(&'a str);
impl Visitor for Check<'_> {
    fn visit<F: KnownOrder, const N: usize, const AT: usize, const TWO: usize>(
        &mut self,
        _: &str,
        _: &str,
        fixture: Fixture<F>,
    ) {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).unwrap();
        let values: Vec<F> = text
            .split_whitespace()
            .map(|v| F::from_str(v).unwrap())
            .collect();
        println!("{}", fixture.accepts(self.0, &values));
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
    match arguments[..] {
        ["list"] => fixtures(None, &mut List),
        ["selftest"] => fixtures(None, &mut SelfTest),
        [command, id] => {
            let (fixture, question) = id.split_once('/').expect("fixture/question");
            assert!(QUESTIONS.contains(&question), "{question}");
            match command {
                "smt" => fixtures(Some(fixture), &mut Smt(question)),
                "solve" => fixtures(Some(fixture), &mut Solve(question)),
                "check" => fixtures(Some(fixture), &mut Check(question)),
                _ => panic!("{command}"),
            }
        }
        _ => panic!("list | selftest | smt ID | solve ID | check ID"),
    }
}
