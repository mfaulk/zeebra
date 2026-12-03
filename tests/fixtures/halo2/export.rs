//! Writes each circuit's constraint system, layout and one accepted witness, as halo2 (zcash)
//! serializes the first two.
//!
//!     cargo run --release -- <output directory>

use std::{env, fs, path::PathBuf};

use ff::{Field, PrimeField};
use halo2_gadgets::poseidon::{
    primitives::{self, ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    dev::{circuit_fixture::CircuitFixtureRecorder, MockProver},
    plonk::{
        Advice, Any, Assigned, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed,
        FloorPlanner, Instance, Selector, TableColumn,
    },
    poly::Rotation,
};
use num_bigint::BigUint;
use pasta_curves::Fp;

fn decimal(value: &Fp) -> String {
    BigUint::from_bytes_le(value.to_repr().as_ref()).to_string()
}

/// `Column::index` is private; `Debug` prints `Column { index: <i>, .. }`.
fn index(column: Column<Advice>) -> usize {
    let text = format!("{column:?}");
    let digits = text.split(|c: char| !c.is_ascii_digit());
    digits.filter(|d| !d.is_empty()).next().unwrap().parse().unwrap()
}

/// Records the advice cells a circuit assigns.
#[derive(Default)]
struct Witness(Vec<(usize, usize, Fp)>);

impl Assignment<Fp> for Witness {
    fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, _: N) {}
    fn exit_region(&mut self) {}
    fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
        &mut self,
        _: A,
        _: &Selector,
        _: usize,
    ) -> Result<(), Error> {
        Ok(())
    }
    fn query_instance(&self, _: Column<Instance>, _: usize) -> Result<Value<Fp>, Error> {
        Ok(Value::unknown())
    }
    fn assign_advice<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Advice>,
        row: usize,
        to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        to().map(|v| {
            let value = Into::<Assigned<Fp>>::into(v).evaluate_vartime();
            self.0.push((index(column), row, value));
        });
        Ok(())
    }
    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        _: A,
        _: Column<Fixed>,
        _: usize,
        _: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        Ok(())
    }
    fn copy(&mut self, _: Column<Any>, _: usize, _: Column<Any>, _: usize) -> Result<(), Error> {
        Ok(())
    }
    fn fill_from_row(
        &mut self,
        _: Column<Fixed>,
        _: usize,
        _: Value<Assigned<Fp>>,
    ) -> Result<(), Error> {
        Ok(())
    }
    fn push_namespace<NR: Into<String>, N: FnOnce() -> NR>(&mut self, _: N) {}
    fn pop_namespace(&mut self, _: Option<String>) {}
}

fn export<C: Circuit<Fp>>(name: &str, k: u32, circuit: &C, instance: Vec<Vec<Fp>>) {
    let prover = MockProver::run(k, circuit, instance.clone()).unwrap();
    assert_eq!(prover.verify(), Ok(()), "{name}");

    let mut meta = ConstraintSystem::default();
    let config = C::configure(&mut meta);
    let constants = meta.lean_dump_constants();
    let mut recorder = CircuitFixtureRecorder::default();
    C::FloorPlanner::synthesize(&mut recorder, circuit, config.clone(), constants.clone()).unwrap();
    let mut witness = Witness::default();
    C::FloorPlanner::synthesize(&mut witness, circuit, config, constants).unwrap();

    let directory = PathBuf::from(env::args().nth(1).expect("an output directory"));
    let write = |kind: &str, text: String| {
        fs::write(directory.join(format!("{name}.{kind}.json")), text + "\n").unwrap();
    };
    write("cs", recorder.render_cs_json(&meta, 1 << k));
    let fills: Vec<usize> = (0..16).collect();
    write("layout", recorder.render_layout_json(&meta, k, &fills));
    let cells = |cells: Vec<(usize, usize, Fp)>| {
        let cells = cells.iter().map(|(c, r, v)| format!("{c} {r} {}\n", decimal(v)));
        cells.collect::<String>()
    };
    let public = instance.iter().enumerate().flat_map(|(column, values)| {
        values.iter().enumerate().map(move |(row, v)| (column, row, *v))
    });
    let text = format!("advice\n{}instance\n{}", cells(witness.0), cells(public.collect()));
    fs::write(directory.join(format!("{name}.witness.txt")), text).unwrap();
}

/// out = 1 if x = 0 and 0 otherwise. The sound one has the second constraint.
#[derive(Clone)]
struct IsZero<const SOUND: bool>(Value<Fp>);

impl<const SOUND: bool> Circuit<Fp> for IsZero<SOUND> {
    type Config = (Selector, [Column<Advice>; 3], Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Value::unknown())
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let q = meta.selector();
        let advice = [(); 3].map(|()| meta.advice_column());
        let instance = meta.instance_column();
        meta.enable_equality(advice[2]);
        meta.enable_equality(instance);
        meta.create_gate("is zero", |cells| {
            let q = cells.query_selector(q);
            let [x, inverse, out] = advice.map(|c| cells.query_advice(c, Rotation::cur()));
            let one = halo2_proofs::plonk::Expression::Constant(Fp::ONE);
            let mut constraints = vec![q.clone() * (out.clone() - one + x.clone() * inverse)];
            if SOUND {
                constraints.push(q * x * out);
            }
            constraints
        });
        (q, advice, instance)
    }

    fn synthesize(
        &self,
        (q, [x, inverse, out], instance): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let inverted = self.0.map(|x| x.invert().unwrap_or(Fp::ZERO));
        let cell = layouter.assign_region(
            || "is \"zero\"",
            |mut region| {
                q.enable(&mut region, 0)?;
                region.assign_advice(|| "x", x, 0, || self.0)?;
                region.assign_advice(|| "inverse", inverse, 0, || inverted)?;
                let value = self.0.zip(inverted).map(|(x, i)| Fp::ONE - x * i);
                region.assign_advice(|| "out", out, 0, || value)
            },
        )?;
        layouter.constrain_instance(cell.cell(), instance, 0)
    }
}

/// c = a ^ b for two-bit a and b, by a table of three columns, and a + 4·c in a four-bit table, on
/// the row after, through a copy of each.
#[derive(Clone)]
struct Lookups(Value<(u64, u64)>);

#[derive(Clone)]
struct LookupsConfig {
    q_xor: Selector,
    q_range: Selector,
    advice: [Column<Advice>; 3],
    xor: [TableColumn; 3],
    range: TableColumn,
}

impl Circuit<Fp> for Lookups {
    type Config = LookupsConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Value::unknown())
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let (q_xor, q_range) = (meta.complex_selector(), meta.complex_selector());
        let advice = [(); 3].map(|()| meta.advice_column());
        advice.iter().for_each(|c| meta.enable_equality(*c));
        let xor = [(); 3].map(|()| meta.lookup_table_column());
        let range = meta.lookup_table_column();
        meta.lookup(|cells| {
            let q = cells.query_selector(q_xor);
            let values = advice.map(|c| q.clone() * cells.query_advice(c, Rotation::cur()));
            values.into_iter().zip(xor).collect()
        });
        meta.lookup(|cells| {
            let q = cells.query_selector(q_range);
            let a = cells.query_advice(advice[0], Rotation::cur());
            let c = cells.query_advice(advice[2], Rotation::cur());
            vec![(q * (a + c * Fp::from(4)), range)]
        });
        LookupsConfig { q_xor, q_range, advice, xor, range }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_table(
            || "xor",
            |mut table| {
                for a in 0..4u64 {
                    for b in 0..4 {
                        for (column, value) in config.xor.iter().zip([a, b, a ^ b]) {
                            let row = (4 * a + b) as usize;
                            let value = || Value::known(Fp::from(value));
                            table.assign_cell(|| "xor", *column, row, value)?;
                        }
                    }
                }
                Ok(())
            },
        )?;
        layouter.assign_table(
            || "range",
            |mut table| {
                (0..16u64).try_for_each(|v| {
                    let value = || Value::known(Fp::from(v));
                    table.assign_cell(|| "range", config.range, v as usize, value)
                })
            },
        )?;
        layouter.assign_region(
            || "main",
            |mut region| {
                config.q_xor.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 1)?;
                let [a, b, c] = config.advice;
                let value = |f: fn(u64, u64) -> u64| self.0.map(|(a, b)| Fp::from(f(a, b)));
                let first = region.assign_advice(|| "a", a, 0, || value(|a, _| a))?;
                region.assign_advice(|| "b", b, 0, || value(|_, b| b))?;
                let third = region.assign_advice(|| "c", c, 0, || value(|a, b| a ^ b))?;
                first.copy_advice(|| "a", &mut region, a, 1)?;
                third.copy_advice(|| "c", &mut region, c, 1)?;
                Ok(())
            },
        )
    }
}

/// halo2_gadgets' Poseidon hash of two words, its output public.
#[derive(Clone)]
struct Poseidon(Value<[Fp; 2]>);

impl Circuit<Fp> for Poseidon {
    type Config = (Pow5Config<Fp, 3, 2>, [Column<Advice>; 3], Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Value::unknown())
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let state = [(); 3].map(|()| meta.advice_column());
        let partial_sbox = meta.advice_column();
        let rc_a = [(); 3].map(|()| meta.fixed_column());
        let rc_b = [(); 3].map(|()| meta.fixed_column());
        let instance = meta.instance_column();
        meta.enable_equality(instance);
        meta.enable_constant(rc_b[0]);
        let pow5 = Pow5Chip::configure::<P128Pow5T3>(meta, state, partial_sbox, rc_a, rc_b);
        (pow5, state, instance)
    }

    fn synthesize(
        &self,
        (config, state, instance): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let chip = Pow5Chip::construct(config);
        let message = layouter.assign_region(
            || "message",
            |mut region| {
                let mut word = |i: usize| {
                    let value = self.0.map(|m| m[i]);
                    region.assign_advice(|| "word", state[i], 0, || value)
                };
                Ok([word(0)?, word(1)?])
            },
        )?;
        let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<2>, 3, 2>::init(
            chip,
            layouter.namespace(|| "init"),
        )?;
        let output = hasher.hash(layouter.namespace(|| "hash"), message)?;
        layouter.constrain_instance(output.cell(), instance, 0)
    }
}

fn main() {
    let seven = Value::known(Fp::from(7));
    export("is_zero", 4, &IsZero::<true>(seven), vec![vec![Fp::ZERO]]);
    export("is_zero_bug", 4, &IsZero::<false>(seven), vec![vec![Fp::ZERO]]);
    export("lookups", 5, &Lookups(Value::known((3, 1))), vec![]);
    let message = [Fp::from(1), Fp::from(2)];
    let digest = primitives::Hash::<_, P128Pow5T3, ConstantLength<2>, 3, 2>::init().hash(message);
    export("poseidon", 7, &Poseidon(Value::known(message)), vec![vec![digest]]);
}
