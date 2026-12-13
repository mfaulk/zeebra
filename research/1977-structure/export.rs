//! Export sparse terms after lowering the pinned fixtures through Zeebra's readers.
//! Each header lists the trace coordinates (fixed identities have no row).
use std::{collections::BTreeMap, env, fs};
use zeebra::{
    acir::Acir,
    air::{Air, ConstantForm, TraceShape},
    ccs::Ccs,
    fields::{BabyBear, Bn254Fr, Mersenne31, PallasFq},
    halo2::{Cell, Column, Halo2},
    r1cs::{ImportLimits, R1cs},
    KnownOrder,
};

fn emit<F: KnownOrder>(name: &str, c: &Ccs<F>, labels: Vec<String>, bind: usize) {
    let n = c.columns() - 1;
    let labels = if labels.is_empty() {
        (0..n).map(|i| format!("v{i}")).collect()
    } else {
        labels
    };
    assert_eq!(labels.len(), n);
    println!("# {name} {}", labels.join(" "));
    // As in Ccs::expand_within, but keep only the variable indices in a product.
    // This avoids an array of 1,208 exponents per cubic on the last chain.
    // Audit the sparse expansion against the production path on every checked-in fixture.
    let reference = (n <= 160).then(|| {
        c.expand_within::<160>(&ImportLimits {
            max_wires: 161,
            ..Default::default()
        })
        .unwrap()
    });
    for i in 0..c.rows() {
        let mut row = BTreeMap::new();
        for term in c.terms() {
            if term
                .matrices
                .iter()
                .any(|&j| c.matrices()[j].row(i).is_empty())
            {
                continue;
            }
            let mut product = vec![(Vec::new(), term.coefficient)];
            for &j in &term.matrices {
                let mut next = Vec::new();
                for (vars, value) in product {
                    for &(wire, a) in c.matrices()[j].row(i) {
                        let mut key = vars.clone();
                        if wire != 0 {
                            key.push(wire - 1);
                        }
                        next.push((key, value * a));
                    }
                }
                product = next;
            }
            for (mut key, value) in product {
                key.sort_unstable();
                *row.entry(key).or_insert(F::zero()) += value;
            }
        }
        row.retain(|_, value| !value.is_zero());
        if let Some(reference) = &reference {
            let terms = reference.polynomials[i].terms();
            assert_eq!(terms.len(), row.len());
            for (m, c) in terms {
                let mut key = Vec::new();
                for (v, &e) in m.exponents().iter().enumerate() {
                    key.extend(std::iter::repeat_n(v as u32, e as usize));
                }
                assert_eq!(row.get(&key), Some(c));
            }
        }
        for (key, value) in row {
            print!("{value}");
            for v in key {
                print!(",{v}");
            }
            print!(" ");
        }
        println!();
    }
    for i in 0..bind {
        print!("{},{i}", F::one());
        if i != 0 {
            print!(" {}", -F::new(i as u64));
        }
        println!();
    }
}

fn air<F: KnownOrder>(
    name: &str,
    text: &str,
    form: ConstantForm,
    shape: (usize, usize, usize),
    bind: usize,
    l: &ImportLimits,
) {
    let (height, width, public_values) = shape;
    let mut trace = TraceShape {
        height,
        width,
        public_values,
        preprocessed: vec![],
        periodic: vec![],
    };
    if name.starts_with("rounds") {
        trace.preprocessed = [1, 0, 1, 1].map(|x| vec![F::new(x)]).to_vec();
        trace.periodic = vec![vec![F::new(2), F::new(9)]];
    }
    let a = Air::<F>::parse(text, form, l)
        .unwrap()
        .lower(&trace, l)
        .unwrap();
    let labels = (0..public_values)
        .map(|i| format!("p{i}"))
        .chain((0..height * width).map(|i| format!("t{}:{}", i % width, i / width)))
        .collect();
    emit(&format!("air/{name}"), a.ccs(), labels, bind);
}

fn main() {
    let l = &ImportLimits {
        max_wires: 2000,
        max_constraints: 4000,
        max_products: 4_000_000,
        max_expanded_terms: 4_000_000,
        timeout: std::time::Duration::from_secs(300),
        ..Default::default()
    };
    let read = |path: String| fs::read_to_string(format!("tests/fixtures/{path}")).unwrap();
    for kind in ["r1cs", "acir", "halo2"] {
        let mut paths: Vec<_> = fs::read_dir(format!("tests/fixtures/{kind}"))
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        paths.sort();
        for file in paths {
            let path = format!("{kind}/{file}");
            if let Some(name) = path.strip_suffix(".r1cs") {
                let r =
                    R1cs::<Bn254Fr>::parse(&fs::read(format!("tests/fixtures/{path}")).unwrap(), l)
                        .unwrap();
                emit(name, &Ccs::from_r1cs(&r), vec![], 0);
            } else if let Some(name) = path.strip_suffix(".acir") {
                emit(
                    name,
                    Acir::<Bn254Fr>::parse(&read(path.clone()), l)
                        .unwrap()
                        .ccs(),
                    vec![],
                    0,
                );
            } else if let Some(name) = path.strip_suffix(".cs.json") {
                let h = Halo2::<PallasFq>::parse(
                    &read(path.clone()),
                    &read(format!("{name}.layout.json")),
                    l,
                )
                .unwrap();
                let labels = h
                    .columns()
                    .iter()
                    .enumerate()
                    .skip(1)
                    .map(|(i, col)| match col {
                        Column::Cell(Cell::Advice { column, row }) => format!("a{column}:{row}"),
                        _ => format!("fixed{i}"),
                    })
                    .collect();
                emit(name, h.ccs(), labels, 0);
            }
        }
    }
    let mont = ConstantForm::Montgomery32;
    for (name, shape) in [
        ("fibonacci", (4, 2, 3)),
        ("is_zero", (1, 3, 0)),
        ("is_zero_bug", (1, 3, 0)),
        ("rounds_baby_bear", (4, 1, 0)),
    ] {
        air::<BabyBear>(name, &read(format!("air/{name}.json")), mont, shape, 0, l);
    }
    air::<Mersenne31>(
        "rounds_mersenne31",
        &read("air/rounds_mersenne31.json".into()),
        ConstantForm::Canonical,
        (4, 1, 0),
        0,
        l,
    );
    let chain = fs::read_to_string(format!(
        "{}/poseidon2_chain.json",
        env::args().nth(1).unwrap()
    ))
    .unwrap();
    for h in [1, 2, 4] {
        air::<BabyBear>(
            &format!("poseidon2-air-chain-{h}"),
            &chain,
            mont,
            (h, 298, 16),
            16,
            l,
        );
    }
}
