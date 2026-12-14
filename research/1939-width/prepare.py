"""Instrument only a fresh private copy of the conventional F4 runner."""
from pathlib import Path
import argparse
import shutil

here = Path(__file__).resolve().parent
root = here.parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path)
parser.add_argument("--control", action="store_true", help="leave engine constructors untouched")
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
for name in ("src", "examples"):
    shutil.copytree(root / name, work / name)
for name in ("build.rs", "Cargo.toml", "Cargo.lock", "README.md"):
    shutil.copy(root / name, work)
for name in ("tools", "tests", "docs", "research", "benches", ".cargo"):
    (work / name).symlink_to(root / name)


def patch(name, old, new):
    if args.control:
        return
    path = work / "src" / name
    text = path.read_text()
    assert text.count(old) == 1, old
    path.write_text(text.replace(old, new))


with (work / "src/lib.rs").open("a") as lib:
    lib.write((here / "width.rs.in").read_text())
mono = "poly/multivariate/monomial.rs"
patch(mono, "Self { exponents: e }", "crate::CREATED.record(&e); Self { exponents: e }")
patch(mono, "Self { exponents }", "crate::CREATED.record(&exponents); Self { exponents }")
patch(mono, "Self::new(&lcm)", "crate::LCMS.record(&lcm); Self::new(&lcm)")
patch("grobner/pairs.rs", "(Monomial::new(&lcm), degree, b_degree, mask)",
      "crate::LCMS.record(&lcm); (Monomial::new(&lcm), degree, b_degree, mask)")
patch("poly/multivariate/monomial_arithmetic.rs", "        Monomial { exponents }",
      "        crate::PRODUCTS.record(&exponents); Monomial { exponents }")

example = work / "examples/m34_matrix.rs"
text = example.read_text()
i = text.index('            "2" => Zp2:', text.index("macro_rules! full_shapes"))
j = text.index("\n        }", i)
text = text[:i] + """
            "2147483647" => Zp2147483647: [7, 11, 12, 16],
            "2013265921" => BabyBear: [314, 612, 910, 1208]""" + text[j:]
i = text.index("    if args.route_only", text.index("fn run<const N:"))
j = text.index("\n}", i)
example.write_text(text[:i] + (here / "run.rs.in").read_text() + text[j:])

# Avoid a JSON node per zero exponent (over half a billion nodes at height four).
marker = '            let exponents = term\n'
text = example.read_text()
assert text.count(marker) == 1
example.write_text(text.replace(marker, """
            if let Some(pairs) = term.get("nonzero") {
                let mut vector = vec![0; variables.len()];
                for pair in pairs.items() {
                    let [i, e] = pair.items() else { panic!("bad exponent pair") };
                    let i = usize::try_from(i.as_int().unwrap()).unwrap();
                    assert_eq!(vector[i], 0);
                    vector[i] = u32::try_from(e.as_int().unwrap()).unwrap();
                    assert_ne!(vector[i], 0);
                }
                terms.push((coefficient, vector));
                continue;
            }
""" + marker))
