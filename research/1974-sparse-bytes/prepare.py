"""Instrument a private source copy at ac69789d. No changes to the checkout."""
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
dest = Path(sys.argv[1]).resolve()
dest.mkdir()
for name in ("src", "examples"):
    shutil.copytree(root / name, dest / name)
for name in ("Cargo.lock", "Cargo.toml", "build.rs", "README.md"):
    shutil.copy(root / name, dest)
for name in ("docs", "benches", "tests", "research", ".cargo"):
    (dest / name).symlink_to(root / name)


def inject(path, anchor, extra):
    text = path.read_text()
    assert text.count(anchor) == 1, anchor
    path.write_text(text.replace(anchor, extra + anchor))


def fixture(path, start):
    text = (root / path).read_text()
    return text[text.index(start):].split("\n}\n\n///", 1)[0] + "\n}\n"


lane = dest / "src/linalg/lane.rs"
inject(lane, "let pivot_tail = if let Body::Shared31", "count_sparse(&row.body);\n                        ")
with lane.open("a") as f:
    f.write((here / "probe.rs").read_text())

example = dest / "examples/sigf4_held_bytes.rs"
inject(example, "fn field_run", """
use zeebra::Monomial;
#[path = "sparse_arm_screen/sample.rs"]
mod sample;
""" + fixture("src/grobner/sigf4/tests.rs", "fn chandrasekhar_h<")
       + fixture("examples/accumulator_bookkeeping.rs", "struct Mix(u64);")
       + fixture("examples/accumulator_bookkeeping.rs", "fn dense_mq<"))
inject(example, '        "eco-12" =>', '''
        "h-13" => run(chandrasekhar_h::<13, F>(), a),
        "mq-12" => run(dense_mq::<12, F>(12), a),
''')
inject(example, '        "m31" =>', '''
        "babybear" => field_run::<zeebra::fields::BabyBear>(&a),
''')
inject(example, '    let result = args()', '''
    if let Some(path) = std::env::var_os("SAMPLE") {
        let s = sample::Sample::from_bytes(&std::fs::read(path).unwrap()).unwrap();
        assert_eq!(s.p, 2147483647);
        let trace = sample::Trace::new(&s, 1974);
        zeebra::linalg::lane::replay(&trace.pivots, &trace.applications.iter()
            .map(|a| (a.pivot, a.negated)).collect::<Vec<_>>(), trace.width);
        return;
    }
''')
inject(example, '        ("held",', '''
        ("sparse_products", Json::Array(zeebra::linalg::lane::counts().into_iter().map(Json::size).collect())),
''')
