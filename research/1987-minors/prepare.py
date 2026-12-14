"""Install the #1987 probe into an expendable git archive, never the working tree."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
if (root / '.git').exists() or root.resolve() == Path(__file__).resolve().parents[2]:
    raise SystemExit('expected an expendable source archive')
engine = root / 'src/grobner/sigf4/engine.rs'
anchor = '        self.stats.coefficient_products += products;'
probe = '''
        if kind == Kind::Zero {
            println!("z {} {} {:?}", t.index, products, t.mono.exponents());
        } else {
            println!("p {} {}", t.degree(), products);
        }
'''
text = engine.read_text()
if text.count(anchor) != 1 or probe in text:
    raise ValueError('expected a unique uninstrumented settlement site')
engine.write_text(text.replace(anchor, anchor + probe))
source = (root / 'research/1850-minrank-dispatch/rows.rs').read_text()
helpers = source[source.index('fn element<'):source.index("/// msolve's input")]
example = Path(__file__).with_name('census.rs').read_text()
(root / 'examples/minor_census.rs').write_text(example + '\n' + helpers)
