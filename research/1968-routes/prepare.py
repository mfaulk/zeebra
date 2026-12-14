"""Instrument a private copy of the pipeline without changing library defaults."""
from pathlib import Path
import shutil
import sys

root = Path(__file__).resolve().parents[2]
work = Path(sys.argv[1]).resolve()
work.mkdir()
for name in ('src', 'examples'):
    shutil.copytree(root / name, work / name)
for name in ('build.rs', 'Cargo.toml', 'Cargo.lock', 'README.md'):
    shutil.copy(root / name, work / name)
for name in ('tools', 'tests', 'docs', 'research', 'benches', '.cargo'):
    (work / name).symlink_to(root / name)


def replace(path, marker, replacement):
    s = path.read_text()
    assert s.count(marker) == 1, marker
    path.write_text(s.replace(marker, replacement))


example = work / 'examples/lex_pipeline.rs'
fglm = work / 'src/grobner/fglm'
solver = fglm / 'wiedemann.rs'
s = example.read_text()
replace(example, s[s.index('    macro_rules! dispatch {'):s.index('    fields.push((', s.index('    macro_rules! dispatch {'))],
        '''    assert_eq!(request.modulus, 65537);
    fields.extend(match request.variables.len() {
''' + ''.join(f'        {n} => report::<{n}, Zp65537>(&request, arm, workers, wall, budget),\n'
              for n in (3, 4, 7, 9, 10, 11)) + '''        _ => panic!(),
    });
''')
replace(example, 'by_n!(3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)', 'by_n!(7, 9, 10, 11)')
replace(example, 'match parts[0] {', '''match parts[0] {
        "powers" => (names(3, false), vec!["x0^8".into(), "x1^8".into(), "x2^8".into()]),''')
replace(example, 'let options = fglm_options(budget, arm.strategy().expect("a converting arm"));',
        '''let mut options = fglm_options(budget, arm.strategy().expect("a converting arm"));
            options.wiedemann_workers = workers;
            options.border_batch.workers = workers;''')
for field in ('last_cost', 'product_team', 'border_team', 'closed_at', 'degree_closed'):
    marker = 'pub wiedemann_attempts: usize,'
    replace(fglm / 'statistics.rs', marker, marker + f'\n    pub {field}: usize,')
    marker = '("attempts", Json::size(s.wiedemann_attempts)),'
    replace(example, marker, marker + f'\n            ("{field}", Json::size(s.{field})),')
marker = 'if options.conversion_strategy == ConversionStrategy::Adaptive {'
replace(solver, marker, '''let op = algebra.operator(N - 1);
    stats.last_cost = op.stored_cells() + op.standard_columns();
    stats.product_team = product_workers(options.wiedemann_workers, stats.last_cost);
    stats.border_team = border_workers(options);
    ''' + marker)
replace(solver, 'if closed {\n                return Ok(Err(Rejection {',
        '''if closed {
                stats.closed_at = k + 1;
                stats.degree_closed = candidate.as_ref().unwrap().len() - 1;
                return Ok(Err(Rejection {''')
replace(solver, 'retry: !closed?,', '''retry: {
                if closed? {
                    stats.closed_at = 2 * d;
                    stats.degree_closed = p.len() - 1;
                    false
                } else { true }
            },''')
