#!/usr/bin/env python3
"""M45 I, the integration read (#2281): records, ledger and tables of the jobs `plan.py` declares.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds
    tables.py near records.jsonl.gz        # guard cells above 1.015 of Z0, as ROW:WORKERS,...
    tables.py tables records.jsonl.gz > tables.md

Everything but `near` is #2277's `tables.py` with this read's arms: `rc` pairs with `z0` and with
`final`, per repetition inside one job, on the engine's `call_ns` and the solver's peak resident
size. The gates are plan section 4's.
"""
import contextlib
import importlib.util
import io
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('tables_2277', HERE.parent / '2277-combined' / 'tables.py')
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
T.HERE = HERE
T.PAIRS = [('final', 'z0'), ('rc', 'final')]  # `block` adds (`rc`, `z0`) itself
T.TITLES = dict(guard="Guards: M40's 24 rows", wide='Bilinear 4×12, held out',
                airpt='AIR chain heights 1 and 2, point')
NEAR = 1.015


def near(path):
    records = T.load(path)
    cells = []
    for (inst, w), arms in sorted(T.cells_of(records, 'guard').items()):
        t, _ = T.pair(arms, 'rc', 'z0', f'guard {inst} {w} rc z0')
        if t is not None and t['ci'].median > NEAR:
            cells.append(f'{inst}:{w}')
    print(','.join(cells))
    return 0 if cells else 1


def main():
    if len(sys.argv) == 3 and sys.argv[1] == 'near':
        sys.exit(near(sys.argv[2]))
    if len(sys.argv) >= 2 and sys.argv[1] == 'tables':
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            T.main()
        text = out.getvalue()
        text = text.replace('# M45 S, the combined read: tables (#2277)', '# M45 I, the integration read: tables (#2281)')
        text = text.replace('`cand` is the candidate tree with no flag, `ranked` the same binary under '
                            '`--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0.',
                            '`rc` is the release candidate with no flag, `final` the final tree with no flag, '
                            '`z0` Z0.')
        sys.stdout.write(text)
        return
    T.main()


if __name__ == '__main__':
    main()
