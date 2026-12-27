#!/usr/bin/env python3
"""M46 I, the integration read (#2460): records, ledger and tables of the read's jobs.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds
    tables.py flagged records.jsonl.gz     # guard cells holding a flagged attempt, as ROW:WORKERS,...
    tables.py tables records.jsonl.gz > tables.md

Everything but `flagged` is #2277's `tables.py` with this read's arms: `final` pairs with `z0`,
`cand` (main with #2517) with `base`, and `final` with each comparand, per repetition inside one
job, on the engine's `call_ns` and the solver's peak resident size. The gates are plan section
4's. An arm is `<group>-<arm>`; #1916's pinned manifest names its arms `z0` and `new`, which are
read as `air-z0` and `air-final`.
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
T.PAIRS = [('final', 'z0'), ('cand', 'base'), ('final', 'msolve'), ('final', 'grobx')]
T.TITLES = dict(guard="Guards: M40's 24 rows", guard1='Guards, re-read at 1 worker',
                guard8='Guards, re-read at 8 workers', guard32='Guards, re-read at 32 workers',
                wide='Bilinear 4×12, held out', air='AIR chain heights 1–4, basis',
                airc='AIR chain heights 1–4, basis, beside the comparands',
                b8='Bilinear 8×8 at BabyBear', g8='Bilinear 8×8 at Goldilocks',
                probe='#2339: main with #2517 (`cand`) against main (`base`), the point task')
PREFIXES = ('m46-i-', 'm46-c-scored-', 'm46-w-')
load_2277 = T.load


def load(path):
    records = load_2277(path)
    for r in records:
        if not r['arm']:  # no hyphen in the manifest's arm name: #1916's pinned manifest
            r['group'], r['arm'] = 'air', {'new': 'final'}.get(r['group'], r['group'])
        for prefix in PREFIXES:
            r['short'] = r['short'].removeprefix(prefix)
    return records


T.load = load
pair_2277 = T.pair


def pair(cells, num, den, label):
    # #2277's block also pairs every arm it does not know against `z0` and `cand`; here those
    # are the denominators of PAIRS read upside down.
    if (num, den) not in T.PAIRS:
        return None, None
    return pair_2277(cells, num, den, label)


T.pair = pair


def flagged(path):
    cells = sorted({f"{r['instance']}:{r['workers']}" for r in load(path)
                    if r['group'].startswith('guard') and r['flagged']})
    print(','.join(cells))
    return 0 if cells else 1


def main():
    if len(sys.argv) == 3 and sys.argv[1] == 'flagged':
        sys.exit(flagged(sys.argv[2]))
    if len(sys.argv) >= 2 and sys.argv[1] == 'tables':
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            T.main()
        text = out.getvalue()
        text = text.replace('# M45 S, the combined read: tables (#2277)', '# M46 I, the integration read: tables (#2460)')
        text = text.replace(f' against a budget of {T.BUDGET} s', '')
        text = text.replace('`cand` is the candidate tree with no flag, `ranked` the same binary under '
                            '`--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0.',
                            '`final` is the final tree with no flag, `z0` Z0; in the `probe` group `base` is main '
                            'before the freeze and `cand` that commit with #2517; `msolve` is msolve 0.12.0 as it '
                            'ships and `grobx` grobx 0.202.2.')
        sys.stdout.write(text)
        return
    T.main()


if __name__ == '__main__':
    main()
