#!/usr/bin/env python3
"""Add #2148's phase marks to a scratch copy of the tree: mark.py DIR.

DIR is an extracted `git archive` of the measured commit. Each mark names the phase that begins,
at the same lines as conventional F4's stage clocks (#1935), so a phase's span is the clock's.
"""
import pathlib
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
M = 'crate::phase_mark::mark'

F4 = [
    ('    let total_clock = StageClock::new(options.diagnostics.measure_stages);\n',
     f'    let total_clock = StageClock::new(options.diagnostics.measure_stages);\n    {M}("setup");\n'),
    ('        let mut clock = StageClock::new(measuring);\n        let selected = pending.select_batch(cap);',
     f'        {M}("selection");\n        let mut clock = StageClock::new(measuring);\n'
     '        let selected = pending.select_batch(cap);'),
    ('        clock.lap();\n        let batch = pending.filter_batch(',
     f'        clock.lap();\n        {M}("criteria");\n        let batch = pending.filter_batch('),
    ('        statistics.signature_stages.criteria += clock.lap();\n',
     f'        statistics.signature_stages.criteria += clock.lap();\n        {M}("other");\n'),
    ('            let mut clock = StageClock::new(measuring);\n            // Already monic',
     f'            {M}("update");\n            let mut clock = StageClock::new(measuring);\n'
     '            // Already monic'),
    ('            statistics.signature_stages.update += clock.lap();\n',
     f'            statistics.signature_stages.update += clock.lap();\n            {M}("pairs");\n'),
    ('            statistics.signature_stages.pairs += clock.lap();\n',
     f'            statistics.signature_stages.pairs += clock.lap();\n            {M}("other");\n'),
    ('    let mut interreduction_clock = StageClock::new(options.diagnostics.measure_stages);\n',
     '    let mut interreduction_clock = StageClock::new(options.diagnostics.measure_stages);\n'
     f'    {M}("interreduction");\n'),
    ('    statistics.stages.interreduction = interreduction_clock.lap();\n',
     f'    statistics.stages.interreduction = interreduction_clock.lap();\n    {M}("other");\n'),
    ('    statistics.total = total_clock.elapsed();\n',
     f'    statistics.total = total_clock.elapsed();\n    {M}("end");\n    crate::phase_mark::dump();\n'),
]
REDUCTION = [
    ('    // Preprocessing bounds rows as it discovers them;',
     f'    {M}("symbolic");\n    // Preprocessing bounds rows as it discovers them;'),
    ('    stages.symbolic = clock.lap();\n',
     f'    stages.symbolic = clock.lap();\n    {M}("construction");\n'),
    ('    stages.construction = clock.lap();\n',
     f'    stages.construction = clock.lap();\n    {M}("other");\n'),
    ('    clock.lap();\n\n    // #1184', f'    clock.lap();\n    {M}("elimination");\n\n    // #1184'),
    ('    stages.elimination = clock.lap();\n',
     f'    stages.elimination = clock.lap();\n    {M}("extraction");\n'),
    ('    stages.extraction = clock.lap();\n',
     f'    stages.extraction = clock.lap();\n    {M}("other");\n'),
]


def edit(path, pairs):
    text = path.read_text()
    for old, new in pairs:
        assert text.count(old) == 1, (path, old)
        text = text.replace(old, new)
    path.write_text(text)


def main():
    root = pathlib.Path(sys.argv[1])
    shutil.copy(HERE / 'phase_mark.rs.in', root / 'src' / 'phase_mark.rs')
    lib = root / 'src' / 'lib.rs'
    text = lib.read_text()
    at = text.index('\npub mod ')
    lib.write_text(text[:at] + '\npub mod phase_mark;' + text[at:])
    edit(root / 'Cargo.toml', [('[dependencies]\n', '[dependencies]\nlibc = "0.2"\n')])
    edit(root / 'src' / 'grobner' / 'f4' / 'mod.rs', F4)
    edit(root / 'src' / 'grobner' / 'f4' / 'reduction.rs', REDUCTION)


if __name__ == '__main__':
    main()
