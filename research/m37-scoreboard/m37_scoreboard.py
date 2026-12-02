#!/usr/bin/env python3
"""M37's scoreboard (#1424, package A): job manifests, the score reader and the memory table.

    m37_scoreboard.py inputs   --panel PANEL --catalog CATALOG --out DIR [--times RECORDS ...]
    m37_scoreboard.py manifest --panel PANEL --inputs DIR --job probe|r-5|r-3|certified|extend|comparands \\
                               --zeebra BIN --zeebra-commit SHA --grobx BIN --grobx-gated BIN \\
                               --gated-patch SHA256 --agent ID [--profile release|release-fat] \\
                               [--split development|untouched] [--times RECORDS ...] > manifest.json
    m37_scoreboard.py extract  --job-dir DIR --inputs DIR --out RECORDS
    m37_scoreboard.py score    --panel PANEL RECORDS ... [--split development|untouched]
    m37_scoreboard.py memory   --panel PANEL RECORDS ... [--split development|untouched]

The plan is `docs/MILESTONE-PRIME-FIELD-THROUGHPUT.md`. The inputs, manifests, extraction and every
statistic are `research/m36-scoreboard/scoreboard.py`'s; this file holds what M37 changes: the arms,
the scores by field width, the reported field, the per-row target times and the memory table.
"""
import argparse
import json
import random
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'research' / 'm36-scoreboard'))
import scoreboard as sb  # noqa: E402

EXACT, GROBX_DEFAULT, GROBX_GATED, GROBX_CERTIFIED = sb.EXACT, sb.GROBX_DEFAULT, sb.GROBX_GATED, sb.GROBX_CERTIFIED
# No probabilistic Zeebra arm in M37 (plan §1): the timed jobs run the dispatcher and two grobx arms.
TIMED = [EXACT, GROBX_DEFAULT, GROBX_GATED]
JOBS = ('probe', 'r-5', 'r-3', 'certified', 'extend', 'comparands')

# Plan §1, as (label, what, Zeebra arm, grobx arm, field width, scored). Each is read at one width.
SCORES = [
    ('E31', 'exact, one worker, 31-bit primes; grobx random tests off (modified)', (EXACT, 1), (GROBX_GATED, 1), 31, True),
    ('E64', 'exact, one worker, 64-bit primes; grobx random tests off (modified)', (EXACT, 1), (GROBX_GATED, 1), 64, True),
    ('D31', 'exact against grobx default (probabilistic, no bound stated), 31-bit; reported', (EXACT, 1), (GROBX_DEFAULT, 1), 31, False),
    ('D64', 'exact against grobx default (probabilistic, no bound stated), 64-bit; reported', (EXACT, 1), (GROBX_DEFAULT, 1), 64, False),
    ('Q4b31', '16 workers, exact; grobx random tests off at one thread, 31-bit; reported', (EXACT, 16), (GROBX_GATED, 1), 31, False),
    ('Q4b64', '16 workers, exact; grobx random tests off at one thread, 64-bit; reported', (EXACT, 16), (GROBX_GATED, 1), 64, False),
    ('C31', 'exact, one worker; grobx-certified, 31-bit; reported', (EXACT, 1), (GROBX_CERTIFIED, 1), 31, False),
    ('C64', 'exact, one worker; grobx-certified, 64-bit; reported', (EXACT, 1), (GROBX_CERTIFIED, 1), 64, False),
]

# Plan §5's memory rows, at every scored field the panel holds them at.
MEMORY_ROWS = ('eco-13', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13', 'katsura-12')
MEMORY_GATE = 1.5                # plan §6, provisional until A's note fixes it
# Zeebra's library figure is `m34_matrix`'s `call_peak_rss_bytes`: the process high-water mark read
# when the call returns, before the digest renders the basis (#1294). It is the library's peak plus
# the parsed input and the process image. `peak_rss_bytes`, read at exit, also holds the rendered basis.
ZEEBRA_LIBRARY_KEY = 'call_peak_rss_bytes'
# A whole process: GNU time's `wait4` of the binary alone (`tools/bench-job`, #990), or the driver's
# own VmHWM at exit. Never `peak_rss_bytes`, the wrapper tree's upper bound.
PROCESS_KEYS = ('solver_peak_rss_bytes', 'kernel_peak_rss_bytes')
# grobx's like-for-like figure (#1476): the driver's high-water mark when grobx returned, which is
# what `ZEEBRA_LIBRARY_KEY` is on Zeebra's side. Its whole process also digests the basis (about 2.6x
# this figure on Katsura-12, Eco-13 and Chandrasekhar-H 13) or, before #1476, printed it (about 1.5x).
GROBX_CALL_KEY = 'call_peak_rss_bytes'


def scored(panel_rows):
    return [r for r in panel_rows if r.get('scored', True)]


def unscored(panel_rows):
    return [r for r in panel_rows if not r.get('scored', True)]


# ------------------------------------------------------------------------------------------------
# Scores.
# ------------------------------------------------------------------------------------------------

def score_all(records, panel_rows, draws=sb.bench_stats.DRAWS):
    """Every score of `SCORES` over the scored rows of its width, under M36's rule (`sb.read_score`)."""
    rows = sb.Rows(records)
    rng = random.Random(sb.SEED)
    results = {}
    for label, what, num, den, bits, _ in SCORES:
        num, den = sb.name(*num), sb.name(*den)
        subset = [r for r in scored(panel_rows) if r['bits'] == bits]
        present = {arm for r in subset for arm in rows.all[r['id']]}
        # Zeebra's one-worker arm is in most scores, so a score is read once both its arms have attempts.
        if num not in present or den not in present:
            results[label] = dict(unread=True, what=what, num=num, den=den, per_row={})
            continue
        results[label] = dict(sb.read_score(rows, subset, num, den, rng, draws), what=what, num=num, den=den)
    return results


def reported(rows, panel_rows, draws=sb.bench_stats.DRAWS):
    """{row id: {'gated', 'default', 'gated16': (kind, interval)}} for the rows no score reads."""
    out = {}
    for r in unscored(panel_rows):
        rid = r['id']
        out[rid] = {
            key: sb.row_ratio(rows, rid, sb.name(*num), sb.name(*den), seed=f'{sb.SEED}/{rid}/{key}', draws=draws)
            for key, num, den in (('gated', (EXACT, 1), (GROBX_GATED, 1)),
                                  ('default', (EXACT, 1), (GROBX_DEFAULT, 1)),
                                  ('gated16', (EXACT, 16), (GROBX_GATED, 1)))}
    return out


def median_seconds(samples):
    return statistics.median(r['call_ns'] / 1e9 for r in samples) if samples else None


def z0_targets(rows, panel_rows):
    """Per row: Zeebra's exact one-worker median and the Zeebra time at which `R` against the gated
    arm is 1.00, which is that arm's median (#1424 item 5). `factor` is the first over the second."""
    out = {}
    for r in panel_rows:
        zeebra = median_seconds(rows.ok[r['id']][sb.name(EXACT, 1)])
        target = median_seconds(rows.ok[r['id']][sb.name(GROBX_GATED, 1)])
        out[r['id']] = dict(zeebra_s=zeebra, target_s=target,
                            factor=zeebra / target if zeebra and target else None)
    return out


def cell(ratio):
    kind, ci = ratio
    if kind == 'incomplete':
        return 'incomplete'
    if kind == 'truncated':
        return f'< {sb.TRUNCATED_R}'
    return f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f})'


def seconds(value):
    return '—' if value is None else f'{value:.3f}'


def render(records, panel_rows, draws=sb.bench_stats.DRAWS):
    rows = sb.Rows(records)
    regime_of = {r['id']: r['regime'] for r in panel_rows}
    split_of = {r['id']: r['split'] for r in panel_rows}
    lines = [sb.render(score_all(records, panel_rows, draws), scored(panel_rows)), '',
             f'Scored: {", ".join(label for label, *_, s in SCORES if s)}. '
             f'Reported: {", ".join(label for label, *_, s in SCORES if not s)}.']
    lines += ['', '## Reported, not scored: KoalaBear', '',
              '| Row | Regime | `zeebra-exact@1` ÷ `grobx-gated@1` (95%) | ÷ `grobx@1` (95%) '
              '| `zeebra-exact@16` ÷ `grobx-gated@1` (95%) |', '|---|---|---|---|---|']
    table = reported(rows, panel_rows, draws)
    for rid, by in table.items():
        lines.append(f'| `{rid}` | {regime_of[rid]} | {cell(by["gated"])} | {cell(by["default"])} '
                     f'| {cell(by["gated16"])} |')
    if not table:
        lines.append('| — | | | | |')
    lines += ['', '## Z0 target times (#1424 item 5)', '',
              'The Zeebra one-worker time at which the ratio against `grobx-gated@1` is 1.00 is that '
              "arm's median on the row. *Factor* is Zeebra's median over it.", '',
              '| Row | Split | `zeebra-exact@1` median (s) | Zeebra time at R = 1.00 (s) | Factor |',
              '|---|---|--:|--:|--:|']
    for rid, t in z0_targets(rows, panel_rows).items():
        lines.append(f'| `{rid}` | {split_of[rid]} | {seconds(t["zeebra_s"])} | {seconds(t["target_s"])} '
                     f'| {seconds(t["factor"])} |')
    return '\n'.join(lines)


# ------------------------------------------------------------------------------------------------
# Memory.
# ------------------------------------------------------------------------------------------------

def process_peak(record):
    """(bytes, key) of an attempt's whole-process peak, or (None, None)."""
    for key in PROCESS_KEYS:
        if record.get(key):
            return record[key], key
    return None, None


def grobx_peak(record):
    """(bytes, key) of a grobx attempt's peak: at the call's return where the reply has it, else the
    whole process."""
    if record.get(GROBX_CALL_KEY):
        return record[GROBX_CALL_KEY], GROBX_CALL_KEY
    return process_peak(record)


def memory_table(records, panel_rows):
    """Plan §1's M per memory row: Zeebra's library peak over grobx's whole-process peak, each a
    median over the row's complete one-worker attempts. Peak memory does not depend on a neighbour's
    CPU use, so an attempt flagged as contaminated for timing is still a sample."""
    by = {}
    for r in records:
        if r['status'] == 'complete' and r.get('workers', 1) == 1:
            by.setdefault((r['id'], r['arm']), []).append(r)
    out = {}
    for row in scored(panel_rows):
        rid = row['id']
        if rid.split('@')[0] not in MEMORY_ROWS:
            continue
        zeebra, grobx = by.get((rid, EXACT), []), by.get((rid, GROBX_DEFAULT), [])
        library = [r[ZEEBRA_LIBRARY_KEY] for r in zeebra if r.get(ZEEBRA_LIBRARY_KEY)]
        z_process = [p for p, _ in map(process_peak, zeebra) if p]
        g_process = [(p, key) for p, key in map(grobx_peak, grobx) if p]
        med = lambda values: statistics.median(values) if values else None  # noqa: E731
        z, g = med(library), med([p for p, _ in g_process])
        out[rid] = dict(zeebra_library=z, zeebra_process=med(z_process), grobx_process=g,
                        ratio=z / g if z and g else None, n_zeebra=len(library), n_grobx=len(g_process),
                        grobx_basis=sorted({key for _, key in g_process}))
    return out


def mib(value):
    return '—' if value is None else f'{value / 2**20:.1f}'


def render_memory(table):
    lines = ['## Memory (plan §1 M, §6)', '',
             f'Zeebra library peak is `{ZEEBRA_LIBRARY_KEY}` from `zeebra-exact@1`\'s reply; a process '
             f'peak is `{PROCESS_KEYS[0]}` from the journal (GNU time), or the driver\'s `{PROCESS_KEYS[1]}` '
             'where a row names it. grobx\'s figure is the driver\'s peak when grobx returned where a '
             f'row names `{GROBX_CALL_KEY}`, else its process peak. Medians over complete attempts, MiB. '
             f'M is library ÷ grobx; {MEMORY_GATE} is provisional.', '',
             '| Row | Zeebra library | Zeebra process | grobx | M | Gate | n |',
             '|---|--:|--:|--:|--:|---|---|']
    for rid, row in table.items():
        ratio = row['ratio']
        gate = '—' if ratio is None else f'{"within" if ratio <= MEMORY_GATE else "above"} {MEMORY_GATE}'
        fallback = '' if row['grobx_basis'] in ([], [PROCESS_KEYS[0]]) else f' ({", ".join(row["grobx_basis"])})'
        lines.append(f'| `{rid}` | {mib(row["zeebra_library"])} | {mib(row["zeebra_process"])} '
                     f'| {mib(row["grobx_process"])} | {"—" if ratio is None else f"{ratio:.2f}"} | {gate} '
                     f'| {row["n_zeebra"]}/{row["n_grobx"]}{fallback} |')
    if not table:
        lines.append('| — | | | | | | |')
    return '\n'.join(lines)


# ------------------------------------------------------------------------------------------------
# Manifests and the command line.
# ------------------------------------------------------------------------------------------------

def manifest(a):
    """M36's manifest with M37's timed arms; the exact arm runs at 1 and 16 workers."""
    a.timed = TIMED
    return sb.manifest(a)


def split_rows(a):
    panel = sb.load_panel(a.panel)
    return [r for r in panel['rows'] if a.split is None or r['split'] == a.split]


def parser():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--panel', required=True)
    i.add_argument('--catalog', required=True)
    i.add_argument('--out', required=True)
    i.add_argument('--times', nargs='*')
    i.add_argument('--groebner-jl-launcher', nargs=2, metavar=('JULIA', 'DEPOT'),
                   help='also write OUT/groebner-jl.sh for this julia binary and depot')
    m = sub.add_parser('manifest')
    m.add_argument('--panel', required=True)
    m.add_argument('--inputs', required=True)
    m.add_argument('--job', required=True, choices=JOBS)
    m.add_argument('--zeebra', required=True)
    m.add_argument('--zeebra-commit', required=True)
    m.add_argument('--profile', default='release', choices=sorted(sb.PROFILES),
                   help='the cargo profile every Rust arm was built with (#1459, #1460)')
    m.add_argument('--exact', default='--engine adaptive')
    m.add_argument('--grobx', required=True)
    m.add_argument('--grobx-gated', required=True)
    m.add_argument('--gated-patch', required=True, help='sha256 of the #714 gate patch (#1332)')
    m.add_argument('--msolve', default=str(Path.home() / '.local/opt/zeebra-ext/bin/msolve'))
    m.add_argument('--groebner-jl', help='the launcher `inputs --groebner-jl-launcher` wrote; '
                                         'adds the Groebner.jl arms to the comparands job')
    m.add_argument('--times', nargs='*')
    m.add_argument('--split', choices=('development', 'untouched'),
                   help='restrict the job to one split of the panel')
    m.add_argument('--rows')
    m.add_argument('--reps', type=int)
    m.add_argument('--mode', default='publication', choices=('dev', 'publication'))
    m.add_argument('--issue', type=int, default=1424)
    m.add_argument('--agent', required=True)
    m.add_argument('--cpus', default='8-23')
    e = sub.add_parser('extract')
    e.add_argument('--job-dir', required=True)
    e.add_argument('--inputs', required=True)
    e.add_argument('--out', required=True)
    for name in ('score', 'memory'):
        s = sub.add_parser(name)
        s.add_argument('--panel', required=True)
        s.add_argument('records', nargs='+')
        s.add_argument('--split', choices=('development', 'untouched'))
    return p


def main():
    a = parser().parse_args()
    if a.cmd == 'inputs':
        rows = sb.write_inputs(sb.load_panel(a.panel), a.catalog, a.out, a.times)
        if a.groebner_jl_launcher:
            sb.write_groebner_jl_launcher(Path(a.out, 'groebner-jl.sh'), *a.groebner_jl_launcher)
        print(f'{len(rows)} rows -> {a.out}', file=sys.stderr)
    elif a.cmd == 'manifest':
        m = manifest(a)
        json.dump(m, sys.stdout, indent=1)
        print()
        attempts = sum(len(arm['instances']) * len(arm['workers']) for arm in m['arms']) * m['run']['repetitions']
        print(f'{a.job}: {len(m["instances"])} instances, {attempts} attempts', file=sys.stderr)
    elif a.cmd == 'extract':
        sb.extract(a)
    else:
        records = [r for path in a.records for r in sb.read_jsonl(path)]
        if a.cmd == 'score':
            print(render(records, split_rows(a)))
        else:
            print(render_memory(memory_table(records, split_rows(a))))


if __name__ == '__main__':
    main()
