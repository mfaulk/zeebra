#!/usr/bin/env python3
"""#1415: the re-count on current main, id-backed terms on and the basis returned as columns.

    recount.py sample --m34 M34_MATRIX --inputs DIR --cpu N [--runs 3] --out rss.jsonl
    recount.py census --study SIG_F4_STUDY --inputs DIR --cpu N --out counts.jsonl
    recount.py tables rss.jsonl[.gz] counts.jsonl[.gz]

`sample` runs the shipping route (`m34_matrix --engine adaptive --column-basis`, one worker) and the
forced signature engine with `--stages`, reading the solver's `VmRSS` every 20 ms with
`research/1272-m35-gap-profile/profile.py`'s sampler. `census` runs `sig_f4_study --id-terms
--tail-store` from a `research-reuse` build once a row: #1198's per-batch count. Every byte figure
`tables` prints from the census is a product of counted lengths and a `size_of`; only the columns
headed "sampled" are measurements.
"""
import argparse
import gzip
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '1272-m35-gap-profile'))
import profile as sampler  # noqa: E402

MIB = 2 ** 20
FIELDS = ['m31', 'w59']
ROWS = ['eco-13', 'gen-chandrasekhar-h-13', 'katsura-12']
COEFF = {'m31': 8, 'w59': 8}        # size_of::<F>(): both fields hold a u64
ENTRY = {'m31': 16, 'w59': 16}      # size_of::<(u32, F)>()
ID = 4                              # a stored term's monomial-table id (#1240)
ARMS = [
    ('adaptive', ['--engine', 'adaptive', '--workers', '1', '--column-basis']),
    ('sig', ['--engine', 'sig', '--workers', '1', '--column-basis', '--stages']),
]


def steps(field):
    """What one entry costs after each step, as (a reducer row's, a target's or finished row's).

    Step 1 splits columns from values, which removes padding only where `F` is wider than its
    column. Step 2 drops a reducer row's values. Step 3 narrows the column where the batch has at
    most 2^16 of them.
    """
    c, e = COEFF[field], ENTRY[field]
    return [
        ('1', lambda narrow: (4 + c, 4 + c)),
        ('2', lambda narrow: (e - c, e)),
        ('3', lambda narrow: (e - 2, e - 2) if narrow else (e, e)),
        ('1+2', lambda narrow: (4, 4 + c)),
        ('1+2+3', lambda narrow: (2, 2 + c) if narrow else (4, 4 + c)),
    ]


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f]


def record(inputs, field, row):
    return f'{inputs}/{field}/{row}/record.json'


def sample(a):
    with open(a.out, 'a') as out:
        for rnd in range(a.runs):
            for field in FIELDS:
                for row in ROWS:
                    for arm, flags in [x for x in ARMS if x[0] in a.arms]:
                        argv = [a.m34, '--catalog', record(a.inputs, field, row), '--id', f'{row}@{field}',
                                '--wall-s', '900'] + flags
                        stdout, wall, _, rc, series = sampler.run(argv, a.cpu, 960, 0.02)
                        reply = json.loads(stdout.strip().splitlines()[-1])
                        out.write(json.dumps(dict(row=row, field=field, arm=arm, round=rnd, rc=rc,
                                                  process_wall_s=round(wall, 3), rss_series=series,
                                                  reply=reply)) + '\n')
                        out.flush()
                        print(row, field, arm, rc, round(wall, 1), file=sys.stderr)


def census(a):
    with open(a.out, 'a') as out:
        for field in FIELDS:
            for row in ROWS:
                argv = [a.study, '--field', field, '--catalog', record(a.inputs, field, row),
                        '--name', f'{row}@{field}', '--engine', 'sigf4', '--workers', '1', '--wall-s', '1500',
                        '--digest-only', '--id-terms', '--tail-store']
                stdout, wall, _, rc, _ = sampler.run(argv, a.cpu, 1560)
                out.write(json.dumps(dict(row=row, field=field, rc=rc, process_wall_s=round(wall, 3),
                                          run=json.loads(stdout.strip().splitlines()[-1]))) + '\n')
                out.flush()
                print(row, field, rc, round(wall, 1), file=sys.stderr)


def span(xs):
    lo, hi = min(xs), max(xs)
    return f'{lo:,.0f}' if round(lo) == round(hi) else f'{lo:,.0f}–{hi:,.0f}'


def phases(r):
    """Resident MiB sampled before and inside final interreduction, and after the call.

    The call starts once the input is parsed (milliseconds on these rows) and final interreduction
    is its last stage, so the call's clock and that stage's split the series.
    """
    reply, series = r['reply'], r['rss_series']
    end = reply['call_ns'] / 1e9
    start = end - reply['counters']['interreduction_ns'] / 1e9
    before = [m for t, m in series if t < start]
    during = [m for t, m in series if start <= t <= end]
    after = [m for t, m in series if t > end]
    return max(before), max(during or before[-1:]), max(after or [0])


class Row:
    """One row's counted model: what each moment of the call holds, in bytes."""

    def __init__(self, r):
        run = r['run']
        self.field = r['field']
        self.coeff, self.entry = COEFF[self.field], ENTRY[self.field]
        self.s = s = run['statistics']
        self.batches = s['tail_store']
        self.terms = s['signature_basis_terms']
        self.per_term = ID + self.coeff
        assert run['id_terms'] and self.per_term * self.terms == s['signature_basis_term_bytes']
        # `Pending<N>` is a signature (4N + 4) and a 12-byte source. The statistic prices the
        # queue at its longest, which no moment after the last batch holds.
        n = int(r['row'].rsplit('-', 1)[1])
        self.queue = s['peak_pending'] * (4 * n + 16)
        # Signatures, syzygies and the monomial table, which id-backed terms index.
        self.tables = s['signature_metadata_bytes'] - self.queue
        self.matrix_entries = s['interreduction_nonzeros']
        self.matrix_columns = s['interreduction_columns']
        self.output_terms = run['basis_terms']
        # The returned `ColumnBasis`: one `(u32, F)` per term and one monomial per column.
        self.output = self.output_terms * self.entry + self.matrix_columns * 4 * n

    def now(self, narrow):
        return self.entry, self.entry

    def fixed(self, b):
        """The two pivot maps and one workspace: `batch_fixed_bytes` less the rows."""
        return 2 * 4 * b['columns'] + self.coeff * b['columns'] + 8 * ((b['columns'] + 63) // 64)

    def batch_moments(self, cost=None):
        """Per batch: (index, bytes at the charge's peak, bytes when its elements are stored)."""
        cost = cost or self.now
        before = 0
        for k, b in enumerate(self.batches):
            reducer, other = cost(b['columns'] <= 1 << 16)
            built = b['target_entries'] + b['reducer_entries']
            finished = (b['live_peak_bytes'] - self.fixed(b)) // self.entry - built
            rows = reducer * b['reducer_entries'] + other * b['target_entries']
            held = before * self.per_term + self.tables + self.queue + self.fixed(b)
            charge = held + rows + other * finished
            stored = held + rows + (b['basis_terms'] - before) * self.per_term
            yield k, charge, stored
            before = b['basis_terms']

    def signature(self, cost=None):
        return max((max(c, e), k) for k, c, e in self.batch_moments(cost))

    def matrix(self, cost=None):
        """The interreduction matrix. Step 2 does not apply: its rows are swept in place."""
        cost = cost or self.now
        return cost(self.matrix_columns <= 1 << 16)[1] * self.matrix_entries

    def build(self, cost=None):
        """Final interreduction once its matrix is built, the signature basis not yet released."""
        return self.terms * self.per_term + self.tables + self.matrix(cost)

    def sweep(self):
        """Its last moment. The sweep moves each matrix row into the output (#1342), so the
        returned basis is the whole of it beside the tables."""
        return self.tables + self.output

    def peak(self, cost=None):
        s, k = self.signature(cost)
        return max((s, f'batch {k + 1}'), (self.build(cost), 'interreduction, matrix built'),
                   (self.sweep(), 'interreduction, sweep done'))


def tables(a):
    runs = {}
    for r in load(a.rss):
        if r['reply']['status'] != 'complete':
            continue  # the forced-engine arm is refused by a build without research-sigf4
        runs.setdefault((r['row'], r['field'], r['arm']), []).append(r)
    counts = {(r['row'], r['field']): Row(r) for r in load(a.counts)}
    keys = [(row, field) for field in FIELDS for row in ROWS]
    name = lambda k: f'{k[0]}@{k[1]}'  # noqa: E731
    library, sig_phase = {}, {}
    for k in keys:
        adaptive, sig = runs[k + ('adaptive',)], runs[k + ('sig',)]
        assert len({r['reply']['basis_sha256'] for r in adaptive + sig}) == 1, k
        assert all(r['reply']['batches'] == len(counts[k].batches) for r in sig), k
        library[k] = [r['reply']['call_peak_rss_bytes'] / MIB for r in adaptive]
        sig_phase[k] = [phases(r) for r in sig]
    peak = {k: max(v) for k, v in library.items()}
    share = lambda k, cut: f'{cut / MIB:,.0f} ({100 * cut / MIB / peak[k]:.1f}%)'  # noqa: E731

    print('## The library\'s peak (sampled resident MiB; development mode)\n')
    print('| Row | runs | **library peak** (`--engine adaptive --column-basis`, at return) '
          '| forced signature engine: before interreduction | inside it | at return | lane batches of batches |')
    print('|---|---:|---:|---:|---:|---:|---:|')
    for k in keys:
        sig = runs[k + ('sig',)]
        ps = sig_phase[k]
        print(f"| {name(k)} | {len(library[k])} | **{span(library[k])}** | {span([p[0] for p in ps])} | "
              f"{span([p[1] for p in ps])} | {span([r['reply']['call_peak_rss_bytes'] / MIB for r in sig])} | "
              f"{sig[0]['reply']['lane_batches']} of {sig[0]['reply']['batches']} |")

    print('\n## What the call holds (counted bytes, MiB)\n')
    print('| Row | bytes per stored term | signature basis: terms | bytes | pending queue at its longest '
          '| signatures, syzygies and monomial table | interreduction matrix: entries | bytes '
          '| returned basis: terms | as a column basis |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for k in keys:
        row = counts[k]
        print(f"| {name(k)} | {row.per_term} | {row.terms:,} | {row.terms * row.per_term / MIB:,.0f} | "
              f"{row.queue / MIB:,.0f} | {row.tables / MIB:,.0f} | {row.matrix_entries:,} | "
              f"{row.matrix() / MIB:,.0f} | {row.output_terms:,} | {row.output / MIB:,.0f} |")

    print('\n## The three moments (counted MiB against sampled)\n')
    print('| Row | signature phase: its largest moment | batch | sampled before interreduction '
          '| interreduction, matrix built | sweep done | sampled inside interreduction '
          '| **counted peak** | **sampled library peak** | counted ÷ sampled |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for k in keys:
        row = counts[k]
        sig, b = row.signature()
        ps = sig_phase[k]
        print(f"| {name(k)} | {sig / MIB:,.0f} | {b + 1} of {len(row.batches)} | {span([p[0] for p in ps])} | "
              f"{row.build() / MIB:,.0f} | {row.sweep() / MIB:,.0f} | {span([p[1] for p in ps])} | "
              f"**{row.peak()[0] / MIB:,.0f}** | **{peak[k]:,.0f}** | {row.peak()[0] / MIB / peak[k]:.2f} |")

    print('\n## The batch at the signature phase\'s largest moment (counts; bytes in MiB)\n')
    print('| Row | batch | columns | reducer rows | reducer entries | target entries | basis before it '
          '| tables and queue | reducer block | **its coefficients** | share of the sampled peak |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for k in keys:
        row = counts[k]
        _, i = row.signature()
        b = row.batches[i]
        before = row.batches[i - 1]['basis_terms'] if i else 0
        dup = row.coeff * b['reducer_entries']
        print(f"| {name(k)} | {i + 1} | {b['columns']:,} | {b['reducers']:,} | {b['reducer_entries']:,} | "
              f"{b['target_entries']:,} | {before * row.per_term / MIB:,.0f} | "
              f"{(row.tables + row.queue) / MIB:,.0f} | {row.entry * b['reducer_entries'] / MIB:,.0f} | "
              f"**{dup / MIB:,.0f}** | {100 * dup / MIB / peak[k]:.1f}% |")

    print('\n## Batches and their columns (counts)\n')
    print('| Row | batches | widest batch | batches with at most 2^16 columns | interreduction columns |')
    print('|---|---:|---:|---:|---:|')
    for k in keys:
        bs = counts[k].batches
        print(f"| {name(k)} | {len(bs)} | {max(b['columns'] for b in bs):,} | "
              f"{sum(b['columns'] <= 1 << 16 for b in bs)} | {counts[k].matrix_columns:,} |")

    print('\n## What each step removes from the counted peak (MiB; share of the sampled library peak)\n')
    names = [n for n, _ in steps('w59')]
    print('| Row | counted peak | set by | ' + ' | '.join(f'step {n}' for n in names) + ' | then set by |')
    print('|---|---:|---|' + '---:|' * len(names) + '---|')
    verdict = {}
    for k in keys:
        row = counts[k]
        base, moment = row.peak()
        costs = [c for _, c in steps(k[1])]
        cuts = [base - row.peak(c)[0] for c in costs]
        verdict[k] = cuts[-1] / MIB / peak[k]
        print(f"| {name(k)} | {base / MIB:,.0f} | {moment} | " + ' | '.join(share(k, c) for c in cuts) +
              f' | {row.peak(costs[-1])[1]} |')

    print('\n## Go rule\n')
    for field in FIELDS:
        met = [row for row in ROWS if verdict[(row, field)] >= 0.20]
        print(f'- {field}: steps 1–3 count at least 20% of the sampled library peak on {len(met)} of '
              f'{len(ROWS)} rows ' + ', '.join(f'{row} {100 * verdict[(row, field)]:.1f}%' for row in ROWS))
    go = any(sum(verdict[(row, field)] >= 0.20 for row in ROWS) >= 2 for field in FIELDS)
    print(f"- **{'GO' if go else 'NO-GO'}**")

    print('\n## Every batch (counts; bytes in MiB)\n')
    print('| Row | batch | degree | columns | target entries | reducer entries | basis after '
          '| counted at the charge | counted with elements stored |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for k in keys:
        row = counts[k]
        for (i, charge, stored), b in zip(row.batch_moments(), row.batches):
            print(f"| {name(k)} | {i + 1} | {b['degree']} | {b['columns']:,} | {b['target_entries']:,} | "
                  f"{b['reducer_entries']:,} | {b['basis_terms'] * row.per_term / MIB:,.0f} | "
                  f"{charge / MIB:,.0f} | {stored / MIB:,.0f} |")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('sample')
    s.add_argument('--m34', required=True)
    s.add_argument('--runs', type=int, default=3)
    s.add_argument('--arms', nargs='+', default=[n for n, _ in ARMS])
    c = sub.add_parser('census')
    c.add_argument('--study', required=True)
    for x in (s, c):
        x.add_argument('--inputs', required=True)
        x.add_argument('--cpu', type=int, required=True)
        x.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('rss')
    t.add_argument('counts')
    a = p.parse_args()
    {'sample': sample, 'census': census, 'tables': tables}[a.cmd](a)


if __name__ == '__main__':
    main()
