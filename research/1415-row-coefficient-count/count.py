#!/usr/bin/env python3
"""#1415 step 1: row coefficients that duplicate a basis element's, counted on current main.

    count.py tables rss.jsonl[.gz] counts.jsonl[.gz]

Both files are `research/1272-m35-gap-profile/profile.py zeebra` records, as `run.sh` writes them.
`rss.jsonl` is the plain `research-sigf4` build sampled every 20 ms, three runs a row;
`counts.jsonl` is the `research-reuse` build run with `--tail-store`, one run a row. Every byte
figure printed from `counts.jsonl` is a product of counted lengths and a `size_of`; only the
columns headed "sampled" are measurements.
"""
import argparse
import gzip
import json

MIB = 2 ** 20
ENTRY = 16      # size_of::<(u32, F)>() at an 8-byte F: 4 + 8, padded to F's alignment
COEFF = 8       # size_of::<F>()
COLUMN = 4      # size_of::<u32>()
HASH = 8        # one additive hash per stored term; none under `--id-terms` (#1240)
NOW = (ENTRY, ENTRY)
VARIABLES = {'eco-13': 13, 'ch-13': 13, 'katsura-12': 12}
# What one entry costs after each step, as (a reducer row's, a target's or finished row's).
# Step 1 splits columns from values (4 + 8); step 2 drops a reducer row's values; step 3 narrows
# the column where the batch has at most 2^16 of them.
STEPS = [
    ('1', lambda narrow: (12, 12)),
    ('2', lambda narrow: (8, 16)),
    ('3', lambda narrow: (14, 14) if narrow else NOW),
    ('1+2', lambda narrow: (4, 12)),
    ('1+2+3', lambda narrow: (2, 10) if narrow else (4, 12)),
]
ALL = STEPS[-1][1]


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [r for r in map(json.loads, f) if r.get('run')]


def phases(r):
    """Resident MiB sampled before, during and after final interreduction, the call's last stage."""
    run, s, series = r['run'], r['run']['statistics'], r['rss_series']
    end = r['process_wall_s'] - (run['basis_m33_ns'] + run['render_ns']) / 1e9
    start = end - s['interreduction_ns'] / 1e9
    before = [m for t, m in series if t < start]
    during = [m for t, m in series if start <= t <= end]
    after = [m for t, m in series if t > end]
    return max(before), max(during or before[-1:]), max(after or [0])


def span(xs):
    lo, hi = min(xs), max(xs)
    return f'{lo:,.0f}' if round(lo) == round(hi) else f'{lo:,.0f}–{hi:,.0f}'


class Row:
    """One row's counted model: what each moment of the call holds, in bytes."""

    def __init__(self, record):
        run = record['run']
        self.s = s = run['statistics']
        self.batches = s['tail_store']
        self.terms = s['signature_basis_terms']
        self.per_term = s['signature_basis_term_bytes'] // self.terms
        assert self.per_term * self.terms == s['signature_basis_term_bytes']
        # The statistics count the hashes in both byte fields; here they stay with the terms.
        self.hash = 0 if run['id_terms'] else HASH
        metadata = s['signature_metadata_bytes'] - self.hash * self.terms
        # `Pending<N>` is a signature (4N + 4) and a 12-byte source. The statistic prices the
        # queue at its longest, which no moment after the last batch holds.
        n = VARIABLES[record['label'].split()[0]]
        assert run['basis_slot_bytes'] == (4 * n + COEFF + 7) // 8 * 8, 'a term is (Monomial<N>, F)'
        self.queue = s['peak_pending'] * (4 * n + 16)
        self.tables = metadata - self.queue
        self.matrix_entries = s['interreduction_nonzeros']
        self.matrix_columns = s['interreduction_columns']
        # The returned basis: one hash map a polynomial, 8 slots per 7 of usable capacity, each a
        # `(Monomial, F)` and a control byte, with one 16-byte control group past the end.
        self.output_terms = run['basis_terms']
        self.slot = run['basis_slot_bytes']
        slots = run['basis_map_capacity'] * 8 // 7
        self.output = slots * (self.slot + 1) + 16 * run['basis_elements']

    def batch_moments(self, cost=lambda narrow: NOW):
        """Per batch: (index, bytes at the charge's peak, bytes when its elements are stored).

        The first is the basis before the batch plus what the batch charged its live budget, the
        charge's rows repriced by `cost`. The second is the moment `finish_batch` returns: the new
        elements are stored (their hashes are not yet) and the batch's rows as built are still
        held. Both price the pending queue at its longest, whichever batch that was: an upper
        bound on every batch but one.
        """
        before = 0
        for k, b in enumerate(self.batches):
            reducer, other = cost(b['columns'] <= 1 << 16)
            built = b['target_entries'] + b['reducer_entries']
            finished = (b['live_peak_bytes'] - self.fixed(b)) // ENTRY - built
            rows = reducer * b['reducer_entries'] + other * b['target_entries']
            held = before * self.per_term + self.tables + self.queue + self.fixed(b)
            charge = held + rows + other * finished
            stored = held + rows + (b['basis_terms'] - before) * (self.per_term - self.hash)
            yield k, charge, stored
            before = b['basis_terms']

    @staticmethod
    def fixed(b):
        """The two pivot maps and one workspace: `batch_fixed_bytes` less the rows."""
        return 2 * COLUMN * b['columns'] + COEFF * b['columns'] + 8 * ((b['columns'] + 63) // 64)

    def signature(self, cost=lambda narrow: NOW):
        return max((max(c, e), k) for k, c, e in self.batch_moments(cost))

    def matrix(self, cost=lambda narrow: NOW):
        """The interreduction matrix. Its rows keep their values at every step: the basis they
        would read is released before the sweep (#1293), so step 2 has nothing to read there."""
        return cost(self.matrix_columns <= 1 << 16)[1] * self.matrix_entries

    def build(self, cost=lambda narrow: NOW):
        """Final interreduction once its matrix is built, the signature basis not yet released."""
        return self.terms * self.per_term + self.tables + self.matrix(cost)

    def sweep(self, cost=lambda narrow: NOW, flat=False):
        """Its last moment: the matrix and the whole returned basis, the signature basis released.
        `flat` prices the output at one slot a term, a vector of terms and no table (#1342)."""
        output = self.output_terms * self.slot if flat else self.output
        return self.tables + self.matrix(cost) + output

    def peak(self, cost=lambda narrow: NOW, flat=False):
        """(bytes, which moment)."""
        s, k = self.signature(cost)
        return max((s, f'batch {k + 1}'), (self.build(cost), 'interreduction, matrix built'),
                   (self.sweep(cost, flat), 'interreduction, sweep done'))


def tables(a):
    rss = {}
    for r in load(a.rss):
        rss.setdefault(r['label'], []).append(r)
    counts = {r['label']: Row(r) for r in load(a.counts)}
    for label, row in counts.items():
        for r in rss[label]:
            keys = ('signature_basis_terms', 'interreduction_nonzeros', 'claim_peak_live_bytes', 'batches')
            assert all(r['run']['statistics'][k] == row.s[k] for k in keys), label
    measured = {label: [phases(r) for r in runs] for label, runs in rss.items()}
    library = {label: max(max(b, d) for b, d, _ in ps) for label, ps in measured.items()}
    share = lambda label, cut: f'{cut / MIB:,.0f} ({100 * cut / MIB / library[label]:.1f}%)'  # noqa: E731

    print('## The library\'s peak (sampled resident MiB; development mode)\n')
    print('| Row | runs | basis terms | peak before interreduction | peak inside it | **library peak** '
          '| bytes per basis term | after the call (harness digest) | process high-water mark |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, ps in measured.items():
        row = counts[label]
        hwm = [r['run']['peak_rss_bytes'] / MIB for r in rss[label]]
        print(f"| {label} | {len(ps)} | {row.terms:,} | {span([p[0] for p in ps])} | {span([p[1] for p in ps])} | "
              f"**{span([max(p[0], p[1]) for p in ps])}** | {library[label] * MIB / row.terms:.0f} | "
              f"{span([p[2] for p in ps])} | {span(hwm)} |")

    print('\n## What the call holds (counted bytes, MiB)\n')
    print('| Row | bytes per stored term | signature basis | pending queue at its longest '
          '| signatures, syzygies and monomial table | largest batch charge '
          '| interreduction matrix: rows | entries | at 16 B | returned basis: terms | its maps (bytes per term) '
          '| as a vector of terms |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        s = row.s
        print(f"| {label} | {row.per_term} | {row.terms * row.per_term / MIB:,.0f} | {row.queue / MIB:,.0f} | "
              f"{row.tables / MIB:,.0f} | "
              f"{s['claim_peak_live_bytes'] / MIB:,.0f} | {s['interreduction_rows']:,} | {row.matrix_entries:,} | "
              f"{row.matrix() / MIB:,.0f} | {row.output_terms:,} | {row.output / MIB:,.0f} "
              f"({row.output / row.output_terms:.0f}) | {row.output_terms * row.slot / MIB:,.0f} |")

    print('\n## The three moments (counted MiB against sampled)\n')
    print('| Row | signature phase: its largest moment | batch | sampled before interreduction '
          '| interreduction, matrix built | interreduction, sweep done | sampled inside interreduction '
          '| **counted peak** | **sampled peak** |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        sig, k = row.signature()
        ps = measured[label]
        print(f"| {label} | {sig / MIB:,.0f} | {k + 1} of {len(row.batches)} | {span([p[0] for p in ps])} | "
              f"{row.build() / MIB:,.0f} | {row.sweep() / MIB:,.0f} | {span([p[1] for p in ps])} | "
              f"**{row.peak()[0] / MIB:,.0f}** | **{library[label]:,.0f}** |")

    print('\n## Batches and their columns (counts)\n')
    print('| Row | batches | widest batch | batches with at most 2^16 columns | share | share of row entries '
          '| interreduction columns |')
    print('|---|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        bs = row.batches
        narrow = [b for b in bs if b['columns'] <= 1 << 16]
        entries = lambda xs: sum(b['target_entries'] + b['reducer_entries'] for b in xs)  # noqa: E731
        print(f"| {label} | {len(bs)} | {max(b['columns'] for b in bs):,} | {len(narrow)} | "
              f"{100 * len(narrow) / len(bs):.0f}% | {100 * entries(narrow) / entries(bs):.0f}% | "
              f"{row.matrix_columns:,} |")

    print('\n## Duplicated coefficients (counts; bytes in MiB)\n')
    print('| Row | signature phase\'s largest moment: batch | columns | target entries | reducer rows '
          '| reducer entries | reducer block at 16 B | **its coefficients (8 B each)** | largest reducer block '
          '| reducer entries, all batches | interreduction: seed rows | reducer multiples '
          '| **matrix coefficients** |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        s = row.s
        _, k = row.signature()
        b = row.batches[k]
        largest = max(x['reducer_entries'] for x in row.batches)
        print(f"| {label} | {k + 1} | {b['columns']:,} | {b['target_entries']:,} | {b['reducers']:,} | "
              f"{b['reducer_entries']:,} | {ENTRY * b['reducer_entries'] / MIB:,.0f} | "
              f"**{COEFF * b['reducer_entries'] / MIB:,.0f}** | {ENTRY * largest / MIB:,.0f} | "
              f"{sum(x['reducer_entries'] for x in row.batches):,} | {s['reduced_basis_elements']:,} | "
              f"{s['interreduction_rows'] - s['reduced_basis_elements']:,} | "
              f"**{COEFF * row.matrix_entries / MIB:,.0f}** |")

    print('\n## What each step removes from the counted peak (MiB; share of the sampled library peak)\n')
    print('| Row | counted peak | set by | ' + ' | '.join(f'step {name}' for name, _ in STEPS) +
          ' | then set by |')
    print('|---|---:|---|' + '---:|' * len(STEPS) + '---|')
    for label, row in counts.items():
        base, moment = row.peak()
        cells = [share(label, base - row.peak(cost)[0]) for _, cost in STEPS]
        print(f"| {label} | {base / MIB:,.0f} | {moment} | " + ' | '.join(cells) + f' | {row.peak(ALL)[1]} |')

    print('\n## Steps 1–3 by moment, and with the output as a vector of terms (counted MiB)\n')
    print('| Row | signature phase: now | steps 1–3 | matrix built: now | steps 1 and 3 | sweep done: now '
          '| steps 1 and 3 | vector output | vector output, steps 1 and 3 '
          '| cut by steps 1–3 if the signature phase alone set the peak '
          '| cut by a vector output alone | cut by both |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        base = row.peak()[0]
        sig = row.signature()[0]
        print(f"| {label} | {sig / MIB:,.0f} | {row.signature(ALL)[0] / MIB:,.0f} | {row.build() / MIB:,.0f} | "
              f"{row.build(ALL) / MIB:,.0f} | {row.sweep() / MIB:,.0f} | {row.sweep(ALL) / MIB:,.0f} | "
              f"{row.sweep(flat=True) / MIB:,.0f} | {row.sweep(ALL, flat=True) / MIB:,.0f} | "
              f"{share(label, sig - row.signature(ALL)[0])} | "
              f"{share(label, base - row.peak(flat=True)[0])} | {share(label, base - row.peak(ALL, flat=True)[0])} |")

    print('\n## Every batch (counts; bytes in MiB)\n')
    print('| Row | batch | degree | columns | target entries | reducer entries | charge | basis after '
          '| counted at the charge | counted with elements stored |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for label, row in counts.items():
        for (k, charge, stored), b in zip(row.batch_moments(), row.batches):
            print(f"| {label} | {k + 1} | {b['degree']} | {b['columns']:,} | {b['target_entries']:,} | "
                  f"{b['reducer_entries']:,} | {b['live_peak_bytes'] / MIB:,.0f} | "
                  f"{b['basis_terms'] * row.per_term / MIB:,.0f} | {charge / MIB:,.0f} | {stored / MIB:,.0f} |")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    t = sub.add_parser('tables')
    t.add_argument('rss')
    t.add_argument('counts')
    tables(p.parse_args())


if __name__ == '__main__':
    main()
