#!/usr/bin/env python3
"""Elimination by term from 1 to 8 workers against grobx (#1973): the plan and the tables.

    scaling.py plan --placement laptop|one-ccd|two-ccd [--workers 1,2,4,8] --bin DIR --matrix BIN
                    --team BIN --grobx BIN --inputs DIR --commit SHA --agent ID
                    [--row ROW ...] [--mode publication|dev] [--wall-s S] [--budget-s S] > manifest.json
    scaling.py tables records.jsonl.gz
    scaling.py --self-test

Everything a run needs is #1970's: `plan` is `../1970-31bit-reattribution/manifest.py`'s job with
this study's rows, field (2^31 - 1) and worker ladder, `manifest.py check` validates it,
`run.py` runs it by direct invocation on macOS, and `tables.py extract` reads a bench-job journal
into records. Only the tables here are new.

A placement is the CPUs an attempt of w workers takes, `bench-job` giving it the first w of
`run.cpus`:

| `--placement` | `run.cpus` | Rows |
|---|---|---|
| `laptop` | not used (`run.py` pins nothing) | planted MQ-16 and MQ-20 |
| `one-ccd` | `8-15`: every count on CCD 1 of the bench host | planted MQ-20, dense MQ-14 |
| `two-ccd` | one count a manifest, half on CCD 1 and half on CCD 2: `8,16`, `8-9,16-17`, `8-11,16-19` | the same |

The tables set the signature engine's elimination clocks under `--engine sig --stages` beside
grobx's round clocks at each count, and decompose the gap. A figure is the median over a cell's
samples, as in #1970's tables.
"""
import argparse
import collections
import importlib.util
import json
import pathlib
import sys
import tempfile
import types

HERE = pathlib.Path(__file__).resolve().parent
BASE = HERE.parent / '1970-31bit-reattribution'


def _load(name):
    """A module of #1970's harness, under a name of its own."""
    spec = importlib.util.spec_from_file_location(f'reattribution_{name}', BASE / f'{name}.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


tables = _load('tables')

ISSUE = 1973
FIELD = 'm31'
ROWS = {'laptop': ('mq-dense-16-s16', 'mq-dense-20-s20'),
        'one-ccd': ('mq-dense-20-s20', 'mq-full-14-s0'),
        'two-ccd': ('mq-dense-20-s20', 'mq-full-14-s0')}
LADDER = (1, 2, 4, 8)
# Two CCDs of the bench host, half of an attempt's workers on each; one count a manifest, since
# an attempt takes the first w CPUs of `run.cpus`.
TWO_CCD = {2: '8,16', 4: '8-9,16-17', 8: '8-11,16-19'}
# The issue's 5%: under that share of the 8-worker gap a term is closed.
CLOSED = 0.05

# The parts of `counters.elimination_ns`, in the order a batch runs them. `serial` has no clock of
# its own: it is the elimination clock less every part that has one.
PARTS = ('setup', 'phase_a', 'cascade', 'promoted', 'prereduce', 'serial', 'settle')
PART_LABEL = {
    'setup': 'setup (`elimination_setup_ns`), calling thread',
    'phase_a': 'phase A (`claim_phase_a_ns`), team',
    'cascade': 'cascade (`claim_cascade_ns`), team',
    'promoted': 'redo: promoted rows (`claim_promoted_ns`)',
    'prereduce': 'redo: its parallel pass (`elimination_prereduce_ns`)',
    'serial': 'serial pass (no clock: the rest)',
    'settle': 'settle (`elimination_settle_ns`), calling thread',
}
CLOCK = {'setup': 'elimination_setup_ns', 'phase_a': 'claim_phase_a_ns', 'cascade': 'claim_cascade_ns',
         'promoted': 'claim_promoted_ns', 'prereduce': 'elimination_prereduce_ns',
         'settle': 'elimination_settle_ns'}
COUNTS = {'discarded': 'claim_discarded_products', 'fallbacks': 'claim_promotion_fallbacks',
          'kept': 'claim_promotion_kept', 'ranked': 'claim_promotion_ranked',
          'announcement_waits': 'claim_announcement_waits', 'final_waits': 'claim_final_waits',
          'small_team': 'small_team_batches'}


def elimination_terms(reply):
    """A `sig --stages` reply's elimination clock by part, in seconds, and the cascade's counts."""
    c = reply['counters']
    out = {part: c[key] / 1e9 for part, key in CLOCK.items()}
    out['serial'] = c['elimination_ns'] / 1e9 - sum(out.values())
    out.update({name: c[key] for name, key in COUNTS.items()})
    return out


def band_degrees(reply):
    """The degrees of the batches a band swept, inferred: the reply has no per-batch band flag,
    but `band_rows` is the sum of those batches' targets (`selected`), so when exactly one set of
    batches sums to it, that set is the answer. None when no set or more than one does."""
    batches = [(b['degree'], b['selected']) for b in reply.get('signature_batches', []) if b['selected']]
    want, found = reply.get('band_rows', 0), []
    if len(batches) > 16:
        return None
    for mask in range(1 << len(batches)):
        chosen = [b for k, b in enumerate(batches) if mask >> k & 1]
        if sum(n for _, n in chosen) == want:
            found.append(sorted(d for d, _ in chosen))
    return found[0] if len(found) == 1 else None


def zeebra_cell(R, field, row, workers, kind='sig'):
    """Per-key medians of a cell's staged replies: #1970's terms and the parts above."""
    replies = [r['reply'] for r in R.of(field, row, workers, kind) if r['reply'].get('counters')]
    if not replies:
        return None
    return tables.median_terms([dict(tables.zeebra_terms(r), **elimination_terms(r)) for r in replies])


def by_degree(R, field, row, workers):
    """{degree: (Zeebra's median elimination seconds, grobx's median reduce + backsub seconds,
    grobx's charges, whether grobx's rounds there ran in bands)}."""
    z, g = collections.defaultdict(list), collections.defaultdict(list)
    charges, bands = {}, {}
    for r in R.of(field, row, workers, 'sig'):
        per = collections.Counter()
        for b in r['reply'].get('signature_batches', []):
            per[b['degree']] += b['elimination_ns'] / 1e9
        for degree, seconds in per.items():
            z[degree].append(seconds)
    for r in R.of(field, row, workers, 'grobx'):
        if not r['reply'].get('report'):
            continue
        per, count = collections.Counter(), collections.Counter()
        for run in tables.parse_report(r['reply']['report'])['runs']:
            for rnd in run['rounds']:
                per[rnd['degree']] += rnd['reduce'] + rnd['backsub']
                count[rnd['degree']] += rnd['subtracted']
                bands[rnd['degree']] = bands.get(rnd['degree'], True) and bool(rnd['bands'])
        for degree, seconds in per.items():
            g[degree].append(seconds)
            charges[degree] = count[degree]
    return {d: (tables.med(z.get(d, [])), tables.med(g.get(d, [])), charges.get(d), bands.get(d))
            for d in sorted(set(z) | set(g))}


def elimination_excess(z1, g1, z, g):
    """Zeebra's elimination less grobx's at one count, in seconds, as four terms that sum to it.

    grobx's elimination is reduce + backsub + decode; it has no setup clock, so setup is all
    excess. The passes' excess is split at grobx's own speedup s = its passes at this count over
    its passes at one worker: `kernel`, the one-worker gap carried at s, and `deficit`, what
    Zeebra's passes take beyond their one-worker time scaled by s."""
    s = g['passes'] / g1['passes']
    return {'setup': z['setup'], 'settle': z['settle'] - g['settle'],
            'kernel': (z1['passes'] - g1['passes']) * s, 'deficit': z['passes'] - z1['passes'] * s}


def ratio_growth(z1, g1, z, g):
    """{term: its part of (staged call ÷ grobx's call) at this count less the same at one worker}.

    The ratio is the sum over Zeebra's terms of term ÷ grobx's call, so the parts sum to the
    growth. A term that shortens as grobx's whole call does contributes nothing; the passes are
    split as in `elimination_excess`, `passes_at_grobx` being what they would contribute if they
    shortened exactly as grobx's passes do."""
    out = {t: z[t] / g['call'] - z1[t] / g1['call'] for t in tables.TERMS if t != 'passes'}
    s = g['passes'] / g1['passes']
    out['deficit'] = (z['passes'] - z1['passes'] * s) / g['call']
    out['passes_at_grobx'] = z1['passes'] * (s / g['call'] - 1 / g1['call'])
    return out


def speedup(a, b):
    return '–' if not (a and b) else f'{a / b:.2f}'


def secs(x):
    return '–' if x is None else f'{x:.3f}'


def share(x, whole):
    return '–' if not whole or x is None else f'{100 * x / whole:.1f}%'


# ------------------------------------------------------------------------------------------------
# Tables.
# ------------------------------------------------------------------------------------------------

def header(R, out):
    sources = collections.Counter(r['source'] for r in R.all)
    out += ['# Elimination by term from 1 to 8 workers against grobx (#1973)', '',
            'Generated by `scaling.py tables records.jsonl.gz`; do not edit by hand.', '']
    if set(sources) == {'laptop'}:
        loads = [r['load1'] for r in R.all if r.get('load1') is not None]
        out += ['**Development figures.** Every attempt ran by direct invocation (#1970\'s `run.py`) '
                'on a shared, unpinned laptop' + (f' at a one-minute load of {min(loads):.1f}–{max(loads):.1f}'
                                                  if loads else '') +
                '; no figure here is a pinned read, and none transfers to the bench host.', '']
    out += ['Sources: ' + ', '.join(f'`{s}` ({n} attempts)' for s, n in sorted(sources.items()))
            + '. Dropped: ' + (', '.join(f'{v} {k}' for k, v in sorted(R.dropped.items())) or 'none')
            + '.', '']
    if any('waited_s' in r for r in R.all):
        waits = [r['waited_s'] for r in R.all if r.get('waited_s')]
        out += ['A flagged attempt is one `run.py --no-compiler` found another session\'s `rustc` '
                'running beside at 5% or more of its looks, or at any look before that share was '
                'the rule; its cell was tried again. '
                f'{len(waits)} attempts waited for a compiler to finish before starting'
                + (f', {sum(waits) / 60:.0f} minutes in all' if waits else '') + '.', '']
    versions = sorted({f"{r['reply'].get('version')} `{str(r['reply'].get('revision'))[:8]}`"
                       for r in R.all if r['kind'] == 'grobx' and r['reply'].get('version')})
    out += [f"grobx: {', '.join(versions) or '–'}, `exact_reduction`, at the same thread count. A "
            'sample is a complete, unflagged attempt; a figure is the median over a cell\'s samples, '
            'each term\'s own, so a column of terms may differ from its total in the last digit.', '']


def cells(R):
    """{(field, row): {workers: (Zeebra's staged medians, grobx's)}} where both engines have samples."""
    out = {}
    for field, row in R.cells:
        per = {}
        for w in R.workers:
            z, g = zeebra_cell(R, field, row, w), R.grobx(field, row, w)
            if z and g:
                per[w] = (z, g)
        if per:
            out[(field, row)] = per
    return out


def term_table(C, out):
    out += ['## 3. Elimination by term and worker count', '',
            'Zeebra: the staged arm\'s `counters`, seconds. The reply has a clock for setup, for the '
            'parallel cascade\'s phase A and its cascade pass (both zero at one worker, where the '
            'batch runs the serial pass), for the rows a batch promotes (`claim_promoted_ns`), for '
            'the parallel pass of a batch redone after a promotion (`elimination_prereduce_ns`) and '
            'for settle. The serial pass has none: it is `elimination_ns` less the others, which at '
            'one worker is the whole pass and above one worker is the serial redo of a batch the '
            'cascade abandoned, with whatever no clock names. "The passes" is elimination less setup '
            'and settle, #1970\'s term. grobx: its rounds\' reduce and backsub; its encode and decode '
            'are shown beside setup and settle, which is where they sit in a round. A speedup is the '
            'term\'s seconds at the smaller count over the larger; a part that exists only on a '
            'team, or means something else at one worker, has none from one worker.', '']
    for (field, row), per in C.items():
        ws = sorted(per)
        steps = list(zip(ws, ws[1:])) + ([(ws[0], ws[-1])] if len(ws) > 2 else [])
        out += [f'### {tables.name(field, row)}', '',
                '| Term | ' + ' | '.join(f'{w} w (s)' for w in ws) + ' | '
                + ' | '.join(f'{a}→{b}' for a, b in steps) + f' | of elimination at {ws[-1]} |',
                '|---|' + '--:|' * (len(ws) + len(steps) + 1)]

        def line(label, get, whole, team_only=False):
            # A team-only part means something else at one worker: no speedup from there.
            v = {w: get(*per[w]) for w in ws}
            out.append(f'| {label} | ' + ' | '.join(secs(v[w]) for w in ws) + ' | '
                       + ' | '.join('–' if team_only and a == 1 else speedup(v[a], v[b])
                                    for a, b in steps)
                       + f' | {share(v[ws[-1]], whole)} |')

        z_last, g_last = per[ws[-1]]
        g_elim = g_last['passes'] + g_last['settle']
        line('**Zeebra elimination**', lambda z, g: z['elimination'], z_last['elimination'])
        for part in PARTS:
            line(PART_LABEL[part], lambda z, g, part=part: z[part], z_last['elimination'],
                 team_only=part not in ('setup', 'settle'))
        line('the passes (elimination less setup and settle)', lambda z, g: z['passes'],
             z_last['elimination'])
        line('**grobx reduce + backsub + decode**', lambda z, g: g['passes'] + g['settle'], g_elim)
        line('grobx reduce', lambda z, g: g['clock_reduce'], g_elim)
        line('grobx backsub', lambda z, g: g['clock_backsub'], g_elim)
        line('grobx decode', lambda z, g: g['clock_decode'], g_elim)
        line('grobx encode (in its symbolic term)', lambda z, g: g['clock_encode'], g_elim)
        line('Zeebra staged call', lambda z, g: z['call'], None)
        line('grobx call', lambda z, g: g['call'], None)
        out.append('')


def count_table(R, C, out):
    out += ['## 4. Products, throughput and the band', '',
            'The reply counts products once for the whole elimination '
            '(`counters.coefficient_products`), so a rate exists for elimination and for the passes '
            'together, and **not for phase A, the cascade or the redo separately**. Products the '
            'cascade spent on a batch it then abandoned are `claim_discarded_products`, outside the '
            'count. `band_rows` is the target rows of the batches a band swept, as a share of the '
            'targets: rows, not products. **The share of products in band rounds is not in the '
            'reply**; it needs the retired `research-lane-census` (last at `6f22e1e7`) or a replay '
            'of the batches (#1952). grobx\'s report says which rounds ran in bands, shown as a '
            'share of its charges. What can be inferred: `band_rows` is a sum of whole batches\' '
            'targets, and where exactly one set of batches sums to it those are the batches a band '
            'swept ("band batches, by degree"); grobx\'s charges at those degrees, as a share of all '
            'its charges, then stand for the products in them where §1 finds the work equal.', '',
            '| Row | Workers | Zeebra products (M) | ÷ grobx charges | discarded (M) | batches redone / '
            'kept / ranked | announcement / final waits | target rows in a band | lane batches | '
            'small-team batches | Zeebra G products/s, elimination | the passes | grobx G charges/s, '
            'reduce + backsub | Zeebra ÷ grobx, passes per product | grobx charges in band rounds | '
            'Zeebra band batches, by degree (inferred) | grobx charges at those degrees |',
            '|---|--:|--:|--:|--:|---|---|--:|---|--:|--:|--:|--:|--:|--:|---|--:|']
    for (field, row), per in C.items():
        for w, (z, g) in sorted(per.items()):
            zp, gp = z['passes'] / z['products'], g['passes'] / g['products']
            sets = {tuple(d) if d is not None else None
                    for d in (band_degrees(r['reply']) for r in R.of(field, row, w, 'sig'))}
            degrees = sets.pop() if len(sets) == 1 else None
            if degrees is None:
                banded = '– | –'
            else:
                per_degree = by_degree(R, field, row, w)
                inside = sum(per_degree[d][2] or 0 for d in degrees if d in per_degree)
                banded = f"{', '.join(map(str, degrees)) or 'none'} | {share(inside, g['products'])}"
            out.append(
                f"| {tables.name(field, row)} | {w} | {tables.millions(z['products'])} | "
                f"{z['products'] / g['products']:.3f} | {tables.millions(z['discarded'])} | "
                f"{z['fallbacks']:.0f} / {z['kept']:.0f} / {z['ranked']:.0f} | "
                f"{z['announcement_waits']:,.0f} / {z['final_waits']:,.0f} | "
                f"{z['band_rows']:,.0f} of {z['targets']:,.0f} ({share(z['band_rows'], z['targets'])}) | "
                f"{z['lane_batches']:.0f} of {z['batches']:.0f} | {z['small_team']:.0f} | "
                f"{z['products'] / z['elimination'] / 1e9:.2f} | {1 / zp / 1e9:.2f} | {1 / gp / 1e9:.2f} | "
                f"{zp / gp:.3f} | {share(g['band_products'], g['products'])} | {banded} |")
    out.append('')


def degree_table(R, C, out):
    out += ['## 5. Elimination by degree and worker count', '',
            'Zeebra: its batches\' `elimination_ns` at a degree (setup and settle included). grobx: '
            'its rounds\' reduce + backsub there, and whether they ran in bands. The reply has no '
            'per-batch band flag, product count or pass clock. A degree under 1% of both engines\' '
            'one-worker elimination is left out.', '']
    for (field, row), per in C.items():
        ws = sorted(per)
        degrees = {w: by_degree(R, field, row, w) for w in ws}
        base = degrees[ws[0]]
        floor = 0.01 * max(sum(v[0] or 0 for v in base.values()), sum(v[1] or 0 for v in base.values()))
        out += [f'### {tables.name(field, row)}', '',
                '| Degree | grobx charges (M), bands | Engine | ' + ' | '.join(f'{w} w (s)' for w in ws)
                + f' | {ws[0]}→{ws[-1]} |', '|--:|---|---|' + '--:|' * (len(ws) + 1)]
        for d, (z0, g0, charges, bands) in base.items():
            if max(z0 or 0, g0 or 0) < floor:
                continue
            zs = [degrees[w].get(d, (None,) * 4)[0] for w in ws]
            gs = [degrees[w].get(d, (None,) * 4)[1] for w in ws]
            about = f"{tables.millions(charges)}, {'yes' if bands else 'no'}"
            out.append(f'| {d} | {about} | Zeebra | ' + ' | '.join(map(secs, zs))
                       + f' | {speedup(zs[0], zs[-1])} |')
            out.append(f'| {d} | | grobx | ' + ' | '.join(map(secs, gs))
                       + f' | {speedup(gs[0], gs[-1])} |')
            out.append(f'| {d} | | Zeebra ÷ grobx | '
                       + ' | '.join(speedup(a, b) for a, b in zip(zs, gs)) + ' | |')
        out.append('')


def gap_table(C, out):
    out += ['## 6. The gap at each count, and what its growth is made of', '',
            'The gap is the staged call less grobx\'s. **6a** gives each term\'s excess over '
            'grobx\'s term (#1970\'s mapping: grobx has no setup clock, so setup is all excess) as '
            'seconds and as a share of that count\'s gap. **6b** splits elimination\'s excess four '
            'ways that sum to it: setup; settle less grobx\'s decode; the one-worker gap of the '
            'passes carried at grobx\'s own speedup; and the passes\' scaling deficit, what they take '
            'beyond their one-worker time shortened as grobx\'s passes shorten. **6c** decomposes '
            'the growth of the ratio: staged call ÷ grobx\'s call is the sum of Zeebra\'s terms over '
            'grobx\'s call, so each term\'s part of (ratio at w − ratio at 1) is its seconds over '
            'grobx\'s call at w less the same at one worker, and the parts sum to the growth. A term '
            'that shortens as grobx\'s whole call does contributes nothing. The passes are split '
            'into what they would contribute shortening exactly as grobx\'s passes do, and their '
            f'deficit. The issue closes a term under {CLOSED:.0%} of the 8-worker gap.', '']
    verdicts = []
    for (field, row), per in C.items():
        ws = sorted(per)
        z1, g1 = per[ws[0]]
        out += [f'### {tables.name(field, row)}', '', '**6a. Terms of the call.**', '',
                '| Term | ' + ' | '.join(f'{w} w: excess (s) | of the gap' for w in ws) + ' |',
                '|---|' + '--:|--:|' * len(ws)]
        for t in tables.TERMS:
            row_ = []
            for w in ws:
                excess, part = tables.gap_shares(*per[w])[t]
                row_.append(f'{excess:+.3f} | {tables.pct(part)}')
            out.append(f'| {tables.LABEL[t]} | ' + ' | '.join(row_) + ' |')
        out.append('| **gap** (staged call ÷ grobx) | ' + ' | '.join(
            f"{per[w][0]['call'] - per[w][1]['call']:+.3f} | {per[w][0]['call'] / per[w][1]['call']:.3f}"
            for w in ws) + ' |')
        out += ['', '**6b. Elimination\'s excess.**', '',
                '| Part | ' + ' | '.join(f'{w} w: (s) | of the gap' for w in ws) + ' |',
                '|---|' + '--:|--:|' * len(ws)]
        names = (('setup', 'setup'), ('settle', 'settle less grobx\'s decode'),
                 ('kernel', 'the passes: one-worker gap at grobx\'s speedup'),
                 ('deficit', 'the passes: scaling deficit'))
        split = {w: elimination_excess(z1, g1, *per[w]) for w in ws}
        gap = {w: per[w][0]['call'] - per[w][1]['call'] for w in ws}
        for key, label in names:
            out.append(f'| {label} | ' + ' | '.join(
                f"{split[w][key]:+.3f} | {tables.pct(split[w][key] / gap[w]) if gap[w] > 0 else '–'}"
                for w in ws) + ' |')
        out.append('| **elimination\'s excess** | ' + ' | '.join(
            f"{sum(split[w].values()):+.3f} | "
            f"{tables.pct(sum(split[w].values()) / gap[w]) if gap[w] > 0 else '–'}" for w in ws) + ' |')
        later = ws[1:]
        if later:
            growth = {w: ratio_growth(z1, g1, *per[w]) for w in later}
            total = {w: per[w][0]['call'] / per[w][1]['call'] - z1['call'] / g1['call'] for w in later}
            out += ['', f'**6c. Growth of the ratio from {ws[0]} worker.**', '',
                    '| Term | ' + ' | '.join(f'{w} w: ratio points | of the growth' for w in later) + ' |',
                    '|---|' + '--:|--:|' * len(later)]
            labels = [(t, tables.LABEL[t]) for t in tables.TERMS if t != 'passes']
            labels[3:3] = [('passes_at_grobx', 'the passes, shortening as grobx\'s passes do'),
                           ('deficit', 'the passes: scaling deficit')]
            for key, label in labels:
                out.append(f'| {label} | ' + ' | '.join(
                    f"{growth[w][key]:+.4f} | {tables.pct(growth[w][key] / total[w]) if total[w] > 0 else '–'}"
                    for w in later) + ' |')
            out.append('| **growth of the ratio** | ' + ' | '.join(
                f'{total[w]:+.4f} | the terms sum to {sum(growth[w].values()):+.4f}' for w in later) + ' |')
        out.append('')
        top = ws[-1]
        if top > ws[0] and gap[top] > 0:
            zt = per[top][0]
            verdicts.append(
                f"| {tables.name(field, row)} | {top} | {per[top][0]['call'] / per[top][1]['call']:.3f} | "
                f"{tables.pct(split[top]['setup'] / gap[top])} | "
                f"{'yes' if split[top]['setup'] / gap[top] >= CLOSED else 'no'} | "
                f"{tables.pct(split[top]['deficit'] / gap[top])} | "
                f"{share(z1['band_rows'], z1['targets'])} → {share(zt['band_rows'], zt['targets'])} | "
                f"{zt['fallbacks']:.0f} | {secs(zt['promoted'] + zt['prereduce'] + zt['serial'])} |")
    out += ['### The issue\'s two terms at the largest count', '',
            'Setup is all excess (grobx has no setup clock). Band admission has no clock and no '
            'product count: what the reply gives is the share of target rows in a band at each '
            'count, the batches the cascade redid, and the seconds outside the cascade\'s two '
            'passes (promoted rows, the redo\'s parallel pass and the serial rest).', '',
            '| Row | Workers | Staged ÷ grobx | Setup, of the gap | at least '
            f'{CLOSED:.0%} | The passes\' scaling deficit, of the gap | Target rows in a band, 1 worker → this '
            'count | Batches redone | Redo and serial rest (s) |',
            '|---|--:|--:|--:|---|--:|---|--:|--:|']
    out += verdicts or ['| – | | | | | | | | |']
    out.append('')


TEAM_STAGES = ('phase_a', 'cascade')


def team_passes(R, field, row, workers):
    """Medians over a cell's team-build replies of the cascade's two passes together: their wall,
    busy thread-seconds and waiting plus empty thread-seconds; None without such a reply."""
    each = []
    for r in R.of(field, row, workers, 'team'):
        if not r['reply'].get('team_idle'):
            continue
        stages = [s for s in tables.bench_team.account(r['reply'])['stages'] if s['stage'] in TEAM_STAGES]
        each.append({k: sum(s[k] for s in stages) / 1e9 for k in ('wall_ns', 'busy_ns', 'waiting_ns', 'empty_ns')})
    if not each:
        return None
    return {k[:-3]: tables.med([e[k] for e in each]) for k in each[0]}


def team_table(R, C, out):
    lines = []
    tables.team_table(R, lines)
    lines[0] = '## 7. Thread-seconds by stage above one worker'
    out += lines
    out += ['### 7b. The cascade\'s two passes: thread-seconds for the same products', '',
            'Phase A and the cascade pass together on the team build, beside the one-worker serial '
            'pass of the staged arm, which spends the same products on one thread. Busy '
            'thread-seconds over that one-worker pass is how much longer a thread takes per product '
            'when the others are running: contention for memory or cache, the pass\'s own extra '
            'work, or, on an unreserved machine, a descheduled seat. It is not waiting, which is '
            'counted apart. grobx reports no thread-seconds.', '',
            '| Row | Workers | Phase A + cascade wall (s) | Busy (thread-s) | ÷ one-worker pass | '
            'Waiting + empty (thread-s) | of the seats | G products per busy thread-second |',
            '|---|--:|--:|--:|--:|--:|--:|--:|']
    rows = []
    for (field, row), per in C.items():
        base = per.get(1)
        for w in sorted(per):
            t = team_passes(R, field, row, w)
            if not (t and base):
                continue
            z1 = base[0]
            if w == min(k for k in per if k > 1):
                rows.append(f"| {tables.name(field, row)} | 1 | {secs(z1['passes'])} | {secs(z1['passes'])} | "
                            f"1.000 | – | – | {z1['products'] / z1['passes'] / 1e9:.2f} |")
            idle = t['waiting'] + t['empty']
            rows.append(f"| {tables.name(field, row)} | {w} | {secs(t['wall'])} | {secs(t['busy'])} | "
                        f"{t['busy'] / z1['passes']:.3f} | {secs(idle)} | {share(idle, t['busy'] + idle)} | "
                        f"{z1['products'] / t['busy'] / 1e9:.2f} |")
    out += rows or ['| – | | | | | | | |']
    out.append('')


def render(path):
    R = tables.Records(tables.iter_jsonl(path))
    out = []
    header(R, out)
    bad = tables.digest_table(R, out)
    tables.work_table(R, out)
    tables.call_table(R, out)
    C = cells(R)
    term_table(C, out)
    count_table(R, C, out)
    degree_table(R, C, out)
    gap_table(C, out)
    team_table(R, C, out)
    print('\n'.join(out))
    return 1 if bad else 0


# ------------------------------------------------------------------------------------------------
# The plan: #1970's job with this study's rows and ladder.
# ------------------------------------------------------------------------------------------------

def placement(kind, workers):
    """(`run.cpus`, the job's name) of a placement; `two-ccd` takes one count above one."""
    if kind == 'two-ccd':
        if len(workers) != 1 or workers[0] not in TWO_CCD:
            raise ValueError(f'--placement two-ccd takes one count of {sorted(TWO_CCD)} a manifest, '
                             f'not {workers}')
        return TWO_CCD[workers[0]], f'elimination-scaling-two-ccd-w{workers[0]}'
    if max(workers) > 8:
        raise ValueError(f'{kind} holds 8 workers, not {max(workers)}')
    return '8-15', f'elimination-scaling-{kind}'


def plan(a):
    manifest = _load('manifest')
    cpus, name = placement(a.placement, a.workers)
    job = manifest.job(types.SimpleNamespace(
        set='laptop' if a.placement == 'laptop' else 'bench', row=a.row or list(ROWS[a.placement]),
        field=[FIELD], workers=a.workers, repetitions=a.repetitions, mode=a.mode, cpus=cpus,
        wall_s=a.wall_s, budget_s=a.budget_s, bin=a.bin, matrix=a.matrix, team=a.team, grobx=a.grobx,
        inputs=a.inputs, commit=a.commit, agent=a.agent))
    job['context'].update(issue=ISSUE, job=name)
    return job


# ------------------------------------------------------------------------------------------------
# Self-test: synthetic replies through every table.
# ------------------------------------------------------------------------------------------------

def _zeebra(workers, passes, setup=0.5, settle=0.5):
    """A staged reply whose elimination is setup + passes + settle seconds, its call 4 s more."""
    reply = tables._zeebra_reply(1.0, 1000, workers=workers)
    c = reply['counters']
    ns = lambda s: int(round(s * 1e9))
    team = workers > 1
    c.update(elimination_ns=ns(setup + passes + settle), elimination_setup_ns=ns(setup),
             elimination_settle_ns=ns(settle), claim_phase_a_ns=ns(0.75 * passes) if team else 0,
             claim_cascade_ns=ns(0.125 * passes) if team else 0, claim_promoted_ns=0,
             elimination_prereduce_ns=ns(0.0625 * passes) if team else 0,
             claim_discarded_products=7 if team else 0, claim_promotion_fallbacks=int(team),
             claim_promotion_kept=0, claim_promotion_ranked=0, claim_announcement_waits=3 * int(team),
             claim_final_waits=5 * int(team), small_team_batches=0)
    reply['call_ns'] = ns(setup + passes + settle + 4.0)
    reply['signature_batches'] = [dict(degree=3, rows=10, columns=20, matrix_entries=100, selected=30,
                                       elimination_ns=c['elimination_ns']),
                                  dict(degree=4, rows=10, columns=20, matrix_entries=100, selected=10,
                                       elimination_ns=0)]
    return reply


def _grobx(reduce_s, call_s):
    reply = tables._grobx_reply(1005)
    reply['report'] = reply['report'].replace('reduce=2.900', f'reduce={reduce_s:.3f}')
    reply['solve_ns'] = int(call_s * 1e9)
    return reply


def _team(workers, passes):
    """A team-build reply: phase A for `passes` seconds with every seat busy but half of one."""
    reply = _zeebra(workers, passes)
    wall = int(passes * 1e9)
    stage = dict(stage='phase_a', wall_ns=wall, seated_ns=wall * (workers - 1), join_wait_ns=0,
                 announcement_wait_ns=0, final_wait_ns=0, helpers_wait_ns=0, barrier_wait_ns=0,
                 work_wait_ns=wall // 2, busy_ns=wall * workers - wall // 2, idle_ns=wall // 2)
    reply.update(id='x', engine='sig', call_cpu_ns=stage['busy_ns'],
                 team_idle=dict(workers=workers, wall_ns=wall, busy_ns=stage['busy_ns'], spinning_ns=0,
                                idle_ns=stage['idle_ns'], stages=[stage]))
    return reply


def _records():
    out = []
    for w, passes, reduce_s, call_s in ((1, 5.0, 2.9, 5.25), (8, 1.0, 0.4, 1.5)):
        for rep in range(3):
            team = [('zeebra-team', _team(w, passes))] if w > 1 else []
            for arm, reply in (('zeebra-exact', _zeebra(w, passes)), ('zeebra-sig', _zeebra(w, passes)),
                               *team, (f'grobx-exact-t{w}', _grobx(reduce_s, call_s))):
                cell = dict(instance='m31/mq-dense-16-s16', arm=arm, workers=w, rep=rep)
                out.append(tables.record_of('laptop', cell, json.dumps(reply), load1=2.0))
    return out


def self_test():
    close = lambda a, b: abs(a - b) < 1e-9
    one, eight = elimination_terms(_zeebra(1, 5.0)), elimination_terms(_zeebra(8, 1.0))
    assert close(one['serial'], 5.0) and one['phase_a'] == one['cascade'] == 0
    assert close(eight['phase_a'], 0.75) and close(eight['cascade'], 0.125)
    assert close(eight['prereduce'], 0.0625) and close(eight['serial'], 0.0625)
    assert close(sum(eight[p] for p in PARTS), 2.0) and eight['fallbacks'] == 1 and eight['discarded'] == 7

    R = tables.Records(_records())
    C = cells(R)
    (per,) = C.values()
    (z1, g1), (z8, g8) = per[1], per[8]
    assert close(z1['passes'], 5.0) and close(g1['passes'], 3.0) and close(g8['passes'], 0.5)
    # Elimination's excess: four parts that sum to Zeebra's elimination less grobx's.
    split = elimination_excess(z1, g1, z8, g8)
    assert close(split['kernel'], 2.0 / 6) and close(split['deficit'], 1.0 - 5.0 / 6)
    assert close(sum(split.values()), z8['elimination'] - g8['passes'] - g8['settle'])
    assert close(sum(elimination_excess(z1, g1, z1, g1).values()),
                 z1['elimination'] - g1['passes'] - g1['settle'])
    assert close(elimination_excess(z1, g1, z1, g1)['deficit'], 0)
    # The ratio's growth: the parts sum to it.
    growth = ratio_growth(z1, g1, z8, g8)
    assert close(sum(growth.values()), z8['call'] / g8['call'] - z1['call'] / g1['call'])
    assert close(growth['deficit'], (1.0 - 5.0 / 6) / 1.5)
    assert close(growth['setup'], 0.5 / 1.5 - 0.5 / 5.25)
    assert by_degree(R, 'm31', 'mq-dense-16-s16', 8)[3][:3] == (2.0, 0.5, 1005)
    # The band's batches: the one set of batches whose targets sum to `band_rows` (30).
    assert band_degrees(_zeebra(1, 5.0)) == [3]
    assert band_degrees(dict(band_rows=5, signature_batches=[dict(degree=3, selected=5),
                                                             dict(degree=4, selected=5)])) is None
    assert band_degrees(dict(band_rows=7, signature_batches=[dict(degree=3, selected=5)])) is None
    # The team build: 8 seats for 1 s, half a thread-second of it waiting.
    team = team_passes(R, 'm31', 'mq-dense-16-s16', 8)
    assert close(team['wall'], 1.0) and close(team['busy'], 7.5) and close(team['waiting'], 0.5)
    assert team_passes(R, 'm31', 'mq-dense-16-s16', 1) is None

    assert placement('one-ccd', [1, 2, 4, 8]) == ('8-15', 'elimination-scaling-one-ccd')
    assert placement('two-ccd', [8]) == ('8-11,16-19', 'elimination-scaling-two-ccd-w8')
    for kind, workers in (('two-ccd', [1, 8]), ('two-ccd', [1]), ('one-ccd', [16])):
        try:
            placement(kind, workers)
        except ValueError:
            continue
        raise AssertionError(f'{kind} {workers} was not refused')

    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / 'records.jsonl.gz'
        tables.write_records(_records(), path)
        saved, sys.stdout = sys.stdout, open(pathlib.Path(tmp) / 'tables.md', 'w')
        try:
            rc = render(path)
        finally:
            sys.stdout.close()
            sys.stdout = saved
        text = (pathlib.Path(tmp) / 'tables.md').read_text()
    assert rc == 0 and 'Development figures' in text and '**1 of 1 compared rows agree.**' in text
    for heading in ('## 3. Elimination by term', '## 4. Products', '## 5. Elimination by degree',
                    '## 6. The gap', '**6c. Growth of the ratio from 1 worker.**',
                    '## 7. Thread-seconds'):
        assert heading in text, heading
    # Setup is 0.5 s of the 8-worker gap of 6.0 - 1.5 s.
    assert f'| 8 | 4.000 | {100 * 0.5 / 4.5:.1f}% | yes |' in text
    # 7b: 7.5 busy thread-seconds against the one-worker pass of 5 s.
    assert '| 8 | 1.000 | 7.500 | 1.500 | 0.500 | 6.2% |' in text, text[-600:]
    print('scaling.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    pl = sub.add_parser('plan')
    pl.add_argument('--placement', choices=sorted(ROWS), required=True)
    for flag in ('--bin', '--matrix', '--team', '--grobx', '--inputs', '--commit', '--agent'):
        pl.add_argument(flag, required=True)
    pl.add_argument('--row', action='append')
    pl.add_argument('--workers', type=lambda s: [int(w) for w in s.split(',')], default=list(LADDER))
    pl.add_argument('--repetitions', type=int, default=3)
    pl.add_argument('--mode', choices=('publication', 'dev'), default='publication')
    pl.add_argument('--wall-s', type=int, help="the solver's wall; default the discovery tier's")
    pl.add_argument('--budget-s', type=int, help="the job's aggregate wall")
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.command == 'tables':
        return render(a.records)
    if len(a.commit) != 40:
        p.error('--commit takes the full 40-hex commit the binaries were built from')
    try:
        print(json.dumps(plan(a), indent=1))
    except ValueError as e:
        p.error(str(e))


if __name__ == '__main__':
    sys.exit(main())
