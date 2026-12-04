#!/usr/bin/env python3
"""#1351: the scored small-prime panel against msolve and Singular. The declaration is
`docs/research/small-prime-panel.md`; `panel.json` holds the rows, tasks, arms and scores.

    panel.py counts   --qualify BIN --cli BIN [--rows ROW,...]   # development counts at GF(32003)
    panel.py lineage  --catalog CATALOG [--write]                # the S5-field split, checked
    panel.py inputs   --catalog CATALOG --out DIR                # each row's input files
    panel.py manifest TASK --inputs DIR --cli BIN --cli-commit SHA --msolve BIN --singular BIN --agent ID
    panel.py extract  JOB_DIR --inputs DIR --out RECORDS.jsonl.gz
    panel.py scores   RECORDS.jsonl.gz ...
    panel.py smoke    --qualify BIN --cli BIN --msolve BIN --singular BIN --out DIR

The catalog is M36's builder: `research/1333-m36-panel/catalog.py --panel-dir <this directory>`.
`counts` reads GF(32003) only, which is development; `inputs` writes files and runs nothing, and
`smoke` runs rows that are not in the panel.
"""
import argparse
import ast
import collections
import ctypes
import gzip
import hashlib
import json
import math
import statistics
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
sys.path.insert(0, str(ROOT / 'research' / '1333-m36-panel'))
import catalog  # noqa: E402  research/1333-m36-panel: M36's and M37's generators and lineage
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402

DECLARED = json.loads((HERE / 'panel.json').read_text())
TASKS = DECLARED['tasks']
ARMS = DECLARED['arms']
CAP_S = DECLARED['limits']['cap_seconds']
RSS = DECLARED['limits']['rss_bytes']
OUTPUT = 1 << 30
COUNT_FIELD = 'gf32003'

# Capability bounds, declared from each tool's own source or behaviour, never discovered by a read.
MSOLVE_FGLM_BELOW = 1_515_531_529   # `msolve.rs`, MAX_CHARACTERISTIC_ELIMINANT
SINGULAR_FACTORIZE_BELOW = 1 << 29  # Singular 4.4: "characteristic is too large(max is 2^29)"
SINGULAR_FIELD_BELOW = 1 << 31      # `ring r = p,...` requires p < 2^31
MERSENNE31 = (1 << 31) - 1


def libc_rand_is_lehmer(draw=None):
    """Whether this host's `rand()` is the Park-Miller generator r' = 16807 r mod 2^31 - 1 (macOS
    and the BSDs; not glibc). msolve's `-l 42` draws its multipliers as `rand() % p`, so at
    p = 2^31 - 1 they are a geometric progression there and every combination of a block is a
    multiple of the first (#1593, `docs/research/msolve-l42-mersenne31.md`)."""
    if draw is None:
        try:
            draw = ctypes.CDLL(None).rand
        except (OSError, AttributeError):
            return False
    values = [draw() for _ in range(5)]
    return all(b == 16807 * a % MERSENNE31 for a, b in zip(values, values[1:]))


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def field_of(rid):
    return rid.split('@')[1]


def prime(field):
    return int(DECLARED['fields'][field]['characteristic'])


def width(field):
    return DECLARED['fields'][field]['width']


def rows():
    """The scoreboard rows, in `catalog.scoreboard_rows`'s shape."""
    return catalog.scoreboard_rows(DECLARED)


def positive_dimensional(rid):
    return rid.split('@')[0] in DECLARED['positive_dimensional']


def refusal(arm, task, rid):
    """Why `arm` does not run `task` on row `rid` (an honest row, never a time), or None."""
    spec, p = ARMS[arm], prime(field_of(rid))
    if task not in spec['tasks']:
        return f'{arm}: no {task} route ({spec["no_route"].get(task, "not offered")})'
    if task in ('T2', 'T3') and positive_dimensional(rid):
        return 'positive-dimensional: no finite quotient for an eliminant or a point list'
    if spec['library'] == 'msolve' and task == 'T2' and p >= MSOLVE_FGLM_BELOW:
        return f'msolve: sparse-FGLM refuses characteristic >= {MSOLVE_FGLM_BELOW}'
    if spec['library'] == 'msolve' and '42' in spec['argv'] and p == MERSENNE31 and libc_rand_is_lehmer():
        return "msolve -l 42 at 2^31 - 1 under a Park-Miller rand(): a smaller ideal's basis (#1593)"
    if spec['library'] == 'singular':
        if p >= SINGULAR_FIELD_BELOW:
            return 'Singular: prime fields need p < 2^31'
        if task == 'T3' and p >= SINGULAR_FACTORIZE_BELOW:
            return 'Singular: factorize refuses characteristic > 2^29'
    return None


# --- Inputs: msolve's format for Zeebra's command line and msolve, a script per task for Singular. --

def ms_text(record):
    return (','.join(record['variables']) + '\n' + record['field']['characteristic'] + '\n'
            + ',\n'.join(public.generator_texts(record)) + '\n')


SINGULAR_HEAD = '''option(redSB); option(redTail);
system("--ticks-per-sec", 1000000);
ring r = {p},({vars}),dp; short = 0;
ideal i = {eqs};
int t0 = rtimer;
ideal g = std(i);
'''
SINGULAR_LEX = '''if (dim(g) != 0) {{ print("ZB-POSITIVE-DIMENSIONAL"); print("END"); quit; }}
ring s = {p},({vars}),lp; short = 0;
ideal l = fglm(r, g);
'''
# The points of a lex basis, from the last variable up: the univariate element in var(k) once
# var(k+1..n) are fixed, factorized over GF(p); each linear factor is a value, substituted before
# the next variable. Singular's own `std`, `subst` and `factorize` do every step.
SINGULAR_POINTS = '''proc zbRoots(poly f)
{
  list F = factorize(f); list R; int i;
  for (i = 1; i <= size(F[1]); i++) {
    if (deg(F[1][i]) == 1) { R = R + list(-jet(F[1][i], 0) / leadcoef(F[1][i])); }
  }
  return(R);
}
proc zbPoints(ideal J, int k)
{
  if (k == 0) { return(list(list())); }
  poly u = 0; int i;
  for (i = 1; i <= ncols(J); i++) {
    if (J[i] != 0) { if (size(variables(J[i])) == 1) { if (variables(J[i])[1] == var(k)) { u = gcd(u, J[i]); } } }
  }
  if (u == 0) { ERROR("zb: no univariate element"); }
  list R = zbRoots(u); list P; list S; int j; int m;
  for (j = 1; j <= size(R); j++) {
    ideal K = std(subst(J, var(k), R[j]));
    if (K[1] != 1) {
      S = zbPoints(K, k - 1);
      for (m = 1; m <= size(S); m++) { P = P + list(S[m] + list(R[j])); }
    }
    kill K;
  }
  return(P);
}
'''
SINGULAR_TAIL = {
    'T1': '''int t1 = rtimer; int k; int n = size(g);
print("ZB-SOLVE-US " + string(t1 - t0));
print("BEGIN"); print(n);
for (k = 1; k <= n; k++) { print(string(g[k])); }
print("END"); quit;
''',
    'T2': '''poly e = l[1];
int t1 = rtimer;
print("ZB-SOLVE-US " + string(t1 - t0));
print("BEGIN"); print(string(e)); print("END"); quit;
''',
    'T3': '''list P = zbPoints(l, nvars(basering));
int t1 = rtimer; int k;
print("ZB-SOLVE-US " + string(t1 - t0));
print("BEGIN"); print(size(P));
for (k = 1; k <= size(P); k++) { print(string(P[k])); }
print("END"); quit;
''',
}


def singular_script(record, task):
    fill = dict(p=record['field']['characteristic'], vars=','.join(record['variables']),
                eqs=',\n'.join(public.generator_texts(record)))
    text = SINGULAR_HEAD.format(**fill)
    if task in ('T2', 'T3'):
        text += SINGULAR_LEX.format(**fill)
    if task == 'T3':
        text = SINGULAR_POINTS + text
    return text + SINGULAR_TAIL[task]


def write_inputs(record, directory):
    """Every input file one row needs, and their digests."""
    d = Path(directory)
    d.mkdir(parents=True, exist_ok=True)
    (d / 'record.json').write_text('[\n' + json.dumps(record, sort_keys=True) + '\n]\n')
    (d / 'in.ms').write_text(ms_text(record))
    for task in TASKS:
        (d / f'{task.lower()}.sing').write_text(singular_script(record, task))
    return {f.name: sha(f) for f in sorted(d.iterdir())}


# --- Answers: one digest per task, the same for every engine that gives the same answer. ---------

def monic_univariate(polynomial, record):
    """Coefficients, constant first, of a univariate polynomial in the last variable, made monic."""
    p, n = int(record['field']['characteristic']), len(record['variables'])
    terms = {k: c % p for k, c in polynomial.items() if c % p}
    if any(any(k[:n - 1]) for k in terms):
        raise ValueError('not univariate in the last variable')
    degree = max(k[n - 1] for k in terms)
    scale = pow(terms[max(terms, key=lambda k: k[n - 1])], -1, p)
    return [terms.get(tuple([0] * (n - 1) + [e]), 0) * scale % p for e in range(degree + 1)]


def eliminant_digest(coefficients, record):
    return corpus_lineage.sha(dict(format='eliminant-v1', field=record['field'],
                                   variable=record['variables'][-1], coefficients=[str(c) for c in coefficients]))


def points_digest(points, record):
    p = int(record['field']['characteristic'])
    canonical = sorted([[str(int(v) % p) for v in point] for point in points],
                       key=lambda pt: [int(v) for v in pt])
    return corpus_lineage.sha(dict(format='points-v1', field=record['field'], variables=record['variables'],
                                   points=canonical))


def body(text):
    """The answer list of msolve's or Zeebra's output, headers dropped."""
    text = '\n'.join(line for line in text.splitlines() if not line.startswith('#'))
    if '[' not in text or ']' not in text:
        return None
    return text[text.find('['):text.rfind(']') + 1]


def text_answer(task, stdout, record):
    """The digest of an answer printed in msolve's layout, by `zeebra` or by msolve."""
    b = body(stdout)
    if b is None:
        return None
    if task == 'T1':
        return public.basis_digest(record, public.parse_grobx_basis(b, record['variables']))
    if task == 'T2':
        if b.lstrip('[').startswith('0,') or b.startswith('[-1]') or b.startswith('[1,'):
            return msolve_eliminant(b, record)
        polynomial = public.parse_integer_polynomial(b.strip('[]'), record['variables'])
        return eliminant_digest(monic_univariate(polynomial, record), record)
    points = ast.literal_eval(b)
    return points_digest(points, record)


def msolve_eliminant(text, record):
    """The eliminant of msolve's rational parametrization, or None when msolve answered another
    question: a permuted or extended variable list, or a separating form other than the last
    variable (`msolve.rs`, the genericity failure mode)."""
    data = ast.literal_eval(text)
    if data[0] != 0:
        return None
    _, nvars, _, names, form, param = data[1][:6]
    n = len(record['variables'])
    if nvars != n or list(names) != record['variables'] or list(form) != [0] * (n - 1) + [1]:
        return None
    degree, coefficients = param[1][0]
    p = int(record['field']['characteristic'])
    coefficients = [int(c) % p for c in coefficients][:degree + 1]
    scale = pow(coefficients[-1], -1, p)
    return eliminant_digest([c * scale % p for c in coefficients], record)


def singular_answer(task, stdout, record):
    """(digest or None, note) from a Singular script's output; Singular exits 0 after an error,
    so completion is the END marker with no error line."""
    if '? ' in stdout or 'END' not in stdout:
        return None, 'no END marker, or an error line'
    if 'ZB-POSITIVE-DIMENSIONAL' in stdout:
        return None, 'positive-dimensional'
    lines = stdout.split('BEGIN\n', 1)[1].split('\nEND', 1)[0].split('\n')
    names = record['variables']
    if task == 'T1':
        size = int(lines[0])
        basis = [public.parse_integer_polynomial(t, names) for t in lines[1:1 + size]]
        return public.basis_digest(record, basis), None
    if task == 'T2':
        return eliminant_digest(monic_univariate(public.parse_integer_polynomial(lines[0], names), record),
                                record), None
    size = int(lines[0])
    return points_digest([[int(v) for v in line.split(',')] for line in lines[1:1 + size]], record), None


def engine_clock(arm, task, stdout, stderr):
    """The arm's own clock in ns, or None: `zeebra -v`'s total (its `solve` stage for points),
    msolve's F4 `overall(elapsed)` for a basis and its `msolve overall time` otherwise, and the
    Singular script's `rtimer` around the computation."""
    library = ARMS[arm]['library']
    text = stdout + '\n' + stderr
    for line in text.splitlines():
        if library == 'zeebra' and line.startswith('[zeebra] ') and line.endswith(' ms'):
            stage = line[len('[zeebra] '):].split(':')[0]
            if stage == ('solve' if task == 'T3' else 'total'):
                return round(float(line.rsplit(':', 1)[1].split()[0]) * 1e6)
        if library == 'msolve':
            if task == 'T1' and line.startswith('overall(elapsed)'):
                return round(float(line.split()[1]) * 1e9)
            if task == 'T2' and line.startswith('msolve overall time'):
                return round(float(line.split()[3]) * 1e9)
        if library == 'singular' and line.startswith('ZB-SOLVE-US '):
            return int(line.split()[1]) * 1000
    return None


def parse_reply(arm, task, stdout, stderr, record):
    """(engine clock ns, answer digest, extra) from one completed attempt."""
    library = ARMS[arm]['library']
    if library == 'singular':
        digest, note = singular_answer(task, stdout, record)
        return engine_clock(arm, task, stdout, stderr), digest, ({'note': note} if note else {})
    try:
        digest = text_answer(task, stdout, record)
    except (ValueError, SyntaxError, IndexError, TypeError) as error:
        return None, None, {'note': f'unparsed: {error}'}
    return engine_clock(arm, task, stdout, stderr), digest, {}


# --- Manifests: one bench-job per task. ------------------------------------------------------------

def arm_argv(arm, task):
    spec, t = ARMS[arm], TASKS[task]
    if spec['library'] == 'zeebra':
        return (['-f', '{inputs[ms]}', *t['zeebra'], *spec['argv'], '-t', '{workers}',
                 '--time-limit', str(CAP_S), '-v'])
    if spec['library'] == 'msolve':
        # No `-o`: msolve then writes its answer to standard output. `-o /dev/stdout` with standard
        # output a regular file, as bench-job's is, segfaults msolve 0.11.0 in its parametrization
        # mode (laptop smoke, the note's §7).
        return ['-f', '{inputs[ms]}', '-t', '{workers}', *t['msolve'], *spec['argv'], '-v', '2']
    return ['-q', '--no-rc', '--no-warn', '{inputs[' + task.lower() + ']}']


def manifest(task, a):
    instances, names = [], []
    for row in rows():
        rid = row['id']
        d = Path(a.inputs, field_of(rid), rid.split('@')[0])
        files = dict(record='record.json', ms='in.ms', **{t.lower(): f'{t.lower()}.sing' for t in TASKS})
        instances.append(dict(name=f'{field_of(rid)}/{rid.split("@")[0]}', params=dict(id=rid),
                              lineage=dict(split=row['split'], regime=row['regime'], family=row['lineage']),
                              inputs={k: dict(path=str(d / f), sha256=sha(d / f)) for k, f in files.items()}))
        names.append(rid)
    binaries = dict(zeebra=a.cli, msolve=a.msolve, singular=a.singular)
    arms = []
    for name, spec in ARMS.items():
        runs = [f'{field_of(rid)}/{rid.split("@")[0]}' for rid in names if refusal(name, task, rid) is None]
        if not runs:
            continue
        binary = binaries[spec['library']]
        if spec['library'] == 'zeebra':
            recipe = f'git archive {a.cli_commit} | tar -x; cargo build --release --features external-runners --bin zeebra'
            build = dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)', recipe=recipe)
            commit = a.cli_commit
        else:
            build = dict(profile='release', flags='as provisioned', recipe=spec['provenance'],
                         comparand=spec['provenance'])
            commit = spec['commit']
        arms.append(dict(name=name, commit=commit, binary=str(binary), sha256=sha(binary), build=build,
                         argv=arm_argv(name, task), workers=spec['workers'], instances=runs,
                         library=spec['library'], guarantee=spec['guarantee']))
    run = dict(workers=sorted({w for arm in arms for w in arm['workers']}), cpus='8-23',
               repetitions=a.repetitions, interleave='rotate', seeds=[0], retries=0, mode_wait_seconds=3600,
               limits=dict(wall_seconds=CAP_S + 30, kill_after_seconds=30, rss_bytes=RSS, live_bytes=None,
                           output_bytes=OUTPUT))
    return dict(schema='bench-job-manifest-v1', mode='publication',
                context=dict(issue=1351, agent=a.agent, job=f'small-prime-{task.lower()}'),
                arms=arms, instances=instances, run=run)


# --- Scores. -------------------------------------------------------------------------------------

def usable(r):
    return r['status'] == 'ok' and not r.get('contaminated') and r.get('digest') is not None


def medians(records, statistic):
    cells = collections.defaultdict(list)
    for r in records:
        if usable(r) and r.get(statistic) is not None:
            cells[(r['instance'], r['task'], r['arm'], r['workers'])].append(r[statistic])
    return {k: statistics.median(v) for k, v in cells.items()}


def disagreements(records):
    """(instance, task) pairs on which two usable answers differ: no ratio is taken on them."""
    answers = collections.defaultdict(set)
    for r in records:
        if usable(r):
            answers[(r['instance'], r['task'])].add(r['digest'])
    return {k for k, v in answers.items() if len(v) > 1}


def comparand_time(med, inst, task, comparand, workers):
    """The comparand's median for one cell: msolve's exact arm, the faster of its two
    probabilistic arms (declared, so Zeebra is scored against msolve's better one), or Singular."""
    arms = DECLARED['scores']['comparands'][comparand]
    values = [med.get((inst, task, arm, workers)) for arm in arms]
    values = [v for v in values if v is not None]
    return min(values) if values else None


def score_cells():
    """Every declared (task, class, Zeebra arm, comparand, workers) score cell."""
    for cell in DECLARED['scores']['cells']:
        for workers in cell['workers']:
            yield dict(cell, workers=workers)


def scores(records, statistic='process_wall_ns'):
    """Each declared score per split and width: the geometric mean of Zeebra / comparand over rows
    where both answered the same, and the count of every other outcome."""
    med = medians(records, statistic)
    disagree = disagreements(records)
    floor = DECLARED['scores']['floor_ns'][statistic]
    split_of = {f'{field_of(r["id"])}/{r["id"].split("@")[0]}': (r['split'], width(field_of(r['id'])))
                for r in rows()}
    out = []
    for cell in score_cells():
        groups = collections.defaultdict(lambda: dict(ratios=[], counts=collections.Counter()))
        for inst, key in split_of.items():
            g = groups[key]
            z = med.get((inst, cell['task'], cell['zeebra'], cell['workers']))
            c = comparand_time(med, inst, cell['task'], cell['comparand'], cell['workers'])
            if (inst, cell['task']) in disagree:
                g['counts']['answers disagree'] += 1
            elif z is None and c is None:
                g['counts']['neither'] += 1
            elif c is None:
                g['counts']['Zeebra only'] += 1
            elif z is None:
                g['counts']['comparand only'] += 1
            elif min(z, c) < floor:
                g['counts']['below floor'] += 1
            else:
                g['ratios'].append(z / c)
        for (split, bits), g in sorted(groups.items()):
            ratios = g['ratios']
            out.append(dict(task=cell['task'], guarantee=cell['class'], zeebra=cell['zeebra'],
                            comparand=cell['comparand'], workers=cell['workers'], split=split, width=bits,
                            rows=len(ratios), wins=sum(x < 1 for x in ratios),
                            geomean=math.exp(statistics.fmean(map(math.log, ratios))) if ratios else None,
                            **{k: v for k, v in sorted(g['counts'].items())}))
    return out


def verdict(cells, per_width=False):
    """The reading rule of the note's §6, per (task, class, Zeebra arm, comparand, workers), and
    with `per_width` per width too: a claim about one width reads that width's rows alone."""
    by = collections.defaultdict(dict)
    for c in cells:
        key = (c['task'], c['guarantee'], c['zeebra'], c['comparand'], c['workers'])
        by[key + ((c['width'],) if per_width else ())][(c['split'], c['width'])] = c
    out = {}
    for key, parts in by.items():
        untouched = [c['geomean'] for (s, _), c in parts.items() if s == 'untouched' and c['geomean'] is not None]
        development = [c['geomean'] for (s, _), c in parts.items() if s == 'development' and c['geomean'] is not None]
        if not untouched:
            out[key] = 'development only'
        elif all(g < 1 for g in untouched + development):
            out[key] = 'ahead'
        elif all(g > 1 for g in untouched + development):
            out[key] = 'behind'
        else:
            out[key] = 'mixed'
    return out


# --- Subcommands. --------------------------------------------------------------------------------

def run_counts(a):
    """Development counts at GF(32003): sizes and degrees from the input, and the quotient
    dimension D from `zeebra --task dimension`. No time is recorded."""
    out = {}
    wanted = a.rows.split(',') if a.rows else [r for f in DECLARED['families'] for r in f['rows'] + f.get('candidates', [])]
    for family in DECLARED['families']:
        for row in family['rows'] + family.get('candidates', []):
            if row not in wanted:
                continue
            record = catalog.record(dict(DECLARED, split=dict(untouched_support=[], untouched_rows=[])),
                                    family, row, COUNT_FIELD, a.qualify)
            degrees = [max(sum(t['exponents']) for t in eq) for eq in record['equations']]
            entry = dict(variables=len(record['variables']), equations=len(record['equations']),
                         degrees=sorted(degrees, reverse=True), bezout=math.prod(degrees),
                         terms=sum(len(eq) for eq in record['equations']))
            path = Path(a.scratch, f'{row}.ms')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(ms_text(record))
            run = subprocess.run([a.cli, '-f', str(path), '--task', 'dimension', '--engine', 'adaptive',
                                  '-t', str(a.threads), '--time-limit', str(a.limit)], capture_output=True, text=True)
            facts = {line.split(':')[0][1:].strip(): line.split(':', 1)[1].strip()
                     for line in run.stdout.splitlines() if line.startswith('#') and ':' in line}
            entry['krull_dimension'] = int(facts['krull dimension']) if 'krull dimension' in facts else None
            entry['quotient_dimension'] = int(facts['quotient dimension']) if 'quotient dimension' in facts else None
            if run.returncode:
                entry['stopped'] = f'exit {run.returncode} within {a.limit} s'
            out[row] = entry
            print(row, entry, file=sys.stderr, flush=True)
    path = HERE / 'counts.json'
    merged = json.loads(path.read_text()) if path.exists() else {}
    merged.update(out)
    path.write_text(json.dumps(dict(sorted(merged.items())), indent=1) + '\n')


def strict(record):
    """The record as `corpus-instance-v1` admits it: the lineage keys the contract defines, and the
    generator recipe and source the contract requires."""
    rid = record['id']
    generator = record['generator'] or {}
    call = [str(c) for c in generator.get('call', [])]
    family = record['lineage']['family_id']
    out = {k: record[k] for k in ('schema', 'id', 'field', 'variables', 'order', 'task', 'equations',
                                  'normalized_input_digest')}
    out['transformations'] = record.get('transformations', [])
    out['source'] = record.get('source') or dict(url='https://github.com/mfaulk/zeebra',
                                                 revision=DECLARED['generator_revision'], license='MIT OR Apache-2.0')
    out['generator'] = dict(repository='https://github.com/mfaulk/zeebra', revision=DECLARED['generator_revision'],
                            path='examples/m33_qualify.rs' if 'm33_qualify' in ' '.join(call)
                            else 'tools/m34_public_corpus.py', call=call or ['m34_public_corpus.reduce_record'],
                            seed=0 if rid.startswith('mq-full-') else None, parameters={})
    lineage = record['lineage']
    out['lineage'] = dict(support_id=lineage['support_id'], formulation_id=lineage['formulation_id'],
                          family_id=family, source_id=lineage.get('source_id') or f'zeebra/{family}',
                          presentation_parent=lineage.get('presentation_parent'),
                          family_parameters=lineage.get('family_parameters') or {})
    return out


def split_record():
    """The S5-field split: every row at an untouched field is evaluation, every other development."""
    untouched = set(DECLARED['split']['untouched_support'])
    ids = sorted(f'{row}@{f}' for _, row, f in catalog.expand(DECLARED))
    return dict(schema='corpus-split-v1', protocol='S5-field',
                assignments=[dict(id=i, partition='evaluation' if field_of(i) in untouched else 'development')
                             for i in ids])


def run_lineage(a):
    records = [strict(r) for r in json.loads(Path(a.catalog).read_text())]
    split = split_record()
    errors = corpus_lineage.check_split(records, split)
    if a.write:
        (HERE / 'split-s5-field.json').write_text(json.dumps(split, indent=1) + '\n')
    committed = json.loads((HERE / 'split-s5-field.json').read_text())
    if committed != split:
        errors.append('split-s5-field.json differs from the declared rule')
    for e in errors:
        print(e, file=sys.stderr)
    print(f'S5-field: {len(records)} records, '
          f'{sum(x["partition"] == "evaluation" for x in split["assignments"])} evaluation; '
          f'{"no leakage" if not errors else f"{len(errors)} errors"}')
    return 1 if errors else 0


def run_inputs(a):
    digests = {}
    for record in json.loads(Path(a.catalog).read_text()):
        rid = record['id']
        digests[rid] = write_inputs(record, Path(a.out, field_of(rid), rid.split('@')[0]))
    (HERE / 'input-digests.json').write_text(json.dumps(digests, indent=1, sort_keys=True) + '\n')
    print(f'{len(digests)} rows -> {a.out}', file=sys.stderr)


def run_extract(a):
    import attempt_journal as aj
    state = aj.load(Path(a.job_dir) / 'journal')
    flagged = set(((state['stop'] or {}).get('contamination') or {}).get('flagged', {}))
    header = json.loads((Path(a.job_dir) / 'manifest.json').read_text())
    task = header['context']['job'].rsplit('-', 1)[1].upper()
    out = []
    for attempt in state['attempts']:
        cell, md = attempt['cell'], attempt['metadata']
        record = json.loads(Path(a.inputs, cell['instance'], 'record.json').read_text())[0]
        verdict_ = (md.get('contamination') or {}).get('verdict')
        stdout = attempt['stdout'].decode(errors='replace')
        stderr = attempt['stderr'].decode(errors='replace')
        ns, digest, extra = (parse_reply(cell['arm'], task, stdout, stderr, record)
                             if attempt['status'] == 'ok' else (None, None, {}))
        out.append(dict(instance=cell['instance'], task=task, arm=cell['arm'], workers=cell['workers'],
                        rep=cell['rep'], attempt=md['attempt_id'], status=attempt['status'], ns=ns,
                        process_wall_ns=md['process_wall_ns'], solver_peak_rss_bytes=md.get('solver_peak_rss_bytes'),
                        digest=digest, guarantee=ARMS[cell['arm']]['guarantee'],
                        contaminated=bool(verdict_ and verdict_['contaminated']) or md['attempt_id'] in flagged,
                        **extra))
    payload = ''.join(json.dumps(r, sort_keys=True) + '\n' for r in out).encode()
    Path(a.out).write_bytes(gzip.compress(payload, mtime=0))
    print(f'{len(out)} attempts -> {a.out}', file=sys.stderr)


def run_scores(a):
    records = [json.loads(line) for path in a.records for line in gzip.open(path, 'rt')]
    for statistic in ('process_wall_ns', 'ns'):
        cells = scores(records, statistic)
        print(f'\n## {statistic}\n')
        print('| Task | Class | Zeebra | Comparand | Workers | Split | Bits | Rows | Wins | Geomean | Other |')
        print('|---|---|---|---|--:|---|--:|--:|--:|--:|---|')
        base = {'task', 'guarantee', 'zeebra', 'comparand', 'workers', 'split', 'width', 'rows', 'wins', 'geomean'}
        for c in cells:
            other = ', '.join(f'{k} {v}' for k, v in c.items() if k not in base) or '–'
            g = '–' if c['geomean'] is None else f'{c["geomean"]:.2f}'
            print(f'| {c["task"]} | {c["guarantee"]} | `{c["zeebra"]}` | {c["comparand"]} | {c["workers"]} | '
                  f'{c["split"]} | {c["width"]} | {c["rows"]} | {c["wins"]} | {g} | {other} |')
        print('\nVerdicts: ' + '; '.join(f'{"/".join(map(str, k))}: {v}' for k, v in sorted(verdict(cells).items())))
        print('\nPer width: ' + '; '.join(f'{"/".join(map(str, k))}: {v}'
                                          for k, v in sorted(verdict(cells, per_width=True).items())))


SMOKE_ROWS = ('katsura-5', 'cyclic-5', 'eco-6', 'noon-4', 'mq-full-6-s0')


def run_smoke(a):
    """Every arm on tiny rows that are not in the panel, at every field: each task's answers must
    agree across the engines that give one. Plumbing only; no time is kept."""
    binaries = dict(zeebra=a.cli, msolve=a.msolve, singular=a.singular)
    failures = 0
    for field in DECLARED['fields']:
        for row in SMOKE_ROWS:
            family = dict(regime='smoke', lineage='smoke', generator='qualify')
            record = catalog.record(dict(DECLARED, split=dict(untouched_support=[], untouched_rows=[])),
                                    family, row, field, a.qualify)
            d = Path(a.out, field, row)
            write_inputs(record, d)
            rid = f'{row}@{field}'
            for task in TASKS:
                answers = {}
                for arm, spec in ARMS.items():
                    why = refusal(arm, task, rid)
                    if why:
                        answers[arm] = f'refused: {why}'
                        continue
                    argv = [binaries[spec['library']]] + [
                        x.replace('{inputs[ms]}', str(d / 'in.ms')).replace('{workers}', '1')
                         .replace('{inputs[' + task.lower() + ']}', str(d / f'{task.lower()}.sing'))
                        for x in arm_argv(arm, task)]
                    run = subprocess.run(argv, capture_output=True, text=True, timeout=120)
                    _, digest, extra = parse_reply(arm, task, run.stdout, run.stderr, record)
                    answers[arm] = digest or f'no answer (exit {run.returncode}; {extra.get("note", "")})'
                given = {v for v in answers.values() if not v.startswith(('refused', 'no answer'))}
                ok = len(given) == 1
                failures += not ok
                print(f'{rid} {task}: {"agree" if ok else "DISAGREE"} '
                      f'({len([v for v in answers.values() if v in given])} arms)'
                      + ''.join(f'\n    {k}: {v[:16] if v in given else v}' for k, v in answers.items()))
    return 1 if failures else 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    c = sub.add_parser('counts')
    c.add_argument('--qualify', required=True)
    c.add_argument('--cli', required=True)
    c.add_argument('--rows')
    c.add_argument('--threads', type=int, default=8)
    c.add_argument('--limit', type=int, default=300)
    c.add_argument('--scratch', default='/tmp/zb-1351-counts')
    lin = sub.add_parser('lineage')
    lin.add_argument('--catalog', required=True)
    lin.add_argument('--write', action='store_true')
    i = sub.add_parser('inputs')
    i.add_argument('--catalog', required=True)
    i.add_argument('--out', type=Path, required=True)
    m = sub.add_parser('manifest')
    m.add_argument('task', choices=sorted(TASKS))
    for flag in ('--inputs', '--cli', '--cli-commit', '--msolve', '--singular', '--agent'):
        m.add_argument(flag, required=True)
    m.add_argument('--repetitions', type=int, default=DECLARED['limits']['repetitions'])
    e = sub.add_parser('extract')
    e.add_argument('job_dir')
    e.add_argument('--inputs', required=True)
    e.add_argument('--out', required=True)
    s = sub.add_parser('scores')
    s.add_argument('records', nargs='+')
    k = sub.add_parser('smoke')
    for flag in ('--qualify', '--cli', '--msolve', '--singular', '--out'):
        k.add_argument(flag, required=True)
    a = p.parse_args()
    if a.command == 'counts':
        return run_counts(a)
    if a.command == 'lineage':
        return run_lineage(a)
    if a.command == 'inputs':
        return run_inputs(a)
    if a.command == 'manifest':
        print(json.dumps(manifest(a.task, a), indent=1))
        return 0
    if a.command == 'extract':
        return run_extract(a)
    if a.command == 'scores':
        return run_scores(a)
    return run_smoke(a)


if __name__ == '__main__':
    sys.exit(main() or 0)
