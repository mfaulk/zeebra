"""Replay live-share estimates on completed attempts, keeping routes separate."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
from research_records import iter_jsonl, sha256_file  # noqa: E402

GIB = 1 << 30
CEILING = 64 * GIB
ENTRY = 16  # (usize, F) on the archived 64-bit host for these word fields
MQ15_ENTRIES = 584_539_251  # #1759, omitted by discovery.jsonl.gz


@dataclass(frozen=True)
class Sample:
    name: str
    workers: int
    rss: int
    low: int
    high: int

    def __post_init__(self):
        if not (self.workers > 0 and self.rss > 0 and 0 <= self.low <= self.high):
            raise ValueError(self)

    def ratio(self):
        return Fraction(self.rss, self.low)


def signature(name, workers, rss, entries):
    # Adaptive records floor(claim_peak_live_bytes / bytes_per_entry).
    low = entries * ENTRY
    return Sample(name, workers, rss, low, low + ENTRY - 1)


def compare_peak(sample, divisor):
    limit = CEILING // divisor
    if sample.high <= limit:
        return 'within'
    return 'exceeds' if sample.low > limit else 'ambiguous'


def records(name):
    path = HERE.parent / (name + '.jsonl.gz')
    print(name, sha256_file(path))
    return iter_jsonl(path)


def package_a(name):
    skipped = Counter()
    samples = []
    for r in records('1732-z0/' + name):
        if r['library'] != 'zeebra':
            continue
        if r['route'] != 'Signature':
            skipped['mixed'] += 1
        elif r['flagged'] or not r['complete']:
            skipped['flagged/stopped'] += 1
        else:
            samples.append(signature(r['instance'], r['workers'], r['peak_rss_bytes'],
                                     r['peak_live_entries']))
    print('excluded', dict(skipped))
    return samples


def forced():
    groups = {'sig': [], 'f4': []}
    skipped = Counter()
    for attempt in records('1805-row-sized-rules/runs-count'):
        engine = attempt['engine']
        if engine not in groups:
            continue
        r = attempt['reply']
        if attempt['killed'] or attempt['returncode'] or not r or r['status'] != 'complete':
            reason = r['error'].split()[0] if r and r.get('error') else 'missing'
            skipped[engine, reason] += 1
            if reason == 'TooManyNonzeros':
                print(attempt['id'], attempt['workers'], r['error'], 'reported peak',
                      r['peak_live_entries'])
            continue
        if r['engine'] != engine or r['id'] != attempt['id'] or r['workers'] != attempt['workers']:
            raise ValueError('attempt and reply disagree')
        if not 0 < int(r['characteristic']) < 2**64:
            raise ValueError('check field width')
        live = r['peak_live_bytes'] if engine == 'sig' else ENTRY * r['peak_live_entries']
        groups[engine].append(Sample(r['id'], r['workers'], r['peak_rss_bytes'], live, live))
    print('excluded', dict(skipped))
    heavy = [s for s in groups['sig'] if s.low > CEILING // 8]
    for s in heavy:
        print('over C/8', s.name, s.workers, s.low, s.rss)
    return groups


def mq15():
    row, = (r for r in records('1732-z0/discovery') if r['id'] == 'mq-full-15-s0@m31')
    r = row['attempts']['8']
    if r['attempt'] != '9235f7d528e7:0:0' or r['outcome'] != 'completion':
        raise ValueError('wrong MQ-15 attempt')
    return signature(row['id'], 8, r['rss_bytes'], MQ15_ENTRIES)


def report(name, samples, fitted):
    positive = [s for s in samples if s.low]
    if not positive:
        raise ValueError(f'{name}: no positive live measurements')
    worst = max(positive, key=Sample.ratio)
    ratios = [s.ratio() for s in positive]
    print(name, len(samples), 'zero', len(samples) - len(positive),
          'median/max', round(float(median(ratios)), 4), round(float(max(ratios)), 4),
          worst.name, worst.workers, 'above fit', sum(s.rss > fitted*s.high for s in samples),
          'peak live/RSS GiB', round(max(s.high for s in samples)/GIB, 4),
          round(max(s.rss for s in samples)/GIB, 4))
    print('worst live interval and RSS', worst.low, worst.high, worst.rss)
    for divisor in (10, 8, 7, 6, 4):
        counts = Counter(compare_peak(s, divisor) for s in samples)
        print(divisor, dict(counts))


if __name__ == '__main__':
    train = package_a('records')
    bound = max(s.ratio() for s in train)
    print('training envelope', bound, 'ceiling / bound GiB', float(64 / bound))
    report('confirmation', train, bound)
    report('guards', package_a('guard-records'), bound)
    report('MQ-15', [mq15()], bound)
    for engine, samples in forced().items():
        report(engine, samples, bound)
        report(engine + ' >= 256 MiB', [s for s in samples if s.low >= GIB // 4], bound)
