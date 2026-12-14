"""Run each system in its own process. Store only complete, reconciled traces."""
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
EXTENSIONS = {f'ks-m6-n6-k5-r3-s1-{field}': field for field in ('gf16', 'gf256')}


def fixtures():
    yield 'mq'
    source = (HERE.parent / '1850-minrank-dispatch/run.py').read_text()
    yield from re.findall(r"'gf31', '(ks-[^']+)'", source)
    yield from EXTENSIONS
    for shape in ('5x5', '6x6', '4x12', '7x7'):
        for kind in ('h', 'a'):
            yield f'{shape}-{kind}'


def parse(lines):
    system, zeros, totals = [], [], {}
    end = None
    for line in lines:
        tag, *args = line.split()
        if tag == 'input':
            n, k = map(int, args)
        elif tag == 'poly':
            system.append([])
        elif tag == 't':
            system[-1].append([int(args[0]), json.loads(''.join(args[1:]))])
        elif tag in ('p', 'z'):
            index, products = map(int, args[:2])
            degree = index
            if tag == 'z':
                powers = json.loads(''.join(args[2:]))
                degree = sum(powers)
                zeros.append([index, products, powers])
            totals[degree] = totals.get(degree, 0) + products
        elif tag == 'end':
            end = list(map(int, args))
        else:
            raise ValueError(line)
    if not end or end[1:] != [len(zeros), sum(z[1] for z in zeros), sum(totals.values())]:
        raise ValueError(f'census disagrees with engine counters: {end}')
    return dict(n=n, k=k, system=system, basis=end[0], products=totals, zeros=zeros)


def run(binary, name, directory):
    with tempfile.TemporaryFile(mode='w+') as stream:
        try:
            subprocess.run([binary, name], check=True, stdout=stream, timeout=300)
        except subprocess.TimeoutExpired:
            print(name, 'timeout', flush=True)
            return
        stream.seek(0)
        data = parse(stream)
    if name in EXTENSIONS:
        data['field'] = EXTENSIONS[name]
    print(name, len(data['zeros']), max(data['products']), sum(data['products'].values()), flush=True)
    encoded = json.dumps(data, separators=(',', ':')).encode()
    (directory / f'{name}.json.gz').write_bytes(gzip.compress(encoded, mtime=0))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('directory', type=Path)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True)
    for fixture in args.names or fixtures():
        run(args.binary, fixture, args.directory)
