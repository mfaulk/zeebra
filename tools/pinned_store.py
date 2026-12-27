#!/usr/bin/env python3
"""A content-addressed home for pinned binaries, drivers and inputs, outside the build cache (#2272).

    tools/pinned_store.py put FILE [--name NAME] [--note TEXT] [--sha256 EXPECTED]
    tools/pinned_store.py get SHA256 [--to PATH]
    tools/pinned_store.py verify [SHA256 ...]
    tools/pinned_store.py list [--json]

The store is $ZEEBRA_PINNED_STORE, by default /buildcache/bench-jobs/pinned: on the build volume,
and outside /buildcache/cargo-target, which two host timers empty by age. It refuses a root inside
a cargo target directory, $HOME or the checkout. An object is `sha256/<digest>/<name>`, read-only
in a read-only directory, with its record beside it in `sha256/<digest>.json`; nothing here
removes one.

`put` prints `<digest> <path>` and is a no-op for bytes already stored (it repairs an object that
no longer matches its digest). `get` takes a digest or a unique prefix of 8 or more digits,
re-hashes the object and prints its path, or copies it to `--to`.

Exit status. `get` and `list`: 0 with data, 1 when the store holds no such object (or none), 2 when
the read failed: no store at that path, an unreadable or malformed one, an ambiguous prefix, an
object that does not match its digest. A missing store is 2, never 1, because that is what a
deleted store looks like. `verify`: 0 when every object checked matches, 1 for a finding (or
nothing to check), 2 when it could not run. `put`: 0 stored, 2 refused.
"""
import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = 'pinned-store-v1'
DEFAULT_ROOT = '/buildcache/bench-jobs/pinned'
DIGEST = re.compile(r'^[0-9a-f]{64}$')
PREFIX = re.compile(r'^[0-9a-f]{8,64}$')
NAME = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._+-]*$')
# Directory names a sweep or `cargo clean` empties.
SWEPT = ('cargo-target', 'target')


class StoreError(Exception):
    """The store could not be read or written; never 'the object is absent'."""


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def refusal(root):
    """Why a store may not live at `root`, or None where it may."""
    root = Path(root).resolve()
    for name, base in (('$HOME', Path.home().resolve()), ('the checkout', ROOT)):
        if root == base or base in root.parents:
            return f'pinned store {root} is under {name}; set ZEEBRA_PINNED_STORE'
    swept = [part for part in root.parts if part in SWEPT]
    if swept:
        return (f'pinned store {root} is inside a `{swept[0]}` directory, which sweeps and '
                '`cargo clean` empty; set ZEEBRA_PINNED_STORE')
    return None


def store_root():
    root = Path(os.environ.get('ZEEBRA_PINNED_STORE') or DEFAULT_ROOT).resolve()
    reason = refusal(root)
    if reason:
        raise StoreError(reason)
    return root


def _objects(root):
    """The store's object directory, or StoreError when there is no store to read."""
    root = Path(root)
    try:
        marker = json.loads((root / 'store.json').read_text())
    except FileNotFoundError:
        raise StoreError(f'no pinned store at {root} (`put` creates one; a store that was there and '
                         'is gone was deleted)') from None
    except (OSError, ValueError) as e:
        raise StoreError(f'pinned store {root} is unreadable: {e}') from None
    if not isinstance(marker, dict) or marker.get('schema') != SCHEMA:
        raise StoreError(f'{root}/store.json is not a {SCHEMA} store')
    objects = root / 'sha256'
    if not objects.is_dir():
        raise StoreError(f'pinned store {root} has lost its sha256 directory')
    return objects


def _file_of(objects, digest):
    """The one file an object directory holds, or None when the directory is absent or empty."""
    try:
        files = sorted(p for p in (objects / digest).iterdir())
    except FileNotFoundError:
        return None
    except OSError as e:
        raise StoreError(f'object {digest} is unreadable: {e}') from None
    if len(files) > 1:
        raise StoreError(f'object {digest} holds {len(files)} files, not one')
    return files[0] if files else None


def _digests(objects):
    try:
        return sorted(p.name for p in objects.iterdir() if DIGEST.match(p.name) and p.is_dir())
    except OSError as e:
        raise StoreError(f'{objects} is unreadable: {e}') from None


def resolve(prefix, root=None):
    """The full digest `prefix` names in the store, or None when no object has it."""
    if not PREFIX.match(prefix or ''):
        raise StoreError(f'{prefix!r} is not a SHA-256 digest or a prefix of 8 or more hex digits')
    matches = [d for d in _digests(_objects(root or store_root())) if d.startswith(prefix)]
    if len(matches) > 1:
        raise StoreError(f'{prefix} is ambiguous: {", ".join(m[:16] for m in matches)}')
    return matches[0] if matches else None


def lookup(digest, root=None):
    """The path of the object `digest` (or a unique prefix) names, re-hashed; None when the store
    does not hold it. StoreError when the read failed, a mismatched object included."""
    root = Path(root or store_root())
    full = resolve(digest, root)
    path = _file_of(root / 'sha256', full) if full else None
    if path is None:
        return None
    try:
        actual = sha256_file(path)
    except OSError as e:
        raise StoreError(f'object {full} is unreadable: {e}') from None
    if actual != full:
        raise StoreError(f'{path} does not match its digest (it hashes to {actual}); `put` a good copy to repair it')
    return path


def _record(objects, digest):
    try:
        record = json.loads((objects / f'{digest}.json').read_text())
        return record if isinstance(record, dict) else {}
    except (OSError, ValueError):
        return {}


def entries(root=None):
    """Every object's record, by digest: sha256, name, size, executable, and what `put` was told."""
    objects = _objects(root or store_root())
    out = []
    for digest in _digests(objects):
        path, record = _file_of(objects, digest), _record(objects, digest)
        out.append(dict(sha256=digest, name=path.name if path else record.get('name'),
                        size=path.stat().st_size if path else None,
                        executable=bool(path and os.access(path, os.X_OK)), path=str(path) if path else None,
                        put_at=record.get('put_at'), source=record.get('source'), note=record.get('note')))
    return out


def check(root=None, digests=None):
    """(state, digest, name) per object checked: `ok`, `MISMATCH`, `MISSING` (its directory is empty)
    or `ABSENT` (a digest asked for that the store does not hold)."""
    root = Path(root or store_root())
    objects = _objects(root)
    held = _digests(objects)
    wanted = held
    if digests:
        wanted = []
        for d in digests:
            if not DIGEST.match(d):
                raise StoreError(f'{d!r} is not a SHA-256 digest')
            wanted.append(d)
    out = []
    for digest in wanted:
        if digest not in held:
            out.append(('ABSENT', digest, None))
            continue
        path = _file_of(objects, digest)
        if path is None:
            out.append(('MISSING', digest, _record(objects, digest).get('name')))
            continue
        try:
            state = 'ok' if sha256_file(path) == digest else 'MISMATCH'
        except OSError as e:
            raise StoreError(f'object {digest} is unreadable: {e}') from None
        out.append((state, digest, path.name))
    return out


def _init(root):
    try:
        (root / 'sha256').mkdir(parents=True, exist_ok=True)
    except OSError as e:
        raise StoreError(f'cannot create {root}: {e}') from None
    marker = root / 'store.json'
    if not marker.exists():
        marker.write_text(json.dumps(dict(schema=SCHEMA, created=_now())) + '\n')
    return _objects(root)


def _now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')


def _discard(directory):
    if directory.exists():
        directory.chmod(0o755)
        shutil.rmtree(directory)


def put(source, name=None, note=None, expect=None, root=None):
    """Store `source` under its digest; returns (digest, path, 'stored' | 'present' | 'repaired')."""
    source = Path(source)
    if not source.is_file():
        raise StoreError(f'{source} is not a file')
    name = name or source.name
    if not NAME.match(name):
        raise StoreError(f'{name!r} is not a plain file name')
    digest = sha256_file(source)
    if expect is not None and digest != expect:
        raise StoreError(f'{source} does not match --sha256 {expect}: it hashes to {digest}')
    root = Path(root or store_root())
    objects = _init(root)
    final, outcome = objects / digest, 'stored'
    try:
        held = _file_of(objects, digest)
    except StoreError:
        held = None
    if held is not None and sha256_file(held) == digest:
        return digest, held, 'present'
    if final.exists():
        _discard(final)
        outcome = 'repaired'
    stage = Path(tempfile.mkdtemp(prefix=f'.{digest[:12]}.', dir=objects))
    try:
        copy = stage / name
        shutil.copyfile(source, copy)
        if sha256_file(copy) != digest:
            raise StoreError(f'{source} changed while it was being copied')
        copy.chmod(0o555 if os.access(source, os.X_OK) else 0o444)
        record = dict(sha256=digest, name=name, size=copy.stat().st_size, put_at=_now(),
                      source=str(source.resolve()), note=note)
        (objects / f'{digest}.json').write_text(json.dumps(record, sort_keys=True) + '\n')
        stage.rename(final)
    except OSError as e:
        raise StoreError(f'cannot store {source}: {e}') from None
    finally:
        _discard(stage)
    final.chmod(0o555)
    return digest, final / name, outcome


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    pu = sub.add_parser('put')
    pu.add_argument('file')
    pu.add_argument('--name', help='the object\'s file name (default: the file\'s own)')
    pu.add_argument('--note', help='what this is and where it came from')
    pu.add_argument('--sha256', help='refuse a file that does not hash to this')
    ge = sub.add_parser('get')
    ge.add_argument('sha256')
    ge.add_argument('--to', help='copy the object here instead of printing its path in the store')
    ve = sub.add_parser('verify')
    ve.add_argument('sha256', nargs='*')
    ls = sub.add_parser('list')
    ls.add_argument('--json', action='store_true')
    a = p.parse_args(argv)
    try:
        if a.command == 'put':
            digest, path, outcome = put(a.file, a.name, a.note, a.sha256)
            if outcome != 'stored':
                print(f'pinned-store: {digest[:16]} {outcome}', file=sys.stderr)
            print(digest, path)
            return 0
        if a.command == 'get':
            path = lookup(a.sha256)
            if path is None:
                print(f'pinned-store: no object {a.sha256} in {store_root()}', file=sys.stderr)
                return 1
            if a.to:
                shutil.copyfile(path, a.to)
                os.chmod(a.to, 0o755 if os.access(path, os.X_OK) else 0o644)
                if sha256_file(a.to) != path.parent.name:
                    raise StoreError(f'{a.to} does not match {path.parent.name} after the copy')
            print(a.to or path)
            return 0
        if a.command == 'verify':
            rows = check(digests=a.sha256)
            for state, digest, name in rows:
                print(state, digest, name or '-')
            if not rows:
                print('pinned-store: nothing to verify', file=sys.stderr)
            return 0 if rows and all(state == 'ok' for state, _, _ in rows) else 1
        rows = entries()
        if a.json:
            print(json.dumps(rows, indent=1))
        else:
            for e in rows:
                print(e['sha256'], e['size'] if e['size'] is not None else 'MISSING', 'x' if e['executable'] else '-',
                      e['name'] or '-', e['put_at'] or '-', e['note'] or '', sep='  ')
        return 0 if rows else 1
    except (StoreError, OSError) as e:
        print(f'pinned-store: {e}', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
