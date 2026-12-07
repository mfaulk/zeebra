#!/usr/bin/env python3
"""Changelog fragments: `check` validates changelog.d/, `assemble` folds it into CHANGELOG.md.

A pull request records a user-visible change in its own file, `changelog.d/<issue>[-slug].md`, so
two pull requests never edit the same lines. The release step runs `assemble`, which moves every
fragment's entries under `## [Unreleased]` and deletes the fragments.

Exit status: 0 success, 1 a malformed fragment (named on stderr), 2 the read or write failed.
"""
import argparse
import re
import sys
from pathlib import Path

SECTIONS = ['Added', 'Changed', 'Deprecated', 'Removed', 'Fixed', 'Security']
NAME = re.compile(r'^(\d+)(-[a-z0-9][a-z0-9-]*)?\.md$')
MAX_COLUMNS = 100
MAX_LINES = 4
UNRELEASED = '## [Unreleased]'


def parse_sections(lines, where, errors):
    """Split lines into {section: [entry, ...]}; an entry is a bullet's lines joined by newlines."""
    sections = {}
    current = None
    entry = None
    for number, line in enumerate(lines, 1):
        at = f'{where}:{number}'
        if line.startswith('### '):
            current = line[4:].strip()
            entry = None
            if current not in SECTIONS:
                errors.append(f'{at}: section "{current}" is not one of {", ".join(SECTIONS)}')
            sections.setdefault(current, [])
        elif line.startswith('- '):
            if current is None:
                errors.append(f'{at}: an entry before any "### <section>" heading')
                current = SECTIONS[0]
                sections.setdefault(current, [])
            entry = [line]
            sections[current].append(entry)
        elif line.startswith('  ') and line.strip() and entry is not None:
            entry.append(line)
        elif line.strip():
            errors.append(f'{at}: neither a section heading, an entry ("- ") nor its continuation')
    return {name: ['\n'.join(e) for e in entries] for name, entries in sections.items()}


def read_fragments(root):
    """Return ([(issue, name, sections)], errors) for changelog.d/, newest issue first."""
    directory = root / 'changelog.d'
    fragments = []
    errors = []
    if not directory.is_dir():
        return fragments, errors
    for path in sorted(directory.iterdir()):
        if path.name == 'README.md':
            continue
        where = f'changelog.d/{path.name}'
        match = NAME.match(path.name)
        if not match:
            errors.append(f'{where}: name must be <issue>.md or <issue>-<slug>.md')
            continue
        before = len(errors)
        sections = parse_sections(path.read_text().splitlines(), where, errors)
        entries = [e for section in sections.values() for e in section]
        if not entries:
            errors.append(f'{where}: no entries')
        for name, section in sections.items():
            if not section:
                errors.append(f'{where}: section "{name}" has no entries')
        for entry in entries:
            lines = entry.split('\n')
            first = lines[0][:40]
            if len(lines) > MAX_LINES:
                errors.append(f'{where}: entry "{first}…" is {len(lines)} lines; the limit is '
                              f'{MAX_LINES}. Measurements belong in the research note')
            if any(len(line) > MAX_COLUMNS for line in lines):
                errors.append(f'{where}: entry "{first}…" has a line over {MAX_COLUMNS} columns')
        if len(errors) == before:
            fragments.append((int(match.group(1)), path, sections))
    fragments.sort(key=lambda fragment: (-fragment[0], fragment[1].name))
    return fragments, errors


def assemble(root, fragments):
    changelog = root / 'CHANGELOG.md'
    lines = changelog.read_text().splitlines()
    try:
        start = lines.index(UNRELEASED)
    except ValueError:
        raise OSError(f'CHANGELOG.md has no "{UNRELEASED}" heading') from None
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith('## ')), len(lines))
    errors = []
    existing = parse_sections(lines[start + 1:end], 'CHANGELOG.md [Unreleased]', errors)
    if errors:
        raise OSError('; '.join(errors))
    merged = {}
    for _, _, sections in fragments:
        for name, entries in sections.items():
            merged.setdefault(name, []).extend(entries)
    for name, entries in existing.items():
        merged.setdefault(name, []).extend(entries)
    block = [UNRELEASED, '']
    for name in SECTIONS:
        if merged.get(name):
            block += [f'### {name}', '', *merged[name], '']
    changelog.write_text('\n'.join(lines[:start] + block + lines[end:]) + '\n')
    for _, path, _ in fragments:
        path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('command', choices=['check', 'assemble'])
    args = parser.parse_args()
    try:
        fragments, errors = read_fragments(args.root)
        if errors:
            print('\n'.join(errors), file=sys.stderr)
            return 1
        if args.command == 'assemble' and fragments:
            assemble(args.root, fragments)
            print(f'assembled {len(fragments)} fragment(s) into CHANGELOG.md')
    except (OSError, UnicodeDecodeError) as error:
        print(f'changelog: {error}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
