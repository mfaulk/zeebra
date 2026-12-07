#!/usr/bin/env python3
"""Fail when a `research-*` Cargo feature has no owner, or has outlived it without a reason (#1711).

    tools/check-research-features.py [--root DIR] [--online | --states FILE]

A research feature is an instrument for one study. The comment directly above it in Cargo.toml
must carry one of

    # Owner: #1234            the issue the instrument serves (several: `#1234, #1250`)
    # Standing: <reason>      not tied to one issue, and why it stays

and, once every owner issue is closed, the instrument is deleted with its feature unless the
comment also says why it remains:

    # Kept: <reason>

With no flag only the comments are checked, which needs no network and is what CI runs. `--online`
asks GitHub for each owner's state through `gh`; `--states FILE` reads the same answers from a JSON
object of issue number to "OPEN" or "CLOSED". Both print the audit as a Markdown table.

Exit 0: every feature is accounted for. 1: findings, one line each on stderr. 2: the check could
not run (no manifest, no features table, or an issue state could not be read), which is not a pass.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

FEATURE = re.compile(r'^(research-[a-z0-9-]+)\s*=')
OWNER = re.compile(r'^#\s*Owner:\s*(.*)$')
STANDING = re.compile(r'^#\s*Standing:\s*(\S.*)$')
KEPT = re.compile(r'^#\s*Kept:\s*(\S.*)$')
ISSUES = re.compile(r'^#\d+(,\s*#\d+)*$')


class CannotRun(Exception):
    pass


def read_features(manifest):
    """[(name, owners, standing, kept, problem)] for each research feature, in manifest order."""
    try:
        lines = manifest.read_text().splitlines()
    except OSError as error:
        raise CannotRun(f'{manifest}: {error}') from None
    if '[features]' not in lines:
        raise CannotRun(f'{manifest}: no [features] table')
    features = []
    comment = []
    for line in lines[lines.index('[features]') + 1:]:
        if line.startswith('['):
            break
        if line.startswith('#'):
            comment.append(line)
            continue
        match = FEATURE.match(line)
        if match:
            features.append((match.group(1), *read_comment(comment)))
        comment = []
    return features


def read_comment(comment):
    owners, standing, kept, problem = [], None, None, None
    owner_lines = 0
    for line in comment:
        if match := OWNER.match(line):
            owner_lines += 1
            text = match.group(1).strip()
            if ISSUES.match(text):
                owners = [int(number) for number in re.findall(r'\d+', text)]
            else:
                problem = f'"Owner: {text}" is not a list of issues such as "#1234" or "#1234, #1250"'
        elif match := STANDING.match(line):
            standing = match.group(1)
        elif match := KEPT.match(line):
            kept = match.group(1)
    if problem is None:
        if owner_lines > 1:
            problem = 'more than one "Owner:" line'
        elif owners and standing:
            problem = 'both "Owner:" and "Standing:"; a feature is one or the other'
        elif not owners and not standing:
            problem = 'no "# Owner: #<issue>" or "# Standing: <reason>" line in the comment above it'
    return owners, standing, kept, problem


def fetch_states(numbers):
    states = {}
    for number in numbers:
        try:
            result = subprocess.run(['gh', 'issue', 'view', str(number), '--json', 'state', '-q', '.state'],
                                    capture_output=True, text=True, check=False)
        except OSError as error:
            raise CannotRun(f'gh: {error}') from None
        state = result.stdout.strip()
        if result.returncode != 0 or state not in ('OPEN', 'CLOSED'):
            raise CannotRun(f'could not read the state of #{number}: {result.stderr.strip() or state!r}')
        states[number] = state
    return states


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--online', action='store_true')
    source.add_argument('--states', type=Path)
    args = parser.parse_args()
    try:
        features = read_features(args.root / 'Cargo.toml')
        findings = [f'{name}: {problem}' for name, _, _, _, problem in features if problem]
        states = None
        if args.online or args.states:
            numbers = sorted({number for _, owners, _, _, _ in features for number in owners})
            if args.online:
                states = fetch_states(numbers)
            else:
                try:
                    states = {int(k): v for k, v in json.loads(args.states.read_text()).items()}
                except (OSError, ValueError) as error:
                    raise CannotRun(f'{args.states}: {error}') from None
                missing = [n for n in numbers if states.get(n) not in ('OPEN', 'CLOSED')]
                if missing:
                    raise CannotRun('no state for ' + ', '.join(f'#{n}' for n in missing))
    except CannotRun as error:
        print(f'check-research-features: {error}', file=sys.stderr)
        return 2
    if states is not None:
        print('| Feature | Owner | State | Verdict |')
        print('|---|---|---|---|')
        for name, owners, standing, kept, problem in features:
            if problem:
                verdict = 'malformed'
            elif standing:
                verdict = f'standing: {standing}'
            elif any(states[number] == 'OPEN' for number in owners):
                verdict = 'live'
            elif kept:
                verdict = f'kept: {kept}'
            else:
                verdict = '**retire, or say why it stays**'
                findings.append(f'{name}: every owner issue is closed and there is no "# Kept: <reason>" line')
            owner_text = ', '.join(f'#{number}' for number in owners) or '-'
            state_text = ', '.join(states[number].lower() for number in owners) or '-'
            print(f'| `{name}` | {owner_text} | {state_text} | {verdict} |')
    if findings:
        print('\n'.join(findings), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
