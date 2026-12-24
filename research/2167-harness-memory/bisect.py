#!/usr/bin/env python3
"""Rebuild the lib test harness with one group's test modules disabled (#2167).

usage: HARNESS_SCRATCH=<dir> bisect.py JOBS [GROUP...]
GROUP is a key of GROUPS, 'all', or file:<path>. <dir>/tree.tar is a git archive of Cargo.toml,
Cargo.lock, build.rs, src, examples, benches, tests, .cargo, README.md, docs and tools. Prints one
JSON line a build: the harness rustc's peak RSS and its instantiation counts.
"""
import json, os, pathlib, re, shutil, subprocess, sys, tarfile

# A scratch directory outside the worktree: holds tree.tar, the unpacked tree and the reports.
S = pathlib.Path(os.environ['HARNESS_SCRATCH'])
HERE = pathlib.Path(__file__).resolve().parent
GROUPS = {
    'none': [],
    'grobner/f4': ['src/grobner/f4'],
    'grobner/sigf4': ['src/grobner/sigf4'],
    'grobner/fglm': ['src/grobner/fglm'],
    'grobner/external': ['src/grobner/external'],
    'grobner/rest': ['src/grobner'],  # minus the four above
    'poly': ['src/poly'],
    'fields': ['src/fields'],
    'linalg': ['src/linalg'],
    'other': ['src'],  # minus all above
}
NAMED = ['src/grobner/f4', 'src/grobner/sigf4', 'src/grobner/fglm', 'src/grobner/external']
TOP = ['src/grobner', 'src/poly', 'src/fields', 'src/linalg']
# A test module: `#[cfg(test)]` directly above `mod <name>` (inline or in a file).
MODULE = re.compile(r'#\[cfg\(test\)\]\n(\s*(?:#\[[^\n]*\]\n\s*)*(?:pub(?:\([a-z]+\))? )?mod (?:tests?|\w+_tests?)\b)')

def in_group(path, group):
    p = path.as_posix()
    if group == 'all':
        return True
    if group.startswith('file:'):
        return p == group[5:]
    if group == 'grobner/rest':
        return p.startswith('src/grobner/') and not any(p.startswith(n + '/') for n in NAMED)
    if group == 'other':
        return not any(p.startswith(t + '/') for t in TOP)
    return any(p.startswith(r + '/') for r in GROUPS[group])

def main(group, jobs):
    tree = S / 'tree'
    if tree.exists():
        shutil.rmtree(tree)
    tree.mkdir()
    with tarfile.open(S / 'tree.tar') as tar:
        tar.extractall(tree)
    disabled = 0
    if group != 'none':
        for path in sorted((tree / 'src').rglob('*.rs')):
            rel = path.relative_to(tree)
            if not in_group(rel, group):
                continue
            text = path.read_text()
            new, n = MODULE.subn(r'#[cfg(any())]\n\1', text)
            if n:
                path.write_text(new)
                disabled += n
    mono = S / 'mono-b'
    shutil.rmtree(mono, ignore_errors=True)
    mono.mkdir()
    log = S / 'bisect.time'
    env = dict(os.environ,
               CARGO_TARGET_DIR=str(S / 'target'),
               RUSTC_WRAPPER=str(HERE / 'wrap.sh'), RUSTFLAGS='', RUSTC_BOOTSTRAP='1',
               CARGO_PROFILE_DEV_DEBUG='0', CARGO_PROFILE_DEV_CODEGEN_UNITS='64', CARGO_INCREMENTAL='0',
               HARNESS_TIME=str(log),
               HARNESS_EXTRA=f'-Ztime-passes -Zdump-mono-stats={mono} -Zdump-mono-stats-format=json')
    env.pop('HARNESS_STDOUT', None)
    run = subprocess.run(['cargo', 'test', '--lib', '--no-run', f'-j{jobs}'], cwd=tree, env=env,
                         capture_output=True, text=True)
    if run.returncode:
        errors = [l for l in run.stderr.splitlines() if l.startswith('error')][:8]
        print(json.dumps({'group': group, 'disabled': disabled, 'failed': errors}), flush=True)
        return
    rss = int(re.search(r'(\d+)\s+maximum resident', log.read_text())[1])
    walk = re.search(r'rss:\s*\d+MB ->\s*(\d+)MB[^\n]*monomorphization_collector_graph_walk', run.stderr)
    items = json.loads((mono / 'zeebra.mono_items.json').read_text())
    print(json.dumps({'group': group, 'jobs': jobs, 'disabled': disabled, 'peak_rss_gib': round(rss / 2**30, 2),
                      'after_collector_mb': int(walk[1]) if walk else None,
                      'instantiations': sum(i['instantiation_count'] for i in items),
                      'size_estimate': sum(i['total_estimate'] for i in items)}), flush=True)

if __name__ == '__main__':
    jobs = sys.argv[1]
    for group in sys.argv[2:] or GROUPS:
        main(group, jobs)
