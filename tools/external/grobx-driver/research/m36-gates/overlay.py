#!/usr/bin/env python3
"""#1332: close grobx 0.155.1's random tests, for M36's exact control arm (GPL research workspace only).

The gates are #714's, ported from grobx 0.73.3 to the M33 pin: the plain run's combinations and
the signature run's zero tests, plus the two random paths 0.155.1 added since, the GF(2) sketches
and a learn run's tests. Each is closed where grobx decides it, in the predicate its reduction and
its call report both read, so the report's `run` line names the mode the run actually took.
Every `Combine` draw is counted so the driver can refuse a closed-gate solve that drew anyway.
"""
import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = '8005a2a1670a7264617a6f49eeb2618d7fa21701'  # grobx 0.155.1 (research/m33-baseline/grobx-pin.sh)
# The upstream files the overlay edits, at PIN. A different file is refused, never patched.
SOURCES = {
    'src/lib.rs': 'ca8bb1ec7cd63cff367fd2e066636d0aeddb6f89dfc54a8af21554d0eaa026b7',
    'src/matrix.rs': '9f21361dc2fd734f5d17f564975a33a97dd9f25c6d45e594e2dcf8e2dd92301a',
    'src/f4.rs': 'c157344552898cec880c8a1e4e6e7c492d25a3ffc4553985f1e3eeb46a3c1610',
    'src/entry.rs': '1450b0ba3fdba15e007ca6d396ff4b9b8f4e02f3f0803090a5e1960055b456cf',
}
# The whole tree at PIN (`tree_digest`): cargo's checkout and `git archive PIN` both give it.
TREE = '2cd275b06e6f42d26714aac68edeb8e565eef443cf74615e7430dd0094302752'
GATE = 'crate::research_gates::random()'


def replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError('gate anchor changed: ' + old[:80])
    return source.replace(old, new, 1)


def matrix(source):
    source = replace(source, '    p >= COMBINES_FROM\n', f'    {GATE} && p >= COMBINES_FROM\n')
    source = replace(source, '    F::LANES == 1 && zero_combinations(p).is_some()\n',
                     f'    {GATE} && F::LANES == 1 && zero_combinations(p).is_some()\n')
    source = replace(source, 'fn sketches(matrix: &Matrix) -> bool {\n',
                     f'fn sketches(matrix: &Matrix) -> bool {{\n    if !{GATE} {{\n        return false;\n    }}\n')
    source = replace(source, '    fn coef(&mut self, p: u64) -> u64 {\n',
                     '    fn coef(&mut self, p: u64) -> u64 {\n        crate::research_gates::drew();\n')
    return replace(source, '    fn word(&mut self) -> u128 {\n',
                   '    fn word(&mut self) -> u128 {\n        crate::research_gates::drew();\n')


def f4(source):
    source = replace(source, '    !T::LISTENS && L::LISTENS && !C::TRACKS\n',
                     f'    {GATE} && !T::LISTENS && L::LISTENS && !C::TRACKS\n')
    return replace(source, '    combines::<F, M, C, T, L>() && F::PACKS\n',
                   f'    {GATE} && combines::<F, M, C, T, L>() && F::PACKS\n')


def entry(source):
    # A closed gate is the reason a run reduces rows on their own; without this the line says `prime`.
    return replace(source, '                ("rows", Some(by.unwrap_or("prime")))\n',
                   f'                ("rows", Some(by.unwrap_or(if {GATE} {{ "prime" }} else {{ "research-gate" }})))\n')


def driver(source):
    """The driver copy: request key `research_random` (default false), the draw check, and identity."""
    source = replace(source, '    let outcome = grobx::groebner(&text, &params).map_err(|e| e.to_string())?;\n',
                     '''    let random = match input.get("research_random") {
        None => false,
        Some(v) => v.as_bool().ok_or("invalid research_random")?,
    };
    let (outcome, draws) = grobx::research_gates::capture(random, || grobx::groebner(&text, &params));
    let outcome = outcome.map_err(|e| e.to_string())?;
    if !random && draws != 0 {
        return Err(format!("random tests drew {draws} times with the gate closed"));
    }
''')
    source = replace(source, '    output["solve_ns"] = json!(solve_ns);\n',
                     '    output["solve_ns"] = json!(solve_ns);\n'
                     '    output["research_gates"] = json!({"random_tests": random, "draws": draws});\n')
    source = replace(source, '"contract":1,"revision":REVISION,',
                     '"contract":1,"configuration":"modified",'
                     '"research_identity":include_str!("../research-identity.json"),"revision":REVISION,')
    return source + '\n' + (HERE / 'driver-tests.rs').read_text()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tree_digest(root):
    """SHA-256 over every file's path and digest, `.git` and cargo's `.cargo-ok` excluded."""
    root = Path(root)
    lines = []
    for path in sorted(p for p in root.rglob('*') if p.is_file()):
        rel = path.relative_to(root)
        if rel.parts[0] in ('.git', '.cargo-ok'):
            continue
        lines.append(f'{rel.as_posix()}\0{sha(path.read_bytes())}\n')
    return sha(''.join(lines).encode())


def check_sources(source):
    for rel, digest in SOURCES.items():
        if sha((source / rel).read_bytes()) != digest:
            raise ValueError(f'{rel} is not grobx {PIN[:8]}')


def apply(source, driver_dir):
    """Patch a copy of the upstream tree and of the driver in place; return the edited upstream files."""
    source, driver_dir = Path(source), Path(driver_dir)
    check_sources(source)
    before = {rel: (source / rel).read_bytes() for rel in SOURCES}
    (source / 'src/research_gates.rs').write_text((HERE / 'gates.rs').read_text())
    lib = source / 'src/lib.rs'
    lib.write_text(lib.read_text() + '\npub mod research_gates;\n')
    for rel, patch in (('src/matrix.rs', matrix), ('src/f4.rs', f4), ('src/entry.rs', entry)):
        path = source / rel
        path.write_text(patch(path.read_text()))
    main = driver_dir / 'src/main.rs'
    main.write_text(driver(main.read_text()))
    changed = {rel: sha((source / rel).read_bytes()) for rel in before if (source / rel).read_bytes() != before[rel]}
    changed['src/research_gates.rs'] = sha((source / 'src/research_gates.rs').read_bytes())
    return changed
