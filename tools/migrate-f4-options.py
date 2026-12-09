#!/usr/bin/env python3
"""Rewrite a tree written against the flat `F4Options` (zeebra 0.3) to the grouped one (#1304).

    tools/migrate-f4-options.py literals <file.rs>...     # struct literals, imports, doc mentions
    tools/migrate-f4-options.py accesses [-- <cargo check arguments>]
    tools/migrate-f4-options.py signature <file.rs>...  # 0.6 literals to the preset builder
    cargo fmt

`literals` is lexical and leaves an already grouped literal alone. `accesses` runs `cargo check`
and edits where rustc reports a field missing on `F4Options`, until none is left; it needs the
literals done first, because rustc reports accesses only once names resolve. Both are safe to
repeat. The paths after `literals` may be directories.
For code already on grouped 0.6 options, `signature` converts the non-exhaustive option
literals to `configured` calls and moves the signature tuning fields. Reads of direct signature
tuning fields still work. Move references to research options under `research` and consult the
changelog for statistics literals and any manual edits. `accesses` forwards its arguments to
`cargo check` and defaults to `--all-targets --all-features`, which skips the `#[cfg(test)]` code of
examples marked `test = false`; run it again with `-- --profile test --examples --all-features`.

The old `reduction` field and the new `reduction` group share a name. An old `options.reduction`
is rewritten only where rustc reports a type error mentioning both `F4Reduction` and
`ReductionStrategy`, so a use that type-checks either way, such as printing it with `{:?}`, needs
a hand edit. Macro bodies, doc tests, exhaustive patterns, and the imports of a module that reaches
`F4Options` through `use super::*` may too. A field a branch itself adds
to `F4Options` is the branch's to place in a group; `literals` leaves it at the top level.
"""

import json
import os
import re
import subprocess
import sys

# Group field -> (struct, its fields, a renamed one as (old, new)).
GROUPS = {
    "limits": ("F4Limits", [
        "max_matrix_rows", "max_matrix_columns", "max_live_nonzeros", "max_live_bytes",
        "max_batches", "max_wall_time", "max_basis_elements",
    ]),
    "pairs": ("F4Pairs", [
        "criteria", "schedule", "hilbert", "pair_multiples", "max_pairs_per_batch",
    ]),
    "reduction": ("F4Reduction", [
        "elimination", ("reduction", "strategy"), "reducer_selection", "reducer_cache",
        "reduce_batch_rows", "interreduction", "tail_only_interreduction", "gf2_elimination",
        "batch_order", "promote_first", "graded_engine", "signature_id_terms",
    ]),
    "parallel": ("F4Parallel", [
        ("parallel_forward", "forward"), ("parallel_symbolic", "symbolic"),
    ]),
    "lanes": ("F4Lanes", [
        "prime31_lane", "prime64_lane", "forward_lane_min_reuse", "small_prime_lane",
        ("lane_min_entries", "min_entries"), "signature_prime31_lane", "signature_prime64_lane",
    ]),
    "verification": ("F4Verification", ["certify", "max_certify_time", "monte_carlo"]),
    "diagnostics": ("F4Diagnostics", [
        "measure_stages", "measure_divmask", "count_interreduction", "profile_degrees",
    ]),
}

# Old field -> (group field, struct, new field).
FIELDS = {}
for _group, (_struct, _fields) in GROUPS.items():
    for _field in _fields:
        _old, _new = _field if isinstance(_field, tuple) else (_field, _field)
        FIELDS[_old] = (_group, _struct, _new)

PRESETS = ("default", "baseline", "recommended")
TOKEN = re.compile(
    r"""//[^\n]*|/\*.*?\*/|b?r(?P<h>\#*)".*?"(?P=h)|b?"(?:\\.|[^"\\])*"|b?'(?:\\[^\n']+|[^\\'\n])'""",
    re.S,
)


def mask(text):
    """`text` with comments, strings and character literals blanked, offsets unchanged."""
    return TOKEN.sub(lambda m: re.sub(r"[^\n]", " ", m.group()), text)


def closing(masked, start):
    """The offset of the brace closing the one at `start`."""
    depth = 0
    for at in range(start, len(masked)):
        depth += (masked[at] == "{") - (masked[at] == "}")
        if depth == 0:
            return at
    raise ValueError("unbalanced braces")


def split_fields(text, masked, start, end):
    """The comma-separated segments of `text[start:end]`, each with its comments."""
    segments, depth, last, at = [], 0, start, start
    while at < end:
        char = masked[at]
        depth += (char in "([{") - (char in ")]}")
        if char == "," and depth == 0:
            segment = text[last:at]
            # A comment ending the field's line belongs to that field, not to the next.
            trailing = re.compile(r"[ \t]*//[^\n]*").match(text, at + 1, end)
            after = at + 1
            comment = ""
            if trailing:
                comment, after = trailing.group(), trailing.end()
            segments.append((segment, masked[last:at], comment))
            last = at = after
            continue
        at += 1
    if text[last:end].strip():
        code = last + len(masked[last:end].rstrip())
        segments.append((text[last:code], masked[last:code], text[code:end].rstrip()))
    return segments


def group_literal(prefix, body, masked_body):
    """The grouped form of a literal's body, or None if it has no flat field."""
    segments = split_fields(body, masked_body, 0, len(body))
    groups, plain, base = {}, [], None
    for segment, masked, comment in segments:
        code = masked.strip()
        if not code:
            plain.append(comment.strip())
            continue
        if code.startswith(".."):
            base = segment.strip()
            continue
        match = re.match(r"(?:#\[[^\]]*\]\s*)*(\w+)\s*(:)?", code)
        name = match.group(1) if match else None
        value = code[match.end():].strip() if match and match.group(2) else ""
        grouped = name in GROUPS and re.match(r"(?:\w+::)*%s\b" % GROUPS[name][0], value)
        if name not in FIELDS or grouped or (name == "reduction" and value.endswith(".reduction")):
            plain.append(segment.strip("\n") + "," + comment)
            continue
        group, _, new = FIELDS[name]
        if new != name:
            at = masked.index(code) + match.start(1)
            rest = segment[at + len(name):]
            segment = segment[:at] + new + (rest if match.group(2) else ": " + name + rest)
        groups.setdefault(group, []).append((segment.strip("\n"), comment))
    if not groups:
        return None
    out = []
    for group, fields in groups.items():
        struct = GROUPS[group][0]
        inner = "\n".join(segment + "," + comment for segment, comment in fields)
        if base is not None and len(fields) < len(GROUPS[group][1]):
            inner += "\n" + inner_base(base, prefix, group, struct)
        out.append("%s: %s%s {\n%s\n}," % (group, prefix, struct, inner))
    out += plain
    if base is not None and len(groups) + len(plain) < len(GROUPS):
        out.append(base)
    return "\n" + "\n".join(out) + "\n"


def inner_base(base, prefix, group, struct):
    """The `..base` of one group, given the literal's own."""
    expression = base[2:].strip()
    preset = re.fullmatch(r"(?:\w+::)*F4Options::(\w+)\(\)", expression)
    if preset and preset.group(1) in PRESETS:
        return "..%s%s::%s()" % (prefix, struct, preset.group(1))
    if re.fullmatch(r"(?:Default|<_>)::default\(\)", expression):
        return base
    expression = re.sub(r"\.clone\(\)$", "", expression)
    if re.fullmatch(r"\*[\w.]+", expression):
        expression = expression[1:]
    return "..%s.%s" % (expression, group)


def literals(text):
    """Every flat `F4Options { .. }` literal grouped, and the sub-structs imported."""
    matches = list(re.finditer(r"((?:\b\w+::)*)\bF4Options\s*\{", mask(text)))
    # Innermost and last first, so earlier offsets stay valid.
    for match in reversed(matches):
        masked = mask(text)
        before = masked[: match.start()].rstrip()
        if re.search(r"(->\s*(&\s*('\w+\s*)?(mut)?)?|\b(struct|impl|for))$", before):
            continue
        start = match.end() - 1
        end = closing(masked, start)
        body = group_literal(match.group(1), text[start + 1:end], masked[start + 1:end])
        if body is None:
            continue
        text = text[: start + 1] + body + text[end:]
    return import_structs(constants(text))


def import_structs(text):
    """Import each sub-struct beside the `use` of `F4Options` that covers where it is named."""
    masked = mask(text)
    scopes, imported = [], []
    structs = "|".join(struct for struct, _ in GROUPS.values())
    for use in re.finditer(r"\buse\s[^;]*;", masked):
        name = re.search(r"\bF4Options\b(?!\s+as\b)", use.group())
        named = set(re.findall(r"\b(?:%s)\b" % structs, use.group()))
        if not name and not named:
            continue
        depth, at = 0, use.start()
        while at > 0 and depth >= 0:
            at -= 1
            depth += (masked[at] == "}") - (masked[at] == "{")
        end = closing(masked, at) if depth < 0 else len(text)
        imported.append((at, end, named))
        if name:
            scopes.append((at, end, use.start() + name.start(), use.group(), set()))
    for found in re.finditer(r"(?<!::)\b(%s)\b\s*(?:\{|::)" % structs, masked):
        covers = [named for at, end, named in imported if at <= found.start() < end]
        enclosing = [s for s in scopes if s[0] <= found.start() < s[1]]
        if enclosing and not any(found.group(1) in named for named in covers):
            max(enclosing, key=lambda s: s[0])[4].add(found.group(1))
    for _, _, name, use, used in sorted(scopes, key=lambda s: -s[2]):
        missing = sorted(s for s in used if not re.search(r"\b%s\b" % s, use))
        if not missing:
            continue
        names = ", ".join(["F4Options"] + missing)
        if re.search(r"::\s*F4Options\s*;$", use):
            names = "{%s}" % names
        text = text[:name] + names + text[name + len("F4Options"):]
    return text


def mentions(text):
    """`F4Options::field` in comments and prose, as the field's new path."""
    names = "|".join(sorted(FIELDS, key=len, reverse=True))

    def path(old):
        return "%s::%s" % FIELDS[old][1:]

    text = re.sub(
        r"(//[/!][^\n]*)\[`F4Options::(%s)`\](?!\(|: [\w:]+::F4Options::)" % names,
        lambda m: "%s[`%s`](crate::grobner::%s)" % (m.group(1), path(m.group(2)), path(m.group(2))),
        text,
    )
    text = re.sub(
        r"\]\((?:\w+::)*F4Options::(%s)\)" % names,
        lambda m: "](crate::grobner::%s)" % path(m.group(1)),
        text,
    )
    return re.sub(r"\bF4Options::(%s)\b(?!\()" % names, lambda m: path(m.group(1)), text)


def constants(text):
    """The one associated constant that moved to its group."""
    return text.replace("F4Options::FORWARD_LANE_MIN_REUSE", "F4Lanes::FORWARD_LANE_MIN_REUSE")


def edits(message):
    """The (file, byte offset, length, replacement) edits one rustc diagnostic calls for."""
    text = message["message"]
    code = (message.get("code") or {}).get("code")
    missing = re.match(r"no field `(\w+)` on type `[^`]*\bF4Options\b", text)
    if code == "E0609" and missing and missing.group(1) in FIELDS:
        group, _, new = FIELDS[missing.group(1)]
        for span in message["spans"]:
            if span["is_primary"]:
                yield span, missing.group(1), "%s.%s" % (group, new)
        return
    whole = json.dumps(message)
    if "F4Reduction" in whole and "ReductionStrategy" in whole:
        for span in message["spans"]:
            yield span, None, ".strategy"


def accesses(arguments):
    """Repeat `cargo check`, grouping each access it rejects, until it rejects none."""
    command = ["cargo", "check", "--message-format=json", "--keep-going"]
    command += arguments or ["--all-targets", "--all-features"]
    while True:
        output = subprocess.run(command, stdout=subprocess.PIPE, text=True, check=False)
        changes, errors = {}, 0
        for line in output.stdout.splitlines():
            record = json.loads(line) if line.startswith("{") else {}
            message = record.get("message")
            if record.get("reason") != "compiler-message" or message["level"] != "error":
                continue
            errors += 1
            for span, old, new in edits(message):
                changes.setdefault(span["file_name"], set()).add(
                    (span["byte_start"], span["byte_end"], old or "", new)
                )
        applied = 0
        for name, spans in changes.items():
            with open(name, "rb") as file:
                data = file.read()
            for start, end, old, new in sorted(spans, reverse=True):
                found = data[start:end].decode()
                if old and found == old:
                    data = data[:start] + new.encode() + data[end:]
                elif not old:
                    # rustc may mark either operand of a comparison, so take the whole lines.
                    first = data.rfind(b"\n", 0, start) + 1
                    last = data.find(b"\n", end)
                    lines = re.sub(
                        rb"\.reduction\b(?!\s*[.({=])", b".reduction" + new.encode(), data[first:last]
                    )
                    if lines == data[first:last]:
                        continue
                    data = data[:first] + lines + data[last:]
                else:
                    continue
                applied += 1
            with open(name, "wb") as file:
                file.write(data)
        print("%d errors, %d accesses rewritten" % (errors, applied), file=sys.stderr)
        if not applied:
            return 1 if output.returncode else 0


def rust_files(paths):
    for path in paths:
        if os.path.isfile(path):
            yield path
        for directory, children, names in os.walk(path):
            children[:] = [c for c in children if c != "target" and not c.startswith(".")]
            yield from (os.path.join(directory, n) for n in names if n.endswith(".rs"))


SIGNATURE_FIELDS = frozenset("""
    allow_graded_lex band band_cascade band_min_sparse_percent check_signatures column_scan
    id_terms interreduction_lane interreduction_team keep_cascade lead_ideal_stop lead_index
    narrow_columns packed_keys parallel_symbolic prime31_lane prime31_lane_min_reuse
    prime64_lane prime64_lane_min_reuse row_reuse shared_coefficients syzygy_levels table_prefetch
""".split())
SIGNATURE_RESEARCH_FIELDS = frozenset("""
    adjacent adjacent_budget carry early_stop false_zero interreduction_live_entries past_lead
    reference_pairs reuse_census row_sketch run_test tail_store_census variant
""".split())
SIGNATURE_MIRRORS = frozenset("""
    band band_cascade id_terms interreduction_team keep_cascade parallel_symbolic
    prime31_lane prime64_lane shared_coefficients
""".split())


def field_parts(raw, code):
    """Split an ordinary or shorthand Rust field into its prefix, name and value."""
    field = re.search(r'(?:#\[[^\]]*\]\s*)*(\w+)\s*(?::\s*|$)', code.strip())
    if not field or field.start():
        raise ValueError(f'unsupported field initializer: {raw.strip()}')
    offset = code.index(code.strip())
    name = field[1]
    prefix = raw[:offset + field.start(1)].strip()
    value = raw[offset + field.end():].strip() or name
    return prefix, name, value


def signature_builder(text):
    """Convert old options literals to the preset builder and grouped signature controls."""
    pattern = r'((?:\b\w+::)*(F4Options|SigF4Options))\s*\{'
    for match in reversed(list(re.finditer(pattern, mask(text)))):
        masked = mask(text)
        if re.search(r'(?:->|\b(?:struct|impl|for))\s*$', masked[:match.start()]):
            continue
        start = match.end() - 1
        end = closing(masked, start)
        base = f'{match[1]}::default()'
        statements = []
        for raw, code, comment in split_fields(text, masked, start + 1, end):
            if not code.strip():
                continue
            if code.strip().startswith('..'):
                base = raw.strip()[2:].strip()
                if re.fullmatch(r'(?:Default|<_>)::default\(\)', base):
                    base = f'{match[1]}::default()'
                elif not re.fullmatch(r'(?:\w+::)+\w+\(\)', base):
                    base = f'({base}).clone()'
                continue
            prefix, name, value = field_parts(raw, code)
            target = name
            if match[2] == 'SigF4Options':
                if name in SIGNATURE_FIELDS:
                    target = f'tuning.{name}'
                elif name in SIGNATURE_RESEARCH_FIELDS:
                    target = f'research.{name}'
            elif name in {'lanes', 'reduction'}:
                value_mask = mask(value)
                nested = re.match(r'(?:\w+::)*(?:F4Lanes|F4Reduction)\s*\{', value_mask)
                if nested:
                    begin = nested.end() - 1
                    finish = closing(value_mask, begin)
                    kept = []
                    for inner, inner_code, trailing in split_fields(value, value_mask, begin + 1, finish):
                        if not inner_code.strip():
                            continue
                        if inner_code.strip().startswith('..'):
                            kept.append(inner.strip())
                            continue
                        attrs, key, expression = field_parts(inner, inner_code)
                        if key.startswith('signature_') and key[10:] in SIGNATURE_MIRRORS:
                            statement = f'configured.signature.{key[10:]} = {expression};'
                            statements.append(f'{attrs}\n{{ {statement} }}' if attrs else statement)
                        else:
                            kept.append(inner.strip() + ',' + trailing)
                    value = value[:begin + 1] + '\n' + '\n'.join(kept) + '\n' + value[finish:]
            statement = f'configured.{target} = {value};{comment}'
            statements.append(f'{prefix}\n{{ {statement}\n}}' if prefix else statement)
        replacement = f'{base}.configured(|configured| {{\n' + '\n'.join(statements) + '\n})'
        text = text[:match.start()] + replacement + text[end + 1:]
    for name in SIGNATURE_MIRRORS:
        text = re.sub(r'\.(?:lanes|reduction)\s*\.signature_' + name + r'\b',
                      '.signature.' + name, text)
    return text


def main(arguments):
    if arguments[:1] == ["accesses"]:
        return accesses([a for a in arguments[1:] if a != "--"])
    if arguments[:1] not in (["literals"], ["signature"]) or len(arguments) < 2:
        print(__doc__, file=sys.stderr)
        return 64
    for path in rust_files(arguments[1:]):
        with open(path, encoding="utf-8") as file:
            before = file.read()
        after = (signature_builder(before) if arguments[0] == "signature"
                 else mentions(literals(before)))
        if after != before:
            with open(path, "w", encoding="utf-8") as file:
                file.write(after)
            print(path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
