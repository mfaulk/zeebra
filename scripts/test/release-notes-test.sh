#!/usr/bin/env bash
# Tests for scripts/release-notes against fixture changelogs.
set -uo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOL="$HERE/../release-notes"

pass=0 fail=0
check() { # <label> <expected> <actual>
  if [ "$2" = "$3" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    printf 'FAIL  %s\n  expected: %q\n  actual:   %q\n' "$1" "$2" "$3" >&2
  fi
}

WORK=$(mktemp -d "${TMPDIR:-/tmp}/release-notes-test.XXXXXX")
trap 'rm -rf -- "$WORK"' EXIT
CL="$WORK/CHANGELOG.md"
cat >"$CL" <<'EOF'
# Changelog

Preamble.

## [Unreleased]

## [0.2.0] - 2026-11-29

### Added

- Two.

## [0.1.0] - 2026-11-10

First release.

### Added

- One.

[0.2.0]: https://example.invalid/v0.2.0
[0.1.0]: https://example.invalid/v0.1.0
EOF

OUT="" RC=0
run() { OUT=$(bash "$TOOL" "$@" 2>"$WORK/stderr"); RC=$?; }

# A middle section is printed without its heading or surrounding blank lines.
run 0.2.0 "$CL"
check "middle section" $'### Added\n\n- Two.' "$OUT"
check "middle section rc" 0 "$RC"

# The last section stops before the link-reference block.
run 0.1.0 "$CL"
check "last section" $'First release.\n\n### Added\n\n- One.' "$OUT"

# A leading v on the version is accepted, so a tag name can be passed as is.
run v0.2.0 "$CL"
check "v prefix" $'### Added\n\n- Two.' "$OUT"

# A version with no section exits 1 and prints nothing.
run 0.9.0 "$CL"
check "missing rc" 1 "$RC"
check "missing output" "" "$OUT"

# An empty section exits 1, so a release is never published with blank notes.
run Unreleased "$CL"
check "empty rc" 1 "$RC"

# Version dots are literal: 0.1.0 must not match a heading like 0x1y0.
printf '## [0x1y0] - d\n\nWrong.\n' >"$WORK/dots.md"
run 0.1.0 "$WORK/dots.md"
check "literal dots rc" 1 "$RC"

# An unreadable changelog is a failure (2), not an empty section.
run 0.1.0 "$WORK/absent.md"
check "unreadable rc" 2 "$RC"

# The repository's own changelog has a section for every published tag.
for v in 0.1.0 0.2.0 0.3.0 0.4.0 0.5.0 0.6.0; do
  run "$v" "$HERE/../../CHANGELOG.md"
  check "repo changelog $v" 0 "$RC"
done

printf 'release-notes: %d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
