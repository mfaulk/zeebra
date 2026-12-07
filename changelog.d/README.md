# Changelog fragments

A pull request with a user-visible change adds one file here and does not edit `CHANGELOG.md`.
Two pull requests then never touch the same lines. The release step folds the fragments into
`CHANGELOG.md` (`docs/guide/development.md`, *Releasing*).

Name the file `<issue>.md` or `<issue>-<slug>.md`. Its content is what would go under
`## [Unreleased]`: one or more [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) sections
(`Added`, `Changed`, `Deprecated`, `Removed`, `Fixed`, `Security`), each with its entries.

```markdown
### Added

- `F4Options::conventional()` (#1354): the recommended configuration with the conventional
  graded engine. Breaking: none.
```

An entry is at most 4 lines of 100 columns. Say what changed for a caller and whether it breaks
one; a measurement belongs in the research note, which the entry can link.

`python3 tools/changelog.py check` validates the fragments, and CI runs it.
