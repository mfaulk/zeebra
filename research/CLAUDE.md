# research

Committed measurement records, one directory per study. The findings themselves are the notes
under `docs/research/`; start from the index there (`docs/research/README.md`), not from here.

- **Search.** The root `.ignore` hides record payloads (JSON, logs, archives) from ripgrep, and
  leaves READMEs and scripts searchable. To search payloads on purpose:
  `rg --no-ignore -g 'research/**' <pattern>`.
- **A new directory** is named `<issue>-<slug>` and has a `README.md` saying what was run, at
  which commit, on which machine and under which build, and which note reports it. Older
  directories are named by milestone or topic; do not rename them, since notes link to them.
- **Records are evidence.** Do not edit or regenerate a committed record to match new code. A
  re-measurement is a new record beside the old one.
- **Provenance.** A document that publishes a timing or memory figure names its commit in its
  header (`tools/check-measurement-provenance.sh`).
- **Scripts.** Start new directories with `tools/templates/research-campaign/`. Its summary
  imports `tools/research_records/` for JSONL and file hashes. Reuse `tools/bench_stats.py`,
  `tools/campaign_record.py` and `tools/campaign_manifest.py` for statistics and campaign records.
- **Size.** Compress raw runs (`.jsonl.gz`). This tree is most of the checkout, and moving it to
  its own repository is planned (#1301).
- A few record files are read by tests (`tests/committed_records.rs`) and by CI; changing a
  record's shape can fail them.
