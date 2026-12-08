# Study title

- Issue and research note
- Tested commit and binary SHA-256
- Machine, toolchain, build profile, features, and worker count
- Inputs, limits, and commands used to run the campaign

Store raw attempts in `runs.jsonl.gz`. Run `python3 summarize.py` to read them and
report the artifact hash. Extend the summary with the study's reported columns and
reuse the repository's benchmark statistics and campaign helpers where applicable.
