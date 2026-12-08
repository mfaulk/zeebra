# M41 campaign controls on macOS

**Measured at:** `4f4e5618` for the full `m34_matrix` runs and `86e13bf1` for the
explicit 4,096-dimension conversion control. Both use optimized builds on a Mac16,7 with
macOS 15.7.3 and rustc 1.95.0. The latter build retained only the control shapes.

[The research note](../../docs/research/m41-laptop-controls.md) describes the results.
The compressed JSON lines are the runner replies. Rows were regenerated from the campaign
manifest, which compares their normalized identities with its frozen entries. The lex and
point replies hash the lex basis, whereas the GB replies hash the grevlex basis.

Rebuild and regenerate any one of the original rows with:

```sh
cargo build --release --features research-sigf4 \
  --example m33_qualify --example sig_f4_study --example m34_matrix
bin="${CARGO_TARGET_DIR:-target}/release/examples"
tools/campaign_manifest.py catalog --bin "$bin" --row mq-full-13-s0@m31 > catalog.json
"$bin/m34_matrix" --catalog catalog.json --id mq-full-13-s0@m31 \
  --engine adaptive --workers 8 --memory-ceiling 12G --wall-s 360 --stages --task gb
```

Use `--task lex --conversion-dimension 4096` for the explicit Katsura control, and
`--task point` for the separate dense-MQ point check. The host runner's reservation and
RSS accounting are Linux-specific. The 12 GiB option set the solver budgets on this laptop.
