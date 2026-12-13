### Changed

- `SignatureTuning::sparse_cubic_linear` is on by default (#1878): at one worker a sparse cubic
  input with no linear generator, which is Poseidon2 at KoalaBear's shape, keeps the signature
  engine. Breaking: a default changes at one worker; the basis does not, and
  `sparse_cubic_linear = false` gives the earlier route back.
