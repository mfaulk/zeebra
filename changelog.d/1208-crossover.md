### Changed

- `fft_multiplication_crossover` (#1208): 256 for BabyBear and KoalaBear on aarch64, where the
  transform runs packed butterflies; 4096 for every other 4-byte field and target, as before.
  Products and `roots` are unchanged in value. Breaking: none.
