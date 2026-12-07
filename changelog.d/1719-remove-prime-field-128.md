### Removed

- `PrimeFieldElement128`, `Zp221360928884514619393` and `integers::U256` (#1719), deprecated since
  0.1.0. Breaking: use `PrimeFieldElement256` with a two-limb `PrimeModulus256`, as `Proth68Fr`
  does.
