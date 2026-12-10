### Changed

- `FglmOptions::recommended()` routes a dense last operator by `DenseOperatorRule::OperationCount`
  (#1233). The lex basis is unchanged; `conversion_route` changes where the last operator holds
  between about 0.18 and 0.47 of a dense matrix's cells. `QuarterDense` restores the old rule.
