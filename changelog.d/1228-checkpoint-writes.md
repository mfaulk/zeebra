### Fixed

- F4, Wiedemann and resultant checkpoint writes now preserve occupied temporary files
  and isolate concurrent writes. On Unix they also sync the current directory for a
  bare filename (#1228). Breaking: none.
