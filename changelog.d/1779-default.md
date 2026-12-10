### Changed

- `FglmOptions::recommended()` sets `wiedemann_workers` to 16 (#1779): the Wiedemann route shares
  its operator–vector products across up to sixteen threads. The lex basis and every counter are
  unchanged; `with_wiedemann_workers(1)` restores one thread.
