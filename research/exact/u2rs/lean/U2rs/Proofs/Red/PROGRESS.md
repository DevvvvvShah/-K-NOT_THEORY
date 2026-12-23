# uproof-red: progress (both tasks done, `lf.py verify --one`: axioms standard)

- `Proofs/Select/Select.lean`: `U2rs.Select.gw_dominate_total` (any -gwk, any -gwsel; returns; at most
  min(k, gwk) entries, input masks with distinct indices). `gw_dominate_spec_gen`: same shape as
  `WalkTablesPrep.gw_dominate_spec`, with kk <= 10.
- `Proofs/Red/Geom.lean`, `Proofs/Red/Reducer.lean`: `U2rs.Red.reducible_representative` (and the general
  `reducible_ne_one`): on an `IsPolygon`, `Irred` word with 6 <= n <= 56, `reducible = ok (r, _)` gives r != 1.

Left (not in these files):
- connect to callers: the walk proofs still use `gw_dominate_spec` (gwk = 6, gwsel = 0);
  the leaf proof has to show that the array passed to `reducible` is (32,32,32) + vertices of the word.
- `reducible` is proved only for calls that return (no proof of no-panic / termination of the BFS).
