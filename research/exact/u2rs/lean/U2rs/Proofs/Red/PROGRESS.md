# uproof-red: progress

- (1) `Proofs/Select/Select.lean` (any -gwk, any -gwsel, total correctness of gw_dominate): DONE, verified (lake + axioms). Main: `U2rs.Select.gw_dominate_total`.
- (2) `Proofs/Red/Geom.lean` DONE (builds): flips at any corner and window chords against Reach/Irred
  (`poly_flip`, `no_shortcut`). Next: `Proofs/Red/Reducer.lean` (partial correctness of the translated BFS:
  `reducible = ok (r, _)` implies `r != 1`), loop rule `U2rs.WalkDfs.loop_ok_inv`.
